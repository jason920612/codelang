#ifndef _WIN32
#define _POSIX_C_SOURCE 200809L
#endif
#include "host.h"
#include "common.h"

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
typedef HANDLE File;
typedef wchar_t Path;
static Path *native_path(const char *s) {
    int n = MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, NULL, 0);
    if (!n) fail("invalid UTF-8 argument");
    Path *p = alloc((size_t)n * sizeof *p);
    if (!MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, s, -1, p, n))
        fail("cannot convert UTF-8 argument");
    return p;
}
static int separator(char c) { return c == '/' || c == '\\'; }
static void close_input(File f) { CloseHandle(f); }
#else
#include <fcntl.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
typedef int File;
typedef char Path;
static int separator(char c) { return c == '/'; }
static void close_input(File f) { close(f); }
#endif

enum { GRAPH_LIMIT = 16 * 1024 * 1024, CHUNK = 1024 * 1024 };

/* argv[0] may be a bare command name. Never search PATH when reentering
   the driver to prepare the initial verifier. */
const char *driver_path(const char *fallback) {
#ifdef _WIN32
    wchar_t *path = alloc(32768 * sizeof *path);
    DWORD n = GetModuleFileNameW(NULL, path, 32768);
    if (!n || n >= 32768) fail("cannot locate running compiler");
    char *result = alloc(4 * (size_t)n + 1);
    if (!WideCharToMultiByte(CP_UTF8, WC_ERR_INVALID_CHARS, path, (int)n, result, (int)n * 4, NULL, NULL))
        fail("invalid compiler path");
    (void)fallback;
    return result;
#elif defined(__APPLE__)
    (void)fallback;
    uint32_t size = 0;
    _NSGetExecutablePath(NULL,&size);
    char *path = alloc(size);
    if (_NSGetExecutablePath(path,&size)) fail("cannot locate running compiler");
    return path;
#else
    return access("/proc/self/exe", X_OK) == 0 ? "/proc/self/exe" : fallback;
#endif
}

int file_present(const char *path) {
#ifdef _WIN32
    return GetFileAttributesW(native_path(path)) != INVALID_FILE_ATTRIBUTES;
#else
    return access(path, F_OK) == 0;
#endif
}

/* Read to EOF or one byte past the expected limit. Files and compiler
   output are binary streams, including on Windows. */
static int receive(File f, char *buf, size_t capacity, size_t *len) {
    *len = 0;
    while (*len < capacity) {
        size_t want = capacity - *len;
        if (want > CHUNK) want = CHUNK;
#ifdef _WIN32
        DWORD got;
        if (!ReadFile(f, buf + *len, (DWORD)want, &got, NULL))
            return GetLastError() == ERROR_BROKEN_PIPE;
#else
        ssize_t got = read(f, buf + *len, want);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) return 0;
#endif
        if (!got) break;
        *len += (size_t)got;
    }
    return 1;
}

#ifdef _WIN32
/* Quote every argument for the Windows CRT. A run of backslashes is
   doubled only before a quote or the closing delimiter. */
static Path *command_line(const char *const argv[]) {
    size_t size = 0;
    for (size_t i = 0; argv[i]; i++) {
        size_t n = strlen(argv[i]);
        if (n > 4 * 32767 || size > 8 * 32767) fail("compiler command too long");
        size += 3 + 2 * n;
    }
    char *line = alloc(size), *out = line;
    for (size_t i = 0; argv[i]; i++) {
        if (i) *out++ = ' ';
        *out++ = '"';
        const char *p = argv[i];
        while (*p) {
            const char *start = p;
            while (*p == '\\') *out++ = *p++;
            if (*p == '"' || !*p) {
                while (start < p) { *out++ = '\\'; start++; }
                if (!*p) break;
                *out++ = '\\';
            }
            *out++ = *p++;
        }
        *out++ = '"';
    }
    return native_path(line);
}

static HANDLE inherit(DWORD id) {
    HANDLE h = GetStdHandle(id), copy;
    if (!h || h == INVALID_HANDLE_VALUE) return NULL;
    if (!DuplicateHandle(GetCurrentProcess(), h, GetCurrentProcess(), &copy,
                         0, TRUE, DUPLICATE_SAME_ACCESS)) fail("cannot inherit standard stream");
    return copy;
}
#endif

const char *run_graph(const char *const argv[], size_t *len) {
    if (!argv || !argv[0] || !*argv[0]) fail("missing compiler path");
    char *buf = malloc(GRAPH_LIMIT + 1);
    if (!buf) fail("out of memory");
#ifdef _WIN32
    SECURITY_ATTRIBUTES sa = {sizeof sa, NULL, TRUE};
    HANDLE input, output;
    if (!CreatePipe(&input, &output, &sa, 0) ||
        !SetHandleInformation(input, HANDLE_FLAG_INHERIT, 0)) fail("cannot create compiler pipe");
    STARTUPINFOW si = {0};
    si.cb = sizeof si;
    si.dwFlags = STARTF_USESTDHANDLES;
    si.hStdInput = inherit(STD_INPUT_HANDLE);
    si.hStdOutput = output;
    si.hStdError = inherit(STD_ERROR_HANDLE);
    PROCESS_INFORMATION pi;
    if (!CreateProcessW(native_path(argv[0]), command_line(argv), NULL, NULL, TRUE,
                        0, NULL, NULL, &si, &pi)) fail("cannot execute %s", argv[0]);
    CloseHandle(pi.hThread);
    CloseHandle(output);
    if (si.hStdInput) CloseHandle(si.hStdInput);
    if (si.hStdError) CloseHandle(si.hStdError);
#else
    int ends[2];
    if (pipe(ends)) fail("cannot create compiler pipe");
    pid_t child = fork();
    if (child < 0) fail("cannot start compiler");
    if (!child) {
        close(ends[0]);
        if (ends[1] != STDOUT_FILENO) {
            if (dup2(ends[1], STDOUT_FILENO) < 0) _exit(127);
            close(ends[1]);
        }
        execv(argv[0], (char *const *)argv);
        perror(argv[0]);
        _exit(127);
    }
    int input = ends[0];
    close(ends[1]);
#endif
    int ok = receive(input, buf, GRAPH_LIMIT + 1, len) && *len <= GRAPH_LIMIT;
    close_input(input);
#ifdef _WIN32
    if (!ok) TerminateProcess(pi.hProcess, 1);
    DWORD status;
    if (WaitForSingleObject(pi.hProcess, INFINITE) != WAIT_OBJECT_0 ||
        !GetExitCodeProcess(pi.hProcess, &status)) fail("cannot wait for compiler");
    CloseHandle(pi.hProcess);
#else
    if (!ok) kill(child, SIGKILL);
    int status;
    while (waitpid(child, &status, 0) < 0) if (errno != EINTR) fail("cannot wait for compiler");
    status = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
#endif
    if (!ok) fail("could not read compiler graph within 16 MiB");
    if (status) exit((int)status);
    char *result = alloc(*len + 1);
    memcpy(result, buf, *len);
    free(buf);
    return result;
}

#ifdef _WIN32
static HANDLE open_input(const char *path, DWORD access) {
    return CreateFileW(native_path(path), access, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
                       NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, NULL);
}

static int identity(const char *path, BY_HANDLE_FILE_INFORMATION *info) {
    HANDLE f = open_input(path, 0);
    if (f == INVALID_HANDLE_VALUE) return 0;
    int ok = GetFileInformationByHandle(f, info);
    CloseHandle(f);
    return ok;
}
#endif

const char *read_file(const char *path, size_t limit, size_t *len) {
    *len = 0;
    uint64_t size = UINT64_MAX;
#ifdef _WIN32
    HANDLE f = open_input(path, GENERIC_READ);
    if (f == INVALID_HANDLE_VALUE) return NULL;
    BY_HANDLE_FILE_INFORMATION info;
    if (GetFileType(f) == FILE_TYPE_DISK && GetFileInformationByHandle(f, &info) &&
        !(info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY))
        size = (uint64_t)info.nFileSizeHigh << 32 | info.nFileSizeLow;
#else
    int f = open(path, O_RDONLY | O_NONBLOCK);
    if (f < 0) return NULL;
    struct stat st;
    if (!fstat(f, &st) && S_ISREG(st.st_mode) && st.st_size >= 0) size = (uint64_t)st.st_size;
#endif
    if (size > limit || size >= SIZE_MAX) {
        close_input(f);
        return NULL;
    }
    char *data = alloc((size_t)size + 1);
    size_t got;
    int ok = receive(f, data, (size_t)size + 1, &got);
    close_input(f);
    if (!ok || got != size) return NULL;
    *len = got;
    return data;
}

int same_file(const char *a, const char *b) {
#ifdef _WIN32
    BY_HANDLE_FILE_INFORMATION x, y;
    return identity(a, &x) && identity(b, &y) && x.dwVolumeSerialNumber == y.dwVolumeSerialNumber &&
           x.nFileIndexHigh == y.nFileIndexHigh && x.nFileIndexLow == y.nFileIndexLow;
#else
    struct stat x, y;
    return !stat(a, &x) && !stat(b, &y) && x.st_dev == y.st_dev && x.st_ino == y.st_ino;
#endif
}

int regular_output(const char *path) {
    if (!*path || separator(path[strlen(path)-1])) return 0;
#ifdef _WIN32
    DWORD attr = GetFileAttributesW(native_path(path));
    if (attr == INVALID_FILE_ATTRIBUTES) {
        DWORD error = GetLastError();
        return error == ERROR_FILE_NOT_FOUND || error == ERROR_PATH_NOT_FOUND;
    }
    return !(attr & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT | FILE_ATTRIBUTE_DEVICE));
#else
    struct stat st;
    return lstat(path, &st) ? errno == ENOENT : S_ISREG(st.st_mode);
#endif
}

int executable(const char *path) {
#ifdef _WIN32
    BY_HANDLE_FILE_INFORMATION info;
    return identity(path, &info) && !(info.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY);
#else
    struct stat st;
    return !stat(path, &st) && S_ISREG(st.st_mode) && !access(path, X_OK);
#endif
}

void make_parents(const char *path) {
    char *dir = alloc(strlen(path) + 1);
    memcpy(dir, path, strlen(path) + 1);
    char *p = dir;
#ifdef _WIN32
    /* Never try to create a drive, UNC server or share. */
    if (separator(p[0]) && separator(p[1])) {
        p += 2;
        if (!strncmp(p, "?\\UNC\\", 6)) p += 6;
        for (int part = 0; part < 2; ++part) {
            while (*p && !separator(*p)) ++p;
            if (*p) ++p;
        }
    } else if (p[0] && p[1] == ':') p += 2;
#endif
    for (; *p; ++p) {
        if (!separator(*p) || p == dir || separator(p[-1])) continue;
#ifdef _WIN32
        if (p[-1] == ':') continue;
#endif
        char sep = *p;
        *p = 0;
#ifdef _WIN32
        const Path *name = native_path(dir);
        if (!CreateDirectoryW(name, NULL)) {
            DWORD attr = GetFileAttributesW(name);
            if (attr == INVALID_FILE_ATTRIBUTES || !(attr & FILE_ATTRIBUTE_DIRECTORY))
                fail("cannot create directory %s", dir);
        }
#else
        if (mkdir(dir, 0777)) {
            struct stat st;
            if (errno != EEXIST || stat(dir, &st) || !S_ISDIR(st.st_mode))
                fail("cannot create directory %s", dir);
        }
#endif
        *p = sep;
    }
}

typedef struct Stage {
    const char *name;
    const Path *path;
    struct Stage *next;
} Stage;
static Stage *pending;

static void discard_stages(void) {
    for (Stage *s = pending; s; s = s->next) {
#ifdef _WIN32
        DeleteFileW(s->path);
#else
        unlink(s->path);
#endif
    }
}

static int write_all(File f, const unsigned char *data, size_t length) {
    while (length) {
        size_t chunk = length > CHUNK ? CHUNK : length;
#ifdef _WIN32
        DWORD done;
        if (!WriteFile(f, data, (DWORD)chunk, &done, NULL) || !done) return 0;
#else
        ssize_t done = write(f, data, chunk);
        if (done < 0 && errno == EINTR) continue;
        if (done <= 0) return 0;
#endif
        data += done;
        length -= (size_t)done;
    }
    return 1;
}

const char *stage_file(const char *out, const void *data, size_t length, int executable_bit) {
    static int registered;
    if (!registered && atexit(discard_stages)) fail("cannot register file cleanup");
    registered = 1;
    if (!regular_output(out)) fail("not a regular output file: %s", out);
    Stage *s = alloc(sizeof *s);
#ifdef _WIN32
    static unsigned serial;
    (void)executable_bit;
    HANDLE f;
    for (;;) {
        s->name = format("%s.%lu.%u.tmp", out, GetCurrentProcessId(), serial++);
        s->path = native_path(s->name);
        f = CreateFileW(s->path, GENERIC_WRITE, 0, NULL, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, NULL);
        if (f != INVALID_HANDLE_VALUE) break;
        if (GetLastError() != ERROR_FILE_EXISTS) fail("cannot stage %s", out);
    }
#else
    char *name = alloc(strlen(out) + sizeof ".XXXXXX");
    strcpy(name, out);
    strcat(name, ".XXXXXX");
    int f = mkstemp(name);
    if (f < 0) fail("cannot stage %s", out);
    s->name = name;
    s->path = name;
#endif
    s->next = pending;
    pending = s;
    int ok = write_all(f, data, length);
#ifdef _WIN32
    if (!CloseHandle(f)) ok = 0;
#else
    if (ok && executable_bit && fchmod(f, 0755)) ok = 0;
    if (close(f)) ok = 0;
#endif
    if (!ok) fail("cannot write %s", out);
    return s->name;
}

void publish_file(const char *staged, const char *out) {
    Stage **link = &pending;
    while (*link && strcmp((*link)->name, staged)) link = &(*link)->next;
    if (!*link || !regular_output(out)) fail("cannot publish %s", out);
    Stage *s = *link;
#ifdef _WIN32
    if (!MoveFileExW(s->path, native_path(out), MOVEFILE_REPLACE_EXISTING))
#else
    if (rename(s->path, out))
#endif
        fail("cannot replace %s", out);
    *link = s->next;
}
