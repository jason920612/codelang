/* Optional C caller for the AMD64 ABI. No C compiler is used by clself. */
#include "../tools/codelang.h"
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <xmmintrin.h>
#ifdef _WIN32
#include <windows.h>
typedef HMODULE library;
#define load_library(path) LoadLibraryA(path)
#define find_export(lib, name) ((cl_entry)GetProcAddress(lib, name))
#define unload_library(lib) FreeLibrary(lib)
#else
#include <dlfcn.h>
typedef void *library;
#define load_library(path) dlopen(path, RTLD_NOW | RTLD_LOCAL)
#define find_export(lib, name) ((cl_entry)dlsym(lib, name))
#define unload_library(lib) dlclose(lib)
#endif

static void rejected(cl_entry fn, uint64_t version, uint64_t n, cl_slot *slots, int expected) {
    cl_slot before[6];
    memcpy(before, slots, sizeof before);
    assert(fn(version, n, slots) == expected);
    assert(!memcmp(before, slots, sizeof before));
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    library point = load_library(argv[1]), scale = load_library(argv[2]);
    assert(point && scale);
    assert(!find_export(point, "undeclared"));
    cl_entry move = find_export(point, "movePoint");
    cl_entry resize = find_export(scale, "vertexScale");
    assert(move && resize);

    cl_slot frame[6] = { {.real = -4}, {.real = 6}, {.real = -1}, {.real = 1},
                         {.integer = 1}, {.integer = 123} };
    rejected(move, 2, 6, frame, CL_VERSION);
    rejected(move, 1, 5, frame, CL_LENGTH);
    rejected(move, 1, UINT64_MAX, frame, CL_LENGTH);
    assert(move(1, 6, NULL) == CL_FRAME);
    assert(move(1, 6, (cl_slot *)((char *)frame + 1)) == CL_FRAME);
    frame[0].real = NAN;
    rejected(move, 1, 6, frame, CL_RANGE);
    frame[0].real = -INFINITY;
    rejected(move, 1, 6, frame, CL_RANGE);
    frame[0].real = 7;
    rejected(move, 1, 6, frame, CL_PRECONDITION);
    frame[0].real = -4;
    frame[4].integer = 2;
    rejected(move, 1, 6, frame, CL_RANGE);
    frame[4].integer = 1;

    unsigned old = _mm_getcsr();
    _mm_setcsr(0xbfc0); /* Deliberately non-default rounding and subnormal mode. */
    assert(move(CL_ABI_VERSION, 6, frame) == CL_OK);
    assert(_mm_getcsr() == 0xbfc0);
    _mm_setcsr(old);
    assert(frame[0].real == -4 && frame[1].real == 6);
    assert(frame[2].real == -2.5 && frame[3].real == 3.5);
    assert(frame[4].integer == 1 && frame[5].real == 3.5);
    frame[4].integer = 0;
    assert(move(CL_ABI_VERSION, 6, frame) == CL_OK);
    assert(frame[2].real == -3.25 && frame[3].real == 4.75 && frame[5].real == -3.25);

    frame[0].real = -32.0;
    frame[1].real = 64.0;
    frame[2].real = 0.1;
    rejected(resize, 1, 4, frame, CL_RANGE);
    frame[2].real = 0.5;
    assert(resize(CL_ABI_VERSION, 4, frame) == CL_OK);
    assert(frame[0].real == -16.0 && frame[1].real == 32.0 && frame[3].real == -16.0);
    unload_library(point);
    unload_library(scale);
    puts("C host loaded named exports and validated results, writeback, MXCSR and rejection");
    return 0;
}
