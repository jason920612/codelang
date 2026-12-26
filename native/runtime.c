/* AMD64 runtime emitters. The host need not be the target platform.
   Calls use the compiler's internal convention except at the OS boundary. */
#include "runtime.h"
#include "amd64.h"

/* Windows APIs require 16-byte alignment, shadow space and up to four more
   stack arguments. Procedure calls can arrive with arbitrary stack depth. */
static void frame(int windows) {
    if (windows) {
        push(RBP);
        mov(RBP, RSP);
        raw("48 83 e4 f0 48 83 ec 40");
    }
}

static void return_frame(int windows) {
    if (windows) {
        mov(RSP, RBP);
        pop(RBP);
    }
    ret();
}

/* One Windows transfer, RBX handle, RSI address, RDI size, EAX transferred. */
static void windows_transfer(int reading, Label error) {
    mov(RCX, RBX);
    mov(RDX, RSI);
    mov(R8, RDI);
    raw("4c 8d 4c 24 28 48 c7 44 24 20 00 00 00 00"); /* &transferred, NULL */
    api(reading ? "ReadFile" : "WriteFile");
    raw("85 c0");
    jcc("e", error);
    raw("8b 44 24 28");
}

/* R12 walks argv. RDI and R15 bound the output buffer. R13 and R14 belong
   to the caller's array loops, including across calls to the helpers. */
static struct {
    int windows, convert, parse, decimal;
    Label output;
} console;

void io_start(int windows, int argc) {
    console.windows = windows;
    console.convert = console.parse = console.decimal = 0;
    console.output = NULL;
    raw("fc"); /* CLD */
    if (windows) {
        raw("48 83 e4 f0 48 83 ec 30");
        api("GetCommandLineW");
        mov(RCX, RAX);
        raw("48 8d 54 24 20"); /* &argc */
        api("CommandLineToArgvW");
        test(RAX);
        jcc("e", "bad");
        raw("4c 8d 60 08 8b 44 24 20 48 83 c4 30"); /* argv+1, argc */
    } else {
        raw("48 8b 04 24 4c 8d 64 24 10"); /* argc, &argv[1] */
    }
    imm(RCX, argc);
    cmp(RAX, RCX);
    jcc("ne", "bad");
}

void io_argument(int text) {
    raw("49 8b 34 24 49 83 c4 08"); /* rsi = *r12++ */
    if (text) {
        console.convert = 1;
        addr(RAX, bss(4097));
        call("io_string");
    } else {
        console.parse = 1;
        call("io_integer");
    }
}

static void io_string(void) {
    mark("io_string");
    if (console.windows) {
        frame(1);
        mov(RDI, RAX);
        imm(RCX, 65001); /* CP_UTF8 */
        imm(RDX, 0x80);  /* WC_ERR_INVALID_CHARS */
        mov(R8, RSI);
        imm(R9, -1); /* count the terminator in the 4097-byte limit */
        raw("48 89 44 24 20 c7 44 24 28 01 10 00 00");
        raw("31 c0 48 89 44 24 30 48 89 44 24 38");
        api("WideCharToMultiByte");
        raw("85 c0");
        jcc("e", "bad");
        mov(RAX, RDI);
    } else {
        Label loop = fresh(), done = fresh();
        mov(RDX, RAX);
        mov(RDI, RAX);
        imm(RCX, 4097);
        mark(loop);
        raw("ac aa 84 c0"); /* lodsb, stosb, test al,al */
        jcc("e", done);
        raw("ff c9");
        jcc("ne", loop);
        jmp("bad");
        mark(done);
        mov(RAX, RDX);
    }
    return_frame(console.windows);
}

/* Parse byte strings or UTF-16 argv directly. Leading zeros have no length
   limit. Accumulating a negative value keeps INT64_MIN representable. */
static void integer_parser(int wide, Label entry, Label bad) {
    const char *read_char = wide ? "0f b7 0e 48 83 c6 02" : "0f b6 0e 48 ff c6";
    Label sign = fresh(), first = fresh(), digit = fresh(), done = fresh();
    mark(entry);
    raw(read_char);
    raw("83 f9 20");
    jcc("e", entry);
    raw("8d 51 f7 83 fa 04"); /* unsigned (c-9) <= 4 */
    jcc("be", entry);
    mov(R8, RCX);
    raw("83 f9 2b"); /* '+' */
    jcc("e", sign);
    raw("83 f9 2d"); /* '-' */
    jcc("ne", first);
    mark(sign);
    raw(read_char);
    mark(first);
    raw("31 c0");
    mark(digit);
    raw("83 e9 30 83 f9 09");
    jcc("a", bad);
    raw("48 6b c0 0a"); /* imul rax,rax,10 */
    jcc("o", bad);
    sub(RAX, RCX);
    jcc("o", bad);
    raw(read_char);
    test(RCX);
    jcc("ne", digit);
    raw("41 83 f8 2d");
    jcc("e", done);
    raw("48 f7 d8"); /* neg rax */
    jcc("o", bad);
    mark(done);
    ret();
}

void io_begin(size_t bytes) {
    console.output = bss(bytes + 1); /* reserve the final newline */
    addr(RDI, console.output);
    imm(R15, (int64_t)bytes);
    add(R15, RDI);
}

static void io_room(void) {
    cmp(RDI, R15);
    jcc("ae", "bad");
}

void io_append(int text) {
    if (!text) {
        console.decimal = 1;
        call("io_decimal");
        return;
    }
    Label loop = fresh(), done = fresh();
    mov(RSI, RAX);
    mark(loop);
    raw("ac 84 c0");
    jcc("e", done);
    io_room();
    raw("aa");
    jmp(loop);
    mark(done);
}

static void io_decimal(void) {
    Label digit = fresh(), copy = fresh();
    mark("io_decimal");
    /* Write backwards into 24 bytes of scratch, then copy the signed span. */
    mov(RSI, RSP);
    raw("48 83 ec 18");
    mov(R8, RAX);
    imm(RCX, 10);
    test(RAX);
    jcc("ns", digit);
    raw("48 f7 d8");
    mark(digit);
    raw("31 d2 48 f7 f1 80 c2 30"); /* unsigned div rcx, dl += '0' */
    raw("48 ff ce 88 16");
    test(RAX);
    jcc("ne", digit);
    test(R8);
    jcc("ns", copy);
    raw("48 ff ce c6 06 2d");
    mark(copy);
    raw("48 8d 4c 24 18");
    sub(RCX, RSI);
    mov(RDX, R15);
    sub(RDX, RDI);
    cmp(RCX, RDX);
    jcc("a", "bad");
    raw("f3 a4 48 83 c4 18");
    ret();
}

void io_space(void) {
    io_room();
    raw("c6 07 20 48 ff c7");
}

static void io_write(void) {
    raw("c6 07 0a 48 ff c7");
    addr(RSI, console.output);
    sub(RDI, RSI);
    Label loop = fresh();
    if (console.windows) {
        raw("48 83 e4 f0 48 83 ec 30");
        imm(RCX, -11);
        api("GetStdHandle");
        mov(RBX, RAX);
        mark(loop);
        windows_transfer(0, "bad");
    } else {
        mark(loop);
        mov(RDX, RDI);
        imm(RAX, 1); /* write */
        imm(RDI, 1);
        raw("0f 05");
        mov(RDI, RDX);
        raw("48 83 f8 fc"); /* retry -EINTR */
        jcc("e", loop);
    }
    test(RAX);
    jcc("le", "bad");
    add(RSI, RAX);
    sub(RDI, RAX);
    jcc("ne", loop);
}

static void exit_process(int windows) {
    if (windows) {
        raw("48 83 e4 f0 48 83 ec 20");
        api("ExitProcess");
    } else {
        imm(RAX, 60);
        raw("0f 05");
    }
}

void io_finish(void) {
    int status = console.windows ? RCX : RDI;
    io_write();
    imm(status, 0);
    jmp("io_exit");
    mark("bad");
    imm(status, 2);
    mark("io_exit");
    exit_process(console.windows);
    if (console.convert) io_string();
    if (console.parse) integer_parser(console.windows, "io_integer", "bad");
    if (console.decimal) io_decimal();
}

/* Procedure startup is called directly from the process entry point.
   Store byte argv in both targets, retaining the vector until exit. */
static void system_init(int windows) {
    mark("sys_init");
    raw("fc");
    if (!windows) {
        raw("48 8b 44 24 08");
        store("argc", RAX);
        raw("48 8d 44 24 10");
        store("argv", RAX);
        ret();
        return;
    }

    frame(1);
    api("GetCommandLineW");
    mov(RCX, RAX);
    raw("48 8d 54 24 20");
    api("CommandLineToArgvW");
    test(RAX);
    jcc("e", "bad");
    store("argv", RAX);
    mov(R12, RAX);
    raw("8b 44 24 20");
    store("argc", RAX);
    mov(R13, RAX);
    /* At most three UTF-8 bytes per Windows UTF-16 command line unit. */
    enum { ARGV_BYTES = 32768 * 3 };
    addr(R14, bss(ARGV_BYTES));
    imm(R15, ARGV_BYTES);
    Label loop = fresh();
    mark(loop);
    test(R15); /* zero would request a size query */
    jcc("e", "bad");
    imm(RCX, 65001);
    imm(RDX, 0x80);
    raw("4d 8b 04 24");
    imm(R9, -1);
    raw("4c 89 74 24 20 4c 89 7c 24 28");
    raw("31 c0 48 89 44 24 30 48 89 44 24 38");
    api("WideCharToMultiByte");
    raw("89 c0 85 c0");
    jcc("e", "bad");
    raw("4d 89 34 24 49 83 c4 08"); /* *r12++ = r14 */
    add(R14, RAX);
    sub(R15, RAX);
    raw("49 ff cd");
    jcc("ne", loop);
    return_frame(1);
}

/* Each transfer may return a short count. Preserve RSI and RDI for retry. */
static void transfer(int windows, int reading) {
    Label error = reading ? "sys_file_error" : "bad";
    if (windows) {
        windows_transfer(reading, error);
    } else {
        mov(RDX, RDI);
        mov(RDI, RBX);
        Label retry = fresh();
        mark(retry);
        imm(RAX, reading ? 0 : 1);
        raw("0f 05 48 83 f8 fc");
        jcc("e", retry);
        mov(RDI, RDX);
        test(RAX);
        jcc("s", error);
    }
}

static void system_write(int windows) {
    mark("sys_write");
    frame(windows);
    mov(RSI, RCX);
    mov(RDI, RDX);
    if (windows) {
        imm(RCX, -10);
        sub(RCX, RAX); /* stdout -11, stderr -12 */
        api("GetStdHandle");
    }
    mov(RBX, RAX);
    Label loop = fresh(), done = fresh();
    test(RDI);
    jcc("e", done);
    mark(loop);
    transfer(windows, 0);
    test(RAX);
    jcc("e", "bad");
    add(RSI, RAX);
    sub(RDI, RAX);
    jcc("ne", loop);
    mark(done);
    imm(RAX, 0);
    return_frame(windows);
}

static void system_open(int windows) {
    if (windows) {
        addr(RBX, bss(32768 * 2));
        imm(RCX, 65001);
        imm(RDX, 8); /* MB_ERR_INVALID_CHARS */
        mov(R8, R12);
        imm(R9, -1);
        raw("48 89 5c 24 20 c7 44 24 28 00 80 00 00");
        api("MultiByteToWideChar");
        raw("85 c0");
        jcc("e", "sys_file_error");
        mov(RCX, RBX);
        imm(RDX, 0x80000000); /* GENERIC_READ */
        imm(R8, 3); /* share read/write */
        imm(R9, 0);
        raw("c7 44 24 20 03 00 00 00"); /* OPEN_EXISTING */
        raw("c7 44 24 28 80 00 00 00"); /* FILE_ATTRIBUTE_NORMAL */
        raw("48 c7 44 24 30 00 00 00 00");
        api("CreateFileW");
        raw("48 83 f8 ff"); /* INVALID_HANDLE_VALUE */
        jcc("e", "sys_file_error");
    } else {
        mov(RDI, R12);
        imm(RSI, 0); /* O_RDONLY */
        Label retry = fresh();
        mark(retry);
        imm(RAX, 2);
        raw("0f 05 48 83 f8 fc");
        jcc("e", retry);
        test(RAX);
        jcc("s", "sys_file_error");
    }
    mov(RBX, RAX);
}

/* Check the expected prefix, then permit any number of trailing CR/LF.
   R13 advances through the prefix, R14 counts bytes left, R15 is scratch. */
static void baseline_compare(int windows) {
    mark("sys_compare");
    test(R13);
    jcc("e", "stream_no_capture");
    Label block = fresh(), prefix = fresh(), tail = fresh();
    Label next_byte = fresh(), mismatch = fresh(), eof = fresh();
    mark(block);
    mov(RSI, R15);
    imm(RDI, 4096);
    transfer(windows, 1);
    test(RAX);
    jcc("e", eof);
    mov(RCX, RAX);
    cmp(RCX, R14);
    jcc("be", prefix);
    mov(RCX, R14);
    mark(prefix);
    sub(R14, RCX);
    sub(RAX, RCX); /* bytes beyond the prefix in this block */
    mov(RDI, R13);
    test(RCX);
    jcc("e", tail);
    raw("fc f3 a6"); /* cld, repe cmpsb */
    jcc("ne", mismatch);
    mov(R13, RDI);
    mark(tail);
    test(RAX);
    jcc("e", block);
    raw("8a 16 80 fa 0d");
    jcc("e", next_byte);
    raw("80 fa 0a");
    jcc("ne", mismatch);
    mark(next_byte);
    raw("48 ff c6 48 ff c8");
    jmp(tail);
    mark(mismatch);
    imm(R14, 0);
    jmp("sys_close");
    mark(eof);
    test(R14);
    boolean_cc("e");
    mov(R14, RAX);
}

static void system_read(int windows) {
    /* Both entries take RAX = path, RCX = buffer, RDX = size. */
    mark("sys_read");
    imm(R15, 0);
    jmp("sys_file");
    mark("sys_baseline");
    addr(R15, bss(4096));
    mark("sys_file");
    frame(windows);
    mov(R12, RAX); /* preserve the original path for diagnostics */
    mov(R13, RCX);
    mov(R14, RDX);
    system_open(windows);
    test(R15);
    jcc("ne", "sys_compare");
    mov(RSI, R13);
    mov(RDI, R14);
    Label loop = fresh(), done = fresh();
    mark(loop);
    test(RDI);
    jcc("e", done);
    transfer(windows, 1);
    test(RAX);
    jcc("e", done);
    add(RSI, RAX);
    sub(RDI, RAX);
    jmp(loop);
    mark(done);
    sub(R14, RDI);
    jmp("sys_close");

    baseline_compare(windows);
    mark("sys_close");
    if (windows) {
        mov(RCX, RBX);
        api("CloseHandle");
        raw("85 c0");
        jcc("e", "sys_file_error");
    } else {
        mov(RDI, RBX);
        imm(RAX, 3);
        raw("0f 05");
        test(RAX);
        jcc("s", "sys_file_error");
    }
    mov(RAX, R14);
    return_frame(windows);

    mark("sys_file_error");
    mov(RCX, R12);
    imm(RDX, 0);
    Label count = fresh(), report = fresh();
    mark(count);
    raw("80 3c 11 00");
    jcc("e", report);
    raw("48 ff c2");
    jmp(count);
    mark(report);
    imm(RAX, 2);
    call("sys_write");
    static const char message[] = ": cannot read file\n";
    addr(RCX, literal(message));
    imm(RDX, sizeof message - 1);
    imm(RAX, 2);
    call("sys_write");
    call("flush");
    imm(RAX, 2);
    jmp("sys_exit");
}

void emit_system(int windows) {
    system_init(windows);
    system_write(windows);
    system_read(windows);
    mark("sys_exit");
    mov(windows ? RCX : RDI, RAX);
    exit_process(windows);
}

static void runtime_error(Label entry, const char *message) {
    mark(entry);
    addr(RAX, literal(message));
    jmp("panic");
}

/* Decode the quoted source payload before interning it. The 4096-byte
   limit applies to decoded bytes, and intern takes an explicit length. */
static void pool_decode(void) {
    Label scratch = bss(4096);
    mark("rt_decode");
    call("ptr");
    mov(RSI, RAX);
    addr(RDI, scratch);
    raw("fc 31 c9");
    mark("pool_decode");
    raw("ac 84 c0");
    jcc("e", "pool_decoded");
    raw("3c 20");
    jcc("b", "pool_literal");
    raw("81 f9 00 10 00 00");
    jcc("ae", "pool_literal");
    raw("3c 5c");
    jcc("ne", "pool_put");
    raw("ac 3c 5c");
    jcc("e", "pool_put");
    raw("3c 22");
    jcc("e", "pool_put");
    static const unsigned char escapes[][2] = {{'n', 10}, {'r', 13}, {'t', 9}};
    for (size_t i = 0; i < sizeof escapes / sizeof escapes[0]; ++i) {
        Label skip = fresh();
        byte(0x3c); byte(escapes[i][0]); /* cmp al,letter */
        jcc("ne", skip);
        byte(0xb0); byte(escapes[i][1]); /* mov al,decoded */
        jmp("pool_put");
        mark(skip);
    }
    jmp("pool_escape");
    mark("pool_put");
    raw("aa ff c1");
    jmp("pool_decode");
    mark("pool_decoded");
    addr(RAX, scratch);
    jmp("intern");
}

enum { STR_COUNT = 65536, STR_BYTES = 4194304, STR_BUCKETS = 131071 };

void emit_pool(void) {
    /* Record zero is the empty string. Each record holds a 32-bit offset
       and length. The tail points at the last NUL, initially byte zero. */
    Label pool = bss(STR_BYTES);
    Label records = bss(8 * STR_COUNT);
    Label buckets = bss(4 * STR_BUCKETS);
    Label last = bss(8);
    Label tail = bss(8);
    mark("ptr");
    load(RCX, last);
    cmp(RAX, RCX);
    jcc("a", "pool_invalid");
    addr(R8, records);
    raw("41 8b 4c c0 04 41 8b 04 c0"); /* ecx,eax = len,off */
    addr(R8, pool);
    add(RAX, R8);
    ret();

    mark("rt_len");
    call("ptr");
    mov(RAX, RCX);
    ret();

    mark("rt_byte");
    mov(RDX, RCX);
    call("ptr");
    cmp(RDX, RCX);
    jcc("ae", "pool_zero");
    raw("0f b6 04 10");
    ret();

    mark("rt_part");
    mov(RSI, RCX);
    call("ptr");
    cmp(RSI, RCX);
    jcc("a", "pool_bounds");
    sub(RCX, RSI);
    cmp(RDX, RCX);
    jcc("a", "pool_bounds");
    add(RAX, RSI);
    mov(RCX, RDX);
    jmp("intern");

    mark("rt_arg");
    load(RCX, "argc");
    cmp(RAX, RCX);
    jcc("ae", "pool_arg");
    load(RCX, "argv");
    raw("48 8b 04 c1");
    mark("cstr");
    mov(RDI, RAX);
    mov(R8, RAX);
    imm(RCX, -1);
    raw("fc 31 c0 f2 ae"); /* repne scasb through NUL */
    raw("48 f7 d1 48 ff c9");
    mov(RAX, R8);

    /* Retain the span in R8 and R9 while hashing and probing. */
    mark("intern");
    test(RCX);
    jcc("e", "pool_zero");
    mov(R8, RAX);
    mov(R9, RCX);
    raw("fc 31 c0 31 d2");
    mark("pool_hash");
    raw("41 0f b6 0c 10");
    test(RCX);
    jcc("e", "pool_nul");
    raw("6b c0 1f 01 c8 48 ff c2"); /* hash = hash * 31 + byte (mod 2^32) */
    cmp(RDX, R9);
    jcc("b", "pool_hash");
    imm(RCX, STR_BUCKETS);
    raw("31 d2 f7 f1");
    addr(R10, buckets);
    addr(R11, records);
    addr(RBX, pool);
    mark("pool_probe");
    raw("41 8b 04 92");
    test(RAX);
    jcc("e", "pool_insert");
    raw("41 8b 4c c3 04");
    cmp(RCX, R9);
    jcc("ne", "pool_next");
    raw("41 8b 3c c3");
    add(RDI, RBX);
    mov(RSI, R8);
    raw("f3 a6");
    jcc("e", "pool_found");
    mark("pool_next");
    raw("ff c2");
    imm(RCX, STR_BUCKETS);
    cmp(RDX, RCX);
    jcc("b", "pool_probe");
    raw("31 d2");
    jmp("pool_probe");

    /* Check capacity only on a miss. A full table still serves lookups.
       Publish the new handle after copying the bytes and terminating NUL. */
    mark("pool_insert");
    load(RAX, last);
    raw("48 ff c0");
    imm(RCX, STR_COUNT);
    cmp(RAX, RCX);
    jcc("ae", "pool_full");
    load(R12, tail);
    raw("49 ff c4");
    imm(RCX, STR_BYTES);
    sub(RCX, R12);
    cmp(R9, RCX);
    jcc("ae", "pool_full");
    mov(RSI, R8);
    mov(RDI, RBX);
    add(RDI, R12);
    mov(RCX, R9);
    raw("f3 a4 c6 07 00");
    raw("45 89 24 c3 45 89 4c c3 04"); /* records[rax] = {r12d,r9d} */
    add(R12, R9);
    store(tail, R12);
    raw("41 89 04 92");
    store(last, RAX);
    mark("pool_found");
    ret();
    mark("pool_zero");
    raw("31 c0");
    ret();

    mark("rt_number");
    call("ptr");
    mov(RSI, RAX);
    integer_parser(0, "pool_integer", "pool_number");
    pool_decode();
    runtime_error("pool_invalid", "runtime: invalid text\n");
    runtime_error("pool_arg", "runtime: buffer bounds\n");
    runtime_error("pool_bounds", "runtime: substring bounds\n");
    runtime_error("pool_nul", "runtime: NUL in text\n");
    runtime_error("pool_full", "runtime: text capacity\n");
    runtime_error("pool_number", "runtime: integer range or syntax\n");
    runtime_error("pool_literal", "runtime: invalid string literal\n");
    runtime_error("pool_escape", "runtime: invalid escape\n");
}

enum { CAPTURE_BYTES = 4 * 1024 * 1024, SOURCE_BYTES = 1024 * 1024, OUTPUT_BYTES = 16384 };

/* Produce a temporary address and length. Printing a number never consumes
   a string handle. Unsigned division covers the magnitude of INT64_MIN. */
static void stream_decimal(void) {
    mark("stream_decimal");
    mov(RSI, RAX);
    addr(RDI, bss(24));
    raw("48 83 c7 18");
    mov(RCX, RDI);
    imm(R8, 10);
    test(RAX);
    jcc("ns", "stream_digit");
    raw("48 f7 d8");
    mark("stream_digit");
    raw("31 d2 49 f7 f0 80 c2 30"); /* unsigned div r8, dl += '0' */
    raw("48 ff cf 88 17");
    test(RAX);
    jcc("ne", "stream_digit");
    test(RSI);
    jcc("ns", "stream_digits");
    raw("48 ff cf c6 07 2d");
    mark("stream_digits");
    sub(RCX, RDI);
    mov(RAX, RDI);
    ret();
}

static void stream_quote(void) {
    mark("rt_quote");
    call("ptr");
    push(RAX);
    addr(RAX, literal("\""));
    call("stream");
    pop(RSI);
    /* Send each run of plain bytes in one span. The scanned string remains
       immutable across calls to stream_write, even during a flush. */
    mark("stream_run");
    mov(RDX, RSI);
    mark("stream_scan");
    raw("8a 06 3c 20");
    jcc("b", "stream_escape");
    raw("3c 22");
    jcc("e", "stream_escape");
    raw("3c 5c");
    jcc("e", "stream_escape");
    raw("48 ff c6");
    jmp("stream_scan");
    mark("stream_escape");
    cmp(RSI, RDX);
    jcc("e", "stream_special");
    push(RSI);
    mov(RAX, RDX);
    mov(RCX, RSI);
    sub(RCX, RDX);
    call("stream_write");
    pop(RSI);
    mark("stream_special");
    raw("0f b6 06");
    test(RAX);
    jcc("e", "stream_close");
    raw("48 ff c6");
    static const struct { unsigned ch; const char *escaped; } escapes[] = {
        {'\r', "\\r"}, {'\n', "\\n"}, {'\t', "\\t"}, {'"', "\\\""}, {'\\', "\\\\"}
    };
    for (size_t i = 0; i < sizeof escapes / sizeof escapes[0]; ++i) {
        Label skip = fresh();
        byte(0x3c); byte(escapes[i].ch);
        jcc("ne", skip);
        addr(RAX, literal(escapes[i].escaped));
        jmp("stream_escaped");
        mark(skip);
    }
    jmp("stream_control");
    mark("stream_escaped");
    push(RSI);
    imm(RCX, 2);
    call("stream_write");
    pop(RSI);
    jmp("stream_run");
    mark("stream_close");
    addr(RAX, literal("\""));
    jmp("stream");
}

static void stream_message(const char *text) {
    addr(RAX, literal(text));
    call("stream_message");
}

static void stream_diagnostics(void) {
    mark("rt_warn");
    call("ptr");
    jmp("stream_stderr");
    mark("rt_warnNum");
    call("stream_decimal");
    jmp("stream_stderr");
    mark("stream_message");
    call("stream_length");
    mark("stream_stderr");
    mov(RDX, RCX);
    mov(RCX, RAX);
    imm(RAX, 2);
    jmp("sys_write");

    mark("rt_failAt");
    push(RDX); /* detail */
    push(RCX); /* code */
    test(RAX);
    jcc("e", "stream_detail");
    push(RAX); /* line */
    load(RAX, "argc");
    imm(RCX, 2);
    cmp(RAX, RCX);
    jcc("le", "stream_input");
    load(RAX, "argv");
    raw("48 8b 40 10"); /* argv[2] */
    jmp("stream_path");
    mark("stream_input");
    addr(RAX, literal("input"));
    mark("stream_path");
    call("stream_message");
    stream_message(":");
    pop(RAX);
    call("rt_warnNum");
    stream_message(": ");
    mark("stream_detail");
    pop(RAX);
    call("rt_warn");
    stream_message(" ");
    pop(RAX);
    call("rt_warn");
    addr(RAX, literal("\n"));
    mark("panic");
    call("stream_message");
    call("flush");
    imm(RAX, 1);
    jmp("sys_exit");
}

static void stream_read(void) {
    /* Read one extra byte to detect truncation. Check for embedded NUL
       before interning so that read reports the source diagnostic. */
    Label data = bss(SOURCE_BYTES + 1);
    mark("rt_read");
    call("ptr");
    addr(RCX, data);
    imm(RDX, SOURCE_BYTES + 1);
    call("sys_read");
    imm(RCX, SOURCE_BYTES);
    cmp(RAX, RCX);
    jcc("a", "stream_source");
    mov(RDX, RAX);
    test(RAX);
    jcc("e", "stream_intern");
    mov(RCX, RAX);
    addr(RDI, data);
    raw("31 c0 fc f2 ae");
    jcc("e", "stream_source");
    mark("stream_intern");
    addr(RAX, data);
    mov(RCX, RDX);
    jmp("intern");
}

void emit_stream(void) {
    /* A zero cursor selects ordinary output. An active cursor points one
       past the captured bytes, with one extra byte reserved for NUL. */
    Label capture = bss(CAPTURE_BYTES + 1);
    Label cursor = bss(8);
    Label output = bss(OUTPUT_BYTES);
    Label pending = bss(8);
    mark("rt_capture");
    load(RAX, cursor);
    test(RAX);
    jcc("ne", "stream_nested");
    addr(RAX, capture);
    store(cursor, RAX);
    jmp("stream_zero");

    /* Preserve the path in RAX. sys_baseline opens it before reporting
       a missing capture, maintaining the normal file error priority. */
    mark("rt_matchFile");
    call("ptr");
    call("stream_take");
    jmp("sys_baseline");
    mark("rt_finish");
    call("stream_take");
    test(RCX);
    jcc("e", "stream_no_capture");
    mov(RAX, RCX);
    mov(RCX, RDX);
    jmp("intern");

    mark("stream_take");
    load(RDX, cursor);
    imm(RCX, 0);
    test(RDX);
    jcc("e", "stream_taken");
    raw("c6 02 00");
    store(cursor, RCX);
    addr(RCX, capture);
    sub(RDX, RCX);
    mark("stream_taken");
    ret();

    mark("stream_length");
    mov(RSI, RAX);
    mov(RDI, RAX);
    imm(RCX, -1);
    raw("31 c0 fc f2 ae");
    raw("48 f7 d1 48 ff c9");
    mov(RAX, RSI);
    ret();

    mark("rt_put");
    call("ptr");
    jmp("stream_write");
    mark("rt_num");
    call("stream_decimal");
    jmp("stream_write");
    mark("stream");
    call("stream_length");
    mark("stream_write"); /* RAX = bytes, RCX = length */
    mov(RSI, RAX);
    load(RDI, cursor);
    test(RDI);
    jcc("e", "stream_stdout");
    addr(RDX, capture);
    imm(R8, CAPTURE_BYTES);
    add(RDX, R8);
    sub(RDX, RDI);
    cmp(RCX, RDX);
    jcc("a", "stream_capacity");
    raw("fc f3 a4");
    store(cursor, RDI);
    jmp("stream_zero");

    mark("stream_stdout");
    load(RDX, pending);
    mov(RAX, RDX);
    add(RAX, RCX);
    imm(R8, OUTPUT_BYTES);
    cmp(RAX, R8);
    jcc("a", "stream_direct");
    addr(RDI, output);
    add(RDI, RDX);
    raw("fc f3 a4");
    store(pending, RAX);
    mark("stream_zero");
    raw("31 c0");
    ret();

    /* Flush the older prefix before directly writing a span which would
       exceed the remaining output space, even if larger than the buffer. */
    mark("stream_direct");
    push(RSI);
    push(RCX);
    call("flush");
    pop(RDX);
    pop(RCX);
    jmp("stream_send");
    mark("flush");
    load(RDX, pending);
    test(RDX);
    jcc("e", "stream_zero");
    addr(RCX, output);
    raw("31 c0");
    store(pending, RAX);
    mark("stream_send");
    imm(RAX, 1);
    jmp("sys_write");

    stream_decimal();
    stream_quote();
    stream_diagnostics();
    stream_read();
    runtime_error("stream_nested", "runtime: nested capture\n");
    runtime_error("stream_no_capture", "runtime: no active capture\n");
    runtime_error("stream_capacity", "runtime: capture capacity\n");
    runtime_error("stream_control", "runtime: invalid text character\n");
    runtime_error("stream_source", "runtime: expected text up to 1 MiB without NUL\n");
}
