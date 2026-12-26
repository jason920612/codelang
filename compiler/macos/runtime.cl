// Runtime templates are ordered lists of fixed words and symbolic relocations.
// The contract fixes the exact template. The implementation keeps instruction
// groups next to their disassembly. Each entry ends with a semicolon. Spaces
// after the first one belong to the operand, including spaces in literals.
// The linker resolves distances for each image, including long branches.
// Builtins take x0..x3 and return x0. Nonleaf calls preserve x30 on the stack.

// Darwin UNIX traps take the syscall number in x16. Carry indicates
// failure, with errno in x0. Retry EINTR and advance on partial writes.
// sys_write(x0 descriptor, x1 data, x2 size) preserves x6 through x15.
intent ArmOutput() -> string {
    uses [];
    ensures result ==
        "label sys_write;hex e30300aa e40301aa e50302aa;hex bf0000f1;b.eq io_zero;" +
        "label sys_more;hex e00303aa e10304aa e20305aa;hex 900080d2 011000d4;b.lo sys_progress;hex 1f1000f1;b.eq sys_more;" +
        "b bad;label sys_progress;hex 1f0000f1;b.eq bad;hex 8400008b a50000eb;b.ne sys_more;" +
        "label io_zero;hex 000080d2 c0035fd6;label sys_exit;hex 300080d2 011000d4 000020d4;bss digits;" +
        "label stream_decimal;addr1 digits;hex 21600091 e20301aa 430180d2;hex 1f0000f1 045480da;" +
        "label decimal_more;hex 8508c39a a690039b c6c00091;hex 46fc1f38 e40305aa 9f0000f1;b.ne decimal_more;hex 1f0000f1;" +
        "b.pl decimal_done;hex a6058052 46fc1f38;label decimal_done;hex 210002cb e00302aa c0035fd6;";
}
fn armOutput implements ArmOutput {
    return [] =
        // mov x3,x0; mov x4,x1; mov x5,x2; cmp x5,#0
        "label sys_write;hex e30300aa e40301aa e50302aa;hex bf0000f1;b.eq io_zero;" +
        // mov x0,x3; mov x1,x4; mov x2,x5; mov x16,#4; svc #0x80
        "label sys_more;hex e00303aa e10304aa e20305aa;hex 900080d2 011000d4;b.lo sys_progress;" +
        "hex 1f1000f1;b.eq sys_more;" + // cmp x0,#4
        "b bad;" +
        "label sys_progress;hex 1f0000f1;b.eq bad;" + // cmp x0,#0
        "hex 8400008b a50000eb;b.ne sys_more;" + // add x4,x4,x0; subs x5,x5,x0
        "label io_zero;hex 000080d2 c0035fd6;" + // mov x0,#0; ret
        "label sys_exit;hex 300080d2 011000d4 000020d4;" + // mov x16,#1; svc #0x80; brk #0

        // Return an unsigned decimal span in x0,x1, with a minus sign for a
        // negative original value. Unsigned division covers INT64_MIN as well.
        "bss digits;" +
        // add x1,x1,#24; mov x2,x1; mov x3,#10; cmp x0,#0; cneg x4,x0,mi
        "label stream_decimal;addr1 digits;hex 21600091 e20301aa 430180d2;hex 1f0000f1 045480da;" +
        // udiv x5,x4,x3; msub x6,x5,x3,x4; add x6,x6,#48; strb w6,[x2,#-1]!; mov x4,x5; cmp x4,#0
        "label decimal_more;hex 8508c39a a690039b c6c00091;hex 46fc1f38 e40305aa 9f0000f1;" +
        "b.ne decimal_more;" +
        "hex 1f0000f1;b.pl decimal_done;" + // cmp x0,#0
        "hex a6058052 46fc1f38;" + // mov w6,#45; strb w6,[x2,#-1]!
        "label decimal_done;hex 210002cb e00302aa c0035fd6;"; // sub x1,x1,x2; mov x0,x2; ret
}

// LC_MAIN supplies argc and a vector of NUL-terminated byte strings.
intent ArmOpen() -> string {
    uses [];
    ensures result ==
        "label sys_init;hex e003002a;store0 argc;store1 argv;hex c0035fd6;bss file_block;" +
        "label sys_read;hex 0c0080d2;b sys_file;label sys_baseline;addr12 file_block;" +
        "label sys_file;hex e90300aa ea0301aa eb0302aa;hex ed0302aa;label sys_open;hex e00309aa 010080d2 020080d2;" +
        "hex b00080d2 011000d4;b.lo sys_opened;hex 1f1000f1;b.eq sys_open;b sys_file_error;" +
        "label sys_opened;hex e80300aa;hex 9f0100f1;b.eq sys_chunk;hex fe0f1ff8;bl stream_take;hex fe0741f8;" +
        "hex ea0301aa eb0302aa ed0302aa;";
}
fn armOpen implements ArmOpen {
    return [] =
        "label sys_init;hex e003002a;store0 argc;store1 argv;hex c0035fd6;" + // mov w0,w0; ret

        // sys_read(path, destination, capacity) returns the byte count.
        // sys_baseline(path) takes the capture only after opening the file.
        // Match AMD64 and the reference runtime's file error precedence.
        // Keep the file descriptor, path, cursor and remaining length in x8..x11.
        "bss file_block;" +
        "label sys_read;hex 0c0080d2;b sys_file;" + // mov x12,#0
        "label sys_baseline;addr12 file_block;" +
        "label sys_file;hex e90300aa ea0301aa eb0302aa;hex ed0302aa;" + // mov x9,x0; mov x10,x1; mov x11,x2; mov x13,x2
        // mov x0,x9; mov x1,#0; mov x2,#0; mov x16,#5; svc #0x80
        "label sys_open;hex e00309aa 010080d2 020080d2;hex b00080d2 011000d4;b.lo sys_opened;" +
        "hex 1f1000f1;b.eq sys_open;" + // cmp x0,#4
        "b sys_file_error;" +
        "label sys_opened;hex e80300aa;hex 9f0100f1;b.eq sys_chunk;" + // mov x8,x0; cmp x12,#0
        "hex fe0f1ff8;bl stream_take;" + // str x30,[sp,#-16]!
        "hex fe0741f8;hex ea0301aa eb0302aa ed0302aa;"; // ldr x30,[sp],#16; mov x10,x1; mov x11,x2; mov x13,x2
}

intent ArmRead() -> string {
    uses [];
    ensures result ==
        "label sys_chunk;hex 9f0100f1;b.ne sys_compare;hex 7f0100f1;b.eq sys_done;hex e1030aaa e2030baa;b sys_transfer;" +
        "label sys_compare;hex e1030caa 020082d2;label sys_transfer;hex e00308aa 700080d2 011000d4;b.lo sys_received;" +
        "hex 1f1000f1;b.eq sys_chunk;b sys_file_error;label sys_received;hex 1f0000f1;b.eq sys_done;hex 9f0100f1;" +
        "b.ne sys_block;hex 4a01008b 6b0100cb;b sys_chunk;label sys_block;hex e1030caa;" +
        "label sys_prefix;hex 22144038 7f0100f1;b.eq sys_tail;hex 43154038 5f00036b;b.ne sys_mismatch;hex 6b0500d1;" +
        "b sys_next;label sys_tail;hex 5f340071;b.eq sys_next;hex 5f280071;b.ne sys_mismatch;" +
        "label sys_next;hex 000400f1;b.ne sys_prefix;b sys_chunk;label sys_mismatch;hex 0d0080d2;b sys_close;" +
        "label sys_done;hex ad010bcb 7f0100f1 e3179f9a;hex 9f0100f1 ad01839a;" +
        "label sys_close;hex e00308aa d00080d2 011000d4;b.hs sys_file_error;hex e0030daa c0035fd6;" +
        "label sys_file_error;hex e00309aa;bl stream_message;lit0 : cannot read file\n;bl stream_message;bl flush;" +
        "hex 400080d2;b sys_exit;";
}
fn armRead implements ArmRead {
    return [] =
        "label sys_chunk;hex 9f0100f1;b.ne sys_compare;" + // cmp x12,#0
        "hex 7f0100f1;b.eq sys_done;" + // cmp x11,#0
        "hex e1030aaa e2030baa;b sys_transfer;" + // mov x1,x10; mov x2,x11
        "label sys_compare;hex e1030caa 020082d2;" + // mov x1,x12; mov x2,#4096
        "label sys_transfer;hex e00308aa 700080d2 011000d4;b.lo sys_received;" + // mov x0,x8; mov x16,#3; svc #0x80
        "hex 1f1000f1;b.eq sys_chunk;" + // cmp x0,#4
        "b sys_file_error;" +
        "label sys_received;hex 1f0000f1;b.eq sys_done;" + // cmp x0,#0
        "hex 9f0100f1;b.ne sys_block;" + // cmp x12,#0
        "hex 4a01008b 6b0100cb;b sys_chunk;" + // add x10,x10,x0; sub x11,x11,x0
        "label sys_block;hex e1030caa;" + // mov x1,x12
        "label sys_prefix;hex 22144038 7f0100f1;b.eq sys_tail;" + // ldrb w2,[x1],#1; cmp x11,#0
        "hex 43154038 5f00036b;b.ne sys_mismatch;" + // ldrb w3,[x10],#1; cmp w2,w3
        "hex 6b0500d1;b sys_next;" + // sub x11,x11,#1
        "label sys_tail;hex 5f340071;b.eq sys_next;" + // cmp w2,#13
        "hex 5f280071;b.ne sys_mismatch;" + // cmp w2,#10
        "label sys_next;hex 000400f1;b.ne sys_prefix;" + // subs x0,x0,#1
        "b sys_chunk;" +
        "label sys_mismatch;hex 0d0080d2;b sys_close;" + // mov x13,#0
        // sub x13,x13,x11; cmp x11,#0; cset x3,eq; cmp x12,#0; csel x13,x13,x3,eq
        "label sys_done;hex ad010bcb 7f0100f1 e3179f9a;hex 9f0100f1 ad01839a;" +
        "label sys_close;hex e00308aa d00080d2 011000d4;b.hs sys_file_error;" + // mov x0,x8; mov x16,#6; svc #0x80
        "hex e0030daa c0035fd6;" + // mov x0,x13; ret
        "label sys_file_error;hex e00309aa;bl stream_message;" + // mov x0,x9
        "lit0 : cannot read file\n;bl stream_message;" +
        "bl flush;" +
        "hex 400080d2;b sys_exit;"; // mov x0,#2
}

// Accept ASCII whitespace and one optional sign. Accumulate negatively
// so the minimum signed integer can be read. Check both halves of each
// multiplication, the subtraction and the final sign conversion.
intent ArmInteger() -> string {
    uses [];
    ensures result ==
        "label io_integer;hex e60300aa;label io_space;hex c1144038 3f800071;b.eq io_space;hex 22240051 5f100071;" +
        "b.ls io_space;hex e303012a 3fac0071;b.eq io_sign;hex 3fb40071;b.ne io_first;" +
        "label io_sign;hex c1144038;label io_first;hex 000080d2 420180d2;label io_digit;hex 21c00051 3f240071;" +
        "b.hi invalid_number;hex 047c429b 007c029b 9ffc80eb;b.ne invalid_number;hex 000001eb;b.vs invalid_number;" +
        "hex c1144038 3f000071;b.ne io_digit;hex 7fb40071;b.eq io_done;hex e00300eb;b.vs invalid_number;" +
        "label io_done;hex c0035fd6;";
}
fn armInteger implements ArmInteger {
    return [] =
        "label io_integer;hex e60300aa;" + // mov x6,x0
        "label io_space;hex c1144038 3f800071;b.eq io_space;" + // ldrb w1,[x6],#1; cmp w1,#32
        "hex 22240051 5f100071;b.ls io_space;" + // sub w2,w1,#9; cmp w2,#4
        "hex e303012a 3fac0071;b.eq io_sign;" + // mov w3,w1; cmp w1,#43
        "hex 3fb40071;b.ne io_first;" + // cmp w1,#45
        "label io_sign;hex c1144038;" + // ldrb w1,[x6],#1
        "label io_first;hex 000080d2 420180d2;" + // mov x0,#0; mov x2,#10
        "label io_digit;hex 21c00051 3f240071;b.hi invalid_number;" + // sub w1,w1,#48; cmp w1,#9
        "hex 047c429b 007c029b 9ffc80eb;b.ne invalid_number;" + // smulh x4,x0,x2; mul x0,x0,x2; cmp x4,x0,asr #63
        "hex 000001eb;b.vs invalid_number;" + // subs x0,x0,x1
        "hex c1144038 3f000071;b.ne io_digit;" + // ldrb w1,[x6],#1; cmp w1,#0
        "hex 7fb40071;b.eq io_done;" + // cmp w3,#45
        "hex e00300eb;b.vs invalid_number;" + // negs x0,x0
        "label io_done;hex c0035fd6;"; // ret
}

// Handle zero names the empty string. Each record contains a 32-bit
// offset and a 32-bit length. ptr returns x0 data, x1 length, using x4/x5.
intent ArmPool() -> string {
    uses [];
    ensures result ==
        "bss pool_bytes;bss pool_rows;bss pool_buckets;bss pool_last;bss pool_end;" +
        "label ptr;load4 pool_last;hex 1f0004eb;b.hi pool_invalid;addr4 pool_rows;hex 840c008b 80044029;addr5 pool_bytes;" +
        "hex a000008b c0035fd6;label rt_len;hex fe0f1ff8;bl ptr;hex e00301aa;hex fe0741f8;hex c0035fd6;" +
        "label rt_byte;hex e20301aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 5f0001eb;b.hs pool_zero;hex 00686238 c0035fd6;" +
        "label rt_part;hex e30301aa;hex fe0f1ff8;bl ptr;hex fe0741f8;hex 210003eb;b.lo pool_bounds;hex 5f0001eb;" +
        "b.hi pool_bounds;hex 0000038b e10302aa;b intern;label rt_arg;load1 argc;hex 1f0001eb;b.hs pool_arg;load1 argv;" +
        "hex 207860f8;";
}
fn armPool implements ArmPool {
    return [] =
        "bss pool_bytes;bss pool_rows;bss pool_buckets;bss pool_last;bss pool_end;" +
        "label ptr;load4 pool_last;hex 1f0004eb;b.hi pool_invalid;" + // cmp x0,x4
        // add x4,x4,x0,lsl #3; ldp w0,w1,[x4]; add x0,x5,x0; ret
        "addr4 pool_rows;hex 840c008b 80044029;addr5 pool_bytes;hex a000008b c0035fd6;" +
        "label rt_len;hex fe0f1ff8;bl ptr;" + // str x30,[sp,#-16]!
        "hex e00301aa;hex fe0741f8;hex c0035fd6;" + // mov x0,x1; ldr x30,[sp],#16; ret
        "label rt_byte;hex e20301aa;hex fe0f1ff8;bl ptr;" + // mov x2,x1; str x30,[sp,#-16]!
        "hex fe0741f8;hex 5f0001eb;b.hs pool_zero;" + // ldr x30,[sp],#16; cmp x2,x1
        "hex 00686238 c0035fd6;" + // ldrb w0,[x0,x2]; ret
        "label rt_part;hex e30301aa;hex fe0f1ff8;bl ptr;" + // mov x3,x1; str x30,[sp,#-16]!
        "hex fe0741f8;hex 210003eb;b.lo pool_bounds;" + // ldr x30,[sp],#16; subs x1,x1,x3
        "hex 5f0001eb;b.hi pool_bounds;" + // cmp x2,x1
        "hex 0000038b e10302aa;b intern;" + // add x0,x0,x3; mov x1,x2
        "label rt_arg;load1 argc;hex 1f0001eb;b.hs pool_arg;" + // cmp x0,x1
        "load1 argv;hex 207860f8;"; // ldr x0,[x1,x0,lsl #3]
}

intent ArmIntern() -> string {
    uses [];
    ensures result ==
        "label cstr;hex fe0f1ff8;bl stream_length;hex fe0741f8;label intern;hex 3f0000f1;b.eq pool_zero;" +
        "hex 02008052 030080d2 e5038052;label pool_hash;hex 04686338 9f000071;b.eq pool_nul;" +
        "hex 4210051b 63040091 7f0001eb;b.lo pool_hash;hex c5ffbf12 4308c51a 6288051b;addr6 pool_buckets;addr7 pool_rows;" +
        "addr8 pool_bytes;label pool_probe;hex c97862b8 3f010071;b.eq pool_insert;hex ea0c098b 43114029 3f0004eb;" +
        "b.ne pool_next;hex 6300088b 040080d2;label pool_compare;hex 0a686438 6b686438 5f010b6b;b.ne pool_next;" +
        "hex 84040091 9f0001eb;b.lo pool_compare;b pool_found;label pool_next;hex 42040011 5f00056b 42309f1a;b pool_probe;";
}
fn armIntern implements ArmIntern {
    return [] =
        "label cstr;hex fe0f1ff8;bl stream_length;" + // str x30,[sp,#-16]!
        "hex fe0741f8;" + // ldr x30,[sp],#16

        // Reject embedded NUL before probing the intern table. Hash with
        // unsigned 32-bit arithmetic, then reduce modulo 131071. Keep the
        // source and length in x0/x1 throughout lookup and insertion.
        "label intern;hex 3f0000f1;b.eq pool_zero;" + // cmp x1,#0
        "hex 02008052 030080d2 e5038052;" + // mov w2,#0; mov x3,#0; mov w5,#31
        "label pool_hash;hex 04686338 9f000071;b.eq pool_nul;" + // ldrb w4,[x0,x3]; cmp w4,#0
        "hex 4210051b 63040091 7f0001eb;b.lo pool_hash;" + // madd w2,w2,w5,w4; add x3,x3,#1; cmp x3,x1
        // mov w5,#131071; udiv w3,w2,w5; msub w2,w3,w5,w2
        "hex c5ffbf12 4308c51a 6288051b;addr6 pool_buckets;addr7 pool_rows;addr8 pool_bytes;" +
        "label pool_probe;hex c97862b8 3f010071;b.eq pool_insert;" + // ldr w9,[x6,x2,lsl #2]; cmp w9,#0
        "hex ea0c098b 43114029 3f0004eb;b.ne pool_next;" + // add x10,x7,x9,lsl #3; ldp w3,w4,[x10]; cmp x1,x4
        "hex 6300088b 040080d2;" + // add x3,x3,x8; mov x4,#0
        // ldrb w10,[x0,x4]; ldrb w11,[x3,x4]; cmp w10,w11
        "label pool_compare;hex 0a686438 6b686438 5f010b6b;b.ne pool_next;" +
        "hex 84040091 9f0001eb;b.lo pool_compare;" + // add x4,x4,#1; cmp x4,x1
        "b pool_found;" +
        "label pool_next;hex 42040011 5f00056b 42309f1a;b pool_probe;"; // add w2,w2,#1; cmp w2,w5; csel w2,w2,wzr,lo
}

intent ArmInsert() -> string {
    uses [];
    ensures result ==
        "label pool_insert;load9 pool_last;hex 29050091 3f4140f1;b.hs pool_full;load3 pool_end;" +
        "hex 63040091 0408a0d2 840003cb;hex 3f0004eb;b.hs pool_full;hex 0a01038b 040080d2;" +
        "label pool_copy;hex 0b686438 4b692438 84040091;hex 9f0001eb;b.lo pool_copy;hex 5f692438 ea0c098b 43050029;" +
        "hex 6300018b;store3 pool_end;hex c97822b8;store9 pool_last;label pool_found;hex e00309aa c0035fd6;" +
        "label pool_zero;hex 000080d2 c0035fd6;label rt_number;hex fe0f1ff8;bl ptr;hex fe0741f8;";
}
fn armInsert implements ArmInsert {
    return [] =
        // Reserve a terminating NUL. Publish the handle only after writing the
        // complete span, so a full pool still answers successful lookups.
        "label pool_insert;load9 pool_last;hex 29050091 3f4140f1;b.hs pool_full;" + // add x9,x9,#1; cmp x9,#65536
        // add x3,x3,#1; mov x4,#4194304; sub x4,x4,x3; cmp x1,x4
        "load3 pool_end;hex 63040091 0408a0d2 840003cb;hex 3f0004eb;b.hs pool_full;" +
        "hex 0a01038b 040080d2;" + // add x10,x8,x3; mov x4,#0
        // ldrb w11,[x0,x4]; strb w11,[x10,x4]; add x4,x4,#1; cmp x4,x1
        "label pool_copy;hex 0b686438 4b692438 84040091;hex 9f0001eb;b.lo pool_copy;" +
        // strb wzr,[x10,x4]; add x10,x7,x9,lsl #3; stp w3,w1,[x10]; add x3,x3,x1; str w9,[x6,x2,lsl #2]
        "hex 5f692438 ea0c098b 43050029;hex 6300018b;store3 pool_end;hex c97822b8;store9 pool_last;" +
        "label pool_found;hex e00309aa c0035fd6;" + // mov x0,x9; ret
        "label pool_zero;hex 000080d2 c0035fd6;" + // mov x0,#0; ret
        "label rt_number;hex fe0f1ff8;bl ptr;" + // str x30,[sp,#-16]!
        "hex fe0741f8;"; // ldr x30,[sp],#16
}

intent ArmDecode() -> string {
    uses [];
    ensures result ==
        "bss decoded;label rt_decode;hex fe0f1ff8;bl ptr;hex fe0741f8;hex e20300aa;addr0 decoded;hex 010080d2;" +
        "label pool_decode;hex 43144038 7f000071;b.eq intern;hex 7f800071;b.lo pool_literal;hex 3f0440f1;" +
        "b.hs pool_literal;hex 7f700171;b.ne pool_put;hex 43144038 7f700171;b.eq pool_put;hex 7f880071;b.eq pool_put;" +
        "hex 7fb80171;b.ne pool_cr;hex 43018052;b pool_put;label pool_cr;hex 7fc80171;b.ne pool_tab;hex a3018052;" +
        "b pool_put;label pool_tab;hex 7fd00171;b.ne pool_escape;hex 23018052;" +
        "label pool_put;hex 03682138 21040091;b pool_decode;label pool_invalid;lit0 runtime: invalid text\n;b panic;" +
        "label pool_arg;lit0 runtime: buffer bounds\n;b panic;label pool_bounds;lit0 runtime: substring bounds\n;b panic;" +
        "label pool_nul;lit0 runtime: NUL in text\n;b panic;label pool_full;lit0 runtime: text capacity\n;b panic;" +
        "label invalid_number;label pool_number;lit0 runtime: integer range or syntax\n;b panic;" +
        "label pool_literal;lit0 runtime: invalid string literal\n;b panic;label pool_escape;" +
        "lit0 runtime: invalid escape\n;b panic;";
}
fn armDecode implements ArmDecode {
    return [] =
        // Decode only the five supported escape sequences.
        "bss decoded;" +
        "label rt_decode;hex fe0f1ff8;bl ptr;" + // str x30,[sp,#-16]!
        "hex fe0741f8;hex e20300aa;addr0 decoded;hex 010080d2;" + // ldr x30,[sp],#16; mov x2,x0; mov x1,#0
        "label pool_decode;hex 43144038 7f000071;b.eq intern;" + // ldrb w3,[x2],#1; cmp w3,#0
        "hex 7f800071;b.lo pool_literal;" + // cmp w3,#32
        "hex 3f0440f1;b.hs pool_literal;" + // cmp x1,#4096
        "hex 7f700171;b.ne pool_put;" + // cmp w3,#92
        "hex 43144038 7f700171;b.eq pool_put;" + // ldrb w3,[x2],#1; cmp w3,#92
        "hex 7f880071;b.eq pool_put;" + // cmp w3,#34
        "hex 7fb80171;b.ne pool_cr;" + // cmp w3,#110
        "hex 43018052;b pool_put;" + // mov w3,#10
        "label pool_cr;hex 7fc80171;b.ne pool_tab;" + // cmp w3,#114
        "hex a3018052;b pool_put;" + // mov w3,#13
        "label pool_tab;hex 7fd00171;b.ne pool_escape;" + // cmp w3,#116
        "hex 23018052;" + // mov w3,#9
        "label pool_put;hex 03682138 21040091;b pool_decode;" + // strb w3,[x0,x1]; add x1,x1,#1
        "label pool_invalid;lit0 runtime: invalid text\n;b panic;" +
        "label pool_arg;lit0 runtime: buffer bounds\n;b panic;" +
        "label pool_bounds;lit0 runtime: substring bounds\n;b panic;" +
        "label pool_nul;lit0 runtime: NUL in text\n;b panic;" +
        "label pool_full;lit0 runtime: text capacity\n;b panic;" +
        "label invalid_number;" +
        "label pool_number;lit0 runtime: integer range or syntax\n;b panic;" +
        "label pool_literal;lit0 runtime: invalid string literal\n;b panic;" +
        "label pool_escape;lit0 runtime: invalid escape\n;b panic;";
}

// A nonzero cursor selects capture. Reserve a trailing NUL separately
// and clear the cursor before exposing a finished span in x1,x2.
intent ArmCapture() -> string {
    uses [];
    ensures result ==
        "bss captured;bss current_capture;bss written;bss pending_bytes;label rt_capture;load0 current_capture;" +
        "hex 1f0000f1;b.ne stream_nested;addr0 captured;store0 current_capture;b io_zero;" +
        "label rt_matchFile;hex fe0f1ff8;bl ptr;hex fe0741f8;b sys_baseline;" +
        "label rt_finish;hex fe0f1ff8;bl stream_take;hex fe0741f8;hex e00301aa e10302aa;b intern;" +
        "label stream_take;load2 current_capture;hex 5f0000f1;b.eq stream_no_capture;hex 5f000039 010080d2;" +
        "store1 current_capture;addr1 captured;hex 420001cb c0035fd6;label stream_length;hex 010080d2;" +
        "label stream_count;hex 02686138 5f000071;b.eq stream_counted;hex 21040091;b stream_count;" +
        "label stream_counted;hex c0035fd6;";
}
fn armCapture implements ArmCapture {
    return [] =
        "bss captured;bss current_capture;bss written;bss pending_bytes;" +
        "label rt_capture;load0 current_capture;hex 1f0000f1;b.ne stream_nested;" + // cmp x0,#0
        "addr0 captured;store0 current_capture;b io_zero;" +
        "label rt_matchFile;hex fe0f1ff8;bl ptr;" + // str x30,[sp,#-16]!
        "hex fe0741f8;b sys_baseline;" + // ldr x30,[sp],#16
        "label rt_finish;hex fe0f1ff8;bl stream_take;" + // str x30,[sp,#-16]!
        "hex fe0741f8;hex e00301aa e10302aa;b intern;" + // ldr x30,[sp],#16; mov x0,x1; mov x1,x2
        "label stream_take;load2 current_capture;hex 5f0000f1;b.eq stream_no_capture;" + // cmp x2,#0
        // strb wzr,[x2]; mov x1,#0; sub x2,x2,x1; ret
        "hex 5f000039 010080d2;store1 current_capture;addr1 captured;hex 420001cb c0035fd6;" +
        "label stream_length;hex 010080d2;" + // mov x1,#0
        "label stream_count;hex 02686138 5f000071;b.eq stream_counted;" + // ldrb w2,[x0,x1]; cmp w2,#0
        "hex 21040091;b stream_count;" + // add x1,x1,#1
        "label stream_counted;hex c0035fd6;"; // ret
}

intent ArmWrite() -> string {
    uses [];
    ensures result ==
        "label rt_put;hex fe0f1ff8;bl ptr;hex fe0741f8;b stream_write;label rt_num;hex fe0f1ff8;bl stream_decimal;" +
        "hex fe0741f8;b stream_write;label stream;hex fe0f1ff8;bl stream_length;hex fe0741f8;" +
        "label stream_write;load2 current_capture;hex 5f0000f1;b.eq stream_stdout;addr3 captured;" +
        "hex 63005091 630002cb 3f0003eb;b.hi stream_capacity;hex 4300018b;store3 current_capture;b stream_copy;" +
        "label stream_stdout;load3 pending_bytes;hex 6400018b 9f1040f1;b.hi stream_direct;store4 pending_bytes;" +
        "addr2 written;hex 4200038b;label stream_copy;hex 3f0000f1;b.eq io_zero;" +
        "label stream_more;hex 03144038 43140038 210400f1;b.ne stream_more;b io_zero;" +
        "label stream_direct;hex fe0f1ff8;hex e007bfa9;bl flush;hex e10bc1a8;hex fe0741f8;b stream_send;" +
        "label flush;load2 pending_bytes;hex 5f0000f1;b.eq io_zero;addr1 written;hex 000080d2;store0 pending_bytes;" +
        "label stream_send;hex 200080d2;b sys_write;label rt_quote;hex fe0f1ff8;bl ptr;hex ec0300aa;lit0 \";bl stream;" +
        "label stream_run;hex e0030caa;label stream_scan;hex 81014039 3f800071;b.lo stream_escape;hex 3f880071;" +
        "b.eq stream_escape;hex 3f700171;b.eq stream_escape;hex 8c050091;b stream_scan;" +
        "label stream_escape;hex 810100eb;b.eq stream_special;bl stream_write;";
}
fn armWrite implements ArmWrite {
    return [] =
        // The three writers converge on x0 address, x1 length. Do not clobber
        // x12, which rt_quote uses as the resume pointer across partial writes.
        "label rt_put;hex fe0f1ff8;bl ptr;" + // str x30,[sp,#-16]!
        "hex fe0741f8;b stream_write;" + // ldr x30,[sp],#16
        "label rt_num;hex fe0f1ff8;bl stream_decimal;" + // str x30,[sp,#-16]!
        "hex fe0741f8;b stream_write;" + // ldr x30,[sp],#16
        "label stream;hex fe0f1ff8;bl stream_length;" + // str x30,[sp,#-16]!
        "hex fe0741f8;" + // ldr x30,[sp],#16
        "label stream_write;load2 current_capture;hex 5f0000f1;b.eq stream_stdout;" + // cmp x2,#0
        // add x3,x3,#4194304; sub x3,x3,x2; cmp x1,x3
        "addr3 captured;hex 63005091 630002cb 3f0003eb;b.hi stream_capacity;" +
        "hex 4300018b;store3 current_capture;b stream_copy;" + // add x3,x2,x1
        // add x4,x3,x1; cmp x4,#16384
        "label stream_stdout;load3 pending_bytes;hex 6400018b 9f1040f1;b.hi stream_direct;" +
        "store4 pending_bytes;addr2 written;hex 4200038b;" + // add x2,x2,x3
        "label stream_copy;hex 3f0000f1;b.eq io_zero;" + // cmp x1,#0
        // ldrb w3,[x0],#1; strb w3,[x2],#1; subs x1,x1,#1
        "label stream_more;hex 03144038 43140038 210400f1;b.ne stream_more;" +
        "b io_zero;" +

        // Flush a buffered prefix before a write that will not fit.
        "label stream_direct;hex fe0f1ff8;hex e007bfa9;bl flush;" + // str x30,[sp,#-16]!; stp x0,x1,[sp,#-16]!
        "hex e10bc1a8;hex fe0741f8;b stream_send;" + // ldp x1,x2,[sp],#16; ldr x30,[sp],#16
        "label flush;load2 pending_bytes;hex 5f0000f1;b.eq io_zero;" + // cmp x2,#0
        "addr1 written;hex 000080d2;store0 pending_bytes;" + // mov x0,#0
        "label stream_send;hex 200080d2;b sys_write;" + // mov x0,#1

        // Copy ordinary runs whole. An escaped byte contributes two characters.
        "label rt_quote;hex fe0f1ff8;bl ptr;" + // str x30,[sp,#-16]!
        "hex ec0300aa;lit0 \";bl stream;" + // mov x12,x0
        "label stream_run;hex e0030caa;" + // mov x0,x12
        "label stream_scan;hex 81014039 3f800071;b.lo stream_escape;" + // ldrb w1,[x12]; cmp w1,#32
        "hex 3f880071;b.eq stream_escape;" + // cmp w1,#34
        "hex 3f700171;b.eq stream_escape;" + // cmp w1,#92
        "hex 8c050091;b stream_scan;" + // add x12,x12,#1
        "label stream_escape;hex 810100eb;b.eq stream_special;" + // subs x1,x12,x0
        "bl stream_write;";
}

intent ArmEscape() -> string {
    uses [];
    ensures result ==
        "label stream_special;hex 81154038 3f000071;b.eq stream_close;hex 3f340071;b.ne escape_next_0;lit0 \\r;" +
        "b stream_escaped;label escape_next_0;hex 3f280071;b.ne escape_next_1;lit0 \\n;b stream_escaped;" +
        "label escape_next_1;hex 3f240071;b.ne escape_next_2;lit0 \\t;b stream_escaped;" +
        "label escape_next_2;hex 3f880071;b.ne escape_next_3;lit0 \\\";b stream_escaped;" +
        "label escape_next_3;hex 3f700171;b.ne escape_next_4;lit0 \\\\;b stream_escaped;" +
        "label escape_next_4;b stream_control;label stream_escaped;hex 410080d2;bl stream_write;b stream_run;" +
        "label stream_close;hex fe0741f8;lit0 \";b stream;";
}
fn armEscape implements ArmEscape {
    return [] =
        "label stream_special;hex 81154038 3f000071;b.eq stream_close;" + // ldrb w1,[x12],#1; cmp w1,#0
        "hex 3f340071;b.ne escape_next_0;" + // cmp w1,#13
        "lit0 \\r;b stream_escaped;" +
        "label escape_next_0;hex 3f280071;b.ne escape_next_1;" + // cmp w1,#10
        "lit0 \\n;b stream_escaped;" +
        "label escape_next_1;hex 3f240071;b.ne escape_next_2;" + // cmp w1,#9
        "lit0 \\t;b stream_escaped;" +
        "label escape_next_2;hex 3f880071;b.ne escape_next_3;" + // cmp w1,#34
        "lit0 \\\";b stream_escaped;" +
        "label escape_next_3;hex 3f700171;b.ne escape_next_4;" + // cmp w1,#92
        "lit0 \\\\;b stream_escaped;" +
        "label escape_next_4;b stream_control;" +
        "label stream_escaped;hex 410080d2;bl stream_write;" + // mov x1,#2
        "b stream_run;" +
        "label stream_close;hex fe0741f8;lit0 \";b stream;"; // ldr x30,[sp],#16
}

intent ArmMessages() -> string {
    uses [];
    ensures result ==
        "label rt_warn;hex fe0f1ff8;bl ptr;hex fe0741f8;b stream_stderr;label rt_warnNum;hex fe0f1ff8;bl stream_decimal;" +
        "hex fe0741f8;b stream_stderr;label stream_message;hex fe0f1ff8;bl stream_length;hex fe0741f8;" +
        "label stream_stderr;hex e20301aa e10300aa 400080d2;b sys_write;label rt_failAt;hex e10bbfa9 1f0000f1;" +
        "b.eq stream_detail;hex e00f1ff8;load0 argc;hex 1f0800f1;b.ls stream_input;load0 argv;hex 000840f9;b stream_path;" +
        "label stream_input;lit0 input;label stream_path;bl stream_message;lit0 :;bl stream_message;hex e00741f8;" +
        "bl rt_warnNum;lit0 : ;bl stream_message;label stream_detail;hex e00340f9;bl rt_warn;lit0  ;bl stream_message;" +
        "hex e00740f9;bl rt_warn;lit0 \n;label panic;bl stream_message;bl flush;hex 200080d2;b sys_exit;bss source_bytes;";
}
fn armMessages implements ArmMessages {
    return [] =
        // Diagnostics bypass capture. Panic flushes preceding stdout before exit.
        "label rt_warn;hex fe0f1ff8;bl ptr;" + // str x30,[sp,#-16]!
        "hex fe0741f8;b stream_stderr;" + // ldr x30,[sp],#16
        "label rt_warnNum;hex fe0f1ff8;bl stream_decimal;" + // str x30,[sp,#-16]!
        "hex fe0741f8;b stream_stderr;" + // ldr x30,[sp],#16
        "label stream_message;hex fe0f1ff8;bl stream_length;" + // str x30,[sp,#-16]!
        "hex fe0741f8;" + // ldr x30,[sp],#16
        "label stream_stderr;hex e20301aa e10300aa 400080d2;b sys_write;" + // mov x2,x1; mov x1,x0; mov x0,#2
        "label rt_failAt;hex e10bbfa9 1f0000f1;b.eq stream_detail;" + // stp x1,x2,[sp,#-16]!; cmp x0,#0
        "hex e00f1ff8;load0 argc;hex 1f0800f1;b.ls stream_input;" + // str x0,[sp,#-16]!; cmp x0,#2
        "load0 argv;hex 000840f9;b stream_path;" + // ldr x0,[x0,#16]
        "label stream_input;lit0 input;" +
        "label stream_path;bl stream_message;" +
        "lit0 :;bl stream_message;" +
        "hex e00741f8;bl rt_warnNum;" + // ldr x0,[sp],#16
        "lit0 : ;bl stream_message;" +
        "label stream_detail;hex e00340f9;bl rt_warn;" + // ldr x0,[sp]
        "lit0  ;bl stream_message;" +
        "hex e00740f9;bl rt_warn;" + // ldr x0,[sp,#8]
        "lit0 \n;" +
        "label panic;bl stream_message;" +
        "bl flush;" +
        "hex 200080d2;b sys_exit;" + // mov x0,#1

        // Read one byte beyond the input limit, rejecting a truncated source
        // or embedded NUL before interning the bytes.
        "bss source_bytes;";
}

intent ArmSource() -> string {
    uses [];
    ensures result ==
        "label rt_read;hex fe0f1ff8;bl ptr;addr1 source_bytes;hex 0202a0d2 42040091;bl sys_read;hex fe0741f8;hex 1f0044f1;" +
        "b.hi stream_source;hex e10300aa;addr0 source_bytes;hex 020080d2;label stream_check;hex 5f0001eb;b.eq intern;" +
        "hex 03686238 7f000071;b.eq stream_source;hex 42040091;b stream_check;" +
        "label stream_nested;lit0 runtime: nested capture\n;b panic;label stream_no_capture;" +
        "lit0 runtime: no active capture\n;b panic;label stream_capacity;lit0 runtime: capture capacity\n;b panic;" +
        "label stream_control;lit0 runtime: invalid text character\n;b panic;" +
        "label stream_source;lit0 runtime: expected text up to 1 MiB without NUL\n;b panic;";
}
fn armSource implements ArmSource {
    return [] =
        "label rt_read;hex fe0f1ff8;bl ptr;" + // str x30,[sp,#-16]!
        "addr1 source_bytes;hex 0202a0d2 42040091;bl sys_read;" + // mov x2,#1048576; add x2,x2,#1
        "hex fe0741f8;hex 1f0044f1;b.hi stream_source;" + // ldr x30,[sp],#16; cmp x0,#1048576
        "hex e10300aa;addr0 source_bytes;hex 020080d2;" + // mov x1,x0; mov x2,#0
        "label stream_check;hex 5f0001eb;b.eq intern;" + // cmp x2,x1
        "hex 03686238 7f000071;b.eq stream_source;" + // ldrb w3,[x0,x2]; cmp w3,#0
        "hex 42040091;b stream_check;" + // add x2,x2,#1
        "label stream_nested;lit0 runtime: nested capture\n;b panic;" +
        "label stream_no_capture;lit0 runtime: no active capture\n;b panic;" +
        "label stream_capacity;lit0 runtime: capture capacity\n;b panic;" +
        "label stream_control;lit0 runtime: invalid text character\n;b panic;" +
        "label stream_source;lit0 runtime: expected text up to 1 MiB without NUL\n;b panic;";
}

// Checked strings contain at most 4096 bytes. length clobbers only
// x0, x4 and x5. compare returns the signed byte difference and NZCV.
intent ArmText() -> string {
    uses [];
    ensures result ==
        "label length;hex e40300aa 000080d2;label length_more;hex 85686038 bf000071;b.eq length_done;" +
        "hex 00040091 1f0440f1;b.ls length_more;b bad;label length_done;hex c0035fd6;" +
        "label compare;hex e40300aa;label compare_more;hex 82144038 23144038 400003eb;b.ne compare_done;hex 7f000071;" +
        "b.ne compare_more;label compare_done;hex c0035fd6;";
}
fn armText implements ArmText {
    return [] =
        "label length;hex e40300aa 000080d2;" + // mov x4,x0; mov x0,#0
        "label length_more;hex 85686038 bf000071;b.eq length_done;" + // ldrb w5,[x4,x0]; cmp w5,#0
        "hex 00040091 1f0440f1;b.ls length_more;" + // add x0,x0,#1; cmp x0,#4096
        "b bad;" +
        "label length_done;hex c0035fd6;" + // ret
        "label compare;hex e40300aa;" + // mov x4,x0
        // ldrb w2,[x4],#1; ldrb w3,[x1],#1; subs x0,x2,x3
        "label compare_more;hex 82144038 23144038 400003eb;b.ne compare_done;" +
        "hex 7f000071;b.ne compare_more;" + // cmp w3,#0
        "label compare_done;hex c0035fd6;"; // ret
}

intent ArmJoin() -> string {
    uses [];
    ensures result ==
        "label copy;lit1 ;label join;hex fe0f1ff8;hex e60300aa;bl length;hex e70300aa e00301aa;bl length;hex fe0741f8;" +
        "hex e400008b 9f0440f1;b.hi bad;hex e40303aa ff0000f1;b.eq join_right;" +
        "label join_left;hex c5144038 85140038 e70400f1;b.ne join_left;label join_right;hex 25144038 85140038 bf000071;" +
        "b.ne join_right;hex e00303aa c0035fd6;label span;hex fe0f1ff8;hex e60300aa;bl length;hex fe0741f8;hex 5f0000eb;" +
        "b.hi bad;hex 420001eb;b.lo bad;hex c600018b e00303aa 5f0000f1;b.eq span_done;" +
        "label span_more;hex c5144038 65140038 420400f1;b.ne span_more;label span_done;hex 7f000039 c0035fd6;";
}
fn armJoin implements ArmJoin {
    return [] =
        // x3 points at an independent destination. Validate both lengths
        // before copying the left and right strings in x0 and x1.
        "label copy;lit1 ;" +
        "label join;hex fe0f1ff8;hex e60300aa;bl length;" + // str x30,[sp,#-16]!; mov x6,x0
        "hex e70300aa e00301aa;bl length;" + // mov x7,x0; mov x0,x1
        "hex fe0741f8;hex e400008b 9f0440f1;b.hi bad;" + // ldr x30,[sp],#16; add x4,x7,x0; cmp x4,#4096
        "hex e40303aa ff0000f1;b.eq join_right;" + // mov x4,x3; cmp x7,#0
        // ldrb w5,[x6],#1; strb w5,[x4],#1; subs x7,x7,#1
        "label join_left;hex c5144038 85140038 e70400f1;b.ne join_left;" +
        "label join_right;hex 25144038 85140038 bf000071;b.ne join_right;" + // ldrb w5,[x1],#1; strb w5,[x4],#1; cmp w5,#0
        "hex e00303aa c0035fd6;" + // mov x0,x3; ret

        // A half-open slice requires 0 <= x1 <= x2 <= length(x0).
        "label span;hex fe0f1ff8;hex e60300aa;bl length;" + // str x30,[sp,#-16]!; mov x6,x0
        "hex fe0741f8;hex 5f0000eb;b.hi bad;" + // ldr x30,[sp],#16; cmp x2,x0
        "hex 420001eb;b.lo bad;" + // subs x2,x2,x1
        "hex c600018b e00303aa 5f0000f1;b.eq span_done;" + // add x6,x6,x1; mov x0,x3; cmp x2,#0
        // ldrb w5,[x6],#1; strb w5,[x3],#1; subs x2,x2,#1
        "label span_more;hex c5144038 65140038 420400f1;b.ne span_more;" +
        "label span_done;hex 7f000039 c0035fd6;"; // strb wzr,[x3]; ret
}

// Immediately follows the call to the raw entry. Preserve its status
// while flushing. I/O failure in the final flush changes the status to 2.
intent ArmExit() -> string {
    uses [];
    ensures result ==
        "bss finishing;hex f30300aa 200080d2;store0 finishing;bl flush;hex e00313aa;b sys_exit;" +
        "label bad;load0 finishing;hex 00040091;b sys_exit;label fault:subtraction overflow;" +
        "lit0 runtime: subtraction overflow\n;b panic;label fault:addition overflow;lit0 runtime: addition overflow\n;" +
        "b panic;label fault:multiplication overflow;lit0 runtime: multiplication overflow\n;b panic;" +
        "label fault:invalid division;lit0 runtime: invalid division\n;b panic;" +
        "label fault:invalid remainder;lit0 runtime: invalid remainder\n;b panic;" +
        "label fault:call depth;lit0 runtime: call depth\n;b panic;label fault:buffer bounds;" +
        "lit0 runtime: buffer bounds\n;b panic;label fault:argument-range;lit0 runtime: argument-range\n;b panic;" +
        "label fault:string-length;lit0 runtime: string-length\n;b panic;label fault:precondition;" +
        "lit0 runtime: precondition\n;b panic;label fault:update-alias;lit0 runtime: update-alias\n;b panic;" +
        "label rt_cacheOpen;label rt_cacheGet;label rt_cachePut;label rt_cacheCommit;b io_zero;" +
        "label rt_nargs;load0 argc;hex c0035fd6;";
}
fn armExit implements ArmExit {
    return [] =
        "bss finishing;hex f30300aa 200080d2;store0 finishing;bl flush;" + // mov x19,x0; mov x0,#1
        "hex e00313aa;b sys_exit;" + // mov x0,x19
        "label bad;load0 finishing;hex 00040091;b sys_exit;" + // add x0,x0,#1
        "label fault:subtraction overflow;lit0 runtime: subtraction overflow\n;b panic;" +
        "label fault:addition overflow;lit0 runtime: addition overflow\n;b panic;" +
        "label fault:multiplication overflow;lit0 runtime: multiplication overflow\n;b panic;" +
        "label fault:invalid division;lit0 runtime: invalid division\n;b panic;" +
        "label fault:invalid remainder;lit0 runtime: invalid remainder\n;b panic;" +
        "label fault:call depth;lit0 runtime: call depth\n;b panic;" +
        "label fault:buffer bounds;lit0 runtime: buffer bounds\n;b panic;" +
        "label fault:argument-range;lit0 runtime: argument-range\n;b panic;" +
        "label fault:string-length;lit0 runtime: string-length\n;b panic;" +
        "label fault:precondition;lit0 runtime: precondition\n;b panic;" +
        "label fault:update-alias;lit0 runtime: update-alias\n;b panic;" +

        // Applications have no access to the proof store.
        "label rt_cacheOpen;" +
        "label rt_cacheGet;" +
        "label rt_cachePut;" +
        "label rt_cacheCommit;b io_zero;" +
        "label rt_nargs;load0 argc;hex c0035fd6;"; // ret
}

// The newline has its own reserved slot. Output is all-or-nothing
// with respect to argument, precondition and result validation.
intent ArmConsole() -> string {
    uses [];
    ensures result ==
        "hex 41018052 c1160038;addr1 io_buffer;hex c20201cb 200080d2;bl sys_write;hex 000080d2;b sys_exit;" +
        "label invalid_number;label bad;hex 400080d2;b sys_exit;label io_string;hex fe0f1ff8;hex e20300aa;bl length;" +
        "hex fe0741f8;hex e10300aa e00302aa;b io_append;label io_decimal;hex fe0f1ff8;bl stream_decimal;hex fe0741f8;" +
        "label io_append;hex e20216cb 3f0002eb;b.hi bad;hex 3f0000f1;b.eq io_done_copy;" +
        "label io_copy;hex 02144038 c2160038 210400f1;b.ne io_copy;label io_done_copy;hex c0035fd6;";
}
fn armConsole implements ArmConsole {
    return [] =
        // mov w1,#10; strb w1,[x22],#1; sub x2,x22,x1; mov x0,#1
        "hex 41018052 c1160038;addr1 io_buffer;hex c20201cb 200080d2;bl sys_write;" +
        "hex 000080d2;b sys_exit;" + // mov x0,#0
        "label invalid_number;" +
        "label bad;hex 400080d2;b sys_exit;" + // mov x0,#2
        "label io_string;hex fe0f1ff8;hex e20300aa;bl length;" + // str x30,[sp,#-16]!; mov x2,x0
        "hex fe0741f8;hex e10300aa e00302aa;b io_append;" + // ldr x30,[sp],#16; mov x1,x0; mov x0,x2
        "label io_decimal;hex fe0f1ff8;bl stream_decimal;" + // str x30,[sp,#-16]!
        "hex fe0741f8;" + // ldr x30,[sp],#16
        "label io_append;hex e20216cb 3f0002eb;b.hi bad;" + // sub x2,x23,x22; cmp x1,x2
        "hex 3f0000f1;b.eq io_done_copy;" + // cmp x1,#0
        "label io_copy;hex 02144038 c2160038 210400f1;b.ne io_copy;" + // ldrb w2,[x0],#1; strb w2,[x22],#1; subs x1,x1,#1
        "label io_done_copy;hex c0035fd6;"; // ret
}

// Conditional branches use the lowering interface IDs. B, BL and
// page-relative operations use the assembler relocation kinds directly.
intent ArmBranch(key:string) -> -1..15 {
    uses [];
    ensures result == (key=="b.vs" ? 0 : key=="b.lo" ? 2 : key=="b.hs" ? 3 :
        key=="b.eq" ? 4 : key=="b.ne" ? 5 : key=="b.ls" ? 6 :
        key=="b.hi" ? 7 : key=="b.pl" ? 9 : key=="b" ? 14 :
        key=="bl" ? 15 : -1);
}
fn armBranch implements ArmBranch {
    return [key] = key=="b.vs" ? 0 : key=="b.lo" ? 2 : key=="b.hs" ? 3 :
        key=="b.eq" ? 4 : key=="b.ne" ? 5 : key=="b.ls" ? 6 :
        key=="b.hi" ? 7 : key=="b.pl" ? 9 : key=="b" ? 14 :
        key=="bl" ? 15 : -1;
}

intent ArmMemory(key:string) -> -1..126 {
    uses [];
    ensures result == (key=="addr0" ? 32 : key=="addr1" ? 33 : key=="addr2" ? 34 :
        key=="addr3" ? 35 : key=="addr4" ? 36 : key=="addr5" ? 37 :
        key=="addr6" ? 38 : key=="addr7" ? 39 : key=="addr8" ? 40 :
        key=="addr12" ? 44 : key=="load0" ? 64 : key=="load1" ? 65 :
        key=="load2" ? 66 : key=="load3" ? 67 : key=="load4" ? 68 :
        key=="load9" ? 73 : key=="store0" ? 96 : key=="store1" ? 97 :
        key=="store3" ? 99 : key=="store4" ? 100 : key=="store9" ? 105 :
        key=="addr10" ? 42 : key=="lit0" ? 32 : key=="lit1" ? 33 :
        key=="bss0" ? 32 : key=="bss1" ? 33 : key=="bss3" ? 35 :
        -1);
}
fn armMemory implements ArmMemory {
    return [key] = key=="addr0" ? 32 : key=="addr1" ? 33 : key=="addr2" ? 34 :
        key=="addr3" ? 35 : key=="addr4" ? 36 : key=="addr5" ? 37 :
        key=="addr6" ? 38 : key=="addr7" ? 39 : key=="addr8" ? 40 :
        key=="addr12" ? 44 : key=="load0" ? 64 : key=="load1" ? 65 :
        key=="load2" ? 66 : key=="load3" ? 67 : key=="load4" ? 68 :
        key=="load9" ? 73 : key=="store0" ? 96 : key=="store1" ? 97 :
        key=="store3" ? 99 : key=="store4" ? 100 : key=="store9" ? 105 :
        key=="addr10" ? 42 : key=="lit0" ? 32 : key=="lit1" ? 33 :
        key=="bss0" ? 32 : key=="bss1" ? 33 : key=="bss3" ? 35 :
        -1;
}

intent ArmStorage(key:string) -> -1..4194305 {
    uses [];
    ensures result == (key=="digits" ? 24 : key=="file_block" ? 4096 : key=="pool_bytes" ? 4194304 :
        key=="pool_rows" ? 524288 : key=="pool_buckets" ? 524284 : key=="pool_last" ? 8 :
        key=="pool_end" ? 8 : key=="decoded" ? 4096 : key=="captured" ? 4194305 :
        key=="current_capture" ? 8 : key=="written" ? 16384 : key=="pending_bytes" ? 8 :
        key=="source_bytes" ? 1048577 : key=="finishing" ? 8 : key=="proof_state" ? 32 :
        key=="proof_path" ? 4097 : key=="published_bytes" ? 8 : key=="wipe_start" ? 8 :
        key=="argc" ? 8 : key=="argv" ? 8 : -1);
}
fn armStorage implements ArmStorage {
    return [key] = key=="digits" ? 24 : key=="file_block" ? 4096 : key=="pool_bytes" ? 4194304 :
        key=="pool_rows" ? 524288 : key=="pool_buckets" ? 524284 : key=="pool_last" ? 8 :
        key=="pool_end" ? 8 : key=="decoded" ? 4096 : key=="captured" ? 4194305 :
        key=="current_capture" ? 8 : key=="written" ? 16384 : key=="pending_bytes" ? 8 :
        key=="source_bytes" ? 1048577 : key=="finishing" ? 8 : key=="proof_state" ? 32 :
        key=="proof_path" ? 4097 : key=="published_bytes" ? 8 : key=="wipe_start" ? 8 :
        key=="argc" ? 8 : key=="argv" ? 8 : -1;
}

// Check the boundary between two records or between a mnemonic and
// its operand. Literal operands may be empty or start with a space.
intent ArmField(code:string,start:0..4095,end:0..4095,delimiter:32..59) -> string {
    uses [];
    requires start<=end && end<#code &&
        (delimiter==32 ? start<end && code[end:end+1]==" " && (start==0 || code[start-1]==59) :
            delimiter==59 && code[end:end+1]==";" && start>0 && code[start-1]==32);
    ensures result == code[start:end];
}
fn armField implements ArmField {
    return [code,start,end] = code[start:end];
}

// X3 receives a private checked string. X0 and X1 receive the two
// proof banks. Never accept an arbitrary size from a template.
intent ArmScratch(key:string,sizeText:string) -> 4097..4210688 {
    uses [];
    requires key=="bss3" ? sizeText=="4097" :
        (key=="bss0" || key=="bss1") && sizeText=="4210688";
    ensures result == (key=="bss3" ? 4097 : 4194304+2048*8);
}
fn armScratch implements ArmScratch {
    return [key] = key=="bss3" ? 4097 : 4210688;
}

// A single forward scan streams each compiler template to the assembler.
// Only @ references in memory instructions denote self-compiler buffers.
// Resolve labels in the usual table, so the same template can be emitted
// before or after the one MiB boundary.
unverified proc mStream(code) uses [len,byte,armField,armScratch,part,mError,mRaw,armBranch,armMemory,mIf,mRel,mLit,mBss,armStorage,bufIndex] {
    [len,code] var n = len(code);
    [] var i = 0;
    [i,n] while (i<n) {
        [i] var start = i;
        [i,n,byte,code] while (i<n && byte(code,i)!=32) { [i] i = i+1; }
        [armField,code,start,i] var key = armField(code,start,i,32);
        [i] i = i+1;
        [i] start = i;
        [i,n,byte,code] while (i<n && byte(code,i)!=59) { [i] i = i+1; }
        [i,n] if (i>=n) { [mError] return mError("incomplete runtime template"); }
        [armField,code,start,i] var operand = armField(code,start,i,59);
        [i] i = i+1;
        [key] if (key=="hex") { [mRaw,operand] mRaw(operand); }
        [key] if (key=="label") { [mRel,operand] mRel(operand,16); }
        [key] if (key=="bss") {
            [operand,mBss,armStorage] mBss(operand,armStorage(operand));
        }
        [key] if (key!="hex" && key!="label" && key!="bss") {
            [armBranch,key] var kind = armBranch(key);
            [kind] if (kind<0) {
                [armMemory,key] kind = armMemory(key);
                [kind] if (kind<0) { [mError] return mError("unknown runtime instruction"); }
                [key] if (key=="lit0" || key=="lit1") {
                    [mLit,operand] operand = mLit(operand);
                } else {
                    [key] if (key=="bss0" || key=="bss1" || key=="bss3") {
                        [mBss,armScratch,key,operand] operand = mBss(0,armScratch(key,operand));
                    } else {
                        [byte,operand] if (byte(operand,0)==64) {
                            [bufIndex,part,operand,len] operand = 71000+bufIndex[part(operand,1,len(operand)-1)];
                        }
                    }
                }
            }
            [kind] if (kind<14) { [mIf,kind,operand] mIf(kind,operand); }
            else { [mRel,operand,kind] mRel(operand,kind); }
        }
    }
    [] return 0;
}

unverified proc mBegin(maxBytes) uses [mBss,mRel,mImm,mRaw] {
    [mBss,maxBytes] mBss("io_buffer",maxBytes+1);
    [mRel] mRel("io_buffer",54); // adrp/add x22
    [mImm,maxBytes] mImm(23,maxBytes);
    [mRaw] return mRaw("f702168b"); // add x23,x23,x22
}

// Console commands and raw applications share integer conversion, output
// and checked strings. Their error paths differ. The console's "bad"
// handler is already bound when the integer parser is emitted.
unverified proc mRuntime(console) uses [mStream,armConsole,armInteger,armOutput,armExit,armOpen,armRead,armPool,armIntern,armInsert,armDecode,armCapture,armWrite,armEscape,armMessages,armSource,armText,armJoin] {
    [console] if (console) {
        [mStream,armConsole] mStream(armConsole());
        [mStream,armInteger] mStream(armInteger());
        [mStream,armOutput] mStream(armOutput());
    } else {
        [mStream,armExit] mStream(armExit());
        [mStream,armOutput] mStream(armOutput());
        [mStream,armOpen] mStream(armOpen());
        [mStream,armRead] mStream(armRead());
        [mStream,armPool] mStream(armPool());
        [mStream,armIntern] mStream(armIntern());
        [mStream,armInsert] mStream(armInsert());
        [mStream,armInteger] mStream(armInteger());
        [mStream,armDecode] mStream(armDecode());
        [mStream,armCapture] mStream(armCapture());
        [mStream,armWrite] mStream(armWrite());
        [mStream,armEscape] mStream(armEscape());
        [mStream,armMessages] mStream(armMessages());
        [mStream,armSource] mStream(armSource());
    }
    [mStream,armText] mStream(armText());
    [mStream,armJoin] return mStream(armJoin());
}
