// Darwin arm64 runtime. Each group of four little-endian bytes in mRaw
// is one fixed instruction. Branches and addresses use the assembler's
// relocation table. Builtins take x0..x3 and return x0. SP stays aligned
// to 16 bytes and nonleaf calls save x30 before changing the link register.

unverified proc mFault(symbol,detail) uses [mMark,mRip,mLit,mJump] {
    [mMark,symbol] mMark(symbol);
    [mRip,mLit,detail] mRip(141,0,mLit(detail));
    [mJump] return mJump("panic");
}

unverified proc mMessage(message) uses [mRip,mLit,mCall] {
    [mRip,mLit,message] mRip(141,0,mLit(message));
    [mCall] return mCall("stream_message");
}

unverified proc mEscape(compareByte,escaped) uses [mFresh,mRaw,mIf,mRip,mLit,mJump,mMark] {
    [mFresh] var nextTest = mFresh();
    [mRaw,compareByte] mRaw(compareByte);
    [mIf,nextTest] mIf(5,nextTest);
    [mRip,mLit,escaped] mRip(141,0,mLit(escaped));
    [mJump] mJump("stream_escaped");
    [mMark,nextTest] return mMark(nextTest);
}

// Darwin UNIX traps take the syscall number in x16. Carry indicates
// failure, with errno in x0. Retry EINTR and advance on partial writes.
// sys_write(x0 descriptor, x1 data, x2 size) preserves x6 through x15.
unverified proc mIO() uses [mMark,mRaw,mIf,mJump,mAlias,mBss,mRip] {
    [mMark] mMark("sys_write");
    [mRaw] mRaw("e30300aa e40301aa e50302aa"); // mov x3,x0; mov x4,x1; mov x5,x2
    [mRaw] mRaw("bf0000f1"); // cmp x5,#0
    [mIf] mIf(4,"io_zero");
    [mMark] mMark("sys_more");
    [mRaw] mRaw("e00303aa e10304aa e20305aa"); // mov x0,x3; mov x1,x4; mov x2,x5
    [mRaw] mRaw("900080d2 011000d4"); // mov x16,#4; svc #0x80
    [mIf] mIf(2,"sys_progress");
    [mRaw] mRaw("1f1000f1"); // cmp x0,#4
    [mIf] mIf(4,"sys_more");
    [mJump] mJump("bad");
    [mMark] mMark("sys_progress");
    [mRaw] mRaw("1f0000f1"); // cmp x0,#0
    [mIf] mIf(4,"bad");
    [mRaw] mRaw("8400008b a50000eb"); // add x4,x4,x0; subs x5,x5,x0
    [mIf] mIf(5,"sys_more");
    [mMark] mMark("io_zero");
    [mRaw] mRaw("000080d2 c0035fd6"); // mov x0,#0; ret
    [mMark] mMark("sys_exit");
    [mRaw] mRaw("300080d2 011000d4 000020d4"); // mov x16,#1; svc #0x80; brk #0

    // Return an unsigned decimal span in x0,x1, with a minus sign for a
    // negative original value. Unsigned division covers INT64_MIN as well.
    [mAlias,mBss] mAlias("digits",mBss(24));
    [mMark] mMark("stream_decimal");
    [mRip] mRip(141,1,"digits");
    [mRaw] mRaw("21600091 e20301aa 430180d2"); // add x1,x1,#24; mov x2,x1; mov x3,#10
    [mRaw] mRaw("1f0000f1 045480da"); // cmp x0,#0; cneg x4,x0,mi
    [mMark] mMark("decimal_more");
    [mRaw] mRaw("8508c39a a690039b c6c00091"); // udiv x5,x4,x3; msub x6,x5,x3,x4; add x6,x6,#48
    [mRaw] mRaw("46fc1f38 e40305aa 9f0000f1"); // strb w6,[x2,#-1]!; mov x4,x5; cmp x4,#0
    [mIf] mIf(5,"decimal_more");
    [mRaw] mRaw("1f0000f1"); // cmp x0,#0
    [mIf] mIf(9,"decimal_done");
    [mRaw] mRaw("a6058052 46fc1f38"); // mov w6,#45; strb w6,[x2,#-1]!
    [mMark] mMark("decimal_done");
    [mRaw] return mRaw("210002cb e00302aa c0035fd6"); // sub x1,x1,x2; mov x0,x2; ret
}

// LC_MAIN supplies argc and a vector of NUL-terminated byte strings.
unverified proc mSystem() uses [mMark,mRaw,mRip,mAlias,mBss,mJump,mIf,mCall,mMessage,mPush,mPop] {
    [mMark] mMark("sys_init");
    [mRaw] mRaw("e003002a"); // mov w0,w0
    [mRip] mRip(137,0,"argc");
    [mRip] mRip(137,1,"argv");
    [mRaw] mRaw("c0035fd6"); // ret

    // sys_read(path, destination, capacity) returns the byte count.
    // sys_baseline(path) takes the capture only after opening the file.
    // Match AMD64 and the reference runtime's file error precedence.
    // Keep the file descriptor, path, cursor and remaining length in x8..x11.
    [mAlias,mBss] mAlias("file_block",mBss(4096));
    [mMark] mMark("sys_read");
    [mRaw] mRaw("0c0080d2"); // mov x12,#0
    [mJump] mJump("sys_file");
    [mMark] mMark("sys_baseline");
    [mRip] mRip(141,12,"file_block");
    [mMark] mMark("sys_file");
    [mRaw] mRaw("e90300aa ea0301aa eb0302aa"); // mov x9,x0; mov x10,x1; mov x11,x2
    [mRaw] mRaw("ed0302aa"); // mov x13,x2
    [mMark] mMark("sys_open");
    [mRaw] mRaw("e00309aa 010080d2 020080d2"); // mov x0,x9; mov x1,#0; mov x2,#0
    [mRaw] mRaw("b00080d2 011000d4"); // mov x16,#5; svc #0x80
    [mIf] mIf(2,"sys_opened");
    [mRaw] mRaw("1f1000f1"); // cmp x0,#4
    [mIf] mIf(4,"sys_open");
    [mJump] mJump("sys_file_error");
    [mMark] mMark("sys_opened");
    [mRaw] mRaw("e80300aa"); // mov x8,x0
    [mRaw] mRaw("9f0100f1"); // cmp x12,#0
    [mIf] mIf(4,"sys_chunk");
    [mPush] mPush(30);
    [mCall] mCall("stream_take");
    [mPop] mPop(30);
    [mRaw] mRaw("ea0301aa eb0302aa ed0302aa"); // mov x10,x1; mov x11,x2; mov x13,x2
    [mMark] mMark("sys_chunk");
    [mRaw] mRaw("9f0100f1"); // cmp x12,#0
    [mIf] mIf(5,"sys_compare");
    [mRaw] mRaw("7f0100f1"); // cmp x11,#0
    [mIf] mIf(4,"sys_done");
    [mRaw] mRaw("e1030aaa e2030baa"); // mov x1,x10; mov x2,x11
    [mJump] mJump("sys_transfer");
    [mMark] mMark("sys_compare");
    [mRaw] mRaw("e1030caa 020082d2"); // mov x1,x12; mov x2,#4096
    [mMark] mMark("sys_transfer");
    [mRaw] mRaw("e00308aa 700080d2 011000d4"); // mov x0,x8; mov x16,#3; svc #0x80
    [mIf] mIf(2,"sys_received");
    [mRaw] mRaw("1f1000f1"); // cmp x0,#4
    [mIf] mIf(4,"sys_chunk");
    [mJump] mJump("sys_file_error");
    [mMark] mMark("sys_received");
    [mRaw] mRaw("1f0000f1"); // cmp x0,#0
    [mIf] mIf(4,"sys_done");
    [mRaw] mRaw("9f0100f1"); // cmp x12,#0
    [mIf] mIf(5,"sys_block");
    [mRaw] mRaw("4a01008b 6b0100cb"); // add x10,x10,x0; sub x11,x11,x0
    [mJump] mJump("sys_chunk");
    [mMark] mMark("sys_block");
    [mRaw] mRaw("e1030caa"); // mov x1,x12
    [mMark] mMark("sys_prefix");
    [mRaw] mRaw("22144038 7f0100f1"); // ldrb w2,[x1],#1; cmp x11,#0
    [mIf] mIf(4,"sys_tail");
    [mRaw] mRaw("43154038 5f00036b"); // ldrb w3,[x10],#1; cmp w2,w3
    [mIf] mIf(5,"sys_mismatch");
    [mRaw] mRaw("6b0500d1"); // sub x11,x11,#1
    [mJump] mJump("sys_next");
    [mMark] mMark("sys_tail");
    [mRaw] mRaw("5f340071"); // cmp w2,#13
    [mIf] mIf(4,"sys_next");
    [mRaw] mRaw("5f280071"); // cmp w2,#10
    [mIf] mIf(5,"sys_mismatch");
    [mMark] mMark("sys_next");
    [mRaw] mRaw("000400f1"); // subs x0,x0,#1
    [mIf] mIf(5,"sys_prefix");
    [mJump] mJump("sys_chunk");
    [mMark] mMark("sys_mismatch");
    [mRaw] mRaw("0d0080d2"); // mov x13,#0
    [mJump] mJump("sys_close");
    [mMark] mMark("sys_done");
    [mRaw] mRaw("ad010bcb 7f0100f1 e3179f9a"); // sub x13,x13,x11; cmp x11,#0; cset x3,eq
    [mRaw] mRaw("9f0100f1 ad01839a"); // cmp x12,#0; csel x13,x13,x3,eq
    [mMark] mMark("sys_close");
    [mRaw] mRaw("e00308aa d00080d2 011000d4"); // mov x0,x8; mov x16,#6; svc #0x80
    [mIf] mIf(3,"sys_file_error");
    [mRaw] mRaw("e0030daa c0035fd6"); // mov x0,x13; ret
    [mMark] mMark("sys_file_error");
    [mRaw] mRaw("e00309aa"); // mov x0,x9
    [mCall] mCall("stream_message");
    [mMessage] mMessage(": cannot read file\n");
    [mCall] mCall("flush");
    [mRaw] mRaw("400080d2"); // mov x0,#2
    [mJump] return mJump("sys_exit");
}

// Accept ASCII whitespace and one optional sign. Accumulate negatively
// so the minimum signed integer can be read. Check both halves of each
// multiplication, the subtraction and the final sign conversion.
unverified proc mParseNumber(problem) uses [mMark,mRaw,mIf] {
    [mMark] mMark("io_integer");
    [mRaw] mRaw("e60300aa"); // mov x6,x0
    [mMark] mMark("io_space");
    [mRaw] mRaw("c1144038 3f800071"); // ldrb w1,[x6],#1; cmp w1,#32
    [mIf] mIf(4,"io_space");
    [mRaw] mRaw("22240051 5f100071"); // sub w2,w1,#9; cmp w2,#4
    [mIf] mIf(6,"io_space");
    [mRaw] mRaw("e303012a 3fac0071"); // mov w3,w1; cmp w1,#43
    [mIf] mIf(4,"io_sign");
    [mRaw] mRaw("3fb40071"); // cmp w1,#45
    [mIf] mIf(5,"io_first");
    [mMark] mMark("io_sign");
    [mRaw] mRaw("c1144038"); // ldrb w1,[x6],#1
    [mMark] mMark("io_first");
    [mRaw] mRaw("000080d2 420180d2"); // mov x0,#0; mov x2,#10
    [mMark] mMark("io_digit");
    [mRaw] mRaw("21c00051 3f240071"); // sub w1,w1,#48; cmp w1,#9
    [mIf,problem] mIf(7,problem);
    [mRaw] mRaw("047c429b 007c029b 9ffc80eb"); // smulh x4,x0,x2; mul x0,x0,x2; cmp x4,x0,asr #63
    [mIf,problem] mIf(5,problem);
    [mRaw] mRaw("000001eb"); // subs x0,x0,x1
    [mIf,problem] mIf(0,problem);
    [mRaw] mRaw("c1144038 3f000071"); // ldrb w1,[x6],#1; cmp w1,#0
    [mIf] mIf(5,"io_digit");
    [mRaw] mRaw("7fb40071"); // cmp w3,#45
    [mIf] mIf(4,"io_done");
    [mRaw] mRaw("e00300eb"); // negs x0,x0
    [mIf,problem] mIf(0,problem);
    [mMark] mMark("io_done");
    [mRaw] return mRaw("c0035fd6"); // ret
}

// Handle zero names the empty string. Each record contains a 32-bit
// offset and a 32-bit length. ptr returns x0 data, x1 length, using x4/x5.
unverified proc mPool() uses [mAlias,mBss,mMark,mRip,mRaw,mIf,mPush,mCall,mPop,mJump,mParseNumber,mFault] {
    [mAlias,mBss] mAlias("pool_bytes",mBss(4194304));
    [mAlias,mBss] mAlias("pool_rows",mBss(524288));
    [mAlias,mBss] mAlias("pool_buckets",mBss(524284));
    [mAlias,mBss] mAlias("pool_last",mBss(8));
    [mAlias,mBss] mAlias("pool_end",mBss(8));
    [mMark] mMark("ptr");
    [mRip] mRip(139,4,"pool_last");
    [mRaw] mRaw("1f0004eb"); // cmp x0,x4
    [mIf] mIf(7,"pool_invalid");
    [mRip] mRip(141,4,"pool_rows");
    [mRaw] mRaw("840c008b 80044029"); // add x4,x4,x0,lsl #3; ldp w0,w1,[x4]
    [mRip] mRip(141,5,"pool_bytes");
    [mRaw] mRaw("a000008b c0035fd6"); // add x0,x5,x0; ret
    [mMark] mMark("rt_len");
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mRaw] mRaw("e00301aa"); // mov x0,x1
    [mPop] mPop(30);
    [mRaw] mRaw("c0035fd6"); // ret
    [mMark] mMark("rt_byte");
    [mRaw] mRaw("e20301aa"); // mov x2,x1
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mPop] mPop(30);
    [mRaw] mRaw("5f0001eb"); // cmp x2,x1
    [mIf] mIf(3,"pool_zero");
    [mRaw] mRaw("00686238 c0035fd6"); // ldrb w0,[x0,x2]; ret
    [mMark] mMark("rt_part");
    [mRaw] mRaw("e30301aa"); // mov x3,x1
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mPop] mPop(30);
    [mRaw] mRaw("210003eb"); // subs x1,x1,x3
    [mIf] mIf(2,"pool_bounds");
    [mRaw] mRaw("5f0001eb"); // cmp x2,x1
    [mIf] mIf(7,"pool_bounds");
    [mRaw] mRaw("0000038b e10302aa"); // add x0,x0,x3; mov x1,x2
    [mJump] mJump("intern");
    [mMark] mMark("rt_arg");
    [mRip] mRip(139,1,"argc");
    [mRaw] mRaw("1f0001eb"); // cmp x0,x1
    [mIf] mIf(3,"pool_arg");
    [mRip] mRip(139,1,"argv");
    [mRaw] mRaw("207860f8"); // ldr x0,[x1,x0,lsl #3]
    [mMark] mMark("cstr");
    [mPush] mPush(30);
    [mCall] mCall("stream_length");
    [mPop] mPop(30);

    // Reject embedded NUL before probing the intern table. Hash with
    // unsigned 32-bit arithmetic, then reduce modulo 131071. Keep the
    // source and length in x0/x1 throughout lookup and insertion.
    [mMark] mMark("intern");
    [mRaw] mRaw("3f0000f1"); // cmp x1,#0
    [mIf] mIf(4,"pool_zero");
    [mRaw] mRaw("02008052 030080d2 e5038052"); // mov w2,#0; mov x3,#0; mov w5,#31
    [mMark] mMark("pool_hash");
    [mRaw] mRaw("04686338 9f000071"); // ldrb w4,[x0,x3]; cmp w4,#0
    [mIf] mIf(4,"pool_nul");
    [mRaw] mRaw("4210051b 63040091 7f0001eb"); // madd w2,w2,w5,w4; add x3,x3,#1; cmp x3,x1
    [mIf] mIf(2,"pool_hash");
    [mRaw] mRaw("c5ffbf12 4308c51a 6288051b"); // mov w5,#131071; udiv w3,w2,w5; msub w2,w3,w5,w2
    [mRip] mRip(141,6,"pool_buckets");
    [mRip] mRip(141,7,"pool_rows");
    [mRip] mRip(141,8,"pool_bytes");
    [mMark] mMark("pool_probe");
    [mRaw] mRaw("c97862b8 3f010071"); // ldr w9,[x6,x2,lsl #2]; cmp w9,#0
    [mIf] mIf(4,"pool_insert");
    [mRaw] mRaw("ea0c098b 43114029 3f0004eb"); // add x10,x7,x9,lsl #3; ldp w3,w4,[x10]; cmp x1,x4
    [mIf] mIf(5,"pool_next");
    [mRaw] mRaw("6300088b 040080d2"); // add x3,x3,x8; mov x4,#0
    [mMark] mMark("pool_compare");
    [mRaw] mRaw("0a686438 6b686438 5f010b6b"); // ldrb w10,[x0,x4]; ldrb w11,[x3,x4]; cmp w10,w11
    [mIf] mIf(5,"pool_next");
    [mRaw] mRaw("84040091 9f0001eb"); // add x4,x4,#1; cmp x4,x1
    [mIf] mIf(2,"pool_compare");
    [mJump] mJump("pool_found");
    [mMark] mMark("pool_next");
    [mRaw] mRaw("42040011 5f00056b 42309f1a"); // add w2,w2,#1; cmp w2,w5; csel w2,w2,wzr,lo
    [mJump] mJump("pool_probe");

    // Reserve a terminating NUL. Publish the handle only after writing the
    // complete span, so a full pool still answers successful lookups.
    [mMark] mMark("pool_insert");
    [mRip] mRip(139,9,"pool_last");
    [mRaw] mRaw("29050091 3f4140f1"); // add x9,x9,#1; cmp x9,#65536
    [mIf] mIf(3,"pool_full");
    [mRip] mRip(139,3,"pool_end");
    [mRaw] mRaw("63040091 0408a0d2 840003cb"); // add x3,x3,#1; mov x4,#4194304; sub x4,x4,x3
    [mRaw] mRaw("3f0004eb"); // cmp x1,x4
    [mIf] mIf(3,"pool_full");
    [mRaw] mRaw("0a01038b 040080d2"); // add x10,x8,x3; mov x4,#0
    [mMark] mMark("pool_copy");
    [mRaw] mRaw("0b686438 4b692438 84040091"); // ldrb w11,[x0,x4]; strb w11,[x10,x4]; add x4,x4,#1
    [mRaw] mRaw("9f0001eb"); // cmp x4,x1
    [mIf] mIf(2,"pool_copy");
    [mRaw] mRaw("5f692438 ea0c098b 43050029"); // strb wzr,[x10,x4]; add x10,x7,x9,lsl #3; stp w3,w1,[x10]
    [mRaw] mRaw("6300018b"); // add x3,x3,x1
    [mRip] mRip(137,3,"pool_end");
    [mRaw] mRaw("c97822b8"); // str w9,[x6,x2,lsl #2]
    [mRip] mRip(137,9,"pool_last");
    [mMark] mMark("pool_found");
    [mRaw] mRaw("e00309aa c0035fd6"); // mov x0,x9; ret
    [mMark] mMark("pool_zero");
    [mRaw] mRaw("000080d2 c0035fd6"); // mov x0,#0; ret
    [mMark] mMark("rt_number");
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mPop] mPop(30);
    [mParseNumber] mParseNumber("pool_number");

    // Decode only the five supported escape sequences.
    [mAlias,mBss] mAlias("decoded",mBss(4096));
    [mMark] mMark("rt_decode");
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mPop] mPop(30);
    [mRaw] mRaw("e20300aa"); // mov x2,x0
    [mRip] mRip(141,0,"decoded");
    [mRaw] mRaw("010080d2"); // mov x1,#0
    [mMark] mMark("pool_decode");
    [mRaw] mRaw("43144038 7f000071"); // ldrb w3,[x2],#1; cmp w3,#0
    [mIf] mIf(4,"intern");
    [mRaw] mRaw("7f800071"); // cmp w3,#32
    [mIf] mIf(2,"pool_literal");
    [mRaw] mRaw("3f0440f1"); // cmp x1,#4096
    [mIf] mIf(3,"pool_literal");
    [mRaw] mRaw("7f700171"); // cmp w3,#92
    [mIf] mIf(5,"pool_put");
    [mRaw] mRaw("43144038 7f700171"); // ldrb w3,[x2],#1; cmp w3,#92
    [mIf] mIf(4,"pool_put");
    [mRaw] mRaw("7f880071"); // cmp w3,#34
    [mIf] mIf(4,"pool_put");
    [mRaw] mRaw("7fb80171"); // cmp w3,#110
    [mIf] mIf(5,"pool_cr");
    [mRaw] mRaw("43018052"); // mov w3,#10
    [mJump] mJump("pool_put");
    [mMark] mMark("pool_cr");
    [mRaw] mRaw("7fc80171"); // cmp w3,#114
    [mIf] mIf(5,"pool_tab");
    [mRaw] mRaw("a3018052"); // mov w3,#13
    [mJump] mJump("pool_put");
    [mMark] mMark("pool_tab");
    [mRaw] mRaw("7fd00171"); // cmp w3,#116
    [mIf] mIf(5,"pool_escape");
    [mRaw] mRaw("23018052"); // mov w3,#9
    [mMark] mMark("pool_put");
    [mRaw] mRaw("03682138 21040091"); // strb w3,[x0,x1]; add x1,x1,#1
    [mJump] mJump("pool_decode");
    [mFault] mFault("pool_invalid","runtime: invalid text\n");
    [mFault] mFault("pool_arg","runtime: buffer bounds\n");
    [mFault] mFault("pool_bounds","runtime: substring bounds\n");
    [mFault] mFault("pool_nul","runtime: NUL in text\n");
    [mFault] mFault("pool_full","runtime: text capacity\n");
    [mFault] mFault("pool_number","runtime: integer range or syntax\n");
    [mFault] mFault("pool_literal","runtime: invalid string literal\n");
    [mFault] return mFault("pool_escape","runtime: invalid escape\n");
}

// A nonzero cursor selects capture. Reserve a trailing NUL separately
// and clear the cursor before exposing a finished span in x1,x2.
unverified proc mStream() uses [mAlias,mBss,mMark,mRip,mRaw,mIf,mJump,mPush,mCall,mPop,mLit,mEscape,mMessage,mFault] {
    [mAlias,mBss] mAlias("captured",mBss(4194305));
    [mAlias,mBss] mAlias("current_capture",mBss(8));
    [mAlias,mBss] mAlias("written",mBss(16384));
    [mAlias,mBss] mAlias("pending_bytes",mBss(8));
    [mMark] mMark("rt_capture");
    [mRip] mRip(139,0,"current_capture");
    [mRaw] mRaw("1f0000f1"); // cmp x0,#0
    [mIf] mIf(5,"stream_nested");
    [mRip] mRip(141,0,"captured");
    [mRip] mRip(137,0,"current_capture");
    [mJump] mJump("io_zero");
    [mMark] mMark("rt_matchFile");
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mPop] mPop(30);
    [mJump] mJump("sys_baseline");
    [mMark] mMark("rt_finish");
    [mPush] mPush(30);
    [mCall] mCall("stream_take");
    [mPop] mPop(30);
    [mRaw] mRaw("e00301aa e10302aa"); // mov x0,x1; mov x1,x2
    [mJump] mJump("intern");
    [mMark] mMark("stream_take");
    [mRip] mRip(139,2,"current_capture");
    [mRaw] mRaw("5f0000f1"); // cmp x2,#0
    [mIf] mIf(4,"stream_no_capture");
    [mRaw] mRaw("5f000039 010080d2"); // strb wzr,[x2]; mov x1,#0
    [mRip] mRip(137,1,"current_capture");
    [mRip] mRip(141,1,"captured");
    [mRaw] mRaw("420001cb c0035fd6"); // sub x2,x2,x1; ret
    [mMark] mMark("stream_length");
    [mRaw] mRaw("010080d2"); // mov x1,#0
    [mMark] mMark("stream_count");
    [mRaw] mRaw("02686138 5f000071"); // ldrb w2,[x0,x1]; cmp w2,#0
    [mIf] mIf(4,"stream_counted");
    [mRaw] mRaw("21040091"); // add x1,x1,#1
    [mJump] mJump("stream_count");
    [mMark] mMark("stream_counted");
    [mRaw] mRaw("c0035fd6"); // ret

    // The three writers converge on x0 address, x1 length. Do not clobber
    // x12, which rt_quote uses as the resume pointer across partial writes.
    [mMark] mMark("rt_put");
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mPop] mPop(30);
    [mJump] mJump("stream_write");
    [mMark] mMark("rt_num");
    [mPush] mPush(30);
    [mCall] mCall("stream_decimal");
    [mPop] mPop(30);
    [mJump] mJump("stream_write");
    [mMark] mMark("stream");
    [mPush] mPush(30);
    [mCall] mCall("stream_length");
    [mPop] mPop(30);
    [mMark] mMark("stream_write");
    [mRip] mRip(139,2,"current_capture");
    [mRaw] mRaw("5f0000f1"); // cmp x2,#0
    [mIf] mIf(4,"stream_stdout");
    [mRip] mRip(141,3,"captured");
    [mRaw] mRaw("63005091 630002cb 3f0003eb"); // add x3,x3,#4194304; sub x3,x3,x2; cmp x1,x3
    [mIf] mIf(7,"stream_capacity");
    [mRaw] mRaw("4300018b"); // add x3,x2,x1
    [mRip] mRip(137,3,"current_capture");
    [mJump] mJump("stream_copy");
    [mMark] mMark("stream_stdout");
    [mRip] mRip(139,3,"pending_bytes");
    [mRaw] mRaw("6400018b 9f1040f1"); // add x4,x3,x1; cmp x4,#16384
    [mIf] mIf(7,"stream_direct");
    [mRip] mRip(137,4,"pending_bytes");
    [mRip] mRip(141,2,"written");
    [mRaw] mRaw("4200038b"); // add x2,x2,x3
    [mMark] mMark("stream_copy");
    [mRaw] mRaw("3f0000f1"); // cmp x1,#0
    [mIf] mIf(4,"io_zero");
    [mMark] mMark("stream_more");
    [mRaw] mRaw("03144038 43140038 210400f1"); // ldrb w3,[x0],#1; strb w3,[x2],#1; subs x1,x1,#1
    [mIf] mIf(5,"stream_more");
    [mJump] mJump("io_zero");

    // Flush a buffered prefix before a write that will not fit.
    [mMark] mMark("stream_direct");
    [mPush] mPush(30);
    [mRaw] mRaw("e007bfa9"); // stp x0,x1,[sp,#-16]!
    [mCall] mCall("flush");
    [mRaw] mRaw("e10bc1a8"); // ldp x1,x2,[sp],#16
    [mPop] mPop(30);
    [mJump] mJump("stream_send");
    [mMark] mMark("flush");
    [mRip] mRip(139,2,"pending_bytes");
    [mRaw] mRaw("5f0000f1"); // cmp x2,#0
    [mIf] mIf(4,"io_zero");
    [mRip] mRip(141,1,"written");
    [mRaw] mRaw("000080d2"); // mov x0,#0
    [mRip] mRip(137,0,"pending_bytes");
    [mMark] mMark("stream_send");
    [mRaw] mRaw("200080d2"); // mov x0,#1
    [mJump] mJump("sys_write");

    // Copy ordinary runs whole. An escaped byte contributes two characters.
    [mMark] mMark("rt_quote");
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mRaw] mRaw("ec0300aa"); // mov x12,x0
    [mRip,mLit] mRip(141,0,mLit("\""));
    [mCall] mCall("stream");
    [mMark] mMark("stream_run");
    [mRaw] mRaw("e0030caa"); // mov x0,x12
    [mMark] mMark("stream_scan");
    [mRaw] mRaw("81014039 3f800071"); // ldrb w1,[x12]; cmp w1,#32
    [mIf] mIf(2,"stream_escape");
    [mRaw] mRaw("3f880071"); // cmp w1,#34
    [mIf] mIf(4,"stream_escape");
    [mRaw] mRaw("3f700171"); // cmp w1,#92
    [mIf] mIf(4,"stream_escape");
    [mRaw] mRaw("8c050091"); // add x12,x12,#1
    [mJump] mJump("stream_scan");
    [mMark] mMark("stream_escape");
    [mRaw] mRaw("810100eb"); // subs x1,x12,x0
    [mIf] mIf(4,"stream_special");
    [mCall] mCall("stream_write");
    [mMark] mMark("stream_special");
    [mRaw] mRaw("81154038 3f000071"); // ldrb w1,[x12],#1; cmp w1,#0
    [mIf] mIf(4,"stream_close");
    [mEscape] mEscape("3f340071","\\r"); // cmp w1,#13
    [mEscape] mEscape("3f280071","\\n"); // cmp w1,#10
    [mEscape] mEscape("3f240071","\\t"); // cmp w1,#9
    [mEscape] mEscape("3f880071","\\\""); // cmp w1,#34
    [mEscape] mEscape("3f700171","\\\\"); // cmp w1,#92
    [mJump] mJump("stream_control");
    [mMark] mMark("stream_escaped");
    [mRaw] mRaw("410080d2"); // mov x1,#2
    [mCall] mCall("stream_write");
    [mJump] mJump("stream_run");
    [mMark] mMark("stream_close");
    [mPop] mPop(30);
    [mRip,mLit] mRip(141,0,mLit("\""));
    [mJump] mJump("stream");

    // Diagnostics bypass capture. Panic flushes preceding stdout before exit.
    [mMark] mMark("rt_warn");
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mPop] mPop(30);
    [mJump] mJump("stream_stderr");
    [mMark] mMark("rt_warnNum");
    [mPush] mPush(30);
    [mCall] mCall("stream_decimal");
    [mPop] mPop(30);
    [mJump] mJump("stream_stderr");
    [mMark] mMark("stream_message");
    [mPush] mPush(30);
    [mCall] mCall("stream_length");
    [mPop] mPop(30);
    [mMark] mMark("stream_stderr");
    [mRaw] mRaw("e20301aa e10300aa 400080d2"); // mov x2,x1; mov x1,x0; mov x0,#2
    [mJump] mJump("sys_write");
    [mMark] mMark("rt_failAt");
    [mRaw] mRaw("e10bbfa9 1f0000f1"); // stp x1,x2,[sp,#-16]!; cmp x0,#0
    [mIf] mIf(4,"stream_detail");
    [mRaw] mRaw("e00f1ff8"); // str x0,[sp,#-16]!
    [mRip] mRip(139,0,"argc");
    [mRaw] mRaw("1f0800f1"); // cmp x0,#2
    [mIf] mIf(6,"stream_input");
    [mRip] mRip(139,0,"argv");
    [mRaw] mRaw("000840f9"); // ldr x0,[x0,#16]
    [mJump] mJump("stream_path");
    [mMark] mMark("stream_input");
    [mRip,mLit] mRip(141,0,mLit("input"));
    [mMark] mMark("stream_path");
    [mCall] mCall("stream_message");
    [mMessage] mMessage(":");
    [mRaw] mRaw("e00741f8"); // ldr x0,[sp],#16
    [mCall] mCall("rt_warnNum");
    [mMessage] mMessage(": ");
    [mMark] mMark("stream_detail");
    [mRaw] mRaw("e00340f9"); // ldr x0,[sp]
    [mCall] mCall("rt_warn");
    [mMessage] mMessage(" ");
    [mRaw] mRaw("e00740f9"); // ldr x0,[sp,#8]
    [mCall] mCall("rt_warn");
    [mRip,mLit] mRip(141,0,mLit("\n"));
    [mMark] mMark("panic");
    [mCall] mCall("stream_message");
    [mCall] mCall("flush");
    [mRaw] mRaw("200080d2"); // mov x0,#1
    [mJump] mJump("sys_exit");

    // Read one byte beyond the input limit, rejecting a truncated source
    // or embedded NUL before interning the bytes.
    [mAlias,mBss] mAlias("source_bytes",mBss(1048577));
    [mMark] mMark("rt_read");
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mRip] mRip(141,1,"source_bytes");
    [mRaw] mRaw("0202a0d2 42040091"); // mov x2,#1048576; add x2,x2,#1
    [mCall] mCall("sys_read");
    [mPop] mPop(30);
    [mRaw] mRaw("1f0044f1"); // cmp x0,#1048576
    [mIf] mIf(7,"stream_source");
    [mRaw] mRaw("e10300aa"); // mov x1,x0
    [mRip] mRip(141,0,"source_bytes");
    [mRaw] mRaw("020080d2"); // mov x2,#0
    [mMark] mMark("stream_check");
    [mRaw] mRaw("5f0001eb"); // cmp x2,x1
    [mIf] mIf(4,"intern");
    [mRaw] mRaw("03686238 7f000071"); // ldrb w3,[x0,x2]; cmp w3,#0
    [mIf] mIf(4,"stream_source");
    [mRaw] mRaw("42040091"); // add x2,x2,#1
    [mJump] mJump("stream_check");
    [mFault] mFault("stream_nested","runtime: nested capture\n");
    [mFault] mFault("stream_no_capture","runtime: no active capture\n");
    [mFault] mFault("stream_capacity","runtime: capture capacity\n");
    [mFault] mFault("stream_control","runtime: invalid text character\n");
    [mFault] return mFault("stream_source","runtime: expected text up to 1 MiB without NUL\n");
}

// Checked strings contain at most 4096 bytes. length clobbers only
// x0, x4 and x5. compare returns the signed byte difference and NZCV.
unverified proc mStrings() uses [mMark,mRaw,mIf,mJump,mRip,mLit,mPush,mCall,mPop] {
    [mMark] mMark("length");
    [mRaw] mRaw("e40300aa 000080d2"); // mov x4,x0; mov x0,#0
    [mMark] mMark("length_more");
    [mRaw] mRaw("85686038 bf000071"); // ldrb w5,[x4,x0]; cmp w5,#0
    [mIf] mIf(4,"length_done");
    [mRaw] mRaw("00040091 1f0440f1"); // add x0,x0,#1; cmp x0,#4096
    [mIf] mIf(6,"length_more");
    [mJump] mJump("bad");
    [mMark] mMark("length_done");
    [mRaw] mRaw("c0035fd6"); // ret
    [mMark] mMark("compare");
    [mRaw] mRaw("e40300aa"); // mov x4,x0
    [mMark] mMark("compare_more");
    [mRaw] mRaw("82144038 23144038 400003eb"); // ldrb w2,[x4],#1; ldrb w3,[x1],#1; subs x0,x2,x3
    [mIf] mIf(5,"compare_done");
    [mRaw] mRaw("7f000071"); // cmp w3,#0
    [mIf] mIf(5,"compare_more");
    [mMark] mMark("compare_done");
    [mRaw] mRaw("c0035fd6"); // ret

    // x3 points at an independent destination. Validate both lengths
    // before copying the left and right strings in x0 and x1.
    [mMark] mMark("copy");
    [mRip,mLit] mRip(141,1,mLit(""));
    [mMark] mMark("join");
    [mPush] mPush(30);
    [mRaw] mRaw("e60300aa"); // mov x6,x0
    [mCall] mCall("length");
    [mRaw] mRaw("e70300aa e00301aa"); // mov x7,x0; mov x0,x1
    [mCall] mCall("length");
    [mPop] mPop(30);
    [mRaw] mRaw("e400008b 9f0440f1"); // add x4,x7,x0; cmp x4,#4096
    [mIf] mIf(7,"bad");
    [mRaw] mRaw("e40303aa ff0000f1"); // mov x4,x3; cmp x7,#0
    [mIf] mIf(4,"join_right");
    [mMark] mMark("join_left");
    [mRaw] mRaw("c5144038 85140038 e70400f1"); // ldrb w5,[x6],#1; strb w5,[x4],#1; subs x7,x7,#1
    [mIf] mIf(5,"join_left");
    [mMark] mMark("join_right");
    [mRaw] mRaw("25144038 85140038 bf000071"); // ldrb w5,[x1],#1; strb w5,[x4],#1; cmp w5,#0
    [mIf] mIf(5,"join_right");
    [mRaw] mRaw("e00303aa c0035fd6"); // mov x0,x3; ret

    // A half-open slice requires 0 <= x1 <= x2 <= length(x0).
    [mMark] mMark("span");
    [mPush] mPush(30);
    [mRaw] mRaw("e60300aa"); // mov x6,x0
    [mCall] mCall("length");
    [mPop] mPop(30);
    [mRaw] mRaw("5f0000eb"); // cmp x2,x0
    [mIf] mIf(7,"bad");
    [mRaw] mRaw("420001eb"); // subs x2,x2,x1
    [mIf] mIf(2,"bad");
    [mRaw] mRaw("c600018b e00303aa 5f0000f1"); // add x6,x6,x1; mov x0,x3; cmp x2,#0
    [mIf] mIf(4,"span_done");
    [mMark] mMark("span_more");
    [mRaw] mRaw("c5144038 65140038 420400f1"); // ldrb w5,[x6],#1; strb w5,[x3],#1; subs x2,x2,#1
    [mIf] mIf(5,"span_more");
    [mMark] mMark("span_done");
    [mRaw] return mRaw("7f000039 c0035fd6"); // strb wzr,[x3]; ret
}

// Immediately follows the call to the raw entry. Preserve its status
// while flushing. I/O failure in the final flush changes the status to 2.
unverified proc mRuntime() uses [mAlias,mBss,mRaw,mRip,mCall,mJump,mMark,mFault,mIO,mSystem,mPool,mStream,mStrings] {
    [mAlias,mBss] mAlias("finishing",mBss(8));
    [mRaw] mRaw("f30300aa 200080d2"); // mov x19,x0; mov x0,#1
    [mRip] mRip(137,0,"finishing");
    [mCall] mCall("flush");
    [mRaw] mRaw("e00313aa"); // mov x0,x19
    [mJump] mJump("sys_exit");
    [mMark] mMark("bad");
    [mRip] mRip(139,0,"finishing");
    [mRaw] mRaw("00040091"); // add x0,x0,#1
    [mJump] mJump("sys_exit");
    [mFault] mFault("fault:subtraction overflow","runtime: subtraction overflow\n");
    [mFault] mFault("fault:addition overflow","runtime: addition overflow\n");
    [mFault] mFault("fault:multiplication overflow","runtime: multiplication overflow\n");
    [mFault] mFault("fault:invalid division","runtime: invalid division\n");
    [mFault] mFault("fault:invalid remainder","runtime: invalid remainder\n");
    [mFault] mFault("fault:call depth","runtime: call depth\n");
    [mFault] mFault("fault:buffer bounds","runtime: buffer bounds\n");
    [mFault] mFault("fault:argument-range","runtime: argument-range\n");
    [mFault] mFault("fault:string-length","runtime: string-length\n");
    [mFault] mFault("fault:precondition","runtime: precondition\n");
    [mFault] mFault("fault:update-alias","runtime: update-alias\n");

    // Applications have no access to the proof store.
    [mMark] mMark("rt_cacheOpen");
    [mMark] mMark("rt_cacheGet");
    [mMark] mMark("rt_cachePut");
    [mMark] mMark("rt_cacheCommit");
    [mJump] mJump("io_zero");
    [mMark] mMark("rt_nargs");
    [mRip] mRip(139,0,"argc");
    [mRaw] mRaw("c0035fd6"); // ret
    [mIO] mIO();
    [mSystem] mSystem();
    [mPool] mPool();
    [mStream] mStream();
    [mStrings] return mStrings();
}

// Checked commands consume argv through x19. Reserve x20 and x21 for
// array loops and x22 and x23 for the output cursor and its upper bound.
unverified proc mConsoleStart(expectedArgs) uses [mRaw,mImm,mIf] {
    [mRaw] mRaw("e003002a 33200091"); // mov w0,w0; add x19,x1,#8
    [mImm,expectedArgs] mImm(1,expectedArgs);
    [mRaw] mRaw("1f0001eb"); // cmp x0,x1
    [mIf] return mIf(5,"bad");
}

unverified proc mArgument(asText) uses [mRaw,mRip,mBss,mCall] {
    [mRaw] mRaw("608640f8"); // ldr x0,[x19],#8
    [asText] if (asText) {
        [mRip,mBss] mRip(141,3,mBss(4097));
        [mCall] return mCall("copy");
    }
    [mCall] return mCall("io_integer");
}

unverified proc mBegin(maxBytes) uses [mAlias,mBss,mRip,mImm,mRaw] {
    [mAlias,mBss,maxBytes] mAlias("io_buffer",mBss(maxBytes+1));
    [mRip] mRip(141,22,"io_buffer");
    [mImm,maxBytes] mImm(23,maxBytes);
    [mRaw] return mRaw("f702168b"); // add x23,x23,x22
}

unverified proc mAppend(asText) uses [mCall] {
    [mCall,asText] return mCall(asText ? "io_string" : "io_decimal");
}

unverified proc mSpace() uses [mRaw,mIf] {
    [mRaw] mRaw("df0217eb"); // cmp x22,x23
    [mIf] mIf(3,"bad");
    [mRaw] return mRaw("01048052 c1160038"); // mov w1,#32; strb w1,[x22],#1
}

// The newline has its own reserved slot. Output is all-or-nothing
// with respect to argument, precondition and result validation.
unverified proc mFinish() uses [mRaw,mRip,mCall,mJump,mMark,mPush,mPop,mIf,mParseNumber,mIO,mStrings] {
    [mRaw] mRaw("41018052 c1160038"); // mov w1,#10; strb w1,[x22],#1
    [mRip] mRip(141,1,"io_buffer");
    [mRaw] mRaw("c20201cb 200080d2"); // sub x2,x22,x1; mov x0,#1
    [mCall] mCall("sys_write");
    [mRaw] mRaw("000080d2"); // mov x0,#0
    [mJump] mJump("sys_exit");
    [mMark] mMark("bad");
    [mRaw] mRaw("400080d2"); // mov x0,#2
    [mJump] mJump("sys_exit");
    [mMark] mMark("io_string");
    [mPush] mPush(30);
    [mRaw] mRaw("e20300aa"); // mov x2,x0
    [mCall] mCall("length");
    [mPop] mPop(30);
    [mRaw] mRaw("e10300aa e00302aa"); // mov x1,x0; mov x0,x2
    [mJump] mJump("io_append");
    [mMark] mMark("io_decimal");
    [mPush] mPush(30);
    [mCall] mCall("stream_decimal");
    [mPop] mPop(30);
    [mMark] mMark("io_append");
    [mRaw] mRaw("e20216cb 3f0002eb"); // sub x2,x23,x22; cmp x1,x2
    [mIf] mIf(7,"bad");
    [mRaw] mRaw("3f0000f1"); // cmp x1,#0
    [mIf] mIf(4,"io_done_copy");
    [mMark] mMark("io_copy");
    [mRaw] mRaw("02144038 c2160038 210400f1"); // ldrb w2,[x0],#1; strb w2,[x22],#1; subs x1,x1,#1
    [mIf] mIf(5,"io_copy");
    [mMark] mMark("io_done_copy");
    [mRaw] mRaw("c0035fd6"); // ret
    [mParseNumber] mParseNumber("bad");
    [mIO] mIO();
    [mStrings] return mStrings();
}
