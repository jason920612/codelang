// Only --self has this private two-generation cache. Each bank contains
// 2048 row pointers and 4 MiB of records (length, value[16], key).
// The four state words are previous bank, new bank, cursor and pending row.
unverified proc mProofStore() uses [mBuiltin,mAlias,mBss,mRip,mRaw,mJump,mMark,mPush,mCall,mPop,mIf,bufIndex] {
    [mBuiltin] mBuiltin["cacheOpen"] = "proof_open";
    [mBuiltin] mBuiltin["cacheGet"] = "proof_get";
    [mBuiltin] mBuiltin["cachePut"] = "proof_put";
    [mAlias,mBss] mAlias("proof_state",mBss(32));
    [mRip] mRip(141,8,"proof_state");
    [mRip,mBss] mRip(141,0,mBss(4210688));
    [mRaw] mRaw("000100f9"); // str x0,[x8]
    [mRip,mBss] mRip(141,1,mBss(4210688));
    [mJump] mJump("proof_begin");

    [mMark] mMark("proof_open");
    [mRaw] mRaw("200080d2 c0035fd6"); // mov x0,#1; ret

    // Convert (kind, currentFn) to a row. The captured interface key
    // includes the name. Body hits still require a matching interface.
    [mMark] mMark("proof_get");
    [mPush] mPush(30);
    [mCall] mCall("stream_take");
    [mPop] mPop(30);
    [mRaw] mRaw("000400d1 1f0400f1"); // sub x0,x0,#1; cmp x0,#1
    [mIf] mIf(7,"bad");
    [mRip,bufIndex] mRip(139,3,71000+bufIndex["currentFn"]);
    [mRaw] mRaw("630400d1 7ffc0ff1"); // sub x3,x3,#1; cmp x3,#1023
    [mIf] mIf(7,"bad");
    [mRaw] mRaw("6028008b"); // add x0,x3,x0,lsl #10

    // Reserve the record in the current bank. Treat a full bank as a
    // miss and discard its paired put. No text handles cross rounds.
    [mRip] mRip(141,8,"proof_state");
    [mRaw] mRaw("1f0d00f9 069d40a9 e4600091 8400028b"); // str xzr,[x8,#24]; ldp x6,x7,[x8,#8]; add x4,x7,#24; add x4,x4,x2
    [mRaw] mRaw("c5105091 9f0005eb"); // add x5,x6,#4210688; cmp x4,x5
    [mIf] mIf(7,"io_zero");
    [mRaw] mRaw("041d01a9 c77820f8 e20000f9 ff200039"); // stp x4,x7,[x8,#16]; str x7,[x6,x0,lsl #3]; str x2,[x7]; strb wzr,[x7,#8]
    [mRaw] mRaw("e7600091 030080d2 5f0000f1"); // add x7,x7,#24; mov x3,#0; cmp x2,#0
    [mIf] mIf(4,"proof_lookup");
    [mMark] mMark("proof_copy");
    [mRaw] mRaw("24686338 e4682338 63040091 7f0002eb"); // ldrb w4,[x1,x3]; strb w4,[x7,x3]; add x3,x3,#1; cmp x3,x2
    [mIf] mIf(2,"proof_copy");

    // Only compare with the corresponding record in the completed bank.
    [mMark] mMark("proof_lookup");
    [mRaw] mRaw("060140f9 c67860f8 df0000f1"); // ldr x6,[x8]; ldr x6,[x6,x0,lsl #3]; cmp x6,#0
    [mIf] mIf(4,"io_zero");
    [mRaw] mRaw("c40040f9 9f0002eb"); // ldr x4,[x6]; cmp x4,x2
    [mIf] mIf(5,"io_zero");
    [mRaw] mRaw("c0200091 c6600091 5f0000f1"); // add x0,x6,#8; add x6,x6,#24; cmp x2,#0
    [mIf] mIf(4,"cstr");
    [mMark] mMark("proof_compare");
    [mRaw] mRaw("24144038 c5144038 9f00056b"); // ldrb w4,[x1],#1; ldrb w5,[x6],#1; cmp w4,w5
    [mIf] mIf(5,"io_zero");
    [mRaw] mRaw("420400f1"); // subs x2,x2,#1
    [mIf] mIf(5,"proof_compare");
    [mJump] mJump("cstr");

    // The fourth argument is the value handle. Copy the NUL as well.
    [mMark] mMark("proof_put");
    [mRip] mRip(141,8,"proof_state");
    [mRaw] mRaw("070d40f9 ff0000f1"); // ldr x7,[x8,#24]; cmp x7,#0
    [mIf] mIf(4,"io_zero");
    [mRaw] mRaw("e00303aa"); // mov x0,x3
    [mPush] mPush(30);
    [mCall] mCall("ptr");
    [mPop] mPop(30);
    [mRaw] mRaw("3f3c00f1"); // cmp x1,#15
    [mIf] mIf(7,"bad");
    [mRaw] mRaw("e7200091"); // add x7,x7,#8
    [mMark] mMark("proof_value");
    [mRaw] mRaw("02144038 e2140038 5f000071"); // ldrb w2,[x0],#1; strb w2,[x7],#1; cmp w2,#0
    [mIf] mIf(5,"proof_value");
    [mJump] mJump("io_zero");

    // Recycle the older bank only after verification and output succeed.
    [mMark] mMark("proof_rotate");
    [mRip] mRip(141,8,"proof_state");
    [mRaw] mRaw("010140a9 000100f9"); // ldp x1,x0,[x8]; str x0,[x8]
    [mMark] mMark("proof_begin");
    [mRaw] mRaw("010500f9 020081d2"); // str x1,[x8,#8]; mov x2,#2048
    [mMark] mMark("proof_clear");
    [mRaw] mRaw("3f8400f8 420400f1"); // str xzr,[x1],#8; subs x2,x2,#1
    [mIf] mIf(5,"proof_clear");
    [mRaw] return mRaw("017d01a9"); // stp x1,xzr,[x8,#16]
}

// Run immediately, then accept one request per complete LF or CRLF line.
unverified proc mSession() uses [mAlias,mBss,mJump,mMark,mCall,mMessage,mRip,bufIndex,mRaw,mIf,mFault] {
    [mAlias,mBss] mAlias("proof_path",mBss(4097));
    [mJump] mJump("proof_round");
    [mMark] mMark("proof_wait");
    [mCall] mCall("flush");
    [mMessage] mMessage("incremental verified=");
    [mRip,bufIndex] mRip(139,0,71000+bufIndex["pureCount"]);
    [mRip,bufIndex] mRip(139,1,71000+bufIndex["proofHits"]);
    [mRaw] mRaw("000001cb"); // sub x0,x0,x1
    [mCall] mCall("rt_warnNum");
    [mMessage] mMessage(" proof_hits=");
    [mRip,bufIndex] mRip(139,0,71000+bufIndex["proofHits"]);
    [mCall] mCall("rt_warnNum");
    [mMessage] mMessage(" bytes=");
    [mRip] mRip(139,0,"published_bytes");
    [mCall] mCall("rt_warnNum");
    [mMessage] mMessage("\n");

    // Read a single byte, retrying EINTR. The last byte of the buffer
    // is reserved for the terminator even for a 4096-byte path.
    [mRip] mRip(141,8,"proof_path");
    [mRaw] mRaw("e90308aa 0a054091 0b0080d2"); // mov x9,x8; add x10,x8,#4096; mov x11,#0
    [mMark] mMark("proof_read");
    [mRaw] mRaw("000080d2 e10309aa 220080d2 700080d2"); // mov x0,#0; mov x1,x9; mov x2,#1; mov x16,#3
    [mRaw] mRaw("011000d4"); // svc #0x80
    [mIf] mIf(2,"proof_bytes");
    [mRaw] mRaw("1f1000f1"); // cmp x0,#4
    [mIf] mIf(4,"proof_read");
    [mJump] mJump("proof_input_error");
    [mMark] mMark("proof_bytes");
    [mRaw] mRaw("1f0000f1"); // cmp x0,#0
    [mIf] mIf(4,"proof_eof");
    [mRaw] mRaw("23014039 7f280071"); // ldrb w3,[x9]; cmp w3,#10
    [mIf] mIf(4,"proof_line");
    [mRaw] mRaw("7f0100f1"); // cmp x11,#0
    [mIf] mIf(5,"proof_input");
    [mRaw] mRaw("7f340071"); // cmp w3,#13
    [mIf] mIf(4,"proof_cr");
    [mRaw] mRaw("7f000071"); // cmp w3,#0
    [mIf] mIf(4,"proof_input");
    [mRaw] mRaw("3f010aeb"); // cmp x9,x10
    [mIf] mIf(3,"proof_input");
    [mRaw] mRaw("29050091"); // add x9,x9,#1
    [mJump] mJump("proof_read");
    [mMark] mMark("proof_cr");
    [mRaw] mRaw("2b0080d2"); // mov x11,#1
    [mJump] mJump("proof_read");
    [mMark] mMark("proof_eof");
    [mRaw] mRaw("3f0108eb"); // cmp x9,x8
    [mIf] mIf(5,"proof_input");
    [mRaw] mRaw("7f0100f1"); // cmp x11,#0
    [mIf] mIf(5,"proof_input");
    [mJump] mJump("sys_exit");
    [mFault] mFault("proof_input_error","cannot read incremental requests\n");
    [mFault] mFault("proof_input","expected a complete incremental request line (up to 4096 bytes)\n");

    // argv, proof_path and the cache banks precede wipe_start. Reset the
    // remaining aligned BSS, including literal handles, before interning.
    [mMark] mMark("proof_line");
    [mRaw] mRaw("3f010039"); // strb wzr,[x9]
    [mRip] mRip(141,0,"wipe_start");
    [mRip] mRip(141,1,"wipe_end");
    [mMark] mMark("proof_wipe");
    [mRaw] mRaw("1f8400f8 1f0001eb"); // str xzr,[x0],#8; cmp x0,x1
    [mIf] mIf(2,"proof_wipe");
    [mRaw] mRaw("e00308aa"); // mov x0,x8
    [mCall] mCall("cstr");
    [mRip,bufIndex] mRip(137,0,71000+bufIndex["mNextOutput"]);
    [mJump] mJump("proof_rotate");
    [mMark] mMark("proof_round");
    [mAlias,mBss] return mAlias("wipe_start",mBss(8));
}
