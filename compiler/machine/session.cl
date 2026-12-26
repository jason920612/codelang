// Only a --self executable has this private two-generation store. Each
// bank has 2048 or 3072 pointers followed by 4 MiB of (length, value[16], key).
// Values are NUL-terminated ASCII. No interned handle crosses a round.
// Without mHistory, emit the previous two-group ABI byte for byte.
unverified proc mProofStore() uses [mEmit,mError,size,mAlias,mBss,mBuiltin,mRip,mJump,mMark,mRaw,mCall,mIf,bufIndex,mImm,mRR] {
    [bufIndex] var history = bufIndex["mHistory"];
    [size,history] if (history && size[history]!=1048576) {
        [mError] return mError("invalid code cache");
    }
    [history] if (history) {
        [mAlias,history,mBss] mAlias(71000+history,mBss(8388608));
    }
    [history] var capacity = history ? 4218880 : 4210688;
    [mBss] var previous = mBss(8);
    [mBss] var building = mBss(8);
    [mBss] var cursorAt = mBss(8);
    [mBss] var newRow = mBss(8);
    [mBuiltin] mBuiltin["cacheOpen"] = "proof_open";
    [mBuiltin] mBuiltin["cacheGet"] = "proof_get";
    [mBuiltin] mBuiltin["cachePut"] = "proof_put";
    [mRip,mBss,capacity] mRip(141,0,mBss(capacity));
    [mRip,previous] mRip(137,0,previous);
    [mRip,mBss,capacity] mRip(141,7,mBss(capacity));
    [mJump] mJump("proof_begin");

    [mMark] mMark("proof_open");
    [mRaw,history] mRaw(history ? "b802000000 c3" : "b801000000 c3");
    // RAX = kind. Bind both parts to the same 1-based function row.
    // The interface key includes the function name. The body is only
    // eligible together with its matching interface at this same row.
    [mMark] mMark("proof_get");
    // For a native fragment, RCX names the function being emitted.
    [history] if (history) { [mRaw] mRaw("4989c8"); }
    [mCall] mCall("stream_take");
    [mRaw] mRaw("4885c9");
    [mIf] mIf(4,"stream_no_capture");
    [mRaw,history] mRaw(history ? "48ffc8 4883f802" : "48ffc8 4883f801");
    [mIf] mIf(7,"bad");
    [history] if (history) { [mIf] mIf(4,"proof_slot"); }
    [mRip,bufIndex] mRip(139,8,71000+bufIndex["currentFn"]);
    [history] if (history) { [mMark] mMark("proof_slot"); }
    [mRaw] mRaw("49ffc8 4981f8ff030000");
    [mIf] mIf(7,"bad");
    [mRaw] mRaw("48c1e00a 4c01c0");
    // RCX/RDX = capture address/length. R10 = next record.
    // If it will not fit, drop this row and force a fresh proof.
    [mRaw] mRaw("4531c0");
    [mRip,newRow] mRip(137,8,newRow);
    [mRip,cursorAt] mRip(139,10,cursorAt);
    [mRip,building] mRip(139,11,building);
    [mRaw] mRaw("4d8d441218");
    [mImm,capacity] mImm(9,capacity);
    [mRaw] mRaw("4d01d9 4d39c8");
    [mIf] mIf(7,"stream_zero");
    [mRip,cursorAt] mRip(137,8,cursorAt);
    [mRip,newRow] mRip(137,10,newRow);
    [mRaw] mRaw("4d8914c3 498912 49c7420800000000");
    [mRaw] mRaw("4889ce 498d7a18 4889d1 fc f3a4");
    // Look up the corresponding row only in the last completed bank.
    [mRip,previous] mRip(139,3,previous);
    [mRaw] mRaw("488b1cc3 4885db");
    [mIf] mIf(4,"stream_zero");
    [mRaw] mRaw("483913");
    [mIf] mIf(5,"stream_zero");
    [mRaw] mRaw("498d7218 488d7b18 4889d1 f3a6");
    [mIf] mIf(5,"stream_zero");
    [mRaw] mRaw("488d4308");
    [mJump] mJump("cstr");

    // The paired put supplies "1" or a packed proof of at most ten digits.
    [mMark] mMark("proof_put");
    [mRip,newRow] mRip(139,7,newRow);
    [mRaw] mRaw("4885ff");
    [mIf] mIf(4,"stream_zero");
    [mEmit,mRR] mEmit(mRR(137,0,8));
    [mCall] mCall("ptr");
    [mRaw] mRaw("4883f90f");
    [mIf] mIf(7,"bad");
    [mRaw] mRaw("4883c708 4889c6 48ffc1 fc f3a4");
    [mJump] mJump("stream_zero");

    // Recycle the older bank only after verification and output succeed.
    [mMark] mMark("proof_rotate");
    [mRip,previous] mRip(139,7,previous);
    [mRip,building] mRip(139,0,building);
    [mRip,previous] mRip(137,0,previous);
    [mMark] mMark("proof_begin");
    [mRip,building] mRip(137,7,building);
    [mRaw,history] mRaw(history ? "31c0 b9000c0000 fc f348ab" : "31c0 b900080000 fc f348ab");
    [mRip,cursorAt] mRip(137,7,cursorAt);
    [mRip,newRow] mRip(137,0,newRow);
    [] return 0;
}

// The application and compiler share the same bounded LF/CRLF reader.
// For an event, return the byte string in RAX without interning it.
// Only the compiler protocol rotates proof banks or clears state.
unverified proc mSession() uses [mEmit,mFlags,mBss,mJump,mMark,mCall,mMessage,mRip,bufIndex,mRR,mRaw,mFrameCode,mWindows,mImm,mApi,mIf,mFault,mAlias] {
    [mBss] var line = mBss(4097);
    [mFlags] var events = mFlags[9];
    // An event stream can contain several complete lines per read.
    // Keep the unread suffix across handler calls. A fresh BSS starts
    // with both pointers equal. The compiler protocol still reads just
    // one request at a time, with no change to its published images.
    [events,mBss] var block = events ? mBss(4096) : 0;
    [events,mBss] var head = events ? mBss(8) : 0;
    [events,mBss] var stop = events ? mBss(8) : 0;
    [events] if (events) {
        [mMark] mMark("event_next");
    } else {
        [mJump] mJump("proof_round");
        [mMark] mMark("proof_wait");
        [mCall] mCall("flush");
        [mMessage] mMessage("incremental verified=");
        [mRip,bufIndex] mRip(139,0,71000+bufIndex["pureCount"]);
        [mRip,bufIndex] mRip(139,1,71000+bufIndex["proofHits"]);
        [mEmit,mRR] mEmit(mRR(41,0,1));
        [mCall] mCall("rt_warnNum");
        [mMessage] mMessage(" proof_hits=");
        [mRip,bufIndex] mRip(139,0,71000+bufIndex["proofHits"]);
        [mCall] mCall("rt_warnNum");
        [mMessage] mMessage(" bytes=");
        [mRip] mRip(139,0,"published_bytes");
        [mCall] mCall("rt_warnNum");
        [mMessage] mMessage("\n");
    }
    [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
    [mRip,line] mRip(141,12,line);
    [mRaw] mRaw("4c89e6 4d8dac2400100000 4531f6");
    [mWindows] if (mWindows[0]) {
        [mImm] mImm(1,-10);
        [mApi] mApi("GetStdHandle");
        [mEmit,mRR] mEmit(mRR(137,3,0));
    }
    [mMark] mMark("proof_read");
    [events] if (events) {
        [mRip,head] mRip(139,0,head);
        [mRip,stop] mRip(59,0,stop);
        [mIf] mIf(5,"event_byte");
        [mRip,block] mRip(141,7,block);
    }
    [mWindows] if (mWindows[0]) {
        [mRaw,events] mRaw(events ? "4889d9 4889fa 41b800100000" : "4889d9 4889f2 41b801000000");
        [mRaw] mRaw("4c8d4c2428 48c744242000000000");
        [mApi] mApi("ReadFile");
        [mRaw] mRaw("85c0");
        [mIf] mIf(5,"proof_bytes");
        // A closed anonymous pipe reports ERROR_BROKEN_PIPE. A regular
        // file may signal ERROR_HANDLE_EOF. Other errors must fail.
        [mApi] mApi("GetLastError");
        [mRaw] mRaw("83f86d");
        [mIf] mIf(4,"proof_eof");
        [mRaw] mRaw("83f826");
        [mIf] mIf(4,"proof_eof");
        [mJump] mJump("proof_input_error");
        [mMark] mMark("proof_bytes");
        [mRaw] mRaw("8b442428");
    } else {
        // For block reads preserve the line cursor in R8 across read(2).
        [mRaw,events] mRaw(events ? "4989f0 4889fe 31c0 31ff ba00100000 0f05 4c89c6 4883f8fc" :
            "31c0 31ff ba01000000 0f05 4883f8fc");
        [mIf] mIf(4,"proof_read");
        [mRaw] mRaw("4885c0");
        [mIf] mIf(8,"proof_input_error");
    }
    [mRaw] mRaw("85c0");
    [mIf] mIf(4,"proof_eof");
    [events] if (events) {
        [mRip,block] mRip(141,2,block);
        [mEmit,mRR] mEmit(mRR(1,0,2));
        [mRip,stop] mRip(137,0,stop);
        [mEmit,mRR] mEmit(mRR(137,0,2));
        [mMark] mMark("event_byte");
        [mRaw] mRaw("8a10 8816 48ffc0");
        [mRip,head] mRip(137,0,head);
    }
    [mRaw] mRaw("803e0a");
    [mIf] mIf(4,"proof_line");
    [mRaw] mRaw("4585f6");
    [mIf] mIf(5,"proof_input");
    [mRaw] mRaw("803e0d");
    [mIf] mIf(4,"proof_cr");
    [mRaw] mRaw("803e00");
    [mIf] mIf(4,"proof_input");
    [mRaw] mRaw("4c39ee");
    [mIf] mIf(3,"proof_input");
    [mRaw] mRaw("48ffc6");
    [mJump] mJump("proof_read");
    [mMark] mMark("proof_cr");
    [mImm] mImm(14,1);
    [mJump] mJump("proof_read");
    [mMark] mMark("proof_eof");
    [mRaw] mRaw("4c39e6");
    [mIf] mIf(5,"proof_input");
    [mRaw] mRaw("4585f6");
    [mIf] mIf(5,"proof_input");
    [events] if (events) {
        [mJump] mJump("event_end");
        [mMark] mMark("proof_input_error");
        [mMark] mMark("proof_input");
        [mJump] mJump("bad");
    } else {
        [mRaw] mRaw("31c0");
        [mJump] mJump("sys_exit");
        [mFault] mFault("proof_input_error","cannot read incremental requests\n");
        [mFault] mFault("proof_input","expected a complete incremental request line (up to 4096 bytes)\n");
    }

    // Keep argv, input and both cache banks. Clear the whole mutable
    // compiler, including lazily initialized literal handles, before
    // interning the next path. Never re-run the process entry point.
    [mMark] mMark("proof_line");
    [mRaw] mRaw("c60600");
    [mWindows] if (mWindows[0]) {
        [mRaw] mRaw("c9");
    }
    [events] if (events) {
        [mRip,line] return mRip(141,0,line);
    }
    [mRip] mRip(141,7,"wipe_start");
    [mRip] mRip(141,1,"wipe_end");
    [mRaw] mRaw("4829f9 31c0 fc f3aa");
    [mRip,line] mRip(141,0,line);
    [mCall] mCall("cstr");
    [mRip,bufIndex] mRip(137,0,71000+bufIndex["mNextOutput"]);
    [mJump] mJump("proof_rotate");
    [mMark] mMark("proof_round");
    [mAlias,mBss] return mAlias("wipe_start",mBss(8));
}
