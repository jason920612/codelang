// Only a self build with the two line counters can share its capture
// area with reads. Both read modes reserve an extra byte to detect
// truncation. Older frontends retain their independent input area.
intent MachineReadLimit(self:0..1, cells:0..1048576) -> -1..2097152 {
    uses [];
    ensures result==(self==0 || cells==0 ? 1048576 : cells==2 ? 2097152 : -1)
        && (result<=1048576 || result+1<=4194305);
}
proc mReadLimit implements MachineReadLimit {
    [self,cells] if (self==0 || cells==0) { [] return 1048576; }
    [cells] return cells==2 ? 2097152 : -1;
}

// AMD64 runtime emitted by the compiler. Each mRaw group is one or more
// fixed instructions. Every external address and every branch is linked
// independently. mRip uses checked instruction names. For a memory
// operation the named register is the destination of a load or LEA,
// or the source of a store. A fused test or comparison precedes Jcc.
// Scratch arguments use RAX, RCX, RDX. RBP and RSP survive every call.

// Save the caller's variable stack depth. Windows requires a 16-byte
// boundary and 32 bytes of home space, plus four more stack arguments.
intent MachineFrameCode(windows: 0..1, returning: 0..1) -> string {
    uses [];
    ensures result == (returning == 1 ?
        (windows == 1 ? "4889ec 5d c3" : "c3") :
        (windows == 1 ? "55 4889e5 4883e4f0 4883ec40" : ""));
}
fn mFrameCode implements MachineFrameCode {
    return [returning,windows] = returning == 1 ?
        (windows == 1 ? "4889ec 5d c3" : "c3") :
        (windows == 1 ? "55 4889e5 4883e4f0 4883ec40" : "");
}
// STOSB copies the current character. A cell separator stores a space
// and advances RDI without disturbing the signed value in RAX.
intent MachineOutputByte(cell:0..1) -> string {
    uses [];
    ensures result==(cell==1 ? "c60720 48ffc7" : "aa");
}
proc mOutputByte implements MachineOutputByte {
    [cell] return cell==1 ? "c60720 48ffc7" : "aa";
}

unverified proc mOsExit() uses [mWindows,mRaw,mApi] {
    [mWindows] if (mWindows[0]) {
        [mRaw] mRaw("4883e4f0 4883ec20");
        [mApi] return mApi("ExitProcess");
    }
    [mRaw] return mRaw("48c7c03c000000 0f05");
}

// One synchronous transfer. RBX = file, RSI = address, RDI = remaining.
// Linux may interrupt a syscall before transferring a single byte.
unverified proc mTransfer(reading) uses [mWindows,mRaw,mApi,mRip,mFresh,mMark,mImm,mNext] {
    [reading] var failure = reading ? "sys_file_error" : "bad";
    [mWindows] if (mWindows[0]) {
        [mRaw] mRaw("4889d9 4889f2 4989f8 4c8d4c2428 48c744242000000000");
        [mApi,reading] mApi(reading ? "ReadFile" : "WriteFile");
        [mRip,failure] mRip("test eax je",failure);
        [mRaw] return mRaw("8b442428");
    }
    [mFresh,mNext] var retry = mFresh(mNext);
    [mRaw] mRaw("4889fa 4889df");
    [mMark,retry] mMark(retry);
    [mImm,reading] mImm(0,reading ? 0 : 1);
    [mRaw] mRaw("0f05 4883f8fc"); [mRip,retry] mRip("je",retry);
    [mRaw] mRaw("4889d7 4885c0"); [mRip,failure] return mRip("js",failure);
}

// sys_init is the first call on the process stack. Linux already provides
// byte strings. Convert the Windows UTF-16 vector once, rejecting bad UTF-16.
unverified proc mSystem() uses [mEmit,mSymbols,mMark,mRaw,mWindows,mFrameCode,mApi,mRip,mBss,mImm,mTransfer,mBool,mLit,mOsExit] {
    [mMark] mMark("sys_init"); [mRaw] mRaw("fc");
    [mWindows] if (mWindows[0]) {
        [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
        [mApi] mApi("GetCommandLineW");
        [mRaw] mRaw("4889c1 488d542420");
        [mApi] mApi("CommandLineToArgvW");
        [mRip] mRip("test rax je","bad");
        [mRip] mRip("store rax","argv"); [mRaw] mRaw("4989c4 8b442420");
        [mRip] mRip("store rax","argc"); [mRaw] mRaw("4989c5");
        // Three bytes per UTF-16 command unit, including terminators.
        [mRip,mSymbols,mBss] mRip("lea r14",mSymbols["argvText"] ? "argvText" : mBss(98304)); [mImm] mImm(15,98304);
        [mMark] mMark("sys_arg"); [mRaw] mRaw("4d85ff"); [mRip] mRip("je","bad");
        [mImm] mImm(1,65001); [mImm] mImm(2,128);
        [mRaw] mRaw("4d8b0424 49c7c1ffffffff 4c89742420 4c897c2428 31c0 4889442430 4889442438");
        [mApi] mApi("WideCharToMultiByte");
        [mRaw] mRaw("89c0 85c0"); [mRip] mRip("je","bad");
        [mRaw] mRaw("4d893424 4983c408 4901c6 4929c7 49ffcd"); [mRip] mRip("jne","sys_arg");
    } else {
        [mRaw] mRaw("488b442408"); [mRip] mRip("store rax","argc");
        [mRaw] mRaw("488d442410"); [mRip] mRip("store rax","argv");
    }
    [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],1));

    // sys_write takes RAX = 1 for stdout or 2 for stderr. Complete every
    // partial transfer. Zero progress or an OS error terminates the process.
    [mMark] mMark("sys_write"); [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
    [mRaw] mRaw("4889ce 4889d7");
    [mWindows] if (mWindows[0]) {
        [mImm] mImm(1,-10); [mRaw] mRaw("4829c1"); [mApi] mApi("GetStdHandle");
    }
    [mRaw] mRaw("4889c3 4885ff"); [mRip] mRip("je","sys_written");
    [mMark] mMark("sys_more"); [mTransfer] mTransfer(0);
    [mRip] mRip("test rax je","bad");
    [mRaw] mRaw("4801c6 4829c7"); [mRip] mRip("jne","sys_more");
    [mMark] mMark("sys_written"); [mImm] mImm(0,0); [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],1));

    // sys_read and sys_baseline take RAX = path, RCX = bytes, RDX = size.
    // R15 is zero for reads and holds a comparison buffer for baselines.
    [mMark] mMark("sys_read"); [mImm] mImm(15,0); [mRip] mRip("jmp","sys_file");
    [mMark] mMark("sys_baseline"); [mRip,mBss] mRip("lea r15",mBss(4096));
    [mMark] mMark("sys_file"); [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0)); [mRaw] mRaw("4989c4 4989cd 4989d6");
    [mWindows] if (mWindows[0]) {
        [mRip,mBss] mRip("lea rbx",mBss(65536)); [mImm] mImm(1,65001); [mImm] mImm(2,8);
        [mRaw] mRaw("4d89e0 49c7c1ffffffff 48895c2420 c744242800800000");
        [mApi] mApi("MultiByteToWideChar"); [mRip] mRip("test eax je","sys_file_error");
        // GENERIC_READ, share read/write, OPEN_EXISTING.
        [mRaw] mRaw("4889d9"); [mImm] mImm(2,2147483648); [mImm] mImm(8,3); [mImm] mImm(9,0);
        [mRaw] mRaw("c744242003000000 c744242880000000 48c744243000000000");
        [mApi] mApi("CreateFileW"); [mRaw] mRaw("4883f8ff"); [mRip] mRip("je","sys_file_error");
    } else {
        [mRaw] mRaw("4c89e7"); [mImm] mImm(6,0);
        [mMark] mMark("sys_open"); [mImm] mImm(0,2);
        [mRaw] mRaw("0f05 4883f8fc"); [mRip] mRip("je","sys_open");
        [mRip] mRip("test rax js","sys_file_error");
    }
    [mRaw] mRaw("4889c3 4d85ff"); [mRip] mRip("jne","sys_compare");
    [mRaw] mRaw("4c89ee 4c89f7");
    [mMark] mMark("sys_chunk"); [mRip] mRip("test rdi je","sys_done");
    [mTransfer] mTransfer(1); [mRip] mRip("test rax je","sys_done");
    [mRaw] mRaw("4801c6 4829c7"); [mRip] mRip("jmp","sys_chunk");
    [mMark] mMark("sys_done"); [mRaw] mRaw("4929fe"); [mRip] mRip("jmp","sys_close");

    // Compare the complete expected prefix. Permit only trailing CR/LF,
    // including tails that span more than one block. R14 counts bytes left.
    [mMark] mMark("sys_compare"); [mRaw] mRaw("4d85ed"); [mRip] mRip("je","stream_no_capture");
    [mMark] mMark("sys_block"); [mRaw] mRaw("4c89fe"); [mImm] mImm(7,4096);
    [mTransfer] mTransfer(1); [mRip] mRip("test rax je","sys_eof");
    [mRaw] mRaw("4889c1 4c39f1"); [mRip] mRip("jbe","sys_prefix"); [mRaw] mRaw("4c89f1");
    [mMark] mMark("sys_prefix"); [mRaw] mRaw("4929ce 4829c8 4c89ef 4885c9"); [mRip] mRip("je","sys_tail");
    [mRaw] mRaw("fc f3a6"); [mRip] mRip("jne","sys_mismatch"); [mRaw] mRaw("4989fd");
    [mMark] mMark("sys_tail"); [mRip] mRip("test rax je","sys_block");
    [mRaw] mRaw("8a16 80fa0d"); [mRip] mRip("je","sys_next"); [mRaw] mRaw("80fa0a"); [mRip] mRip("jne","sys_mismatch");
    [mMark] mMark("sys_next"); [mRaw] mRaw("48ffc6 48ffc8"); [mRip] mRip("jmp","sys_tail");
    [mMark] mMark("sys_mismatch"); [mImm] mImm(14,0); [mRip] mRip("jmp","sys_close");
    [mMark] mMark("sys_eof"); [mRaw] mRaw("4d85f6"); [mEmit,mBool] mEmit(mBool(4)); [mRaw] mRaw("4989c6");
    [mMark] mMark("sys_close");
    [mWindows] if (mWindows[0]) {
        [mRaw] mRaw("4889d9"); [mApi] mApi("CloseHandle"); [mRip] mRip("test eax je","sys_file_error");
    } else {
        [mRaw] mRaw("4889df"); [mImm] mImm(0,3); [mRaw] mRaw("0f05 4885c0"); [mRip] mRip("js","sys_file_error");
    }
    [mRaw] mRaw("4c89f0"); [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],1));

    // R12 retains the original UTF-8 path, even after conversion.
    [mMark] mMark("sys_file_error"); [mRaw] mRaw("4c89e1"); [mImm] mImm(2,0);
    [mMark] mMark("sys_count"); [mRaw] mRaw("803c1100"); [mRip] mRip("je","sys_report");
    [mRaw] mRaw("48ffc2"); [mRip] mRip("jmp","sys_count");
    [mMark] mMark("sys_report"); [mImm] mImm(0,2); [mRip] mRip("call","sys_write");
    [mRip,mLit] mRip("lea rcx",mLit(": cannot read file\n"));
    [mImm] mImm(2,19); [mImm] mImm(0,2); [mRip] mRip("call","sys_write");
    [mRip] mRip("call","flush"); [mImm] mImm(0,2); [mRip] mRip("jmp","sys_exit");
    [mMark] mMark("sys_exit"); [mRaw,mWindows] mRaw(mWindows[0] ? "4889c1" : "4889c7");
    [mOsExit] return mOsExit();
}

// Accept ASCII whitespace, an optional sign, then at least one decimal
// digit. Accumulate negatively so the signed minimum remains representable.
// Windows event programs need both UTF-16 argv and byte-stream decoders.
unverified proc mParseNumber(isWide,problem) uses [mMark,mRaw,mRip] {
    [isWide] var readChar = isWide ? "0fb70e 4883c602" : "0fb60e 48ffc6";
    [isWide] var begin = isWide ? "wide_integer" : "io_integer";
    [isWide] var signPart = isWide ? "wide_sign" : "io_sign";
    [isWide] var firstDigit = isWide ? "wide_first" : "io_first";
    [isWide] var more = isWide ? "wide_digit" : "io_digit";
    [isWide] var done = isWide ? "wide_done" : "io_done";
    [mMark,begin] mMark(begin); [mRaw,readChar] mRaw(readChar);
    [mRaw] mRaw("83f920"); [mRip,begin] mRip("je",begin);
    [mRaw] mRaw("8d51f7 83fa04"); [mRip,begin] mRip("jbe",begin);
    [mRaw] mRaw("4989c8 83f92b"); [mRip,signPart] mRip("je",signPart); [mRaw] mRaw("83f92d"); [mRip,firstDigit] mRip("jne",firstDigit);
    [mMark,signPart] mMark(signPart); [mRaw,readChar] mRaw(readChar);
    [mMark,firstDigit] mMark(firstDigit); [mRaw] mRaw("31c0");
    [mMark,more] mMark(more); [mRaw] mRaw("83e930 83f909"); [mRip,problem] mRip("ja",problem);
    [mRaw] mRaw("486bc00a"); [mRip,problem] mRip("jo",problem);
    [mRaw] mRaw("4829c8"); [mRip,problem] mRip("jo",problem);
    [mRaw,readChar] mRaw(readChar); [mRip,more] mRip("test rcx jne",more);
    [mRaw] mRaw("4183f82d"); [mRip,done] mRip("je",done); [mRaw] mRaw("48f7d8"); [mRip,problem] mRip("jo",problem);
    [mMark,done] mMark(done); [mRaw] return mRaw("c3");
}

unverified proc mFault(symbol,detail) uses [mMark,mRip,mLit] {
    [mMark,symbol] mMark(symbol); [mRip,mLit,detail] mRip("lea rax",mLit(detail)); [mRip] return mRip("jmp","panic");
}

// Pool handle zero is the empty string. Each record is a 32-bit offset
// and 32-bit length. The tail is the offset of the last terminating NUL.
unverified proc mPool() uses [mBss,mMark,mRip,mRaw,mImm,mParseNumber,mFault] {
    [mBss] var bytesArea = mBss(4194304);
    [mBss] var recordsArea = mBss(524288);
    [mBss] var bucketsArea = mBss(524284);
    [mBss] var lastHandle = mBss(8);
    [mBss] var lastNul = mBss(8);
    [mMark] mMark("ptr");
    [mRip,lastHandle] mRip("load rcx",lastHandle); [mRip] mRip("cmp rax rcx ja","pool_invalid");
    [mRip,recordsArea] mRip("lea r8",recordsArea); [mRaw] mRaw("418b4cc004 418b04c0");
    [mRip,bytesArea] mRip("lea r8",bytesArea); [mRaw] mRaw("4c01c0 c3");

    [mMark] mMark("rt_len"); [mRip] mRip("call","ptr"); [mRaw] mRaw("4889c8 c3");
    [mMark] mMark("rt_byte"); [mRaw] mRaw("4889ca"); [mRip] mRip("call","ptr");
    [mRip] mRip("cmp rdx rcx jae","pool_zero"); [mRaw] mRaw("0fb60410 c3");
    [mMark] mMark("rt_part"); [mRaw] mRaw("4889ce"); [mRip] mRip("call","ptr");
    [mRaw] mRaw("4839ce"); [mRip] mRip("ja","pool_bounds");
    [mRaw] mRaw("4829f1 4839ca"); [mRip] mRip("ja","pool_bounds");
    [mRaw] mRaw("4801f0 4889d1"); [mRip] mRip("jmp","intern");
    [mMark] mMark("rt_arg"); [mRip] mRip("load rcx","argc"); [mRip] mRip("cmp rax rcx jae","pool_arg");
    [mRip] mRip("load rcx","argv"); [mRaw] mRaw("488b04c1");
    [mMark] mMark("cstr"); [mRaw] mRaw("4889c7 4989c0 48c7c1ffffffff fc 31c0 f2ae 48f7d1 48ffc9 4c89c0");

    // R8 and R9 keep the input span. Reject NUL, then probe the 131071
    // buckets with the 32-bit recurrence hash = hash * 31 + byte.
    [mMark] mMark("intern"); [mRip] mRip("test rcx je","pool_zero");
    [mRaw] mRaw("4989c0 4989c9 fc 31c0 31d2");
    [mMark] mMark("pool_hash"); [mRaw] mRaw("410fb60c10 4885c9"); [mRip] mRip("je","pool_nul");
    [mRaw] mRaw("6bc01f 01c8 48ffc2 4c39ca"); [mRip] mRip("jb","pool_hash");
    [mImm] mImm(1,131071); [mRaw] mRaw("31d2 f7f1");
    [mRip,bucketsArea] mRip("lea r10",bucketsArea); [mRip,recordsArea] mRip("lea r11",recordsArea);
    [mRip,bytesArea] mRip("lea rbx",bytesArea);
    [mMark] mMark("pool_probe"); [mRaw] mRaw("418b0492 4885c0"); [mRip] mRip("je","pool_insert");
    [mRaw] mRaw("418b4cc304 4c39c9"); [mRip] mRip("jne","pool_next");
    [mRaw] mRaw("418b3cc3 4801df 4c89c6 f3a6"); [mRip] mRip("je","pool_found");
    [mMark] mMark("pool_next"); [mRaw] mRaw("ffc2"); [mImm] mImm(1,131071);
    [mRip] mRip("cmp rdx rcx jb","pool_probe"); [mRaw] mRaw("31d2"); [mRip] mRip("jmp","pool_probe");

    // Full tables still answer lookups. Reserve space for the terminator
    // and publish the handle only after copying the complete text.
    [mMark] mMark("pool_insert"); [mRip,lastHandle] mRip("load rax",lastHandle); [mRaw] mRaw("48ffc0");
    [mImm] mImm(1,65536); [mRip] mRip("cmp rax rcx jae","pool_full");
    [mRip,lastNul] mRip("load r12",lastNul); [mRaw] mRaw("49ffc4"); [mImm] mImm(1,4194304);
    [mRaw] mRaw("4c29e1 4939c9"); [mRip] mRip("jae","pool_full");
    [mRaw] mRaw("4c89c6 4889df 4c01e7 4c89c9 f3a4 c60700");
    [mRaw] mRaw("458924c3 45894cc304 4d01cc"); [mRip,lastNul] mRip("store r12",lastNul);
    [mRaw] mRaw("41890492"); [mRip,lastHandle] mRip("store rax",lastHandle);
    [mMark] mMark("pool_found"); [mRaw] mRaw("c3");
    [mMark] mMark("pool_zero"); [mRaw] mRaw("31c0 c3");

    [mMark] mMark("rt_number"); [mRip] mRip("call","ptr"); [mRaw] mRaw("4889c6");
    [mParseNumber] mParseNumber(0,"pool_number");
    // Decode up to 4096 bytes. The intern entry takes an explicit length.
    [mBss] var decoded = mBss(4096);
    [mMark] mMark("rt_decode"); [mRip] mRip("call","ptr"); [mRaw] mRaw("4889c6");
    [mRip,decoded] mRip("lea rdi",decoded); [mRaw] mRaw("fc 31c9");
    [mMark] mMark("pool_decode"); [mRaw] mRaw("ac 84c0"); [mRip] mRip("je","pool_decoded");
    [mRaw] mRaw("3c20"); [mRip] mRip("jb","pool_literal");
    [mRaw] mRaw("81f900100000"); [mRip] mRip("jae","pool_literal");
    [mRaw] mRaw("3c5c"); [mRip] mRip("jne","pool_put");
    [mRaw] mRaw("ac 3c5c"); [mRip] mRip("je","pool_put");
    [mRaw] mRaw("3c22"); [mRip] mRip("je","pool_put");
    [mRaw] mRaw("3c6e"); [mRip] mRip("jne","pool_cr"); [mRaw] mRaw("b00a"); [mRip] mRip("jmp","pool_put");
    [mMark] mMark("pool_cr"); [mRaw] mRaw("3c72"); [mRip] mRip("jne","pool_tab"); [mRaw] mRaw("b00d");
    [mRip] mRip("jmp","pool_put");
    [mMark] mMark("pool_tab"); [mRaw] mRaw("3c74"); [mRip] mRip("jne","pool_escape"); [mRaw] mRaw("b009");
    [mMark] mMark("pool_put"); [mRaw] mRaw("aa ffc1"); [mRip] mRip("jmp","pool_decode");
    [mMark] mMark("pool_decoded"); [mRip,decoded] mRip("lea rax",decoded); [mRip] mRip("jmp","intern");

    [mFault] mFault("pool_invalid","runtime: invalid text\n");
    [mFault] mFault("pool_arg","runtime: buffer bounds\n");
    [mFault] mFault("pool_bounds","runtime: substring bounds\n");
    [mFault] mFault("pool_nul","runtime: NUL in text\n");
    [mFault] mFault("pool_full","runtime: text capacity\n");
    [mFault] mFault("pool_number","runtime: integer range or syntax\n");
    [mFault] mFault("pool_literal","runtime: invalid string literal\n");
    [mFault] return mFault("pool_escape","runtime: invalid escape\n");
}

// Emit one escaped byte and resume scanning. Each escape consists of
// exactly two bytes. A nonmatching byte falls through to the next test.
unverified proc mEscape(compareBytes,escaped) uses [mFresh,mRaw,mRip,mLit,mMark,mNext] {
    [mFresh,mNext] var nextTest = mFresh(mNext);
    [mRaw,compareBytes] mRaw(compareBytes); [mRip,nextTest] mRip("jne",nextTest);
    [mRip,mLit,escaped] mRip("lea rax",mLit(escaped)); [mRip] mRip("jmp","stream_escaped");
    [mMark,nextTest] return mMark(nextTest);
}

unverified proc mMessage(message) uses [mRip,mLit] {
    [mRip,mLit,message] mRip("lea rax",mLit(message)); [mRip] return mRip("call","stream_message");
}

unverified proc mStream() uses [mReadLimit,mFlags,size,bufIndex,mError,mBss,mMark,mRip,mRaw,mImm,mLit,mEscape,mMessage,mFault] {
    // A null cursor selects stdout. Captured bytes reserve one extra
    // byte for the terminating NUL. Only finish allocates a text handle.
    [mBss] var captured = mBss(4194305);
    [mBss] var current = mBss(8);
    [mBss] var written = mBss(16384);
    [mBss] var pendingBytes = mBss(8);
    [mMark] mMark("rt_capture"); [mRip,current] mRip("load rax",current); [mRip] mRip("test rax jne","stream_nested");
    [mRip,captured] mRip("lea rax",captured); [mRip,current] mRip("store rax",current); [mRip] mRip("jmp","stream_zero");
    [mMark] mMark("rt_matchFile"); [mRip] mRip("call","ptr"); [mRip] mRip("call","stream_take");
    [mRip] mRip("jmp","sys_baseline");
    [mMark] mMark("rt_finish"); [mRip] mRip("call","stream_take"); [mRip] mRip("test rcx je","stream_no_capture");
    [mRaw] mRaw("4889c8 4889d1"); [mRip] mRip("jmp","intern");
    [mMark] mMark("stream_take"); [mRip,current] mRip("load rdx",current); [mImm] mImm(1,0);
    [mRip] mRip("test rdx je","stream_taken");
    [mRaw] mRaw("c60200"); [mRip,current] mRip("store rcx",current); [mRip,captured] mRip("lea rcx",captured);
    [mRaw] mRaw("4829ca");
    [mMark] mMark("stream_taken"); [mRaw] mRaw("c3");

    [mMark] mMark("stream_length");
    [mRaw] mRaw("4889c6 4889c7 48c7c1ffffffff 31c0 fc f2ae 48f7d1 48ffc9 4889f0 c3");
    [mMark] mMark("rt_put"); [mRip] mRip("call","ptr"); [mRip] mRip("jmp","stream_write");
    [mMark] mMark("rt_num"); [mRip] mRip("call","stream_decimal"); [mRip] mRip("jmp","stream_write");
    [mMark] mMark("stream"); [mRip] mRip("call","stream_length");
    [mMark] mMark("stream_write"); [mRaw] mRaw("4889c6"); [mRip,current] mRip("load rdi",current);
    [mRip] mRip("test rdi je","stream_stdout");
    [mRip,captured] mRip("lea rdx",captured); [mImm] mImm(8,4194304);
    [mRaw] mRaw("4c01c2 4829fa 4839d1"); [mRip] mRip("ja","stream_capacity");
    [mRaw] mRaw("fc f3a4"); [mRip,current] mRip("store rdi",current); [mRip] mRip("jmp","stream_zero");

    // Buffer 16 KiB of small writes. If a span will not fit, flush
    // the older prefix before sending that span straight to stdout.
    [mMark] mMark("stream_stdout"); [mRip,pendingBytes] mRip("load rdx",pendingBytes);
    [mRaw] mRaw("4889d0 4801c8"); [mImm] mImm(8,16384);
    [mRaw] mRaw("4c39c0"); [mRip] mRip("ja","stream_direct");
    [mRip,written] mRip("lea rdi",written); [mRaw] mRaw("4801d7 fc f3a4");
    [mRip,pendingBytes] mRip("store rax",pendingBytes);
    [mMark] mMark("stream_zero"); [mRaw] mRaw("31c0 c3");
    [mMark] mMark("stream_direct"); [mRaw] mRaw("56 51"); [mRip] mRip("call","flush"); [mRaw] mRaw("5a 59");
    [mRip] mRip("jmp","stream_send");
    [mMark] mMark("flush"); [mRip,pendingBytes] mRip("load rdx",pendingBytes); [mRip] mRip("test rdx je","stream_zero");
    [mRip,written] mRip("lea rcx",written); [mRaw] mRaw("31c0"); [mRip,pendingBytes] mRip("store rax",pendingBytes);
    [mMark] mMark("stream_send"); [mImm] mImm(0,1); [mRip] mRip("jmp","sys_write");

    // At most 19 digits and a sign, generated backwards by unsigned div.
    [mMark] mMark("stream_decimal"); [mRaw] mRaw("4889c6"); [mRip,mBss] mRip("lea rdi",mBss(24));
    [mRaw] mRaw("4883c718 4889f9"); [mImm] mImm(8,10);
    [mRip] mRip("test rax jns","stream_digit"); [mRaw] mRaw("48f7d8");
    [mMark] mMark("stream_digit"); [mRaw] mRaw("31d2 49f7f0 80c230 48ffcf 8817 4885c0");
    [mRip] mRip("jne","stream_digit");
    [mRaw] mRaw("4885f6"); [mRip] mRip("jns","stream_digits"); [mRaw] mRaw("48ffcf c6072d");
    [mMark] mMark("stream_digits"); [mRaw] mRaw("4829f9 4889f8 c3");

    // Quote runs of ordinary bytes in one write. RSI resumes at the next
    // byte of the immutable input even if the current span caused a flush.
    [mMark] mMark("rt_quote"); [mRip] mRip("call","ptr"); [mRaw] mRaw("50");
    [mRip,mLit] mRip("lea rax",mLit("\"")); [mRip] mRip("call","stream"); [mRaw] mRaw("5e");
    [mMark] mMark("stream_run"); [mRaw] mRaw("4889f2");
    [mMark] mMark("stream_scan"); [mRaw] mRaw("8a06 3c20"); [mRip] mRip("jb","stream_escape");
    [mRaw] mRaw("3c22"); [mRip] mRip("je","stream_escape"); [mRaw] mRaw("3c5c"); [mRip] mRip("je","stream_escape");
    [mRaw] mRaw("48ffc6"); [mRip] mRip("jmp","stream_scan");
    [mMark] mMark("stream_escape"); [mRaw] mRaw("4839d6"); [mRip] mRip("je","stream_special");
    [mRaw] mRaw("56 4889d0 4889f1 4829d1"); [mRip] mRip("call","stream_write"); [mRaw] mRaw("5e");
    [mMark] mMark("stream_special"); [mRaw] mRaw("0fb606 4885c0"); [mRip] mRip("je","stream_close");
    [mRaw] mRaw("48ffc6");
    [mEscape] mEscape("3c0d","\\r"); [mEscape] mEscape("3c0a","\\n"); [mEscape] mEscape("3c09","\\t");
    [mEscape] mEscape("3c22","\\\""); [mEscape] mEscape("3c5c","\\\\"); [mRip] mRip("jmp","stream_control");
    [mMark] mMark("stream_escaped"); [mRaw] mRaw("56"); [mImm] mImm(1,2); [mRip] mRip("call","stream_write");
    [mRaw] mRaw("5e"); [mRip] mRip("jmp","stream_run");
    [mMark] mMark("stream_close"); [mRip,mLit] mRip("lea rax",mLit("\"")); [mRip] mRip("jmp","stream");

    // Diagnostics always go to stderr. Panic preserves preceding stdout.
    [mMark] mMark("rt_warn"); [mRip] mRip("call","ptr"); [mRip] mRip("jmp","stream_stderr");
    [mMark] mMark("rt_warnNum"); [mRip] mRip("call","stream_decimal"); [mRip] mRip("jmp","stream_stderr");
    [mMark] mMark("stream_message"); [mRip] mRip("call","stream_length");
    [mMark] mMark("stream_stderr"); [mRaw] mRaw("4889ca 4889c1"); [mImm] mImm(0,2);
    [mRip] mRip("jmp","sys_write");
    [mMark] mMark("rt_failAt"); [mRaw] mRaw("52 51 4885c0"); [mRip] mRip("je","stream_detail");
    [mRaw] mRaw("50"); [mRip] mRip("load rax","argc"); [mImm] mImm(1,2);
    [mRip] mRip("cmp rax rcx jle","stream_input");
    [mRip] mRip("load rax","argv"); [mRaw] mRaw("488b4010"); [mRip] mRip("jmp","stream_path");
    [mMark] mMark("stream_input"); [mRip,mLit] mRip("lea rax",mLit("input"));
    [mMark] mMark("stream_path"); [mRip] mRip("call","stream_message"); [mMessage] mMessage(":");
    [mRaw] mRaw("58"); [mRip] mRip("call","rt_warnNum"); [mMessage] mMessage(": ");
    [mMark] mMark("stream_detail"); [mRaw] mRaw("58"); [mRip] mRip("call","rt_warn"); [mMessage] mMessage(" ");
    [mRaw] mRaw("58"); [mRip] mRip("call","rt_warn"); [mRip,mLit] mRip("lea rax",mLit("\n"));
    [mMark] mMark("panic"); [mRip] mRip("call","stream_message"); [mRip] mRip("call","flush"); [mImm] mImm(0,1);
    [mRip] mRip("jmp","sys_exit");

    // The new self frontend never reads inside a capture. Check this
    // before writing any bytes. Intern copies the input before returning.
    [mReadLimit,mFlags,size,bufIndex] var limit = mReadLimit(mFlags[3],size[bufIndex["mSourceWindow"]]);
    [limit] if (limit<0) { [mError] return mError("invalid source window"); }
    [limit] var shared = limit>1048576;
    [shared,captured,mBss,limit] var sourceBytes = shared ? captured : mBss(limit+1);
    [mMark] mMark("rt_read");
    [shared] if (shared) {
        [mRip,current] mRip("load rcx",current);
        [mRip] mRip("test rcx jne","stream_nested");
    }
    [mRip] mRip("call","ptr"); [mRip,sourceBytes] mRip("lea rcx",sourceBytes);
    [mImm,limit] mImm(2,limit+1); [mRip] mRip("call","sys_read"); [mImm,limit] mImm(1,limit);
    [mRip] mRip("cmp rax rcx ja","stream_source"); [mRaw] mRaw("4889c2 4885c0");
    [mRip] mRip("je","stream_intern");
    [mRaw] mRaw("4889c1"); [mRip,sourceBytes] mRip("lea rdi",sourceBytes); [mRaw] mRaw("31c0 fc f2ae");
    [mRip] mRip("je","stream_source");
    [mMark] mMark("stream_intern"); [mRip,sourceBytes] mRip("lea rax",sourceBytes); [mRaw] mRaw("4889d1");
    [mRip] mRip("jmp","intern");
    [mFault] mFault("stream_nested","runtime: nested capture\n");
    [mFault] mFault("stream_no_capture","runtime: no active capture\n");
    [mFault] mFault("stream_capacity","runtime: capture capacity\n");
    [mFault] mFault("stream_control","runtime: invalid text character\n");
    [mFault,shared] return mFault("stream_source",shared ? "runtime: expected text up to 2 MiB without NUL\n" :
        "runtime: expected text up to 1 MiB without NUL\n");
}

// Binary64 text routines. real_read takes the text in RSI and its character
// width in EDX and returns the key in RAX. real_write appends the key in
// RAX at RDI up to R15. Both report failure in the carry flag.
// real_io.s begin: generated by tools/real_io.py
unverified proc mRealText() uses [mMark,mRaw] {
    [mRaw] mRaw("bb0100000085c9740b488d1c9b4801dbffc975f5c34183f90274070fb60e48ffc6c30fb70e4883c602c35357554881ecc00000004889e54989c04989c931c04889e7b918000000fcf348ab4531d24531db4981f9360100000f8f720100004981");
    [mRaw] mRaw("f9a7feffff0f8c6e0100004d85c978474c8945004d85c90f84840000004c89c94883f9137605b9130000004929c9e86dffffff31f631ff488b44fd0048f7e34801f04883d200488944fd004889d6ffc783ff1872e2ebbd4c8985a000000041bb");
    [mRaw] mRaw("0005000049f7d94d85c974354c89c94883f9137605b9130000004929c9e81effffff31d2bf18000000ffcf488b44fd0048f7f3488944fd0085ff75ed4909d2ebc6bf1700000048837cfd00007509ffcf79f4e9c2000000488b44fd0031d285ff");
    [mRaw] mRaw("7405488b54fdf8480fbdc889fec1e60601ce4429de4989d083f13f480fa5d049d3e04d09c283ef0278094c0b54fd00ffcf79f781feff0300007f75b90b00000081fe02fcffff7d11b90dfcffff29f183f9407765be02fcffff4889c24531c083");
    [mRaw] mRaw("f940740e4989c049d3e8f7d983c14048d3e248b800000000000000804839c27210770b4d85d2750641f6c001740349ffc04863c64805fe03000048c1e0344c01c048ba000000000000f07f4839d0720b48c7c0ffffffffeb0231c04881c4c000");
    [mRaw] mRaw("00005d5f5bc34489f1ffc9e810feffff488d2c9b4801ed4839eb73294889d84801e848d1e8504c89e94c29f148ffc1e816feffff5a4c39e07306488d5a01ebd74889d5ebd24889d84c89e94c29f148ffc1e8f4fdffff4c39e0c3");
    [mMark] mMark("real_read");
    [mRaw] mRaw("53574189d14531c031ff31db4531d2e8c7fdffff83f92074f68d41f783f80476ee83f92b740983f92d75094183ca01e8a7fdffff8d41d083f809772b4183ca0283ff1273114f8d04804e8d04404d85c0740effc7eb0a85c00f85e3000000ffc3");
    [mRaw] mRaw("e876fdffffebcd41f7c2020000000f84cd00000083f92e7540e85dfdffff8d41d083f8090f87b70000008d41d083f809772783ff1273134f8d04804e8d0440ffcb4d85c0740cffc7eb0885c00f858f000000e824fdffffebd189c883c82083f8");
    [mRaw] mRaw("65754ae813fdffff4531db83f92b740883f92d750841ffc3e8fefcffff8d41d083f809775c31d28d41d083f809771581fa1027000073068d14928d1450e8d9fcffffebe34585db7402f7da01d385c9753031c04d85c074264c89c04863cb4152");
    [mRaw] mRaw("e8cbfcffff415a4885c074154883f8ff740f41f7c201000000740348f7d8f8eb01f95f5bc3");
    [mMark] mMark("real_write");
    [mRaw] mRaw("535541544155415641574883ec584989c44989e74d85e4751041c707302e30004983c703e90d020000790a49f7dc41c6072d49ffc74c89e048c1e8342dff03000069c0d1040000c1f80c4c63e8b8010000004c89e9e851fcffff4c39e0760549");
    [mRaw] mRaw("ffcdebe9b801000000498d4d01e839fcffff4c39e0770549ffc5ebe848c74424280100000048c744243011000000488b442428483b4424307324480344243048d1e84989c6e8bdfdffff75074c89742430ebdb498d46014889442428ebd04c8b");
    [mRaw] mRaw("742428e89ffdffff48895c24384489f1e8acfbffff488d6bff488b5c24384839eb732c4889d84801e848ffc048d1e8504c89e94c29f148ffc1e8adfbffff5a4c39e077054889d3ebd5488d6affebcf48035c243848d1eb4889d84489f1be0a00");
    [mRaw] mRaw("000031d248f7f680c23088540c3fffc975f0488d7424404983fd0f7f744983fdfb7c6e4d85ed784631c9b0304439f173038a040e41880749ffc7ffc14c39e97ee941c6072e49ffc74439f1720c41c6073049ffc7e9bd0000008a040e41880749");
    [mRaw] mRaw("ffc7ffc14439f172f0e9a80000006641c707302e4983c7024c89e948f7d185c9740b41c6073049ffc7ffc9ebf131c9ebc88a0641880741c647012e4983c702b9010000004183fe01770941c6073049ffc7eb108a040e41880749ffc7ffc14439");
    [mRaw] mRaw("f172f041c6076549ffc74c89e84885c0790a48f7d841c6072d49ffc783f8647215b96400000031d2f7f1043041880749ffc789d0eb0583f80a7213b90a00000031d2f7f1043041880749ffc789d0043041880749ffc74c89f94829e14c8b7c24");
    [mRaw] mRaw("584c89fa4829fa4839d177094889e6fcf3a4f8eb01f9488d642458415f415e415d415c5d5bc3");
    [] return 0;
}
// real_io.s end

// Checked text values are terminated byte strings. A join or span writes
// to the caller's independent 4097-byte destination in RDI.
unverified proc mStrings() uses [mMark,mRaw,mImm,mRip,mLit] {
    [mMark] mMark("length"); [mRaw] mRaw("4889c7"); [mImm] mImm(1,4097);
    [mRaw] mRaw("31c0 f2ae"); [mRip] mRip("jne","bad"); [mImm] mImm(0,4096); [mRaw] mRaw("4829c8 c3");
    [mMark] mMark("copy"); [mRip,mLit] mRip("lea rcx",mLit(""));
    [mMark] mMark("join"); [mRaw] mRaw("4889c6 4989f8 4989c9");
    [mRip] mRip("call","length"); [mRaw] mRaw("4889c2 4c89c8"); [mRip] mRip("call","length");
    [mRaw] mRaw("4889d1 4801c2 4881fa00100000"); [mRip] mRip("ja","bad");
    [mRaw] mRaw("4c89c7 f3a4 4c89ce 4889c1 48ffc1 f3a4 4c89c0 c3");
    [mMark] mMark("span"); [mRaw] mRaw("4989f8 4989c9 4889c2 4889f0");
    [mRip] mRip("call","length"); [mRaw] mRaw("4939c1"); [mRip] mRip("ja","bad");
    [mRaw] mRaw("4c89c7 4c89c9 4829d1"); [mRip] mRip("jb","bad");
    [mRaw] mRaw("4801d6 f3a4 c60700 4c89c0 c3");
    [mMark] mMark("compare"); [mRaw] mRaw("4889c6");
    [mMark] mMark("compare_more"); [mRaw] mRaw("0fb606 0fb611 4829d0"); [mRip] mRip("jne","compare_done");
    [mRip] mRip("test rdx je","compare_done"); [mRaw] mRaw("48ffc6 48ffc1");
    [mRip] mRip("jmp","compare_more");
    [mMark] mMark("compare_done"); [mRaw] return mRaw("4885c0 c3");
}

// Insert immediately after calling the raw entry. Preserve its return
// value across flush. A failed final flush exits 2, other faults exit 1.
unverified proc mRuntime() uses [mBss,mRaw,mImm,mRip,mMark,mFault,mSystem,mPool,mStream,mStrings] {
    [mBss] var finishing = mBss(8);
    [mRaw] mRaw("50"); [mImm] mImm(0,1); [mRip,finishing] mRip("store rax",finishing); [mRip] mRip("call","flush");
    [mRaw] mRaw("58"); [mRip] mRip("jmp","sys_exit");
    [mMark] mMark("bad"); [mRip,finishing] mRip("load rax",finishing); [mRaw] mRaw("48ffc0");
    [mRip] mRip("jmp","sys_exit");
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
    // No application receives access to the proof store.
    [mMark] mMark("rt_cacheOpen"); [mMark] mMark("rt_cacheGet"); [mMark] mMark("rt_cachePut");
    [mMark] mMark("rt_cacheCommit");
    [mImm] mImm(0,0); [mRaw] mRaw("c3");
    [mMark] mMark("rt_nargs"); [mRip] mRip("load rax","argc"); [mRaw] mRaw("c3");
    [mSystem] mSystem(); [mPool] mPool(); [mStream] mStream();
    [mStrings] return mStrings();
}

// Standalone checked command. R12 walks argv. R13/R14 are reserved for
// the caller's array loops, RDI/R15 are the output cursor and limit.
unverified proc mConsoleStart(expectedArgs) uses [mRaw,mWindows,mApi,mRip,mImm] {
    [mRaw] mRaw("fc");
    [mWindows] if (mWindows[0]) {
        [mRaw] mRaw("4883e4f0 4883ec30");
        [mApi] mApi("GetCommandLineW"); [mRaw] mRaw("4889c1 488d542420");
        [mApi] mApi("CommandLineToArgvW");
        [mRip] mRip("test rax je","bad");
        [mRaw] mRaw("4c8d6008 8b442420 4883c430");
    } else {
        [mRaw] mRaw("488b0424 4c8d642410");
    }
    [mImm,expectedArgs] mImm(1,expectedArgs); [mRip] return mRip("cmp rax rcx jne","bad");
}
unverified proc mArgument(asText) uses [mRaw,mRip,mBss,mWindows] {
    [mRaw] mRaw("498b3424 4983c408");
    [asText] if (asText) {
        [mRip,mBss] mRip("lea rax",mBss(4097));
        [mRip] return mRip("call","io_string");
    }
    [mRip,mWindows] return mRip("call",mWindows[0] ? "wide_integer" : "io_integer");
}
// A binary64 argument or event line. The entry requested the routines.
buffer mReal[1];
unverified proc mRealArgument(fromLine) uses [mRaw,mImm,mWindows,mRip,mReal] {
    [mReal] mReal[0] = 1;
    [mRaw,fromLine] mRaw(fromLine ? "4889c6" : "498b3424 4983c408");
    [mImm,fromLine,mWindows] mImm(2,!fromLine && mWindows[0] ? 2 : 1);
    [mRip] mRip("call","real_read");
    [mRip] return mRip("jb","bad");
}
unverified proc mRealAppend() uses [mReal,mRip] {
    [mReal] mReal[0] = 1;
    [mRip] mRip("call","real_write");
    [mRip] return mRip("jb","bad");
}
unverified proc mBegin(maxBytes) uses [mAlias,mBss,mRip,mImm,mRaw] {
    [mAlias,mBss,maxBytes] mAlias("io_buffer",mBss(maxBytes+1));
    [mRip] mRip("lea rdi","io_buffer"); [mImm,maxBytes] mImm(15,maxBytes); [mRaw] return mRaw("4901ff");
}
unverified proc mAppend(asText,cell) uses [mRip,mFresh,mRaw,mMark,mNext,mOutputByte] {
    [asText,cell] if (!asText && !cell) {
        [mRip] return mRip("call","io_decimal");
    }
    [] var nextByte = 0;
    [] var stopCopy = 0;
    [asText] if (asText) {
        [mFresh,mNext] nextByte = mFresh(mNext);
        [mFresh,mNext] stopCopy = mFresh(mNext);
        [mRaw] mRaw("4889c6"); [mMark,nextByte] mMark(nextByte);
        [mRaw] mRaw("ac 84c0"); [mRip,stopCopy] mRip("je",stopCopy);
    }
    [mRaw] mRaw("4c39ff"); [mRip] mRip("jae","bad");
    [mRaw,mOutputByte,cell] mRaw(mOutputByte(cell));
    [cell] if (cell) { [mRip] return mRip("call","io_decimal"); }
    [mRip,nextByte] mRip("jmp",nextByte);
    [mMark,stopCopy] return mMark(stopCopy);
}
unverified proc mSpace() uses [mRaw,mRip] {
    [mRaw] mRaw("4c39ff"); [mRip] mRip("jae","bad"); [mRaw] return mRaw("c60720 48ffc7");
}
unverified proc mFinish(terminalSlot) uses [mReal,mRealText,mEmit,mLocal,mRaw,mRip,mWindows,mImm,mApi,mMark,mTransfer,mOsExit,mFrameCode,mParseNumber,mStrings,mFlags] {
    // The newline has its own reserved slot.
    [mRaw] mRaw("c6070a 48ffc7"); [mRip] mRip("lea rsi","io_buffer"); [mRaw] mRaw("4829f7");
    [mWindows] if (mWindows[0]) {
        [mRaw] mRaw("4883e4f0 4883ec30"); [mImm] mImm(1,-11);
        [mApi] mApi("GetStdHandle"); [mRaw] mRaw("4889c3");
    } else {
        [mImm] mImm(3,1);
    }
    [mMark] mMark("io_write"); [mTransfer] mTransfer(0);
    [mRip] mRip("test rax jle","bad");
    [mRaw] mRaw("4801c6 4829c7"); [mRip] mRip("jne","io_write");
    [mFlags] if (mFlags[9]) {
        // Discard Windows call space. RBP still names the startup frame.
        [mWindows] if (mWindows[0]) { [mRaw] mRaw("488da500feffff"); }
        // A status slot always follows a payload, so zero means the
        // legacy interface. The handler cannot change scalar arguments.
        [terminalSlot] if (terminalSlot) {
            [mEmit,mLocal,terminalSlot] mEmit(mLocal(terminalSlot,0));
            [mRaw] mRaw("4883f801");
            [mRip] mRip("je","event_end");
            [mRip] mRip("ja","bad");
        }
        [mRip] mRip("jmp","event_next");
        [mMark] mMark("event_end");
    }
    [mWindows] var statusReg = mWindows[0] ? 1 : 7;
    [mImm,statusReg] mImm(statusReg,0); [mRip] mRip("jmp","io_exit");
    [mMark] mMark("bad"); [mImm,statusReg] mImm(statusReg,2);
    [mMark] mMark("io_exit"); [mOsExit] mOsExit();

    // Keep each decoded argument independent. Include the terminator
    // in the conversion limit on both operating systems.
    [mMark] mMark("io_string");
    [mWindows] if (mWindows[0]) {
        [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0)); [mRaw] mRaw("4889c7"); [mImm] mImm(1,65001); [mImm] mImm(2,128);
        [mRaw] mRaw("4989f0 49c7c1ffffffff 4889442420 c744242801100000");
        [mRaw] mRaw("31c0 4889442430 4889442438");
        [mApi] mApi("WideCharToMultiByte"); [mRip] mRip("test eax je","bad");
        [mRaw] mRaw("4889f8");
    } else {
        [mRaw] mRaw("4889c2 4889c7"); [mImm] mImm(1,4097);
        [mMark] mMark("io_more"); [mRaw] mRaw("ac aa 84c0"); [mRip] mRip("je","io_copied");
        [mRaw] mRaw("ffc9"); [mRip] mRip("jne","io_more"); [mRip] mRip("jmp","bad");
        [mMark] mMark("io_copied"); [mRaw] mRaw("4889d0");
    }
    [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],1));
    [mParseNumber,mWindows] mParseNumber(mWindows[0],"bad");
    [mWindows,mFlags] if (mWindows[0] && mFlags[9]) {
        [mParseNumber] mParseNumber(0,"bad");
    }

    // Print signed results from 24 bytes of temporary stack space.
    [mMark] mMark("io_decimal"); [mRaw] mRaw("4889e6 4883ec18 4989c0"); [mImm] mImm(1,10);
    [mRip] mRip("test rax jns","io_print"); [mRaw] mRaw("48f7d8");
    [mMark] mMark("io_print"); [mRaw] mRaw("31d2 48f7f1 80c230 48ffce 8816 4885c0"); [mRip] mRip("jne","io_print");
    [mRaw] mRaw("4d85c0"); [mRip] mRip("jns","io_copy"); [mRaw] mRaw("48ffce c6062d");
    [mMark] mMark("io_copy"); [mRaw] mRaw("488d4c2418 4829f1 4c89fa 4829fa 4839d1"); [mRip] mRip("ja","bad");
    [mRaw] mRaw("f3a4 4883c418 c3");
    [mReal] if (mReal[0]) { [mRealText] mRealText(); }
    [mStrings] return mStrings();
}
