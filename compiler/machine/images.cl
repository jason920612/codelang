// The IAT and ILT each end both DLL lists with a zero entry. Reading
// lines needs one more kernel32 import and a 16-byte hint/name record.
// The three import descriptors occupy 60 bytes. The last 12 bytes
// of the section contain the base-relocation block.
intent MachineImports(fields[5]: 0..1024, extra: 0..1) -> 0..0 {
    uses [];
    updates fields[0] = 8 * (12 + extra);
    updates fields[1] = 512 + 16 * (12 + extra);
    updates fields[2] = 512 + 16 * (12 + extra) + 60;
    updates fields[3] = 512 + 16 * (12 + extra) + 60 + 192 + 16 * extra;
    updates fields[4] = 16 * (12 + extra) + 60 + 192 + 16 * extra + 12;
    ensures result == 0;
}
proc mImportLayout implements MachineImports {
    [extra] var table: 96..104 = 96 + 8 * extra;
    [fields,table] fields[0] = table;
    [fields,table] fields[1] = 512 + 2 * table;
    [fields,table] fields[2] = 572 + 2 * table;
    [fields,extra] fields[3] = 956 + 32 * extra;
    [fields,extra] fields[4] = 456 + 32 * extra;
    [] return 0;
}

// With the two memory imports the lookup tables are omitted and each
// descriptor binds through its address table. The second kernel32 group
// follows shell32, so every slot of the default layout keeps its place.
// Four descriptors occupy 80 bytes. The names grow by 32 bytes.
intent MachineHeapImports(fields[5]: 0..1024, extra: 0..1) -> 0..0 {
    uses [];
    updates fields[0] = 8 * (15 + extra);
    updates fields[1] = 512 + 8 * (15 + extra);
    updates fields[2] = 512 + 8 * (15 + extra) + 80;
    updates fields[3] = 512 + 8 * (15 + extra) + 80 + 224 + 16 * extra;
    updates fields[4] = 8 * (15 + extra) + 80 + 224 + 16 * extra + 12;
    ensures result == 0;
}
proc mHeapImportLayout implements MachineHeapImports {
    [extra] var table: 120..128 = 120 + 8 * extra;
    [fields,table] fields[0] = table;
    [fields,table] fields[1] = 512 + table;
    [fields,table] fields[2] = 592 + table;
    [fields,extra] fields[3] = 936 + 24 * extra;
    [fields,extra] fields[4] = 436 + 24 * extra;
    [] return 0;
}

// One output image per round. Padding, unused fields and BSS start at
// zero. Each verified header writer receives a cleared array of DWORDs.
buffer mWords[16];
buffer mSizes[7];
buffer mApiNames[16];
buffer mImportSizes[5];

unverified proc mRecord(n) uses [mWords,mDword] {
    [] var i = 0;
    [i,n] while (i<n) {
        [mDword,mWords,i] mDword(mWords[i]);
        [mWords,i] mWords[i] = 0;
        [i] i = i+1;
    }
    [] return 0;
}

unverified proc mCString(s) uses [byte,len,mByte] {
    [len,s] var n = len(s);
    [] var i = 0;
    [i,n] while (i<n) {
        [mByte,byte,s,i] mByte(byte(s,i));
        [i] i = i+1;
    }
    [mByte] return mByte(0);
}

// For .idata only, RVA = file offset + 4096 - 512.
unverified proc mImports() uses [mFlags,bufIndex,mImportLayout,mImportSizes,mApiNames,mPos,mPutWord,mCString,mDword,mError] {
    [mFlags,bufIndex] var extra = mFlags[9] || mFlags[3] && bufIndex["mNextOutput"];
    [mImportLayout,mImportSizes,extra] mImportLayout(mImportSizes,extra);
    [mImportSizes] var tableBytes = mImportSizes[0];
    [mImportSizes] var descriptors = mImportSizes[1];
    [mApiNames] mApiNames[0] = "WriteFile";
    [mApiNames] mApiNames[1] = "GetStdHandle";
    [mApiNames] mApiNames[2] = "ExitProcess";
    [mApiNames] mApiNames[3] = "GetCommandLineW";
    [mApiNames] mApiNames[4] = "WideCharToMultiByte";
    [mApiNames] mApiNames[5] = "MultiByteToWideChar";
    [mApiNames] mApiNames[6] = "CreateFileW";
    [mApiNames] mApiNames[7] = "ReadFile";
    [mApiNames] mApiNames[8] = "CloseHandle";
    [extra] if (extra) { [mApiNames] mApiNames[9] = "GetLastError"; }
    [mApiNames,extra] mApiNames[10+extra] = "CommandLineToArgvW";
    [mPos,mImportSizes] mPos[0] = mImportSizes[2];
    [mPutWord,descriptors,tableBytes] mPutWord(descriptors,4096+tableBytes);
    [mPutWord,descriptors,mPos] mPutWord(descriptors+12,3584+mPos[0]);
    [mPutWord,descriptors] mPutWord(descriptors+16,4096);
    [mCString] mCString("kernel32.dll");
    [] var i = 0;
    [i,extra] while (i<11+extra) {
        [i,extra] if (i==9+extra) {
            [tableBytes] var shell = 4096+tableBytes-16;
            [mPutWord,descriptors,shell,tableBytes] mPutWord(descriptors+20,shell+tableBytes);
            [mPutWord,descriptors,mPos] mPutWord(descriptors+32,3584+mPos[0]);
            [mPutWord,descriptors,shell] mPutWord(descriptors+36,shell);
            [mCString] mCString("shell32.dll");
        } else {
            [mPos] mPos[0] = (mPos[0]+1)/2*2;
            [mPutWord,i,mPos] mPutWord(512+8*i,3584+mPos[0]);
            [mPutWord,i,mPos,tableBytes] mPutWord(512+tableBytes+8*i,3584+mPos[0]);
            [mPos] mPos[0] = mPos[0]+2;
            [mCString,mApiNames,i] mCString(mApiNames[i]);
        }
        [i] i = i+1;
    }
    [mPos] mPos[0] = (mPos[0]+3)/4*4;
    [mPos,mImportSizes] if (mPos[0]!=mImportSizes[3]) { [mError] return mError("invalid import layout"); }
    [mDword] mDword(8192);
    [mDword] mDword(12);
    [mDword] return mDword(0);
}

// Replace the default import section at link time. Addresses already
// emitted for the first twelve or thirteen slots remain valid.
unverified proc mHeapImports() uses [mHeapImportLayout,mImportSizes,mApiNames,mPos,mByte,mPutWord,mCString,mDword,mError] {
    [mImportSizes] var extra = mImportSizes[0]==104;
    [mPos] var saved = mPos[0];
    [mPos] mPos[0] = 512;
    [mPos] while (mPos[0]<1024) { [mByte] mByte(0); }
    [mHeapImportLayout,mImportSizes,extra] mHeapImportLayout(mImportSizes,extra);
    [mImportSizes] var descriptors = mImportSizes[1];
    [mApiNames,extra] mApiNames[12+extra] = "VirtualAlloc";
    [mApiNames,extra] mApiNames[13+extra] = "VirtualFree";
    [mPos,mImportSizes] mPos[0] = mImportSizes[2];
    [mPutWord,descriptors,mPos] mPutWord(descriptors+12,3584+mPos[0]);
    [mPutWord,descriptors] mPutWord(descriptors+16,4096);
    [mPutWord,descriptors,mPos] mPutWord(descriptors+52,3584+mPos[0]);
    [mPutWord,descriptors,extra] mPutWord(descriptors+56,4096+8*(12+extra));
    [mCString] mCString("kernel32.dll");
    [] var i = 0;
    [i,extra] while (i<14+extra) {
        [i,extra] if (i==9+extra) {
            [mPutWord,descriptors,mPos] mPutWord(descriptors+32,3584+mPos[0]);
            [mPutWord,descriptors,extra] mPutWord(descriptors+36,4096+8*(10+extra));
            [mCString] mCString("shell32.dll");
        } else {
            [i,extra] if (i!=11+extra) {
                [mPos] mPos[0] = (mPos[0]+1)/2*2;
                [mPutWord,i,mPos] mPutWord(512+8*i,3584+mPos[0]);
                [mPos] mPos[0] = mPos[0]+2;
                [mCString,mApiNames,i] mCString(mApiNames[i]);
            }
        }
        [i] i = i+1;
    }
    [mPos] mPos[0] = (mPos[0]+3)/4*4;
    [mPos,mImportSizes] if (mPos[0]!=mImportSizes[3]) { [mError] return mError("invalid heap import layout"); }
    [mDword] mDword(8192);
    [mDword] mDword(12);
    [mDword] mDword(0);
    [mPos,saved] mPos[0] = saved;
    [] return 0;
}

unverified proc mApi(name) uses [mApiNames,mWindows,mPos,mBias,mRaw,mDword,mError] {
    [] var i = 0;
    [i,mApiNames,name] while (i<16 && mApiNames[i]!=name) { [i] i = i+1; }
    [mWindows,name,i] if (!mWindows[0] || !name || i==16) { [mError] return mError("invalid API"); }
    [mRaw] mRaw("ff 15");
    [mDword,i,mPos,mBias] return mDword(4096+8*i-(mPos[0]+mBias[0]+4));
}

unverified proc mPE(codeSize) uses [mImportSizes,mPos,mWords,mSizes,mZero,mDataBytes,mPage,mRecord,mError,peLayout,peDos,peCoff,peOptional,peWindows,peDirectories,peAddresses,peSection] {
    [peLayout,mSizes,codeSize,mDataBytes,mZero,mPage,mImportSizes] peLayout(mSizes,mImportSizes[4],codeSize,mDataBytes[0],mZero[0],mPage[0]);
    [mSizes] if (mSizes[5]>2147483647 || mSizes[0]!=512 || mSizes[6]!=512) { [mError] return mError("invalid PE layout"); }
    [mPos] mPos[0] = 0;
    [peDos,mWords] peDos(mWords);
    [mRecord] mRecord(16);
    [peCoff,mWords,mSizes] peCoff(mWords[0,6],mSizes[4]);
    [mRecord] mRecord(6);
    [peOptional,mWords,mSizes,mZero] peOptional(mWords,mSizes[1],mSizes[3],mZero[0],mSizes[5],mSizes[6]);
    [mRecord] mRecord(16);
    [peWindows,mWords] peWindows(mWords[0,12]);
    [mRecord] mRecord(12);
    [peDirectories,mWords,mImportSizes] peDirectories(mWords,3584+mImportSizes[1],mImportSizes[2]-mImportSizes[1],3584+mImportSizes[3],12);
    [mRecord] mRecord(16);
    [peAddresses,mWords,mImportSizes] peAddresses(mWords,4096,mImportSizes[0]);
    [mRecord] mRecord(16);
    [peSection,mWords,mImportSizes] peSection(mWords[0,10],0,mImportSizes[4],4096,512,512);
    [mRecord] mRecord(10);
    [peSection,mWords,codeSize,mSizes] peSection(mWords[0,10],1,codeSize,8192,mSizes[1],1024);
    [mRecord] mRecord(10);
    [mSizes] if (mSizes[4]) {
        [peSection,mWords,mSizes,mPage] peSection(mWords[0,10],2,mSizes[4],mPage[0],mSizes[2],1024+mSizes[1]);
        [mRecord] mRecord(10);
    }
    [mPos,mSizes] mPos[0] = 1024+mSizes[1];
    [mPos,mSizes] return mPos[0]+mSizes[2];
}

unverified proc mELF(codeSize) uses [mPos,mWords,mZero,mDataBytes,mPage,mRecord,elfHeader,elfHeaderLoad,elfCode,elfData,elfStack] {
    [mDataBytes,mZero] var memory = mDataBytes[0]+mZero[0];
    [memory] var n = memory ? 4 : 3;
    [mPos] mPos[0] = 0;
    [elfHeader,mWords,n] elfHeader(mWords,n);
    [mRecord] mRecord(16);
    [elfHeaderLoad,mWords,n] elfHeaderLoad(mWords[0,14],n);
    [mRecord] mRecord(14);
    [elfCode,mWords,codeSize] elfCode(mWords[0,14],codeSize);
    [mRecord] mRecord(14);
    [memory] if (memory) {
        [elfData,mWords,mPage,mDataBytes,memory] elfData(mWords[0,14],mPage[0],0,mDataBytes[0],memory,0);
        [mRecord] mRecord(14);
    }
    [elfStack,mWords] elfStack(mWords[0,14]);
    [mRecord] mRecord(14);
    [mPos,memory,mPage,codeSize] mPos[0] = memory ? mPage[0] : 4096+codeSize;
    [mPos,mDataBytes] return mPos[0]+mDataBytes[0];
}

unverified proc mLink() uses [mHeapUse,mHeap,incremental,warn,warnNum,emitted,codeHits,mFlags,mInteractive,mSymbols,mZero,mNext,mWindows,mPos,mDataBytes,mPage,mValues,mValueCount,mCString,mPatch,mPE,mELF,mError,dataPage] {
    // The shared assembly pass reserves a final scratch word to mark
    // the reset boundary. The original self ABI has no reset loop.
    [mFlags,mInteractive] if (mFlags[3] && !mInteractive[0]) {
        [mZero,mSymbols] mZero[0] = mSymbols["wipe_end"]/4;
    }
    // The allocator follows the last body, and only when one needs it.
    [mHeapUse] if (mHeapUse[0]) { [mHeap] mHeap(); }
    [mPos,mWindows] var codeSize = mPos[0]-(mWindows[0] ? 1024 : 4096);
    [mNext,codeSize] if (mNext[0]<80000 || codeSize<=0) { [mError] return mError("empty or already linked image"); }
    [mNext] mNext[0] = -1;
    [mDataBytes] mDataBytes[0] = (mDataBytes[0]+7)/8*8;
    [dataPage,mPage,codeSize,mWindows] dataPage(mPage,codeSize,mWindows[0]);
    [mPatch] mPatch();
    [mWindows,mPE,mELF,codeSize] var total = mWindows[0] ? mPE(codeSize) : mELF(codeSize);
    [total] if (total>2097152) { [mError] return mError("image too large"); }
    [] var i = 0;
    [i,mValueCount] while (i<mValueCount[0]) {
        [mCString,mValues,i] mCString(mValues[i]);
        [i] i = i+1;
    }
    [incremental] if (incremental[0]) {
        [warn] warn("native compiled=");
        [warnNum,emitted] warnNum(emitted[0]);
        [warn] warn(" code_hits=");
        [warnNum,codeHits] warnNum(codeHits[0]);
        [warn] warn("\n");
    }
    [total] return total;
}

// Emit code in place at its final file offset. The PE text RVA is 7168
// bytes above that offset. In ELF the two coordinates coincide.
buffer mWindows[1];

unverified proc mError(msg) uses [failAt] {
    [failAt,msg] return failAt(0,"amd64",msg);
}

unverified proc mInit(windows) uses [mNext,mWindows,mImports,mPos,mBias,mError] {
    [mNext,windows] if (mNext[0] || windows<0 || windows>1) { [mError] return mError("invalid initialization"); }
    [mNext] mNext[0] = 80000;
    [mWindows,windows] mWindows[0] = windows;
    [windows] if (windows) { [mImports] mImports(); }
    [mPos,windows] mPos[0] = windows ? 1024 : 4096;
    [mBias,windows] mBias[0] = windows ? 7168 : 0;
    [] return 0;
}
