// One output image per invocation. Padding, unused fields and BSS start at
// zero. Each verified header writer receives a cleared array of DWORDs.
buffer mWords[16];
buffer mSizes[7];
buffer mApiNames[11];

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

// The import address table and its lookup copy occupy 96 bytes each.
// Their final slots and the slot at index 9 terminate the two DLL lists.
// For .idata only, RVA = file offset + 4096 - 512.
unverified proc mImports() uses [mApiNames,mPos,mPutWord,mCString,mDword,mError] {
    [mApiNames] mApiNames[0] = "WriteFile";
    [mApiNames] mApiNames[1] = "GetStdHandle";
    [mApiNames] mApiNames[2] = "ExitProcess";
    [mApiNames] mApiNames[3] = "GetCommandLineW";
    [mApiNames] mApiNames[4] = "WideCharToMultiByte";
    [mApiNames] mApiNames[5] = "MultiByteToWideChar";
    [mApiNames] mApiNames[6] = "CreateFileW";
    [mApiNames] mApiNames[7] = "ReadFile";
    [mApiNames] mApiNames[8] = "CloseHandle";
    [mApiNames] mApiNames[10] = "CommandLineToArgvW";
    [mPos] mPos[0] = 764;
    [mPutWord] mPutWord(704,4192);
    [mPutWord] mPutWord(716,4348);
    [mPutWord] mPutWord(720,4096);
    [mCString] mCString("kernel32.dll");
    [] var i = 0;
    [i] while (i<11) {
        [i] if (i==9) {
            [mPutWord] mPutWord(724,4272);
            [mPutWord,mPos] mPutWord(736,3584+mPos[0]);
            [mPutWord] mPutWord(740,4176);
            [mCString] mCString("shell32.dll");
        } else {
            [mPos] mPos[0] = (mPos[0]+1)/2*2;
            [mPutWord,i,mPos] mPutWord(512+8*i,3584+mPos[0]);
            [mPutWord,i,mPos] mPutWord(608+8*i,3584+mPos[0]);
            [mPos] mPos[0] = mPos[0]+2;
            [mCString,mApiNames,i] mCString(mApiNames[i]);
        }
        [i] i = i+1;
    }
    [mPos] mPos[0] = (mPos[0]+3)/4*4;
    [mPos] if (mPos[0]!=956) { [mError] return mError("invalid import layout"); }
    [mDword] mDword(8192);
    [mDword] mDword(12);
    [mDword] return mDword(0);
}

unverified proc mApi(name) uses [mApiNames,mWindows,mPos,mBias,mRaw,mDword,mError] {
    [] var i = 0;
    [i,mApiNames,name] while (i<11 && mApiNames[i]!=name) { [i] i = i+1; }
    [mWindows,name,i] if (!mWindows[0] || !name || i==11) { [mError] return mError("invalid API"); }
    [mRaw] mRaw("ff 15");
    [mDword,i,mPos,mBias] return mDword(4096+8*i-(mPos[0]+mBias[0]+4));
}

unverified proc mPE(codeSize) uses [mPos,mWords,mSizes,mZero,mDataBytes,mPage,mRecord,mError,peLayout,peDos,peCoff,peOptional,peWindows,peDirectories,peAddresses,peSection] {
    [peLayout,mSizes,codeSize,mDataBytes,mZero,mPage] peLayout(mSizes,456,codeSize,mDataBytes[0],mZero[0],mPage[0]);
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
    [peDirectories,mWords] peDirectories(mWords,4288,60,4540,12);
    [mRecord] mRecord(16);
    [peAddresses,mWords] peAddresses(mWords,4096,96);
    [mRecord] mRecord(16);
    [peSection,mWords] peSection(mWords[0,10],0,456,4096,512,512);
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

unverified proc mLink() uses [mNext,mWindows,mPos,mDataBytes,mPage,mValues,mValueCount,mCString,mPatch,mPE,mELF,mError,dataPage] {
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
    [total] return total;
}
