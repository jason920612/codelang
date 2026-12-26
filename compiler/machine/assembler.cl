unverified proc mPutWord(p,x) uses [mPos,mDword] {
    [mPos] var saved = mPos[0];
    [mPos,p] mPos[0] = p;
    [mDword,x] mDword(x);
    [mPos,saved] mPos[0] = saved;
    [] return 0;
}

unverified proc mRaw(hex) uses [byte,len,mByte,mError] {
    [] var i = 0;
    [] var half = -1;
    [len,hex] var n = len(hex);
    [i,n] while (i<n) {
        [byte,hex,i] var c = byte(hex,i);
        [c] if (c!=32 && (c<9 || c>13)) {
            [c] var d = c>=48 && c<=57 ? c-48 : (c>=97 && c<=102 ? c-87 : -1);
            [d] if (d<0) { [mError] return mError("invalid hex"); }
            [half] if (half<0) { [d] half = d; }
            else { [mByte,half,d] mByte(16*half+d); [] half = -1; }
        }
        [i] i = i+1;
    }
    [half] if (half>=0) { [mError] return mError("incomplete hex"); }
    [] return 0;
}

unverified proc mImm(reg,value) uses [regBytes,mByte,mWord,mDword] {
    [regBytes,reg] var regRow = regBytes(reg);
    [mByte,regRow] mByte(regRow/4294967296%256);
    [value] if (value>=-2147483648 && value<=2147483647) {
        [mByte] mByte(199);
        [mByte,regRow] mByte(regRow/16777216%256);
        [mDword,value] return mDword(value);
    }
    [mByte,regRow] mByte(regRow/65536%256);
    [mDword,value] mDword(value);
    [mDword,value,mWord] return mDword((value-mWord(value))/4294967296);
}

unverified proc mRR(opcode,dst,src) uses [pairBytes,mByte] {
    [pairBytes,dst,src] var pair = pairBytes(dst,src);
    [mByte,pair] mByte(pair/256);
    [mByte,opcode] mByte(opcode);
    [mByte,pair] return mByte(pair%256);
}

unverified proc mRip(opcode,reg,label) uses [regBytes,mByte,mRel,mPos,mRefCount,mRefs] {
    [regBytes,reg] var pair = regBytes(reg)/1099511627776;
    [mByte,pair] mByte(pair/256);
    [mByte,opcode] mByte(opcode);
    [mByte,pair] mByte(pair%256);
    [mRel,label,mPos,mRefCount,mRefs] return mRel(mPos,mRefCount,mRefs[mRefCount[0],1],label);
}

unverified proc mPush(reg) uses [stackPrefix,regBytes,mByte] {
    [stackPrefix,reg] var prefix = stackPrefix(reg);
    [prefix] if (prefix) { [mByte,prefix] mByte(prefix); }
    [mByte,regBytes,reg] return mByte(regBytes(reg)/256%256);
}

unverified proc mPop(reg) uses [stackPrefix,regBytes,mByte] {
    [stackPrefix,reg] var prefix = stackPrefix(reg);
    [prefix] if (prefix) { [mByte,prefix] mByte(prefix); }
    [mByte,regBytes,reg] return mByte(regBytes(reg)%256);
}

unverified proc mBool(cc) uses [mByte,conditionBytes,mRaw] {
    [mByte] mByte(15);
    [mByte,conditionBytes,cc] mByte(conditionBytes(cc)%256);
    [mRaw] return mRaw("c0 0f b6 c0");
}

unverified proc mIf(cc,label) uses [mByte,conditionBytes,mRel,mPos,mRefCount,mRefs] {
    [mByte] mByte(15);
    [mByte,conditionBytes,cc] mByte(conditionBytes(cc)/256);
    [mRel,label,mPos,mRefCount,mRefs] return mRel(mPos,mRefCount,mRefs[mRefCount[0],1],label);
}

unverified proc mJump(label) uses [mByte,mRel,mPos,mRefCount,mRefs] {
    [mByte] mByte(233);
    [mRel,label,mPos,mRefCount,mRefs] return mRel(mPos,mRefCount,mRefs[mRefCount[0],1],label);
}

unverified proc mCall(label) uses [mByte,mRel,mPos,mRefCount,mRefs] {
    [mByte] mByte(232);
    [mRel,label,mPos,mRefCount,mRefs] return mRel(mPos,mRefCount,mRefs[mRefCount[0],1],label);
}
