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
