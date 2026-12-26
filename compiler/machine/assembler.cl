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

// AMD64 code labels include the current image bias.
unverified proc mMark(label) uses [mDefine,mPos,mBias,mSymbols] {
    [mDefine,label,mPos,mBias,mSymbols] return mDefine(mSymbols[label,1],4*(mPos[0]+mBias[0])+1);
}

unverified proc mAlias(name,label) uses [mSymbols,mDefine,mError] {
    [label,mSymbols] if (label<0 || label>=262144 || mSymbols[label]%4!=2) { [mError] return mError("invalid BSS alias"); }
    [mDefine,name,mSymbols,label] return mDefine(mSymbols[name,1],mSymbols[label]);
}

unverified proc mBss(nbytes) uses [mReserve,mZero,mFresh,mDefine,mError,mNext,mSymbols] {
    [mReserve,mZero,nbytes] var base = mReserve(mZero,nbytes);
    [base] if (base<0) { [mError] return mError("invalid BSS size"); }
    [mFresh,mNext] var id = mFresh(mNext);
    [mDefine,id,base,mSymbols] mDefine(mSymbols[id,1],base*4+2);
    [id] return id;
}

unverified proc mLit(text) uses [mLiteral,mValues,mValueCount,mDataBytes,mDefine,mFresh,len,mError,mNext,mSymbols] {
    [mLiteral,text] if (mLiteral[text]) { [mLiteral,text] return mLiteral[text]; }
    [len,text] var n = len(text)+1;
    [n,mDataBytes] if (n>2097152-mDataBytes[0]) { [mError] return mError("literal data too large"); }
    [mFresh,mNext] var id = mFresh(mNext);
    [mDefine,id,mDataBytes,mSymbols] mDefine(mSymbols[id,1],4*mDataBytes[0]+3);
    [mDataBytes,n] mDataBytes[0] = mDataBytes[0]+n;
    [mLiteral,text,id] mLiteral[text] = id;
    [mValues,mValueCount,text] mValues[mValueCount[0]] = text;
    [mValueCount] mValueCount[0] = mValueCount[0]+1;
    [id] return id;
}
