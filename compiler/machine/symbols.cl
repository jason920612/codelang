// Labels below 80000 are reserved for interned names and front-end IDs.
unverified proc mFresh() uses [mNext,mError] {
    [mNext] var id = mNext[0];
    [id] if (id<80000 || id>=262144) { [mError] return mError("label limit"); }
    [mNext,id] mNext[0] = id+1;
    [id] return id;
}

// Low two bits: 1 = code RVA, 2 = BSS offset, 3 = data offset.
// Zero is reserved for unresolved symbols, including forward references.
unverified proc mDefine(label,binding) uses [mSymbols,mError] {
    [label,mSymbols] if (label<0 || label>=262144 || mSymbols[label]) { [mError] return mError("invalid or duplicate label"); }
    [mSymbols,label,binding] mSymbols[label] = binding;
    [] return 0;
}

unverified proc mMark(label) uses [mDefine,mPos,mBias] {
    [mDefine,label,mPos,mBias] return mDefine(label,4*(mPos[0]+mBias[0])+1);
}

unverified proc mAlias(name,label) uses [mSymbols,mDefine,mError] {
    [label,mSymbols] if (label<0 || label>=262144 || mSymbols[label]%4!=2) { [mError] return mError("invalid BSS alias"); }
    [mDefine,name,mSymbols,label] return mDefine(name,mSymbols[label]);
}

unverified proc mBss(nbytes) uses [mZero,mFresh,mDefine,mError] {
    [mZero] var base = (mZero[0]+7)/8*8;
    [base,nbytes] if (nbytes<=0 || nbytes>2147483647-base) { [mError] return mError("invalid BSS size"); }
    [mFresh] var id = mFresh();
    [mDefine,id,base] mDefine(id,base*4+2);
    [mZero,base,nbytes] mZero[0] = base+nbytes;
    [id] return id;
}

unverified proc mLit(text) uses [mLiteral,mValues,mValueCount,mDataBytes,mDefine,mFresh,len,mError] {
    [mLiteral,text] if (mLiteral[text]) { [mLiteral,text] return mLiteral[text]; }
    [len,text] var n = len(text)+1;
    [n,mDataBytes] if (n>2097152-mDataBytes[0]) { [mError] return mError("literal data too large"); }
    [mFresh] var id = mFresh();
    [mDefine,id,mDataBytes] mDefine(id,4*mDataBytes[0]+3);
    [mDataBytes,n] mDataBytes[0] = mDataBytes[0]+n;
    [mLiteral,text,id] mLiteral[text] = id;
    [mValues,mValueCount,text] mValues[mValueCount[0]] = text;
    [mValueCount] mValueCount[0] = mValueCount[0]+1;
    [id] return id;
}
