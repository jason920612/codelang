// Reserve exactly one anonymous label. The endpoint is a valid cursor,
// but cannot be handed out as an ID. Lower numbers belong to named labels.
intent MachineFresh(nextLabel[1]:80000..262144) -> 80000..262143 {
    uses [];
    requires nextLabel[0]<262144;
    updates nextLabel[0] = nextLabel[0]+1;
    ensures result == nextLabel[0];
}
proc mFresh implements MachineFresh {
    [nextLabel] var id = nextLabel[0];
    [nextLabel,id] nextLabel[0] = id+1;
    [id] return id;
}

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
