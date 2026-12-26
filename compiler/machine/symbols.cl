// A literal occupies its bytes and the final NUL. Return its tagged
// binding before advancing both cursors. Failure preserves both.
intent MacLiteral(cursorCell[1]:0..2097152, used[1]:0..65536, n:0..2097152) -> -1..8388607 {
    uses [];
    requires used[0]<65536;
    updates used[0] = n<2097152-cursorCell[0] ? used[0]+1 : used[0];
    updates cursorCell[0] = n<2097152-cursorCell[0] ? cursorCell[0]+n+1 : cursorCell[0];
    ensures result == (n<2097152-cursorCell[0] ? 4*cursorCell[0]+3 : -1);
}
proc macLiteral implements MacLiteral {
    [cursorCell] var start = cursorCell[0];
    [n,start] var fits:0..1 = n<2097152-start ? 1 : 0;
    [used,fits] used[0] = used[0]+fits;
    [cursorCell,start,n,fits] cursorCell[0] = fits==1 ? start+n+1 : start;
    [fits,start] return fits==1 ? 4*start+3 : -1;
}

// Labels below 80000 are reserved for interned names and front-end IDs.
unverified proc mFresh() uses [mNext,mError] {
    [mNext] var id = mNext[0];
    [id] if (id<80000 || id>=262144) { [mError] return mError("label limit"); }
    [mNext,id] mNext[0] = id+1;
    [id] return id;
}

// Mach-O code offsets are relative to the beginning of the image.
unverified proc mMark(label) uses [mDefine,mPos,mSymbols] {
    [mDefine,label,mPos,mSymbols] return mDefine(mSymbols[label,1],4*mPos[0]+1);
}

unverified proc mAlias(name,label) uses [mSymbols,mDefine,mError] {
    [label,mSymbols] if (mSymbols[label]%4!=2) { [mError] return mError("invalid BSS alias"); }
    [mDefine,name,mSymbols,label] return mDefine(mSymbols[name,1],mSymbols[label]);
}

unverified proc mBss(nbytes) uses [mReserve,mZero,mFresh,mDefine,mError,mSymbols] {
    [mReserve,mZero,nbytes] var base = mReserve(mZero,nbytes);
    [base] if (base<0) { [mError] return mError("invalid BSS size"); }
    [mFresh] var id = mFresh();
    [mDefine,id,base,mSymbols] mDefine(mSymbols[id,1],base*4+2);
    [id] return id;
}

unverified proc mLit(text) uses [mLiteral,mValues,mValueCount,mDataBytes,mDefine,mFresh,len,mError,macLiteral,mSymbols] {
    [mLiteral,text] if (mLiteral[text]) { [mLiteral,text] return mLiteral[text]; }
    [macLiteral,mDataBytes,mValueCount,len,text] var binding = macLiteral(mDataBytes,mValueCount,len(text));
    [binding] if (binding<0) { [mError] return mError("literal data too large"); }
    [mFresh] var id = mFresh();
    [mDefine,id,binding,mSymbols] mDefine(mSymbols[id,1],binding);
    [mLiteral,text,id] mLiteral[text] = id;
    [mValues,mValueCount,text] mValues[mValueCount[0]-1] = text;
    [id] return id;
}
