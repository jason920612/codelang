// Each fixup occupies four bytes in the image and one packed record here.
unverified proc mRel(label) uses [mPos,mRefs,mRefCount,mError] {
    [mPos] var p = mPos[0];
    [label,p] if (label<0 || label>=262144 || p>2097148) { [mError] return mError("invalid displacement"); }
    [mRefs,mRefCount,p,label] mRefs[mRefCount[0]] = p*262144+label;
    [mRefCount] mRefCount[0] = mRefCount[0]+1;
    [mPos,p] mPos[0] = p+4;
    [] return 0;
}

unverified proc mPatch() uses [mRefs,mRefCount,mSymbols,mPage,mDataBytes,mBias,mPutWord,mError] {
    [] var i = 0;
    [i,mRefCount] while (i<mRefCount[0]) {
        [mRefs,i] var ref = mRefs[i];
        [ref] var p = ref/262144;
        [mSymbols,ref] var sym = mSymbols[ref%262144];
        [sym] if (!sym) { [mError] return mError("unresolved label"); }
        [sym,mPage,mDataBytes] var base = sym%4==1 ? 0 : mPage[0]+(sym%4==2 ? mDataBytes[0] : 0);
        [base,sym,p,mBias] var deltaBytes = base+sym/4-(p+mBias[0]+4);
        [deltaBytes] if (deltaBytes< -2147483648 || deltaBytes>2147483647) { [mError] return mError("displacement out of range"); }
        [mPutWord,p,deltaBytes] mPutWord(p,deltaBytes);
        [i] i = i+1;
    }
    [] return 0;
}
