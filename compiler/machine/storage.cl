// Normalize before extracting bytes. In particular this never negates INT64_MIN.
intent MachineWord<i64>(x:-9223372036854775808..9223372036854775807) -> 0..4294967295 {
    uses [];
    ensures result == (x%4294967296+4294967296)%4294967296;
}
fn mWord implements MachineWord {
    return [x] = (x%4294967296+4294967296)%4294967296;
}

// One image per invocation. The two banks hold one byte per cell.
buffer mImage[1048576];
buffer mImage2[1048576];
buffer mPos[1];
buffer mBias[1];
buffer mNext[1];
buffer mSymbols[262144];
buffer mRefs[524288];
buffer mRefCount[1];
buffer mZero[1];
buffer mLiteral[65536];
buffer mValues[65536];
buffer mValueCount[1];
buffer mDataBytes[1];
buffer mPage[1];

unverified proc mByte(x) uses [mPos,mImage,mImage2,mError] {
    [mPos] var p = mPos[0];
    [x,p] if (x<0 || x>255 || p<0 || p>=2097152) { [mError] return mError("invalid byte or image too large"); }
    [p] if (p<1048576) { [mImage,p,x] mImage[p] = x; }
    else { [mImage2,p,x] mImage2[p-1048576] = x; }
    [mPos,p] mPos[0] = p+1;
    [] return 0;
}

unverified proc mDword(x) uses [mWord,mByte] {
    [mWord,x] var v = mWord(x);
    [mByte,v] mByte(v%256);
    [mByte,v] mByte(v/256%256);
    [mByte,v] mByte(v/65536%256);
    [mByte,v] return mByte(v/16777216);
}
