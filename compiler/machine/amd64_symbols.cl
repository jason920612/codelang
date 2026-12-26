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

// Only an unresolved symbol may be bound. Tag 1 denotes code, 2 denotes
// BSS and 3 denotes data. Every offset must fit in 31 bits.
intent MachineDefine<i64>(cell[1]:0..8589934591, binding:1..8589934591) -> 0..0 {
    uses [];
    requires cell[0]==0 && binding%4!=0;
    updates cell[0] = binding;
    ensures result == 0;
}
proc mDefine implements MachineDefine {
    [cell,binding] cell[0] = binding;
    [] return 0;
}

// The remainder determines how much of the seven-byte padding is unused.
intent MachineAlignment<i64>(prior:0..2147483647, rounded:0..2147483648, tail:0..7) -> 1..1 {
    uses [];
    requires rounded+tail==prior+7;
    ensures result==1 && rounded>=prior && rounded<prior+8;
}
proc mAlignment implements MachineAlignment {
    [rounded,prior] assert rounded>=prior && rounded<prior+8;
    [] return 1;
}

// Round the next free byte up to an eight-byte boundary. On failure
// keep the cursor unchanged. The largest end offset is INT32_MAX.
intent MachineReserve<i64>(pool[1]:0..2147483647, nbytes:1..2147483647) -> -1..2147483646 {
    uses [MachineAlignment];
    updates pool[0] = (pool[0]+7)/8*8+nbytes<=2147483647 ?
        (pool[0]+7)/8*8+nbytes : pool[0];
    ensures result == ((pool[0]+7)/8*8+nbytes<=2147483647 ? (pool[0]+7)/8*8 : -1)
        && (result== -1 || result%8==0);
}
proc mReserve implements MachineReserve {
    [pool] var base = (pool[0]+7)/8*8;
    [mAlignment,pool,base] assert mAlignment(pool[0],base,(pool[0]+7)%8)==1;
    [base] assert base%8==0;
    [base,nbytes] var fits:0..1 = base<=2147483647-nbytes ? 1 : 0;
    [pool,base,nbytes,fits] pool[0] = fits==1 ? base+nbytes : pool[0];
    [fits,base] return fits==1 ? base : -1;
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
