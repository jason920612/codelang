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

// Round the next free byte up to an eight-byte boundary. Publish the
// label, aligned binding and new cursor together. On exhaustion the
// selector returns -1 and does not consume a label or any bytes.
intent MachineReserve<i64>(pool[1]:0..2147483647, cursorCell[1]:80000..262144,
                           symbolCell[1]:0..8589934591, nbytes:1..2147483647) -> -1..262143 {
    uses [MachineAlignment,MachineFresh,MachineDefine];
    requires cursorCell[0]<262144 && symbolCell[0]==0;
    updates pool[0] = (pool[0]+7)/8*8+nbytes<=2147483647 ? (pool[0]+7)/8*8+nbytes : pool[0];
    updates cursorCell[0] = (pool[0]+7)/8*8+nbytes<=2147483647 ? cursorCell[0]+1 : cursorCell[0];
    updates symbolCell[0] = (pool[0]+7)/8*8+nbytes<=2147483647 ? (pool[0]+7)/8*8*4+2 : 0;
    ensures result==((pool[0]+7)/8*8+nbytes<=2147483647 ? cursorCell[0] : -1);
}
proc mReserve implements MachineReserve {
    [pool] var base = (pool[0]+7)/8*8;
    [mAlignment,pool,base] assert mAlignment(pool[0],base,(pool[0]+7)%8)==1;
    [base] assert base%8==0;
    [base,nbytes] if (base>2147483647-nbytes) {
        [pool] pool[0] = pool[0];
        [cursorCell] cursorCell[0] = cursorCell[0];
        [symbolCell] symbolCell[0] = 0;
        [] return -1;
    }
    [base,nbytes,pool] pool[0] = base+nbytes;
    [mFresh,cursorCell] var id = mFresh(cursorCell);
    [mDefine,symbolCell,base] var ok = mDefine(symbolCell,base*4+2);
    [id] return id;
}

// Keep the text lookup, output order, data cursor and label binding
// consistent. Length includes the terminating NUL even for empty text.
intent MachineInsertText<i64>(lookup[1]:0..262143, valueCell[1]:0..65535,
    items[1]:0..65536, dataBytes[1]:0..2097152, cursorCell[1]:80000..262144,
    symbolCell[1]:0..8589934591, key:0..65535, bytes:1..4097) -> 80000..262143 {
    uses [MachineFresh,MachineDefine];
    requires lookup[0]==0 && items[0]<65536 && dataBytes[0]+bytes<=2097152 &&
        cursorCell[0]<262144 && symbolCell[0]==0;
    updates lookup[0] = cursorCell[0];
    updates valueCell[0] = key;
    updates items[0] = items[0]+1;
    updates dataBytes[0] = dataBytes[0]+bytes;
    updates cursorCell[0] = cursorCell[0]+1;
    updates symbolCell[0] = dataBytes[0]*4+3;
    ensures result==cursorCell[0];
}
proc mInsertText implements MachineInsertText {
    [mFresh,cursorCell] var id = mFresh(cursorCell);
    [mDefine,symbolCell,dataBytes] var ok = mDefine(symbolCell,dataBytes[0]*4+3);
    [lookup,id] lookup[0] = id;
    [valueCell,key] valueCell[0] = key;
    [items] items[0] = items[0]+1;
    [dataBytes,bytes] dataBytes[0] = dataBytes[0]+bytes;
    [id] return id;
}

unverified proc mMark(label) uses [mDefine,mPos,mBias,mSymbols] {
    [mDefine,label,mPos,mBias,mSymbols] return mDefine(mSymbols[label,1],4*(mPos[0]+mBias[0])+1);
}

unverified proc mAlias(name,label) uses [mSymbols,mDefine,mError] {
    [label,mSymbols] if (label<0 || label>=262144 || mSymbols[label]%4!=2) { [mError] return mError("invalid BSS alias"); }
    [mDefine,name,mSymbols,label] return mDefine(mSymbols[name,1],mSymbols[label]);
}

unverified proc mBss(nbytes) uses [mReserve,mZero,mNext,mSymbols,mError] {
    [mReserve,mZero,mNext,mSymbols,nbytes] var id = mReserve(mZero,mNext,mSymbols[mNext[0],1],nbytes);
    [id,mError] return id<0 ? mError("invalid BSS size") : id;
}

unverified proc mLit(text) uses [mLiteral,mValues,mValueCount,mDataBytes,mInsertText,len,mError,mNext,mSymbols] {
    [mLiteral,text] if (mLiteral[text]) { [mLiteral,text] return mLiteral[text]; }
    [len,text] var n = len(text)+1;
    [n,mDataBytes] if (n>2097152-mDataBytes[0]) { [mError] return mError("literal data too large"); }
    [mInsertText,mLiteral,text,mValues,mValueCount,mDataBytes,mNext,mSymbols,n] return mInsertText(
        mLiteral[text,1],mValues[mValueCount[0],1],mValueCount,mDataBytes,mNext,mSymbols[mNext[0],1],text,n);
}
