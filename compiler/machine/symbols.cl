// A literal occupies its bytes and the final NUL. Return the previous
// value index on success. Write its tagged binding and advance both
// cursors. Failure preserves both and returns -1.
intent MacLiteral(cursorCell[1]:0..2097152, used[1]:0..65536, n:0..2097152, symbol[1]:0..8388607) -> -1..65535 {
    uses [];
    requires used[0]<65536 && symbol[0]==0;
    updates symbol[0] = n<2097152-cursorCell[0] ? 4*cursorCell[0]+3 : 0;
    updates used[0] = n<2097152-cursorCell[0] ? used[0]+1 : used[0];
    updates cursorCell[0] = n<2097152-cursorCell[0] ? cursorCell[0]+n+1 : cursorCell[0];
    ensures result == (n<2097152-cursorCell[0] ? used[0] : -1);
}
proc macLiteral implements MacLiteral {
    [cursorCell] var start = cursorCell[0];
    [n,start] var fits:0..1 = n<2097152-start ? 1 : 0;
    [symbol,fits,start] symbol[0] = fits==1 ? 4*start+3 : 0;
    [used] var index = used[0];
    [used,index,fits] used[0] = index+fits;
    [cursorCell,start,n,fits] cursorCell[0] = fits==1 ? start+n+1 : start;
    [fits,index] return fits==1 ? index : -1;
}

// A code definition binds the aligned cursor. A BSS definition instead
// reserves a word or larger block. Named regions use an existing ID,
// while a fresh BSS ID advances the anonymous label cursor exactly once.
intent MacDefine<i64>(cell[1]:0..8589934591, position[2]:0..2097152, pool[1]:0..2147483647,
                      nextLabel[1]:80000..262144, label:1..262143, kind:-2147483647..-1) -> 0..262143 {
    uses [MachineDefine,MachineReserve];
    requires cell[0]==0 && position[0]%4==0 &&
        (kind== -1 ? label<nextLabel[0] :
            kind<= -8 && (label<80000 || label==nextLabel[0]) && pool[0]<=2147483640 && (pool[0]+7)/8*8+(0-kind)<=2147483647);
    updates cell[0] = kind== -1 ? 4*position[0]+1 : 4*((pool[0]+7)/8*8)+2;
    updates pool[0] = kind== -1 ? pool[0] : (pool[0]+7)/8*8+(0-kind);
    updates nextLabel[0] = label==nextLabel[0] ? nextLabel[0]+1 : nextLabel[0];
    ensures result == (kind== -1 ? 0 : label);
}
proc macDefine implements MacDefine {
    [pool] var offset = (pool[0]+7)/8*8;
    [kind,position,offset] var binding = kind== -1 ? 4*position[0]+1 : 4*offset+2;
    [mDefine,cell,binding] var status = mDefine(cell,binding);
    [nextLabel,label] nextLabel[0] = label==nextLabel[0] ? nextLabel[0]+1 : nextLabel[0];
    [kind] if (kind== -1) { [pool] pool[0] = pool[0]; [status] return status; }
    [pool,kind,mReserve] var base = mReserve(pool,0-kind);
    [base,offset] assert base==offset;
    [label] return label;
}

unverified proc mLit(text) uses [mLiteral,mValues,mValueCount,mDataBytes,mFresh,mNext,len,failAt,macLiteral,mSymbols] {
    [mLiteral,text] if (mLiteral[text]) { [mLiteral,text] return mLiteral[text]; }
    [mFresh,mNext] var id = mFresh(mNext);
    [macLiteral,mDataBytes,mValueCount,len,text,mSymbols,id] var index =
        macLiteral(mDataBytes,mValueCount,len(text),mSymbols[id,1]);
    [index] if (index<0) { [failAt] return failAt(0,"macos-arm64","literal data too large"); }
    [mLiteral,text,id] mLiteral[text] = id;
    [mValues,index,text] mValues[index] = text;
    [id] return id;
}
