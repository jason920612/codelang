// A literal occupies its bytes and the final NUL. Return its tagged
// binding before advancing both cursors. Failure preserves both.
intent MacLiteral(cursorCell[1]:0..2097152, used[1]:0..65536, n:0..2097152, symbol[1]:0..8388607) -> -1..8388607 {
    uses [];
    requires used[0]<65536 && symbol[0]==0;
    updates symbol[0] = n<2097152-cursorCell[0] ? 4*cursorCell[0]+3 : 0;
    updates used[0] = n<2097152-cursorCell[0] ? used[0]+1 : used[0];
    updates cursorCell[0] = n<2097152-cursorCell[0] ? cursorCell[0]+n+1 : cursorCell[0];
    ensures result == (n<2097152-cursorCell[0] ? 4*cursorCell[0]+3 : -1);
}
proc macLiteral implements MacLiteral {
    [cursorCell] var start = cursorCell[0];
    [n,start] var fits:0..1 = n<2097152-start ? 1 : 0;
    [symbol,fits,start] symbol[0] = fits==1 ? 4*start+3 : 0;
    [used,fits] used[0] = used[0]+fits;
    [cursorCell,start,n,fits] cursorCell[0] = fits==1 ? start+n+1 : start;
    [fits,start] return fits==1 ? 4*start+3 : -1;
}

// A code label records an instruction-aligned position in the image.
intent MacMark(cell[1]:0..8388609, position:0..2097152) -> 0..0 {
    uses [];
    requires cell[0]==0 && position%4==0;
    updates cell[0] = 4*position+1;
    ensures result == 0;
}
proc macMark implements MacMark {
    [cell,position] cell[0] = 4*position+1;
    [] return 0;
}

// Bind a BSS label and reserve its aligned block together. Named
// buffers and anonymous temporaries share the same allocation rules.
intent MacBss<i64>(pool[1]:0..2147483647, nbytes:1..2147483647,
                   cell[1]:0..8589934591, label:1..262143) -> -1..262143 {
    uses [MachineReserve];
    requires cell[0]==0;
    updates pool[0] = (pool[0]+7)/8*8+nbytes<=2147483647 ?
        (pool[0]+7)/8*8+nbytes : pool[0];
    updates cell[0] = (pool[0]+7)/8*8<=2147483647-nbytes ? 4*((pool[0]+7)/8*8)+2 : 0;
    ensures result == ((pool[0]+7)/8*8+nbytes<=2147483647 ? label : -1);
}
proc macBss implements MacBss {
    [pool] var offset = (pool[0]+7)/8*8;
    [cell,offset,nbytes] cell[0] = offset<=2147483647-nbytes ? 4*offset+2 : 0;
    [mReserve,pool,nbytes] var base = mReserve(pool,nbytes);
    [base,label] return base<0 ? -1 : label;
}

// Zero requests a fresh label. Bind named regions directly.
unverified proc mBss(id,nbytes) uses [mZero,mFresh,mNext,macBss,mError,mSymbols] {
    [id] if (!id) { [mFresh,mNext] id = mFresh(mNext); }
    [macBss,mZero,nbytes,mSymbols,id] var bound = macBss(mZero,nbytes,mSymbols[id,1],id);
    [bound,mError] return bound<0 ? mError("invalid BSS size") : bound;
}

unverified proc mLit(text) uses [mLiteral,mValues,mValueCount,mDataBytes,mFresh,mNext,len,mError,macLiteral,mSymbols] {
    [mLiteral,text] if (mLiteral[text]) { [mLiteral,text] return mLiteral[text]; }
    [mFresh,mNext] var id = mFresh(mNext);
    [macLiteral,mDataBytes,mValueCount,len,text,mSymbols,id] var binding =
        macLiteral(mDataBytes,mValueCount,len(text),mSymbols[id,1]);
    [binding] if (binding<0) { [mError] return mError("literal data too large"); }
    [mLiteral,text,id] mLiteral[text] = id;
    [mValues,mValueCount,text] mValues[mValueCount[0]-1] = text;
    [id] return id;
}
