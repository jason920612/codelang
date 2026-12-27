// The cache entry is indexed by the text handle. Bind it only on a miss,
// reserving one label, one literal and n+1 bytes including the final NUL.
// Read the cursors before updating them so all cells refer to this entry.
intent MacLiteral(cursorCell[2]:0..2097152,
        symbol[1]:0..8388607, entry[1]:0..262143, value[1]:0..65535,
        nextLabel[1]:80000..262144, text:0..65535, n:0..2097152) -> 80000..262143 {
    uses [];
    requires cursorCell[1]<65536 && symbol[0]==0 && entry[0]==0 && value[0]==0 &&
        nextLabel[0]<262144 && n<2097152-cursorCell[0];
    updates symbol[0] = 4*cursorCell[0]+3;
    updates cursorCell[0] = cursorCell[0]+n+1;
    updates cursorCell[1] = cursorCell[1]+1;
    updates entry[0] = nextLabel[0];
    updates nextLabel[0] = nextLabel[0]+1;
    updates value[0] = text;
    ensures result == nextLabel[0];
}
proc macLiteral implements MacLiteral {
    [nextLabel] var label = nextLabel[0];
    [cursorCell] var start = cursorCell[0];
    [symbol,start] symbol[0] = 4*start+3;
    [cursorCell,start,n] cursorCell[0] = start+n+1;
    [cursorCell] cursorCell[1] = cursorCell[1]+1;
    [entry,label] entry[0] = label;
    [nextLabel,label] nextLabel[0] = label+1;
    [value,text] value[0] = text;
    [label] return label;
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
