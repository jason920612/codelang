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
