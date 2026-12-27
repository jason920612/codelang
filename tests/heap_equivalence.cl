// Compare the native reservation guards with the reference interpreter
// before asking the OS for any storage. A return of zero denotes a
// rejected request. A valid zero capacity still reserves eight bytes.
intent HeapExtent<i64>(wanted:0..9223372036854775807, room:0..9223372036854775807,
        previous:0..1048576, priorRoom:0..1048576) -> 0..8388616 {
    uses [RefReserve];
    requires previous<=priorRoom;
    ensures result==(previous>wanted || wanted>room || priorRoom>room || room>1048576 ?
        0 : (room+1)*8);
}
proc heapExtent implements HeapExtent {
    [refReserve,wanted,room,previous,priorRoom] var permitted=refReserve(wanted,room,previous,priorRoom);
    [previous,wanted,room,priorRoom] if (previous>wanted || room>1048576 || wanted>room || priorRoom>room) {
        [permitted] assert permitted==0;
        [] return 0;
    }
    [permitted] assert permitted==1;
    [room] var mapping=8*room+8;
    [mapping,room] assert mapping/8==room+1;
    [mapping] assert mapping%8==0;
    [mapping,room] assert mapping>=8 && (mapping-8)/8==room;
    [mapping,wanted,previous] assert previous<=wanted && wanted<=(mapping-8)/8;
    [mapping,priorRoom,room] assert priorRoom==room && mapping==8*priorRoom+8 ||
        priorRoom<room && mapping>8*priorRoom+8;
    [mapping] return mapping;
}

// CMP RAX,-4096 followed by unsigned JBE. Negative values have the
// high bit set and thus compare above all the nonnegative ones.
intent MapResult<i64>(value:-9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result==(value>= -4095 && value<0 ? 0 : value);
}
proc mapResult implements MapResult {
    [value] if (value>=0 || value<= -4096) { [value] return value; }
    [] return 0;
}
