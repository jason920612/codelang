// Exclusive allocation on an ordered queue. The four cells are capacity,
// initialized prefix, latest use, and latest write. Times are queue serials.
intent GpuAllocate<i64>(storage[4]:0..2147483647, op:0..2 @BufferOp,
        bytes:0..2147483647, completed:0..2147483647) -> 0..2147483647 {
    uses [];
    requires storage[1]<=storage[0] && storage[3]<=storage[2] &&
        storage[2]<=completed && (storage[1]>0 || storage[2]==0) &&
        ((op==BufferOp.Create && storage[0]==0 && bytes>0) ||
         (op==BufferOp.Resize && storage[0]>0 && bytes>0) ||
         (op==BufferOp.Release && storage[0]>0 && bytes==0));
    updates storage[0]=bytes;
    updates storage[1]=0;
    updates storage[2]=0;
    updates storage[3]=0;
    ensures result==bytes;
}
proc gpuAllocate implements GpuAllocate {
    [storage,bytes] storage[0]=bytes;
    [storage] storage[1]=0;
    [storage] storage[2]=0;
    [storage] storage[3]=0;
    [bytes] return bytes;
}

// Plan the live capacity and the high-water mark before touching a driver.
// During replacement the old allocation remains live until the new one
// succeeds. A rejected request must preserve both counters.
intent GpuBudget<i64>(usage[2]:0..9223372036854775807, limit:0..9223372036854775807,
        prior:0..2147483647, bytes:0..2147483647) -> 0..1 {
    uses [];
    // At most INT32_MAX live handles of at most INT32_MAX bytes each.
    requires usage[0]<=4611686014132420609 && prior<=usage[0] &&
        usage[0]<=usage[1] && usage[1]<=limit;
    updates usage[0]=bytes>limit-usage[0] ? usage[0] : usage[0]-prior+bytes;
    updates usage[1]=bytes>limit-usage[0] ? usage[1] :
        usage[0]+bytes>usage[1] ? usage[0]+bytes : usage[1];
    ensures result==(bytes<=limit-usage[0] ? 1 : 0);
}
proc gpuBudget implements GpuBudget {
    [usage,limit,bytes] if (bytes>limit-usage[0]) {
        [usage] usage[0]=usage[0];
        [usage] usage[1]=usage[1];
        [] return 0;
    }
    [usage,bytes] var simultaneous=usage[0]+bytes;
    [simultaneous,usage] usage[1]=simultaneous>usage[1] ? simultaneous : usage[1];
    [usage,bytes,prior] usage[0]=usage[0]-prior+bytes;
    [simultaneous,limit] assert simultaneous<=limit;
    [usage,limit] assert usage[1]<=limit;
    [usage,simultaneous] assert usage[1]>=simultaneous;
    [usage,simultaneous] assert usage[0]<=simultaneous;
    [] return 1;
}

// CPU reads can overlap GPU reads. A CPU write requires exclusive access.
intent GpuHost<i64>(storage[4]:0..2147483647, mode:0..1 @BufferMode,
        offset:0..2147483647, bytes:1..2147483647, completed:0..2147483647) -> 0..2147483647 {
    uses [];
    requires storage[1]<=storage[0] && storage[3]<=storage[2] &&
        offset<=storage[1] && offset+bytes<=storage[0] &&
        (mode==BufferMode.Read ? offset+bytes<=storage[1] && storage[3]<=completed :
            storage[2]<=completed) && (storage[1]>0 || storage[2]==0);
    updates storage[1]=offset+bytes>storage[1] ? offset+bytes : storage[1];
    ensures result==offset+bytes;
}
proc gpuHost implements GpuHost {
    [offset,bytes] var end=offset+bytes;
    [storage,end] storage[1]=end>storage[1] ? end : storage[1];
    [end] return end;
}

// RAW=1, WAR=2, WAW=4. Each transfer declares one predecessor per
// allocation. For two queues gpuSchedule also joins outstanding readers.
intent GpuTransfer<i64>(storage[4]:0..2147483647, mode:0..1 @BufferMode,
        offset:0..2147483647, bytes:1..2147483647, after:0..2147483647,
        submitted:0..2147483646) -> 0..6 {
    uses [];
    requires storage[1]<=storage[0] && storage[3]<=storage[2] && storage[2]<=submitted &&
        offset<=storage[1] && offset+bytes<=storage[0] &&
        (mode==BufferMode.Read ? after==storage[3] && offset+bytes<=storage[1] :
            after==storage[2]) && (storage[1]>0 || storage[2]==0);
    updates storage[1]=offset+bytes>storage[1] ? offset+bytes : storage[1];
    updates storage[2]=submitted+1;
    updates storage[3]=mode==BufferMode.Write ? submitted+1 : storage[3];
    ensures result==(mode==BufferMode.Read ? (storage[3]>0 ? 1 : 0) :
        (storage[2]>storage[3] ? 2 : 0)+(storage[3]>0 ? 4 : 0));
}
proc gpuTransfer implements GpuTransfer {
    [mode,storage] var hazards=mode==BufferMode.Read ? (storage[3]>0 ? 1 : 0) :
        (storage[2]>storage[3] ? 2 : 0)+(storage[3]>0 ? 4 : 0);
    [offset,bytes] var end=offset+bytes;
    [storage,end] storage[1]=end>storage[1] ? end : storage[1];
    [storage,submitted] storage[2]=submitted+1;
    [storage,mode,submitted] storage[3]=mode==BufferMode.Write ? submitted+1 : storage[3];
    [hazards] return hazards;
}

// Both descriptors expose precisely the active prefix. A partial group
// is safe because each invocation checks both runtime array lengths.
intent GpuDispatch<i64>(region[1]:0..16776960, lanes:1..4194240,
        sourceStorage:0..1, targetStorage:0..1) -> 1..65535 {
    uses [];
    requires sourceStorage==1 && targetStorage==1;
    updates region[0]=lanes*4;
    ensures result==(lanes+63)/64 && result*64+(lanes+63)%64==lanes+63;
}
proc gpuDispatch implements GpuDispatch {
    [region,lanes] region[0]=lanes*4;
    [lanes] var groups=(lanes+63)/64;
    [lanes] var tail=(lanes+63)%64;
    [groups,tail,lanes] assert groups*64+tail==lanes+63 && tail>=0 && tail<64;
    [groups] return groups;
}
