// Replay one allocation shared by two submissions. The caller supplies
// the observed completion serial before the allocation can be released.
intent GpuSequence<i64>(bytes:1..2147483647, completed:2..2147483647) -> 0..6 {
    uses [GpuAllocate,GpuTransfer];
    ensures result==1;
}
proc gpuSequence implements GpuSequence {
    [] var storage[4]:0..2147483647=0;
    [gpuAllocate,storage,bytes] var size=gpuAllocate(storage,BufferOp.Create,bytes,0);
    [gpuTransfer,storage,size] var first=gpuTransfer(storage,BufferMode.Write,0,size,0,0);
    [first] assert first==0;
    [storage] var ready=storage[3];
    [gpuTransfer,storage,size,ready] var barrier=gpuTransfer(storage,BufferMode.Read,0,size,ready,1);
    [gpuAllocate,storage,completed] var freed=gpuAllocate(storage,BufferOp.Release,0,completed);
    [storage,freed] assert freed==0 && storage[0]==0;
    [barrier] return barrier;
}

// Upload and initialize tails, two ordered dispatches on distinct tracked buffers, then
// read both prefixes. Completion is observed by the host before readback.
intent GpuPair<i64>(lanes:1..4194240,completed:2..2147483647) -> 1..65535 {
    uses [GpuAllocate,GpuHost,GpuTransfer,GpuDispatch];
    ensures result==(lanes+63)/64;
}
proc gpuPair implements GpuPair {
    [] var region[1]:0..16776960=0;
    [gpuDispatch,region,lanes] var groups=gpuDispatch(region,lanes,1,1);
    [region] var bytes=region[0];
    [] var a[4]:0..2147483647=0;
    [] var b[4]:0..2147483647=0;
    [gpuAllocate,a,bytes] var capacity=gpuAllocate(a,BufferOp.Create,bytes+256,0);
    [gpuAllocate,b,bytes] var padded=gpuAllocate(b,BufferOp.Create,bytes+256,0);
    [gpuHost,a,capacity] var uploaded=gpuHost(a,BufferMode.Write,0,capacity,0);
    [gpuHost,b,padded] var initialized=gpuHost(b,BufferMode.Write,0,padded,0);
    [gpuTransfer,a,bytes] var firstRead=gpuTransfer(a,BufferMode.Read,0,bytes,0,0);
    [gpuTransfer,b,bytes] var firstWrite=gpuTransfer(b,BufferMode.Write,0,bytes,0,0);
    [firstRead,firstWrite] assert firstRead==0 && firstWrite==0;
    [gpuTransfer,b,bytes] var secondRead=gpuTransfer(b,BufferMode.Read,0,bytes,1,1);
    [gpuTransfer,a,bytes] var secondWrite=gpuTransfer(a,BufferMode.Write,0,bytes,1,1);
    [secondRead,secondWrite] assert secondRead==1 && secondWrite==2;
    [gpuHost,b,initialized,completed] var readB=gpuHost(b,BufferMode.Read,0,initialized,completed);
    [gpuHost,a,uploaded,completed] var readA=gpuHost(a,BufferMode.Read,0,uploaded,completed);
    [readB,readA,bytes] assert readB==bytes+256 && readA==bytes+256;
    [groups] return groups;
}

// A is read on both queues. Ticket 3 is unrelated. Ticket 4 sees the
// latest reader (2) on its own queue, but must also wait for reader 1.
intent GpuForkJoin<i64>() -> 0..2147483646 {
    uses [GpuSchedule];
    ensures result==1;
}
proc gpuForkJoin implements GpuForkJoin {
    [] var a[2]:0..2147483647=0;
    [] var b[2]:0..2147483647=0;
    [] var c[2]:0..2147483647=0;
    [] var d[2]:0..2147483647=0;
    [gpuSchedule,a,b] var first=gpuSchedule(a,b,0,0);
    [gpuSchedule,a,c] var second=gpuSchedule(a,c,0,1);
    [first,second,a] assert first==0 && second==0 && a[0]==1 && a[1]==2;
    [gpuSchedule,d,b] var third=gpuSchedule(d,b,0,2);
    [third] assert third==0;
    [gpuSchedule,d,a] var join=gpuSchedule(d,a,0,3);
    [a] assert a[0]==0 && a[1]==4;
    [join] return join;
}
