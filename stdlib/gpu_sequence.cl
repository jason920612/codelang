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
