// cells[0] holds the nonzero pool identity. In object slots the states
// are free (even), live (odd) and permanently retired (2147483646).
// A handle is the whole triple (id, slot, pool), not the generation alone.
generic T(id:Value);

// Share one zero-initialized counter among all pools of this type.
// Opening an already named pool or exhausting the counter changes neither.
intent _Open(n:2..1048576, cells[n]:Value, last[1]:Value) -> Value {
    uses [];
    updates cells[0]=cells[0]==0 && last[0]<2147483646 ? last[0]+1 : cells[0];
    updates last[0]=cells[0]==0 && last[0]<2147483646 ? last[0]+1 : last[0];
    ensures result==(cells[0]==0 && last[0]<2147483646 ? last[0]+1 : 0);
}
proc _open implements _Open {
    [] var owner:Value=0;
    [cells,last] if (cells[0]==0 && last[0]<2147483646) {
        [last] owner=last[0]+1;
    }
    [cells,owner] cells[0]=owner==0 ? cells[0] : owner;
    [last,owner] last[0]=owner==0 ? last[0] : owner;
    [owner] return owner;
}

// Preview a reservation before starting a multi-pool update.
// Valid until the next change to the pool.
intent _Next(n:2..1048576, cells[n]:Value, slot:1..1048575) -> Value {
    uses [];
    requires slot<n;
    ensures result==(cells[0]!=0 && cells[slot]<2147483646 && cells[slot]%2==0 ?
        cells[slot]+1 : 0);
}
proc _next implements _Next {
    [cells,slot] var old:Value=cells[slot];
    [cells,old] return cells[0]!=0 && old<2147483646 && old%2==0 ? old+1 : 0;
}

// The caller chooses the slot. A zero result never publishes an object.
intent _Take(n:2..1048576, cells[n]:Value, slot:1..1048575) -> Value {
    uses [_Next];
    requires slot<n;
    updates cells[slot]=cells[0]!=0 && cells[slot]<2147483646 && cells[slot]%2==0 ?
        cells[slot]+1 : cells[slot];
    ensures result==(cells[0]!=0 && cells[slot]<2147483646 && cells[slot]%2==0 ?
        cells[slot]+1 : 0);
}
proc _take implements _Take {
    [cells,slot] var old:Value=cells[slot];
    [_next,n,cells,slot] var id:Value=_next(n,cells[0,n],slot);
    [cells,slot,id,old] cells[slot]=id==0 ? old : id;
    [id] return id;
}

// Resolve returns a usable one-based index, or zero for any invalid key.
intent _Resolve(n:2..1048576, cells[n]:Value, key:T) -> 0..1048575 {
    uses [];
    ensures result==(key.slot>0 && key.slot<n && key.pool!=0 && cells[0]==key.pool &&
        key.id<2147483646 && key.id%2==1 && cells[key.slot]==key.id ? key.slot : 0) && result<n;
}
proc _resolve implements _Resolve {
    [key.slot,n,key.pool,cells,key.id] return key.slot>0 && key.slot<n &&
        key.pool!=0 && cells[0]==key.pool && key.id<2147483646 && key.id%2==1 &&
        cells[key.slot]==key.id ? key.slot : 0;
}

// A foreign or out-of-range key is also safe to pass to drop.
intent _Drop(n:2..1048576, cells[n]:Value, key:T) -> 0..1 {
    uses [_Resolve];
    updates cells[key.slot<n ? key.slot : 0]=
        key.slot>0 && key.slot<n && key.pool!=0 && cells[0]==key.pool &&
        key.id<2147483646 && key.id%2==1 && cells[key.slot]==key.id ?
        key.id+1 : cells[key.slot<n ? key.slot : 0];
    ensures result==(key.slot>0 && key.slot<n && key.pool!=0 && cells[0]==key.pool &&
        key.id<2147483646 && key.id%2==1 && cells[key.slot]==key.id ? 1 : 0);
}
proc _drop implements _Drop {
    [_resolve,n,cells,key.id,key.slot,key.pool] var found=_resolve(n,cells[0,n],T{key});
    [key.slot,n] var index=key.slot<n ? key.slot : 0;
    [found] var ok=found!=0 ? 1 : 0;
    [cells,index,ok,key.id] cells[index]=ok==1 ? key.id+1 : cells[index];
    [ok] return ok;
}
