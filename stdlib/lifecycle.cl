// The same slot and version are live in two pools. Only the pool that
// issued the handle can resolve it. Exercise the final two generations.
intent Lifecycle(n:2..1048576, slot:1..1048575, step:0..6) -> 0..1048575 {
    uses [Edges_Open, Edges_Take, Edges_Resolve, Edges_Drop];
    requires slot<n;
    ensures result==(step==0 || step==4 ? slot : 0);
}
proc lifecycle implements Lifecycle {
    [] var counter[1]:0..2147483646 @Edge=0;
    [counter] counter[0]=2147483644;
    [n] var a[heap n]:0..2147483646 @Edge=0;
    [n] var b[heap n]:0..2147483646 @Edge=0;
    [Edges_open,n,a,counter] var owner:0..2147483646 @Edge=Edges_open(n,a[0,n],counter);
    [Edges_open,n,b,counter] var other:0..2147483646 @Edge=Edges_open(n,b[0,n],counter);
    [owner,other] assert owner!=other;
    [a,slot] a[slot]=2147483642;
    [b,slot] b[slot]=2147483642;
    [Edges_take,n,a,slot] var first:0..2147483646 @Edge=Edges_take(n,a[0,n],slot);
    [Edges_take,n,b,slot] var peer:0..2147483646 @Edge=Edges_take(n,b[0,n],slot);
    [first,peer] assert first==peer && first==2147483643;
    [] var old:Edge={
        [first] id=first;
        [slot] slot=slot;
        [owner] pool=owner;
    };
    [step] if (step==0) {
        [Edges_resolve,n,a,old.id,old.slot,old.pool] return Edges_resolve(n,a[0,n],Edge{old});
    }
    [Edges_drop,n,b,old.id,old.slot,old.pool] var wrong=Edges_drop(n,b[0,n],Edge{old});
    [wrong,b,slot,peer] assert wrong==0 && b[slot]==peer;
    [step] if (step==1) {
        [Edges_resolve,n,b,old.id,old.slot,old.pool] return Edges_resolve(n,b[0,n],Edge{old});
    }
    [Edges_drop,n,a,old.id,old.slot,old.pool] var deleted=Edges_drop(n,a[0,n],Edge{old});
    [deleted] assert deleted==1;
    [step] if (step==2) {
        [Edges_resolve,n,a,old.id,old.slot,old.pool] return Edges_resolve(n,a[0,n],Edge{old});
    }
    [Edges_take,n,a,slot] var second:0..2147483646 @Edge=Edges_take(n,a[0,n],slot);
    [second] assert second==2147483645;
    [Edges_drop,n,a,old.id,old.slot,old.pool] var stale=Edges_drop(n,a[0,n],Edge{old});
    [stale,a,slot,second] assert stale==0 && a[slot]==second;
    [step] if (step==3) {
        [Edges_resolve,n,a,old.id,old.slot,old.pool] return Edges_resolve(n,a[0,n],Edge{old});
    }
    [old] var fresh:Edge=Edge{old};
    [second] fresh.id=second;
    [step] if (step==4) {
        [Edges_resolve,n,a,fresh.id,fresh.slot,fresh.pool] return Edges_resolve(n,a[0,n],Edge{fresh});
    }
    [Edges_drop,n,a,fresh.id,fresh.slot,fresh.pool] var retired=Edges_drop(n,a[0,n],Edge{fresh});
    [Edges_take,n,a,slot] var exhausted:0..2147483646 @Edge=Edges_take(n,a[0,n],slot);
    [retired,exhausted,a,slot] assert retired==1 && exhausted==0 && a[slot]==2147483646;
    [step] if (step==5) {
        [Edges_resolve,n,a,fresh.id,fresh.slot,fresh.pool] return Edges_resolve(n,a[0,n],Edge{fresh});
    }
    [] var c[2]:0..2147483646 @Edge=0;
    [] var size=2;
    [Edges_open,size,c,counter] var refused:0..2147483646 @Edge=Edges_open(size,c[0,size],counter);
    [refused,c,counter] assert refused==0 && c[0]==0 && counter[0]==2147483646;
    [refused,exhausted] return refused==0 && exhausted==0 ? 0 : 1;
}
