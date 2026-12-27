// The two orientations of an undirected edge share one key.
intent UniqueEdges<i64>() -> 1..1 {
    uses [SetChange, SetHas, EdgeKey, MapVisit];
    ensures result==1;
}
proc uniqueEdges implements UniqueEdges {
    [] var n=16;
    [] var cells[16]:0..4294967296=0;
    [] var meta[2]:0..2147483647=0;
    [edgeKey] var ab=edgeKey(1,2);
    [edgeKey] var ba=edgeKey(2,1);
    [edgeKey] var bc=edgeKey(2,3);
    [edgeKey] var loop=edgeKey(2,2);
    [ab,ba,bc,loop] assert ab==4 && ab==ba && bc==8 && loop==5;
    [setChange,n,cells,meta,bc] var ok=setChange(n,cells[0,n],meta,bc,1);
    [ok] assert ok==1;
    [setChange,n,cells,meta,ab] ok=setChange(n,cells[0,n],meta,ab,1);
    [ok] assert ok==1;
    [meta] var revision=meta[1];
    [setChange,n,cells,meta,ba] ok=setChange(n,cells[0,n],meta,ba,1);
    [ok,meta,revision] assert ok==0 && meta[0]==2 && meta[1]==revision;
    [mapVisit,n,cells,meta,revision,ab] var found=mapVisit(n,cells[0,n],meta,revision,ab);
    [found] assert found==0;
    [mapVisit,n,cells,meta,revision,loop] found=mapVisit(n,cells[0,n],meta,revision,loop);
    [found] assert found== -1;
    [setChange,n,cells,meta,ba] ok=setChange(n,cells[0,n],meta,ba,0);
    [ok,meta] assert ok==3 && meta[0]==1;
    [mapVisit,n,cells,meta,revision,bc] found=mapVisit(n,cells[0,n],meta,revision,bc);
    [found] assert found== -3;
    [meta] revision=meta[1];
    [setChange,n,cells,meta,ba] ok=setChange(n,cells[0,n],meta,ba,0);
    [ok,meta,revision] assert ok==0 && meta[1]==revision;
    [mapVisit,n,cells,meta,revision] found=mapVisit(n,cells[0,n],meta,revision,n);
    [found] assert found== -2;
    [setHas,n,cells,ab] var missing=setHas(n,cells[0,n],ab);
    [missing] assert missing==0;
    [setHas,n,cells,bc] return setHas(n,cells[0,n],bc);
}

// A failed grow must leave the original key, count and revision
// untouched. A successful move does not rehash or change old values.
intent GrowMap<i64>(n:2..4096,more:0..1048576,item:u32) -> u32 {
    uses [MapChange, MapGet, MapVisit];
    requires more==0 || more>n;
    ensures result==item;
}
proc growMap implements GrowMap {
    [n] var cells[heap n]:0..4294967296=0;
    [] var meta[2]:0..2147483647=0;
    [mapChange,n,cells,meta,item] var code=mapChange(n,cells[0,n],meta,0,item);
    [code] assert code==1;
    [mapChange,n,cells,meta] code=mapChange(n,cells[0,n],meta,n,17);
    [code,meta] assert code== -1 && meta[0]==1 && meta[1]==1;
    [reserve,cells,more] if (reserve(cells,more)) {
        [cells,more] var next[move more]:0..4294967296=cells;
        [mapVisit,next,more,meta] var old=mapVisit(more,next[0,more],meta,1,0);
        [old,item] assert old==item;
        [mapChange,n,more,next,meta] code=mapChange(more,next[0,more],meta,n,17);
        [code,meta] assert code==1 && meta[0]==2 && meta[1]==2;
        [mapGet,more,next,n] var added=mapGet(more,next[0,more],n);
        [added] assert added==17;
        [mapGet,more,next] return mapGet(more,next[0,more],0);
    }
    [meta] assert meta[0]==1 && meta[1]==1;
    [mapGet,n,cells] return mapGet(n,cells[0,n],0);
}

// Fill every key for a repeatable successful-lookup workload.
intent PopulateMap<i64>(n:1..1048576,cells[n]:0..4294967296) -> 0..0 {
    uses [];
    updates cells[each]=43;
    ensures result==0;
}
proc populateMap implements PopulateMap {
    [] var each:0..1048576=0;
    [each,n] while (each<n)
        invariant [each,n] each<=n;
        decreases [n,each] n-each;
    {
        [cells,each] cells[each]=43;
        [each] each=each+1;
    }
    [] return 0;
}

intent LookupCost<i64>(n:1..1048576,key:0..1048575,repeats:0..100000000) -> 0..100000000 {
    uses [PopulateMap, MapGet];
    requires key<n;
    ensures result==repeats;
}
proc lookupCost implements LookupCost {
    [populateMap,n] var cells[heap n]:0..4294967296=populateMap(n);
    [] var i:0..100000000=0;
    [] var sum:0..100000000=0;
    [i,repeats] while (i<repeats)
        invariant [sum,i,repeats] sum==i && i<=repeats;
        decreases [repeats,i] repeats-i;
    {
        [mapGet,n,cells,key] var value=mapGet(n,cells[0,n],key);
        [value] assert value==42;
        [sum,value] sum=sum+(value==42 ? 1 : 0);
        [i] i=i+1;
    }
    [i,repeats] assert i==repeats;
    [sum] return sum;
}

// Repeating the same insertion is a no-op, even at the revision limit.
intent ManyDuplicates<i64>(repeats:0..100000000) -> 1..1 {
    uses [SetChange];
    ensures result==1;
}
proc manyDuplicates implements ManyDuplicates {
    [] var n=1;
    [] var cells[1]:0..4294967296=0;
    [] var meta[2]:0..2147483647=0;
    [setChange,n,cells,meta] var code=setChange(n,cells[0,n],meta,0,1);
    [code] assert code==1;
    [meta] meta[1]=2147483647;
    [] var i:0..100000000=0;
    [i,repeats] while (i<repeats)
        invariant [i,repeats,cells,meta] i<=repeats && cells[0]==1 && meta[0]==1 && meta[1]==2147483647;
        decreases [repeats,i] repeats-i;
    {
        [setChange,n,cells,meta] code=setChange(n,cells[0,n],meta,0,1);
        [code] assert code==0;
        [i] i=i+1;
    }
    [setChange,n,cells,meta] code=setChange(n,cells[0,n],meta,0,0);
    [code,meta,cells] assert code== -2 && meta[1]==2147483647 && cells[0]==1;
    [meta] return meta[0];
}
