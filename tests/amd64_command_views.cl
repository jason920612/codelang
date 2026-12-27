// The trailing text still occupies one argument after an empty loan.
intent Tagged(n:0..1048576, data[n]:0..100, label:string) -> string {
    uses [];
    updates data[each]=100-data[each];
    ensures result==label;
}
proc tagged implements Tagged {
    [] var each:0..1048576=0;
    [each,n] while (each<n)
        invariant [each,n] each<=n;
        decreases [n,each] n-each;
    {
        [data,each] data[each]=100-data[each];
        [each] each=each+1;
    }
    [label] return label;
}

// All seven possible command sites may be live alongside a local heap.
intent Seven(n:1..1048576, a[n]:0..9, b[n]:0..9, c[n]:0..9, d[n]:0..9,
        e[n]:0..9, f[n]:0..9, out[n]:0..54) -> 0..54 {
    uses [];
    updates out[n-1]=a[0]+b[0]+c[0]+d[0]+e[0]+f[0];
    ensures result==a[0]+b[0]+c[0]+d[0]+e[0]+f[0];
}
proc seven implements Seven {
    [n] var temp[heap n]:0..54=0;
    [temp,a,b,c,d,e,f] temp[0]=a[0]+b[0]+c[0]+d[0]+e[0]+f[0];
    [out,n,temp] out[n-1]=temp[0];
    [out,n] return out[n-1];
}
