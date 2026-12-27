// Borrow two working ranges of different precisions. The caller must
// see neither update if one conversion allocation fails.
intent Adjust<i64>(n:1..1048576, a[n]:f32 -10.0..10.0, b[n]:-10.0..10.0, scale:f32 0.0..1.0) -> f32 -10.0..10.0 {
    uses [];
    requires scale>toF32(0);
    updates a[n-1]=a[n-1]*scale;
    updates b[0]=b[0]*0.5;
    ensures result==a[n-1]*scale;
}
proc adjust implements Adjust {
    [a,n,scale] a[n-1]=a[n-1]*scale;
    [b] b[0]=b[0]*0.5;
    [a,n] return a[n-1];
}

// An input loan and the result have separate lifetimes.
intent Snapshot<i64>(n:1..1048576, src[n]:-10.0..10.0, data[n]:-10.0..10.0) -> heap data {
    uses [];
    updates data[n-1]=src[0];
    ensures result==n;
}
proc snapshot implements Snapshot {
    [src,data,n] data[n-1]=src[0];
    [data] return data;
}

intent Paint<i64>(n:1..1048576, v:f32 -8.0..8.0, out[n]:f32 -8.0..8.0) -> heap out {
    uses [];
    updates out[n-1]=v;
    ensures result==n;
}
proc paint implements Paint {
    [out,n,v] out[n-1]=v;
    [out] return out;
}

intent Init(n:0..1048576, data[n]:0..100) -> heap data {
    uses [];
    updates data[each]=100-data[each];
    ensures result==n;
}
proc init implements Init {
    [] var each:0..1048576=0;
    [each,n] while (each<n)
        invariant [each,n] each<=n;
        decreases [n,each] n-each;
    {
        [data,each] data[each]=100-data[each];
        [each] each=each+1;
    }
    [data] return data;
}
