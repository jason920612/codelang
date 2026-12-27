// Reserve the first mapping, then try to extend the same logical data.
// -1 means even the initial allocation failed. When growth fails we
// can still edit and return the last saved cell of the original array.
intent Append<i64>(n:1..1048576, m:0..9223372036854775807, item:0..97) -> -1..99 {
    uses [];
    allows result == -1 || result == item+1 ||
        (m>n && m<=1048576 && result == item+2);
}
proc append implements Append {
    [reserve,n] if (reserve(n)) {
        [n] var scene[heap n]:0..100=0;
        [scene,n,item] scene[n-1]=item;
        [reserve,scene,m] if (reserve(scene,m)) {
            [scene,m] var larger[move m]:0..100=scene;
            [m,n] assert m>=n && m<=1048576;
            [larger,n,item] assert larger[n-1]==item;
            [m,n] if (m>n) {
                [larger,n] assert larger[n]==0;
                [larger,m] assert larger[m-1]==0;
                [larger,n] larger[n]=larger[n-1]+2;
                [larger,n] return larger[n];
            }
            [larger,n] return larger[n-1]+1;
        }
        [scene,n,item] assert scene[n-1]==item;
        [scene,n] scene[n-1]=scene[n-1]+1;
        [scene,n] return scene[n-1];
    }
    [] return -1;
}

// With a fallback producing the same answer, the function remains
// strictly verified regardless of the actual allocation outcomes.
intent Keep(n:1..1, middle:2..524288, final:524289..1048576, item:0..100) -> 0..100 {
    uses [];
    ensures result==item;
}
proc keep implements Keep {
    [reserve,n] if (reserve(n)) {
        [n] var a[heap n]:0..100=0;
        [a,item] a[0]=item;
        [reserve,a,middle] if (reserve(a,middle)) {
            [a,middle] var b[move middle]:0..100=a;
            [b,middle] b[middle-1]=b[0];
            [reserve,b,final] if (reserve(b,final)) {
                [b,final] var c[move final]:0..100=b;
                [c,middle] assert c[middle]==0;
                [c,final] var saved[move final]:0..100=c;
                [saved,middle] return saved[middle-1];
            }
            [b,middle] return b[middle-1];
        }
        [a] return a[0];
    }
    [item] return item;
}
