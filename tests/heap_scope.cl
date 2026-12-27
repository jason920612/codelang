// The first return must free two owners. The second must still free
// the outer owner, but never the scalar that reuses the inner slot.
intent Choose(n:1..1048576, flag:0..1) -> 7..11 {
    uses [];
    ensures result==(flag==0 ? 7 : 11);
}
proc choose implements Choose {
    [n] var outer[heap n]:0..11=0;
    [outer] outer[0]=7;
    [flag] if (flag==0) {
        [n] var inner[heap n]:0..11=0;
        [inner,outer] inner[0]=outer[0];
        [inner] return inner[0];
    }
    [] var value=11;
    [outer,value] outer[0]=value;
    [outer] return outer[0];
}

intent Repeat(n:1..1048576) -> 36..36 {
    uses [Choose];
    ensures result==36;
}
proc repeat implements Repeat {
    [choose,n] var a=choose(n,0);
    [choose,n] var b=choose(n,1);
    [choose,n] var c=choose(n,1);
    [choose,n] var d=choose(n,0);
    [a,b,c,d] return a+b+c+d;
}
