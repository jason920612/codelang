// The direct check sees only wanted<=room. The second comparison
// supplies the numeric upper bound for the local variable.
intent OrderedSize<i64>(wanted:0..9223372036854775807,room:0..9223372036854775807) -> 0..1048576 {
    uses [];
    ensures result==(wanted>room || room>1048576 ? 0 : wanted);
}
proc orderedSize implements OrderedSize {
    [wanted,room] if (wanted>room || room>1048576) { [] return 0; }
    [wanted] var size:0..1048576=wanted;
    [size] return size;
}

// Only the last comparison provides a numeric bound. The first
// two comparisons have to be followed in the right direction.
intent SmallChain<i64>(x:0..9223372036854775807,y:0..9223372036854775807,
        z:0..9223372036854775807) -> 0..60 {
    uses [];
    ensures result==(x>y || z<y || z>60 ? 0 : x);
}
proc smallChain implements SmallChain {
    [x,y,z] if (x>y || z<y || z>60) { [] return 0; }
    [x] var count:0..60=x;
    [count] assert count*8<=480;
    [count] return count;
}

// Reverse directions, a strict edge and a negative limit.
intent LowerLimit<i64>(x:-9223372036854775808..0,y:-9223372036854775808..0) -> -99..0 {
    uses [];
    ensures result==(y>=x || y< -100 ? 0 : x);
}
proc lowerLimit implements LowerLimit {
    [x,y] if (y>=x || y< -100) { [] return 0; }
    [x] var local:-99..0=x;
    [local] return local;
}

// A middle value can be reached via two independent comparisons.
intent BothEnds<i64>(x:-9223372036854775808..9223372036854775807,
        lower:-9223372036854775808..9223372036854775807,
        upper:-9223372036854775808..9223372036854775807) -> -10..20 {
    uses [];
    ensures result==(x<lower || x>upper || lower< -10 || upper>20 ? 0 : x);
}
proc bothEnds implements BothEnds {
    [x,lower,upper] if (x<lower || x>upper || lower< -10 || upper>20) { [] return 0; }
    [x] var within:-10..20=x;
    [within] return within;
}

// Do not carry an order across a sibling branch.
intent BranchSize<i64>(x:0..9223372036854775807,y:0..9223372036854775807) -> 0..31 {
    uses [];
    ensures result==(x>y || y>31 ? 0 : x);
}
proc branchSize implements BranchSize {
    [x,y] if (x<=y) {
        [y] if (y>31) { [] return 0; }
        [x] var selected:0..31=x;
        [selected] return selected;
    }
    [] return 0;
}
