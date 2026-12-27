// The earlier predicate and the factored test must accept exactly
// the same assembler states, including the final four bytes.
intent SameCommit<i64>(position[2]:0..2097152, left:0..140737488355327, right:0..140737488355327,
                      kind:0..126, binding:0..8589934591) -> 0..1 {
    uses [];
    ensures result == ((position[0]>=4096 && position[0]<=2097148 && position[0]%4==0 && position[1]*4<=position[0]-4096 && left==0 && right==0 &&
        (kind<16 || (kind>=32 && kind%32!=31)) &&
        (kind>=32 || binding==0 || (binding%16==1 && binding/4<=position[0])) &&
        (position[0]<=2097144 || (kind<16 && (kind>=14 || binding==0 || binding/4>=position[0]-1048576)))) ? 1 : 0);
}
proc sameCommit implements SameCommit {
    [position,left,right,kind,binding] return (position[0]>=4096 && position[0]<=2097148 && position[0]%4==0 && position[1]*4<=position[0]-4096 &&
        left+right==0 && (kind<16 || kind>=32 && kind%32!=31) &&
        (kind>=32 ? position[0]<=2097144 :
         binding==0 || binding%16==1 && binding/4<=position[0] &&
             (kind>=14 || position[0]<=2097144 || binding/4>=position[0]-1048576))) ? 1 : 0;
    proof { split left at 1; }
}

// Recheck the same packet property when the caller supplies the
// verified divisor, for all phases and all signed immediates.
intent A64Composition<i64>(mode:127..159, value:-9223372036854775808..9223372036854775807,
                      phase:0..83886079, bits:0..9223372036854775807,
                      scale:1..281474976710656) -> 1..21474836479 {
    uses [A64Packet,A64Scale];
    requires (phase<4 || phase>=256) && ((mode!=127 && mode!=159) || value>=0 && value<=4294967551) &&
        bits==(value<0 ? -1-value : value) &&
        scale==(phase==1 ? 65536 : phase==2 ? 4294967296 : phase==3 ? 281474976710656 : 1);
    ensures result == (phase>=256 ? phase : mode==127 || mode==159 ?
        (value<4294967296 ? 17179869184+value : 1024+value-4294967296) :
        bits/scale>=65536 && bits/scale%65536==0 ? phase+1 :
        (bits/scale<65536 ? 4 : phase+1)*4294967296+
        2097152*phase+(mode-128)+
        (bits%scale==0 ? (value<0 ? 2457862144 : 3531603968)+32*(bits/scale%65536) :
          4068474880+32*(value<0 ? 65535-bits/scale%65536 : bits/scale%65536)));
}
proc a64Composition implements A64Composition {
    [mode,value,phase,bits,a64Packet,a64Scale] return a64Packet(mode,value,phase,bits,a64Scale(phase));
}
