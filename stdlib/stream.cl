// RFC 3629 section 4. State 0 is a scalar boundary. States 1..3
// need that many continuations. States 4..7 follow E0, ED, F0, F4
// and apply a tighter range on just the next byte. Never feed an
// error status back as a state. Reject a nonzero final state at EOF.
intent Utf8Step(state:0..7,b:u8) -> -1..7 {
    uses [];
    ensures result==(state==0 ? (
        b<128 ? 0 : b<194 || b>244 ? -1 : b<224 ? 1 :
        b==224 ? 4 : b==237 ? 5 : b<240 ? 2 :
        b==240 ? 6 : b==244 ? 7 : 3) :
        b<128 || b>191 || state==4 && b<160 || state==5 && b>159 ||
        state==6 && b<144 || state==7 && b>143 ? -1 :
        state<4 ? state-1 : state<6 ? 1 : 2);
}
proc utf8Step implements Utf8Step {
    [state,b] return state==0 ? (
        b<128 ? 0 : b<194 || b>244 ? -1 : b<224 ? 1 :
        b==224 ? 4 : b==237 ? 5 : b<240 ? 2 :
        b==240 ? 6 : b==244 ? 7 : 3) :
        b<128 || b>191 || state==4 && b<160 || state==5 && b>159 ||
        state==6 && b<144 || state==7 && b>143 ? -1 :
        state<4 ? state-1 : state<6 ? 1 : 2;
}

// Write the next accepted byte into free space, including a pending
// prefix. Publish a new committed length only when the result is 0.
intent Utf8Feed(n:1..1048576,data[n]:u8,pos:0..1048575,state:0..7,b:u8) -> -1..7 {
    uses [Utf8Step];
    requires pos<n;
    updates data[pos]=(state==0 ? (
        b<128 ? 0 : b<194 || b>244 ? -1 : b<224 ? 1 :
        b==224 ? 4 : b==237 ? 5 : b<240 ? 2 :
        b==240 ? 6 : b==244 ? 7 : 3) :
        b<128 || b>191 || state==4 && b<160 || state==5 && b>159 ||
        state==6 && b<144 || state==7 && b>143 ? -1 :
        state<4 ? state-1 : state<6 ? 1 : 2)<0 ? data[pos] : b;
    ensures result==(state==0 ? (
        b<128 ? 0 : b<194 || b>244 ? -1 : b<224 ? 1 :
        b==224 ? 4 : b==237 ? 5 : b<240 ? 2 :
        b==240 ? 6 : b==244 ? 7 : 3) :
        b<128 || b>191 || state==4 && b<160 || state==5 && b>159 ||
        state==6 && b<144 || state==7 && b>143 ? -1 :
        state<4 ? state-1 : state<6 ? 1 : 2);
}
proc utf8Feed implements Utf8Feed {
    [utf8Step,state,b] var next=utf8Step(state,b);
    [data,pos,next,b] data[pos]=next<0 ? data[pos] : b;
    [next] return next;
}
