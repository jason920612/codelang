// RFC 3629 section 4. One scalar per call, without replacement.
// -6 end, -5 incomplete, -1..-4 invalid at byte 0..3 relative to pos.
// Inspect only bytes that belong to this scalar and precede end.
intent Utf8Decode(available:0..4,a:u8,b:u8,c:u8,d:u8) -> -6..1114111 {
    uses [];
    ensures result==(available==0 ? -6 :
        a<128 ? a :
        a<194 || a>244 ? -1 :
        available<2 ? -5 :
        b<128 || b>191 ? -2 :
        a<224 ? (a-192)*64+b-128 :
        a<240 ? (
            a==224 && b<160 || a==237 && b>159 ? -2 :
            available<3 ? -5 :
            c/64!=2 ? -3 :
            (a-224)*4096+(b-128)*64+c%64) :
        a==240 && b<144 || a==244 && b>143 ? -2 :
        available<3 ? -5 :
        c/64!=2 ? -3 :
        available<4 ? -5 :
        d/64!=2 ? -4 :
        (a-240)*262144+(b-128)*4096+(c%64)*64+d%64);
}
proc utf8Decode implements Utf8Decode {
    [available,a,b,c,d] return available==0 ? -6 :
        a<128 ? a :
        a<194 || a>244 ? -1 :
        available<2 ? -5 :
        b<128 || b>191 ? -2 :
        a<224 ? (a-192)*64+b-128 :
        a<240 ? (
            a==224 && b<160 || a==237 && b>159 ? -2 :
            available<3 ? -5 :
            c/64!=2 ? -3 :
            (a-224)*4096+(b-128)*64+c%64) :
        a==240 && b<144 || a==244 && b>143 ? -2 :
        available<3 ? -5 :
        c/64!=2 ? -3 :
        available<4 ? -5 :
        d/64!=2 ? -4 :
        (a-240)*262144+(b-128)*4096+(c%64)*64+d%64;
}

intent Utf8Char(text:string,pos:0..4096) -> -6..1114111 {
    uses [];
    requires pos<=#text;
    ensures result==(pos==#text ? -6 :
        text[pos]<128 ? text[pos] :
        text[pos]<194 || text[pos]>244 ? -1 :
        pos>4094 || pos+1>=#text ? -5 :
        text[pos+1]<128 || text[pos+1]>191 ? -2 :
        text[pos]<224 ? (text[pos]-192)*64+text[pos+1]-128 :
        text[pos]<240 ? (
            text[pos]==224 && text[pos+1]<160 || text[pos]==237 && text[pos+1]>159 ? -2 :
            pos>4093 || pos+2>=#text ? -5 :
            text[pos+2]/64!=2 ? -3 :
            (text[pos]-224)*4096+(text[pos+1]-128)*64+text[pos+2]%64) :
        text[pos]==240 && text[pos+1]<144 || text[pos]==244 && text[pos+1]>143 ? -2 :
        pos>4093 || pos+2>=#text ? -5 :
        text[pos+2]/64!=2 ? -3 :
        pos>4092 || pos+3>=#text ? -5 :
        text[pos+3]/64!=2 ? -4 :
        (text[pos]-240)*262144+(text[pos+1]-128)*4096+(text[pos+2]%64)*64+text[pos+3]%64);
}
proc utf8Char implements Utf8Char {
    [text,pos] return pos==#text ? -6 :
        text[pos]<128 ? text[pos] :
        text[pos]<194 || text[pos]>244 ? -1 :
        pos>4094 || pos+1>=#text ? -5 :
        text[pos+1]<128 || text[pos+1]>191 ? -2 :
        text[pos]<224 ? (text[pos]-192)*64+text[pos+1]-128 :
        text[pos]<240 ? (
            text[pos]==224 && text[pos+1]<160 || text[pos]==237 && text[pos+1]>159 ? -2 :
            pos>4093 || pos+2>=#text ? -5 :
            text[pos+2]/64!=2 ? -3 :
            (text[pos]-224)*4096+(text[pos+1]-128)*64+text[pos+2]%64) :
        text[pos]==240 && text[pos+1]<144 || text[pos]==244 && text[pos+1]>143 ? -2 :
        pos>4093 || pos+2>=#text ? -5 :
        text[pos+2]/64!=2 ? -3 :
        pos>4092 || pos+3>=#text ? -5 :
        text[pos+3]/64!=2 ? -4 :
        (text[pos]-240)*262144+(text[pos+1]-128)*4096+(text[pos+2]%64)*64+text[pos+3]%64;
}

intent Utf8Next(n:0..1048576,data[n]:u8,pos:0..1048576,end:0..1048576) -> -6..1114111 {
    uses [];
    requires pos<=end && end<=n;
    ensures result==(pos==end ? -6 :
        data[pos]<128 ? data[pos] :
        data[pos]<194 || data[pos]>244 ? -1 :
        pos+1>=end ? -5 :
        data[pos+1]<128 || data[pos+1]>191 ? -2 :
        data[pos]<224 ? (data[pos]-192)*64+data[pos+1]-128 :
        data[pos]<240 ? (
            data[pos]==224 && data[pos+1]<160 || data[pos]==237 && data[pos+1]>159 ? -2 :
            pos+2>=end ? -5 :
            data[pos+2]/64!=2 ? -3 :
            (data[pos]-224)*4096+(data[pos+1]-128)*64+data[pos+2]%64) :
        data[pos]==240 && data[pos+1]<144 || data[pos]==244 && data[pos+1]>143 ? -2 :
        pos+2>=end ? -5 :
        data[pos+2]/64!=2 ? -3 :
        pos+3>=end ? -5 :
        data[pos+3]/64!=2 ? -4 :
        (data[pos]-240)*262144+(data[pos+1]-128)*4096+(data[pos+2]%64)*64+data[pos+3]%64);
}
proc utf8Next implements Utf8Next {
    [end,pos,data] return pos==end ? -6 :
        data[pos]<128 ? data[pos] :
        data[pos]<194 || data[pos]>244 ? -1 :
        pos+1>=end ? -5 :
        data[pos+1]<128 || data[pos+1]>191 ? -2 :
        data[pos]<224 ? (data[pos]-192)*64+data[pos+1]-128 :
        data[pos]<240 ? (
            data[pos]==224 && data[pos+1]<160 || data[pos]==237 && data[pos+1]>159 ? -2 :
            pos+2>=end ? -5 :
            data[pos+2]/64!=2 ? -3 :
            (data[pos]-224)*4096+(data[pos+1]-128)*64+data[pos+2]%64) :
        data[pos]==240 && data[pos+1]<144 || data[pos]==244 && data[pos+1]>143 ? -2 :
        pos+2>=end ? -5 :
        data[pos+2]/64!=2 ? -3 :
        pos+3>=end ? -5 :
        data[pos+3]/64!=2 ? -4 :
        (data[pos]-240)*262144+(data[pos+1]-128)*4096+(data[pos+2]%64)*64+data[pos+3]%64;
}
