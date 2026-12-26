// IEEE 754 binary64 on ordered integer keys. A key is the sign and the
// 63 magnitude bits of one finite value: -0 is not a value, so integer
// order and equality of keys are exactly the order and equality of the
// numbers. Every operation rounds to nearest, ties to even. A result
// outside the finite range is reported and never represented.
// A binary64 spelling has a point between two digits, in source and as a
// quoted graph number. Its remaining form is checked when it is parsed.
unverified proc realToken(text) uses [byte,digit] {
    [byte,text] var i = byte(text,0)==45;
    [i] var first = i;
    [digit,byte,text,i] while (digit(byte(text,i))) { [i] i = i+1; }
    [i,first,byte,text,digit] return i>first && byte(text,i)==46 && digit(byte(text,i+1));
}
// Scratch integer for decimal conversion, in 30-bit limbs.
buffer realLimb[56];

// Round mant * 2^exp2 to a magnitude. A set sticky flag stands for a
// nonzero tail below mant, and then mant must hold at least 55 bits
// unless the value is far below the smallest subnormal. -1 overflows.
unverified proc realPack(mant,exp2,sticky) uses [] {
    [mant] if (mant==0) { [] return 0; }
    [mant] while (mant>=36028797018963968) {
        [sticky,mant] sticky = sticky || mant%2;
        [mant] mant = mant/2;
        [exp2] exp2 = exp2+1;
    }
    [mant] while (mant<18014398509481984) {
        [mant] mant = mant*2;
        [exp2] exp2 = exp2-1;
    }
    [exp2] var e = exp2+1077;
    [e] if (e>=2047) { [] return -1; }
    [e] if (e<1) {
        [e] var d = 1-e;
        [d] if (d>60) { [] return 0; }
        [d] while (d>0) {
            [sticky,mant] sticky = sticky || mant%2;
            [mant] mant = mant/2;
            [d] d = d-1;
        }
        [] e = 1;
    }
    [mant] var q = mant/4;
    [mant] var r = mant%4;
    [r,sticky,q] if (r>=2 && (r==3 || sticky || q%2)) { [q] q = q+1; }
    [q] if (q>=9007199254740992) {
        [q] q = q/2;
        [e] e = e+1;
    }
    [e] if (e>=2047) { [] return -1; }
    [q,e] return q<4503599627370496 ? q : e*4503599627370496+(q-4503599627370496);
}

// Mode 1 adds and mode -1 subtracts. Both keys are finite.
unverified proc realAdd(a,b,mode) uses [realPack,realNone] {
    [a] var sa = a<0;
    [b,mode] var sb = (b<0)!=(mode<0);
    [a,sa] var ma = sa ? -a : a;
    [b] var mb = b<0 ? -b : b;
    [ma] var ea = ma/4503599627370496;
    [mb] var eb = mb/4503599627370496;
    [ea,ma] ma = ea ? ma%4503599627370496+4503599627370496 : ma;
    [eb,mb] mb = eb ? mb%4503599627370496+4503599627370496 : mb;
    [ea] ea = ea ? ea : 1;
    [eb] eb = eb ? eb : 1;
    [ea,eb] if (ea<eb) {
        [ma] var m = ma; [mb] ma = mb; [m] mb = m;
        [ea] var x = ea; [eb] ea = eb; [x] eb = x;
        [sa] var s = sa; [sb] sa = sb; [s] sb = s;
    }
    [ea,eb] var d = ea-eb;
    [ma] ma = ma*8;
    [mb] mb = mb*8;
    [d] if (d>60) { [mb] mb = mb!=0; }
    else {
        [] var lost = 0;
        [d] while (d>0) {
            [lost,mb] lost = lost || mb%2;
            [mb] mb = mb/2;
            [d] d = d-1;
        }
        [lost,mb] if (lost && mb%2==0) { [mb] mb = mb+1; }
    }
    [sa,sb,ma,mb] var total = sa==sb ? ma+mb : ma-mb;
    [total] if (total==0) { [] return 0; }
    [total,sa] var minus = total<0 ? !sa : sa;
    [total] if (total<0) { [total] total = -total; }
    [realPack,total,ea] var mag = realPack(total,ea-1078,0);
    [mag] if (mag<0) { [realNone] return realNone(); }
    [minus,mag] return minus ? -mag : mag;
}

unverified proc realMul(a,b) uses [realPack,realNone] {
    [a,b] var minus = (a<0)!=(b<0);
    [a] var ma = a<0 ? -a : a;
    [b] var mb = b<0 ? -b : b;
    [ma,mb] if (ma==0 || mb==0) { [] return 0; }
    [ma] var ea = ma/4503599627370496;
    [mb] var eb = mb/4503599627370496;
    [ea,ma] ma = ea ? ma%4503599627370496+4503599627370496 : ma;
    [eb,mb] mb = eb ? mb%4503599627370496+4503599627370496 : mb;
    [ea] ea = ea ? ea : 1;
    [eb] eb = eb ? eb : 1;
    [ma] var a1 = ma/134217728;
    [ma] var a0 = ma%134217728;
    [mb] var b1 = mb/134217728;
    [mb] var b0 = mb%134217728;
    [a1,b0,a0,b1] var mid = a1*b0+a0*b1;
    [a0,b0,mid] var tail = a0*b0+(mid%134217728)*134217728;
    [a1,b1,mid,tail] var head = a1*b1+mid/134217728+tail/18014398509481984;
    [tail] tail = tail%18014398509481984;
    // The product is head * 2^54 + tail. Move tail bits up until
    // head carries 55 bits or the tail is exhausted.
    [ea,eb] var e2 = ea+eb-2096;
    [] var p = 9007199254740992;
    [head,p] while (head<18014398509481984 && p>0) {
        [head,tail,p] head = head*2+tail/p;
        [tail,p] tail = tail%p;
        [p] p = p/2;
        [e2] e2 = e2-1;
    }
    [realPack,head,e2,tail] var mag = realPack(head,e2,tail!=0);
    [mag] if (mag<0) { [realNone] return realNone(); }
    [minus,mag] return minus ? -mag : mag;
}

// The divisor is nonzero. 57 quotient bits leave a sticky remainder.
unverified proc realDiv(a,b) uses [realPack,realNone] {
    [a,b] var minus = (a<0)!=(b<0);
    [a] var ma = a<0 ? -a : a;
    [b] var mb = b<0 ? -b : b;
    [mb] if (mb==0) { [realNone] return realNone(); }
    [ma] if (ma==0) { [] return 0; }
    [ma] var ea = ma/4503599627370496;
    [mb] var eb = mb/4503599627370496;
    [ea,ma] ma = ea ? ma%4503599627370496+4503599627370496 : ma;
    [eb,mb] mb = eb ? mb%4503599627370496+4503599627370496 : mb;
    [ea] ea = ea ? ea : 1;
    [eb] eb = eb ? eb : 1;
    [ma] while (ma<4503599627370496) { [ma] ma = ma*2; [ea] ea = ea-1; }
    [mb] while (mb<4503599627370496) { [mb] mb = mb*2; [eb] eb = eb-1; }
    [] var q = 0;
    [] var n = 57;
    [n] while (n>0) {
        [ma,mb] if (ma>=mb) {
            [q] q = q*2+1;
            [ma,mb] ma = ma-mb;
        } else { [q] q = q*2; }
        [ma] ma = ma*2;
        [n] n = n-1;
    }
    [realPack,q,ea,eb,ma] var mag = realPack(q,ea-eb-56,ma!=0);
    [mag] if (mag<0) { [realNone] return realNone(); }
    [minus,mag] return minus ? -mag : mag;
}

// One checked operation on two keys. Code 5 negates its second operand.
unverified proc realApply(code,a,b) uses [realAdd,realMul,realDiv] {
    [code] if (code==1) { [realAdd,a,b] return realAdd(a,b,1); }
    [code] if (code==2) { [realAdd,a,b] return realAdd(a,b,-1); }
    [code] if (code==3) { [realMul,a,b] return realMul(a,b); }
    [code] if (code==4) { [realDiv,a,b] return realDiv(a,b); }
    [b] return -b;
}

// Decimal text: optional minus, digits, a point, digits and an optional
// exponent. At most 18 significant digits. The marker rejects malformed
// text, a magnitude outside the finite range, and a nonzero literal
// that would round to zero.
unverified proc realParse(text) uses [byte,len,realLimb,realPack,realNone] {
    [] var i = 0;
    [byte,text] var minus = byte(text,0)==45;
    [minus] if (minus) { [] i = 1; }
    [] var d = 0;
    [] var kept = 0;
    [] var e10 = 0;
    [] var whole = 0;
    [byte,text,i] var c = byte(text,i);
    [c] while (c>=48 && c<=57) {
        [kept] if (kept<18) {
            [d,c] d = d*10+(c-48);
            [d] if (d) { [kept] kept = kept+1; }
        } else {
            [c] if (c!=48) { [realNone] return realNone(); }
            [e10] e10 = e10+1;
        }
        [whole] whole = whole+1;
        [i] i = i+1;
        [byte,text,i] c = byte(text,i);
    }
    [whole,c] if (!whole || c!=46) { [realNone] return realNone(); }
    [i] i = i+1;
    [byte,text,i] c = byte(text,i);
    [] var places = 0;
    [c] while (c>=48 && c<=57) {
        [kept] if (kept<18) {
            [d,c] d = d*10+(c-48);
            [d] if (d) { [kept] kept = kept+1; }
            [e10] e10 = e10-1;
        } else {
            [c] if (c!=48) { [realNone] return realNone(); }
        }
        [places] places = places+1;
        [i] i = i+1;
        [byte,text,i] c = byte(text,i);
    }
    [places] if (!places) { [realNone] return realNone(); }
    [c] if (c==101 || c==69) {
        [i] i = i+1;
        [byte,text,i] c = byte(text,i);
        [c] var down = c==45;
        [c] if (c==45 || c==43) {
            [i] i = i+1;
            [byte,text,i] c = byte(text,i);
        }
        [] var scale = 0;
        [] var shown = 0;
        [c] while (c>=48 && c<=57) {
            // Keep the same bound as real_read. It exceeds the entire
            // input so ignored digits cannot cancel a fractional prefix.
            [scale] if (scale<10000000) { [scale,c] scale = scale*10+(c-48); }
            [shown] shown = shown+1;
            [i] i = i+1;
            [byte,text,i] c = byte(text,i);
        }
        [shown] if (!shown) { [realNone] return realNone(); }
        [e10,down,scale] e10 = down ? e10-scale : e10+scale;
    }
    [i,len,text] if (i!=len(text)) { [realNone] return realNone(); }
    [d] if (d==0) { [] return 0; }
    [e10] if (e10>400 || e10< -400) { [realNone] return realNone(); }
    [] var j = 0;
    [j] while (j<56) {
        [realLimb,j] realLimb[j] = 0;
        [j] j = j+1;
    }
    [] var sticky = 0;
    [] var shift = 0;
    [e10] if (e10>=0) {
        [realLimb,d] realLimb[0] = d%1073741824;
        [realLimb,d] realLimb[1] = d/1073741824;
        [e10] while (e10>0) {
            [] var carry = 0;
            [] j = 0;
            [j] while (j<56) {
                [realLimb,j,carry] var t = realLimb[j]*10+carry;
                [realLimb,j,t] realLimb[j] = t%1073741824;
                [t] carry = t/1073741824;
                [j] j = j+1;
            }
            [e10] e10 = e10-1;
        }
    } else {
        [realLimb,d] realLimb[46] = d%1073741824;
        [realLimb,d] realLimb[47] = d/1073741824;
        [] shift = 1380;
        [e10] while (e10<0) {
            [] var rem = 0;
            [] j = 56;
            [j] while (j>0) {
                [j] j = j-1;
                [rem,realLimb,j] var t = rem*1073741824+realLimb[j];
                [realLimb,j,t] realLimb[j] = t/10;
                [t] rem = t%10;
            }
            [sticky,rem] sticky = sticky || rem!=0;
            [e10] e10 = e10+1;
        }
    }
    [] var limbTop = 55;
    [limbTop,realLimb] while (limbTop>0 && realLimb[limbTop]==0) { [limbTop] limbTop = limbTop-1; }
    [realLimb,limbTop] var mant = realLimb[limbTop];
    [shift] var e2 = -shift;
    [limbTop] if (limbTop>=1) {
        [mant,realLimb,limbTop] mant = mant*1073741824+realLimb[limbTop-1];
        [limbTop,shift] e2 = 30*(limbTop-1)-shift;
        [limbTop] j = limbTop-1;
        [limbTop] if (limbTop>=2) {
            [realLimb,limbTop] var rest = realLimb[limbTop-2];
            [] var p = 536870912;
            [mant,p] while (mant<18014398509481984 && p>0) {
                [mant,rest,p] mant = mant*2+rest/p;
                [rest,p] rest = rest%p;
                [p] p = p/2;
                [e2] e2 = e2-1;
            }
            [sticky,rest] sticky = sticky || rest!=0;
            [limbTop] j = limbTop-2;
        }
        [j] while (j>0) {
            [j] j = j-1;
            [sticky,realLimb,j] sticky = sticky || realLimb[j]!=0;
        }
    }
    [realPack,mant,e2,sticky] var mag = realPack(mant,e2,sticky);
    [mag] if (mag<=0) { [realNone] return realNone(); }
    [minus,mag] return minus ? -mag : mag;
}

// A binary64 literal is an integer node holding its key. The spelling
// marks the node and is printed back unchanged. Declaration rows keep
// both spelled endpoints for the same reason.
buffer realText[131072];
buffer realExpr[131072];
buffer realVar[24584];
// A local with a declared range. Other locals take the kind of their value.
buffer realTyped[24584];
buffer realLow[24584];
buffer realHigh[24584];
buffer realOutLow[1025];
buffer realOutHigh[1025];
buffer realNode[32800];
buffer realEdge[2];
// A function that mentions binary64 anywhere. Backends without the
// binary64 lowering reject it instead of treating keys as integers.
buffer realUse[1025];

// Print a declared binary64 range in source or graph spelling. A local
// whose kind was inferred has no spelling and takes the full finite range.
unverified proc realRange(lowText,highText,json) uses [quote,put] {
    [lowText] var first = lowText ? lowText : "-1.7976931348623157e308";
    [highText] var last = highText ? highText : "1.7976931348623157e308";
    [json] if (json) { [quote,first] quote(first); } else { [put,first] put(first); }
    [put,json] put(json ? "," : "..");
    [json] if (json) { [quote,last] return quote(last); }
    [put,last] return put(last);
}
// Only the AMD64 backend computes with binary64. Other consumers of a
// checked program reject every definition that does.
unverified proc realReject(consumer) uses [nf,realUse,issue,fnLine] {
    [] var f = 1;
    [f,nf] while (f<=nf[0]) {
        [realUse,f] if (realUse[f]) { [issue,fnLine,f,consumer] issue(fnLine[f],"f64-target",consumer); }
        [f] f = f+1;
    }
    [] return 0;
}
