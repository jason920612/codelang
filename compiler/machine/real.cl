intent SymJoinExt(ka:string, sameL:0..1, endsA:-262143..262143,
                 kb:string, sameR:0..1, endsB:-262143..262143) -> -262143..262143 {
    uses [];
    ensures result == (ka=="join" && sameL==1 ? endsA : kb=="join" && sameR==1 ? -endsB : 0);
}
fn mSymJoin implements SymJoinExt {
    return [ka,sameL,endsA,kb,sameR,endsB] = ka=="join" && sameL==1 ? endsA : kb=="join" && sameR==1 ? -endsB : 0;
}

intent SymSpanCheck(ka:string, kb:string, sameOwner:0..1, sameEnd:0..1) -> 0..1 {
    uses [];
    ensures result == (ka=="span" && kb=="span" && sameOwner==1 && sameEnd==1 ? 1 : 0);
}
fn mSymSpan implements SymSpanCheck {
    return [ka,kb,sameOwner,sameEnd] = ka=="span" && kb=="span" && sameOwner==1 && sameEnd==1 ? 1 : 0;
}

intent SymTextPred<i64>(opId:string, otherOp:string, pred:1..6 @Predicate,
        used:0..32, lx:-9223372036854775808..9223372036854775807,
        hx:-9223372036854775808..9223372036854775807,
        ly:-9223372036854775808..9223372036854775807,
        hy:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (opId=="id" && otherOp=="text" && used<32 &&
        (pred==2 || pred==5) && lx<hy && hx>ly && (lx<hx || ly<hy) ? 1 : 0);
}
fn mSymTextPred implements SymTextPred {
    return [opId,otherOp,used,pred,lx,hy,hx,ly] =
        opId=="id" && otherOp=="text" && used<32 &&
        (pred==2 || pred==5) && lx<hy && hx>ly && (lx<hx || ly<hy) ? 1 : 0;
}

intent SymCorner<i64>(cr[1]:0..1, opA:0..1, opB:0..1,
        orgA:-9223372036854775808..9223372036854775807,
        orgB:-9223372036854775808..9223372036854775807, dir:0..1) -> 0..0 {
    uses [];
    updates cr[0] = cr[0]==1 && opA==0 && opB==0 && (orgA!=orgB ? 1 : 0)==dir ? 1 : 0;
    ensures result == 0;
}
proc mSymCorner implements SymCorner {
    [cr,opA,opB,orgA,orgB,dir] cr[0] = cr[0]==1 && opA==0 && opB==0 && (orgA!=orgB ? 1 : 0)==dir ? 1 : 0;
    [] return 0;
}

intent SymChoiceRow(tag:1..32767, payload:0..32767, covered:0..7, rows[256]:0..32767) -> 0..32767 {
    uses [];
    ensures result == (tag>=33 ? (covered==0 ? tag : payload) : rows[(tag-1)*8+covered]);
}
proc mSymChoiceRow implements SymChoiceRow {
    [tag] if (tag>=33) { [covered,tag,payload] return covered==0 ? tag : payload; }
    [rows,tag,covered] return rows[(tag-1)*8+covered];
}

intent SymDemandLeft(k:string, demand:-1..2, probe:-1..6) -> -1..1 {
    uses [];
    ensures result == (probe!=0 || demand==0 || demand==2 ? 0 :
        k=="!" ? -demand : k=="&&" && demand==1 ? 1 : k=="||" && demand== -1 ? -1 : 0);
}
fn mSymDemandLeft implements SymDemandLeft {
    return [probe,demand,k] = probe!=0 || demand==0 || demand==2 ? 0 :
        k=="!" ? -demand : k=="&&" && demand==1 ? 1 : k=="||" && demand== -1 ? -1 : 0;
}

intent SymLeafKind(k:string) -> 0..4 {
    uses [];
    ensures result == (k=="num" ? 1 : k=="text" ? 2 : k=="at" ? 3 : k=="span" ? 4 : 0);
}
fn mSymLeafKind implements SymLeafKind {
    return [k] = k=="num" ? 1 : k=="text" ? 2 : k=="at" ? 3 : k=="span" ? 4 : 0;
}

// Binary64 values are ordered integer keys: the sign and the 63 magnitude
// bits of one finite value. Integer order and equality of keys are the
// order and equality of the numbers.
// The largest magnitude is 9218868437227405311. This marker is above it.
intent RealNone<i64>() -> 9223372036854775807..9223372036854775807 {
    uses [];
    ensures result == 9223372036854775807;
}
fn realNone implements RealNone {
    return [] = 9223372036854775807;
}

// Decode the magnitude once per field. Subnormals have effective
// exponent one and no implicit leading bit, including at zero.
intent RealExponent<i64>(mag:0..9218868437227405311) -> 1..2046 {
    uses [];
    ensures result==(mag<4503599627370496 ? 1 : mag/4503599627370496);
}
fn realExponent implements RealExponent {
    return [mag] = mag<4503599627370496 ? 1 : mag/4503599627370496;
}
// The key carries the sign. Truncating remainder keeps it on the
// fraction as well, so normal keys add the signed hidden bit directly.
intent RealSignificand<i64>(key:-9218868437227405311..9218868437227405311) -> -9007199254740991..9007199254740991 {
    uses [];
    ensures result==(key<= -4503599627370496 ? key%4503599627370496-4503599627370496 :
        key<4503599627370496 ? key : key%4503599627370496+4503599627370496);
}
proc realSignificand implements RealSignificand {
    [key] if (key> -4503599627370496 && key<4503599627370496) { [key] return key; }
    [key] return key%4503599627370496+(key<0 ? -4503599627370496 : 4503599627370496);
}

// A carry outside the finite range signals failure regardless of sign.
// Arithmetic can round to zero with either sign. A nonzero literal
// must keep a nonzero magnitude. Exact decimal zero is handled before
// this step, including the spelling -0.0.
intent RealSigned<i64>(mag:-1..9218868437227405311, minus:0..1, nonzero:0..1) -> -9218868437227405311..9223372036854775807 {
    uses [RealNone];
    ensures result==(mag<nonzero ? 9223372036854775807 : minus==1 ? -mag : mag);
}
proc realSigned implements RealSigned {
    [mag,nonzero] if (mag<nonzero) { [realNone] return realNone(); }
    [minus,mag] return minus==1 ? -mag : mag;
}

// Every fractional digit lowers the scale. Once 18 significant digits
// fill the coefficient, only trailing zeroes may be dropped. Each raises
// the scale by one, cancelling the change for a fractional zero.
intent RealDecimalDigit<i64>(coefficient:0..999999999999999999, digitByte:48..57,
        scale[1]:-2147483648..2147483647, fraction:0..1) -> -1..999999999999999999 {
    uses [];
    requires scale[0]>= -2147483647 && scale[0]<=2147483646;
    updates scale[0]=scale[0]+(coefficient<100000000000000000 ? 0 : 1)-fraction;
    ensures result==(coefficient<100000000000000000 ? coefficient*10+digitByte-48 :
        digitByte==48 ? coefficient : -1);
}
proc realDecimalDigit implements RealDecimalDigit {
    [scale,coefficient,fraction] scale[0]=scale[0]+(coefficient>=100000000000000000 ? 1 : 0)-fraction;
    [coefficient,digitByte] return coefficient<100000000000000000 ?
        coefficient*10+digitByte-48 : digitByte==48 ? coefficient : -1;
}

// Zero divides nothing. Callers test the whole divisor interval.
intent RealSpansZero<i64>(floor: -9223372036854775807..9223372036854775807,
                          roof: -9223372036854775807..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (floor <= 0 && roof >= 0 ? 1 : 0);
}
fn realSpansZero implements RealSpansZero {
    return [floor,roof] = floor > 0 || roof < 0 ? 0 : 1;
}

// Only the five binary64 operators may enter packed evaluation.
// Scalar evaluation also accepts the corresponding binary32 codes.
intent RealOperator(kind:string, allowSingle:0..1) -> 0..15 {
    uses [];
    ensures result==(kind=="f+" ? 1 : kind=="f-" ? 2 : kind=="f*" ? 3 :
        kind=="f/" ? 4 : kind=="fneg" ? 5 : allowSingle==0 ? 0 :
        kind=="s+" ? 11 : kind=="s-" ? 12 : kind=="s*" ? 13 :
        kind=="s/" ? 14 : kind=="sneg" ? 15 : 0);
}
fn realOperator implements RealOperator {
    return [kind,allowSingle] = kind=="f+" ? 1 : kind=="f-" ? 2 : kind=="f*" ? 3 :
        kind=="f/" ? 4 : kind=="fneg" ? 5 : allowSingle==0 ? 0 :
        kind=="s+" ? 11 : kind=="s-" ? 12 : kind=="s*" ? 13 :
        kind=="s/" ? 14 : kind=="sneg" ? 15 : 0;
}

// Source and graph text keep the ordinary spelling of each operator.
intent RealSpelling(kind: string) -> string {
    uses [];
    ensures result == (kind == "f+" ? "+" : kind == "f-" ? "-" : kind == "f*" ? "*" :
        kind == "f/" ? "/" : kind == "fneg" ? "neg" :
        kind=="s+" ? "+" : kind=="s-" ? "-" : kind=="s*" ? "*" : kind=="s/" ? "/" :
        kind=="sneg" ? "neg" : kind=="i:f32" ? "toF32" : kind=="s:f64" ? "toF64" : kind=="s:sqrt" ? "sqrt" : kind);
}
fn realSpelling implements RealSpelling {
    return [kind] = kind == "f+" ? "+" : kind == "f-" ? "-" : kind == "f*" ? "*" :
        kind == "f/" ? "/" : kind == "fneg" ? "neg" :
        kind=="s+" ? "+" : kind=="s-" ? "-" : kind=="s*" ? "*" : kind=="s/" ? "/" :
        kind=="sneg" ? "neg" : kind=="i:f32" ? "toF32" : kind=="s:f64" ? "toF64" : kind=="s:sqrt" ? "sqrt" : kind;
}

// realSpelling already recovered the source operator. Give each width
// a distinct cache identity, and reject operators such as remainder.
intent RealRename(kind:string, precision:1..2) -> string {
    uses [];
    ensures result==(kind=="+" ? (precision==1 ? "f+" : "s+") :
        kind=="-" ? (precision==1 ? "f-" : "s-") :
        kind=="*" ? (precision==1 ? "f*" : "s*") :
        kind=="/" ? (precision==1 ? "f/" : "s/") :
        kind=="neg" ? (precision==1 ? "fneg" : "sneg") : "");
}
fn realRename implements RealRename {
    return [kind,precision] = kind=="+" ? (precision==1 ? "f+" : "s+") :
        kind=="-" ? (precision==1 ? "f-" : "s-") :
        kind=="*" ? (precision==1 ? "f*" : "s*") :
        kind=="/" ? (precision==1 ? "f/" : "s/") :
        kind=="neg" ? (precision==1 ? "fneg" : "sneg") : "";
}

// At depth d below the first normal bin the quantum grows by 2^d.
// The spacing between aligned significands doubles per exponent.
// Equal exponents copy every bit. At a gap of 56 or larger, only
// the presence of a nonzero discarded suffix can affect the sum.
intent RealAlignment<i64>(a:1..2046, b:1..2046) -> 1..72057594037927936 {
    uses [RealQuantum];
    ensures result==(a==b ? 1 : (a>b ? a-b : b-a)>=56 ? 72057594037927936 :
        2*(1+255*(((a>b ? a-b : b-a)-1)/16%2))*(1+65535*(((a>b ? a-b : b-a)-1)/32%2))*
        (1+255*(((a>b ? a-b : b-a)+7)/16%2))*(1+65535*(((a>b ? a-b : b-a)+7)/32%2))*
        (1+((a>b ? a-b : b-a)-1)%2)*(1+3*(((a>b ? a-b : b-a)-1)/2%2))*(1+15*(((a>b ? a-b : b-a)-1)/4%2)));
}
proc realAlignment implements RealAlignment {
    [a,b] if (a==b) { [] return 1; }
    [a,b,realQuantum] return realQuantum(1-(a>b ? a-b : b-a));
}

// Error radius for a rounded sum or difference, as a nonnegative key.
// At effective exponent 1, both operands and the exact result are
// multiples of the least subnormal, so rounding introduces no error.
// Otherwise half a spacing is 2^(biased-1076). This is a subnormal
// with bit biased-2 set, or a normal with biased exponent biased-53.
intent RealRadius<i64>(biased:1..2046) -> 0..8975674057349398528 {
    uses [RealQuantum];
    ensures result==(biased==1 ? 0 : biased>=54 ? (biased-53)*4503599627370496 :
        2*(1+255*((biased-2)/16%2))*(1+65535*((biased-2)/32%2))*
        (1+255*((biased+6)/16%2))*(1+65535*((biased+6)/32%2))*
        (1+(biased-2)%2)*(1+3*((biased-2)/2%2))*(1+15*((biased-2)/4%2))/2);
}
proc realRadius implements RealRadius {
    [biased] if (biased==1) { [] return 0; }
    [biased] if (biased>=54) { [biased] return (biased-53)*4503599627370496; }
    [realQuantum,biased] return realQuantum(2-biased)/2;
}

// For a blend, keep the start as well as the rounded endpoint. For
// a residual, only the latter is needed. The optional bound can overflow
// even when the actual operation is finite. In that case keep the original.
intent RealEnvelope<i64>(old:-9218868437227405311..9218868437227405311,
        start:-9218868437227405311..9218868437227405311, candidate:-9218868437227405311..9223372036854775807,
        blend:0..1, upperSide:0..1) -> -9218868437227405311..9218868437227405311 {
    uses [];
    ensures result==(candidate>9218868437227405311 ? old : upperSide==1 ?
        (blend==1 && start>candidate ? (old<start ? old : start) : (old<candidate ? old : candidate)) :
        (blend==1 && start<candidate ? (old>start ? old : start) : (old>candidate ? old : candidate)));
}
proc realEnvelope implements RealEnvelope {
    [candidate] if (candidate>9218868437227405311) { [old] return old; }
    [upperSide] if (upperSide==1) {
        [blend,start,candidate] if (blend==1 && start>candidate) { [old,start] return old<start ? old : start; }
        [old,candidate] return old<candidate ? old : candidate;
    }
    [blend,start,candidate] if (blend==1 && start<candidate) { [old,start] return old>start ? old : start; }
    [old,candidate] return old>candidate ? old : candidate;
}

// The weight is a binary64 interval. 4607182418800017408 encodes 1.0.
intent RealWeight<i64>(lowKey:-9218868437227405311..9218868437227405311,
        highKey:-9218868437227405311..9218868437227405311) -> 0..1 {
    uses [];
    ensures result==(lowKey>=0 && lowKey<=highKey && highKey<=4607182418800017408 ? 1 : 0);
}
fn realWeight implements RealWeight {
    return [lowKey,highKey] = lowKey>=0 && lowKey<=highKey && highKey<=4607182418800017408 ? 1 : 0;
}

// Let B=2^55. For a nonzero n-bit integer, the low 55 bits encode
// floor(mant * 2^(55-n)). The next six bits store n, and bit 61
// records a nonzero discarded suffix. Zero has no bits or remainder.
// The balanced comparisons locate the unique bit width in six steps.
intent RealNormalize<i64>(mant:0..9223372036854775807) -> 0..4611686018427387903 {
    uses [];
    ensures result==(mant<2147483648 ? (mant<32768 ? (mant<128 ? (mant<8 ? (mant<2 ? (mant<1 ? 0 :
                            1*36028797018963968+mant*18014398509481984) :
                        (mant<4 ? 2*36028797018963968+mant*9007199254740992 :
                        3*36028797018963968+mant*4503599627370496)) :
                    (mant<32 ? (mant<16 ? 4*36028797018963968+mant*2251799813685248 :
                        5*36028797018963968+mant*1125899906842624) :
                    (mant<64 ? 6*36028797018963968+mant*562949953421312 :
                    7*36028797018963968+mant*281474976710656))) :
                (mant<2048 ? (mant<512 ? (mant<256 ? 8*36028797018963968+mant*140737488355328 :
                        9*36028797018963968+mant*70368744177664) :
                    (mant<1024 ? 10*36028797018963968+mant*35184372088832 :
                    11*36028797018963968+mant*17592186044416)) :
                (mant<8192 ? (mant<4096 ? 12*36028797018963968+mant*8796093022208 :
                    13*36028797018963968+mant*4398046511104) :
                (mant<16384 ? 14*36028797018963968+mant*2199023255552 :
                15*36028797018963968+mant*1099511627776)))) :
            (mant<8388608 ? (mant<524288 ? (mant<131072 ? (mant<65536 ? 16*36028797018963968+mant*549755813888 :
                        17*36028797018963968+mant*274877906944) :
                    (mant<262144 ? 18*36028797018963968+mant*137438953472 :
                    19*36028797018963968+mant*68719476736)) :
                (mant<2097152 ? (mant<1048576 ? 20*36028797018963968+mant*34359738368 :
                    21*36028797018963968+mant*17179869184) :
                (mant<4194304 ? 22*36028797018963968+mant*8589934592 :
                23*36028797018963968+mant*4294967296))) :
            (mant<134217728 ? (mant<33554432 ? (mant<16777216 ? 24*36028797018963968+mant*2147483648 :
                    25*36028797018963968+mant*1073741824) :
                (mant<67108864 ? 26*36028797018963968+mant*536870912 :
                27*36028797018963968+mant*268435456)) :
            (mant<536870912 ? (mant<268435456 ? 28*36028797018963968+mant*134217728 :
                29*36028797018963968+mant*67108864) :
            (mant<1073741824 ? 30*36028797018963968+mant*33554432 :
            31*36028797018963968+mant*16777216))))) :
        (mant<140737488355328 ? (mant<549755813888 ? (mant<34359738368 ? (mant<8589934592 ? (mant<4294967296 ? 32*36028797018963968+mant*8388608 :
                        33*36028797018963968+mant*4194304) :
                    (mant<17179869184 ? 34*36028797018963968+mant*2097152 :
                    35*36028797018963968+mant*1048576)) :
                (mant<137438953472 ? (mant<68719476736 ? 36*36028797018963968+mant*524288 :
                    37*36028797018963968+mant*262144) :
                (mant<274877906944 ? 38*36028797018963968+mant*131072 :
                39*36028797018963968+mant*65536))) :
            (mant<8796093022208 ? (mant<2199023255552 ? (mant<1099511627776 ? 40*36028797018963968+mant*32768 :
                    41*36028797018963968+mant*16384) :
                (mant<4398046511104 ? 42*36028797018963968+mant*8192 :
                43*36028797018963968+mant*4096)) :
            (mant<35184372088832 ? (mant<17592186044416 ? 44*36028797018963968+mant*2048 :
                45*36028797018963968+mant*1024) :
            (mant<70368744177664 ? 46*36028797018963968+mant*512 :
            47*36028797018963968+mant*256)))) :
        (mant<36028797018963968 ? (mant<2251799813685248 ? (mant<562949953421312 ? (mant<281474976710656 ? 48*36028797018963968+mant*128 :
                    49*36028797018963968+mant*64) :
                (mant<1125899906842624 ? 50*36028797018963968+mant*32 :
                51*36028797018963968+mant*16)) :
            (mant<9007199254740992 ? (mant<4503599627370496 ? 52*36028797018963968+mant*8 :
                53*36028797018963968+mant*4) :
            (mant<18014398509481984 ? 54*36028797018963968+mant*2 :
            55*36028797018963968+mant))) :
        (mant<576460752303423488 ? (mant<144115188075855872 ? (mant<72057594037927936 ? (56+(mant%2==0 ? 0 : 64))*36028797018963968+mant/2 :
                (57+(mant%4==0 ? 0 : 64))*36028797018963968+mant/4) :
            (mant<288230376151711744 ? (58+(mant%8==0 ? 0 : 64))*36028797018963968+mant/8 :
            (59+(mant%16==0 ? 0 : 64))*36028797018963968+mant/16)) :
        (mant<2305843009213693952 ? (mant<1152921504606846976 ? (60+(mant%32==0 ? 0 : 64))*36028797018963968+mant/32 :
            (61+(mant%64==0 ? 0 : 64))*36028797018963968+mant/64) :
        (mant<4611686018427387904 ? (62+(mant%128==0 ? 0 : 64))*36028797018963968+mant/128 :
        (63+(mant%256==0 ? 0 : 64))*36028797018963968+mant/256))))));
}
fn realNormalize implements RealNormalize {
    return [mant] = (mant<2147483648 ? (mant<32768 ? (mant<128 ? (mant<8 ? (mant<2 ? (mant<1 ? 0 :
                            1*36028797018963968+mant*18014398509481984) :
                        (mant<4 ? 2*36028797018963968+mant*9007199254740992 :
                        3*36028797018963968+mant*4503599627370496)) :
                    (mant<32 ? (mant<16 ? 4*36028797018963968+mant*2251799813685248 :
                        5*36028797018963968+mant*1125899906842624) :
                    (mant<64 ? 6*36028797018963968+mant*562949953421312 :
                    7*36028797018963968+mant*281474976710656))) :
                (mant<2048 ? (mant<512 ? (mant<256 ? 8*36028797018963968+mant*140737488355328 :
                        9*36028797018963968+mant*70368744177664) :
                    (mant<1024 ? 10*36028797018963968+mant*35184372088832 :
                    11*36028797018963968+mant*17592186044416)) :
                (mant<8192 ? (mant<4096 ? 12*36028797018963968+mant*8796093022208 :
                    13*36028797018963968+mant*4398046511104) :
                (mant<16384 ? 14*36028797018963968+mant*2199023255552 :
                15*36028797018963968+mant*1099511627776)))) :
            (mant<8388608 ? (mant<524288 ? (mant<131072 ? (mant<65536 ? 16*36028797018963968+mant*549755813888 :
                        17*36028797018963968+mant*274877906944) :
                    (mant<262144 ? 18*36028797018963968+mant*137438953472 :
                    19*36028797018963968+mant*68719476736)) :
                (mant<2097152 ? (mant<1048576 ? 20*36028797018963968+mant*34359738368 :
                    21*36028797018963968+mant*17179869184) :
                (mant<4194304 ? 22*36028797018963968+mant*8589934592 :
                23*36028797018963968+mant*4294967296))) :
            (mant<134217728 ? (mant<33554432 ? (mant<16777216 ? 24*36028797018963968+mant*2147483648 :
                    25*36028797018963968+mant*1073741824) :
                (mant<67108864 ? 26*36028797018963968+mant*536870912 :
                27*36028797018963968+mant*268435456)) :
            (mant<536870912 ? (mant<268435456 ? 28*36028797018963968+mant*134217728 :
                29*36028797018963968+mant*67108864) :
            (mant<1073741824 ? 30*36028797018963968+mant*33554432 :
            31*36028797018963968+mant*16777216))))) :
        (mant<140737488355328 ? (mant<549755813888 ? (mant<34359738368 ? (mant<8589934592 ? (mant<4294967296 ? 32*36028797018963968+mant*8388608 :
                        33*36028797018963968+mant*4194304) :
                    (mant<17179869184 ? 34*36028797018963968+mant*2097152 :
                    35*36028797018963968+mant*1048576)) :
                (mant<137438953472 ? (mant<68719476736 ? 36*36028797018963968+mant*524288 :
                    37*36028797018963968+mant*262144) :
                (mant<274877906944 ? 38*36028797018963968+mant*131072 :
                39*36028797018963968+mant*65536))) :
            (mant<8796093022208 ? (mant<2199023255552 ? (mant<1099511627776 ? 40*36028797018963968+mant*32768 :
                    41*36028797018963968+mant*16384) :
                (mant<4398046511104 ? 42*36028797018963968+mant*8192 :
                43*36028797018963968+mant*4096)) :
            (mant<35184372088832 ? (mant<17592186044416 ? 44*36028797018963968+mant*2048 :
                45*36028797018963968+mant*1024) :
            (mant<70368744177664 ? 46*36028797018963968+mant*512 :
            47*36028797018963968+mant*256)))) :
        (mant<36028797018963968 ? (mant<2251799813685248 ? (mant<562949953421312 ? (mant<281474976710656 ? 48*36028797018963968+mant*128 :
                    49*36028797018963968+mant*64) :
                (mant<1125899906842624 ? 50*36028797018963968+mant*32 :
                51*36028797018963968+mant*16)) :
            (mant<9007199254740992 ? (mant<4503599627370496 ? 52*36028797018963968+mant*8 :
                53*36028797018963968+mant*4) :
            (mant<18014398509481984 ? 54*36028797018963968+mant*2 :
            55*36028797018963968+mant))) :
        (mant<576460752303423488 ? (mant<144115188075855872 ? (mant<72057594037927936 ? (56+(mant%2==0 ? 0 : 64))*36028797018963968+mant/2 :
                (57+(mant%4==0 ? 0 : 64))*36028797018963968+mant/4) :
            (mant<288230376151711744 ? (58+(mant%8==0 ? 0 : 64))*36028797018963968+mant/8 :
            (59+(mant%16==0 ? 0 : 64))*36028797018963968+mant/16)) :
        (mant<2305843009213693952 ? (mant<1152921504606846976 ? (60+(mant%32==0 ? 0 : 64))*36028797018963968+mant/32 :
            (61+(mant%64==0 ? 0 : 64))*36028797018963968+mant/64) :
        (mant<4611686018427387904 ? (62+(mant%128==0 ? 0 : 64))*36028797018963968+mant/128 :
        (63+(mant%256==0 ? 0 : 64))*36028797018963968+mant/256))))));
    proof { split mant at 2147483648; }
}

// For n significant bits the leading exponent is exp2+n-1.
// Offset zero denotes the least normal bin. Keep negative offsets to
// choose the wider rounding quantum shared by subnormal values.
intent RealOffset<i64>(exp2:-2304..2048, normalized:0..4611686018427387903) -> -1283..3132 {
    uses [];
    ensures result==(normalized==0 ? 0 : exp2+1021+normalized/36028797018963968%64);
}
fn realOffset implements RealOffset {
    return [exp2,normalized] = normalized==0 ? 0 : exp2+1021+normalized/36028797018963968%64;
}

// A 55-bit significand cannot reach the midpoint once d exceeds 53.
// Split floor(d/8) into floor(d/16) + floor((d+8)/16).
// For 0 <= d <= 54 both terms fit two bits. The four byte factors
// below can contribute at most 48 bits, the final three factors 7.
// The largest possible product including the leading 2 is 2^56.
intent RealQuantum<i64>(offset:-2044..3132) -> 2..72057594037927936 {
    uses [];
    ensures result==(offset>=0 ? 2 : offset<= -55 ? 72057594037927936 :
        2*(1+255*((-offset)/16%2))*(1+65535*((-offset)/32%2))*
        (1+255*((8-offset)/16%2))*(1+65535*((8-offset)/32%2))*
        (1+(-offset)%2)*(1+3*((-offset)/2%2))*(1+15*((-offset)/4%2)));
}
fn realQuantum implements RealQuantum {
    return [offset] = (offset>=0 ? 2 : offset<= -55 ? 72057594037927936 :
        2*(1+255*((-offset)/16%2))*(1+65535*((-offset)/32%2))*
        (1+255*((8-offset)/16%2))*(1+65535*((8-offset)/32%2))*
        (1+(-offset)%2)*(1+3*((-offset)/2%2))*(1+15*((-offset)/4%2)));
}

// A discarded bit below the midpoint breaks a tie upwards. Only an
// exact tie uses the parity of the retained quotient.
// bias is 1 iff there is a discarded suffix or the quotient is odd.
// Since r is integral, adding it can change r>half only at a tie.
intent RealEven<i64>(normalized:0..4611686018427387903, half:2..72057594037927936, sticky:0..1) -> 0..9007199254740992 {
    uses [];
    ensures result==normalized%36028797018963968/(2*half)+
        (normalized%36028797018963968%(2*half)+
        (1-(1-sticky)*(1-normalized/2305843009213693952)*(1-normalized%36028797018963968/(2*half)%2))>half ? 1 : 0);
}
proc realEven implements RealEven {
    [half] var divisor = 2*half;
    [normalized] var mant = normalized%36028797018963968;
    [mant,divisor] var q = mant/divisor;
    [mant,divisor] var r = mant%divisor;
    [sticky,normalized,q] var bias=1-(1-sticky)*(1-normalized/2305843009213693952)*(1-q%2);
    [q,r,bias,half] return q+(r+bias>half ? 1 : 0);
}

// The extra bit from a rounding carry advances the exponent naturally.
// All subnormals start at offset zero, including a carry to normal.
intent RealJoin<i64>(offset:-1283..3132, q:0..9007199254740992) -> -1..9218868437227405311 {
    uses [];
    ensures result==(offset<=0 ? q : offset>2045 ? -1 :
        offset*4503599627370496+q>9218868437227405311 ? -1 : offset*4503599627370496+q);
}
proc realJoin implements RealJoin {
    [offset] if (offset<=0) { [q] return q; }
    [offset] if (offset>2045) { [] return -1; }
    [offset,q] var bits = offset*4503599627370496+q;
    [bits] return bits>9218868437227405311 ? -1 : bits;
}

// Pack the normalized word w from RealNormalize with binary scale e. In the subnormal
// range the half-spacing depends on the distance to the first normal
// bin. In the normal range it is always two significand units.
// This contract specifies the key directly, independently of the
// intermediate offset, quantum, quotient and carry in the procedure.
// For B=2^55 the low field w%B is the significand. Set
// t=e+1021+(w/B)%64, the offset from the first normal bin. The four
// expanded half-spacings in the t<0 case determine respectively the
// quotient, remainder, parity and comparison against the midpoint.
intent RealPack<i64>(w:0..4611686018427387903, e:-2304..2048,
        sticky:0..1) -> -1..9218868437227405311 {
    uses [RealOffset,RealJoin,RealEven,RealQuantum];
    ensures result==(w==0 ? 0 :
        (e+1021+w/36028797018963968%64)<= -55 ? 0 :
        (e+1021+w/36028797018963968%64)<0 ?
        (w%36028797018963968/(2*
            (2*(1+255*((-(e+1021+w/36028797018963968%64))/16%2))*
             (1+65535*((-(e+1021+w/36028797018963968%64))/32%2))*
             (1+255*((8-(e+1021+w/36028797018963968%64))/16%2))*
             (1+65535*((8-(e+1021+w/36028797018963968%64))/32%2))*
             (1+(-(e+1021+w/36028797018963968%64))%2)*
             (1+3*((-(e+1021+w/36028797018963968%64))/2%2))*
             (1+15*((-(e+1021+w/36028797018963968%64))/4%2))))+
        (w%36028797018963968%(2*
            (2*(1+255*((-(e+1021+w/36028797018963968%64))/16%2))*
             (1+65535*((-(e+1021+w/36028797018963968%64))/32%2))*
             (1+255*((8-(e+1021+w/36028797018963968%64))/16%2))*
             (1+65535*((8-(e+1021+w/36028797018963968%64))/32%2))*
             (1+(-(e+1021+w/36028797018963968%64))%2)*
             (1+3*((-(e+1021+w/36028797018963968%64))/2%2))*
             (1+15*((-(e+1021+w/36028797018963968%64))/4%2))))+
        (1-(1-sticky)*(1-w/2305843009213693952)*(1-w%36028797018963968/(2*
            (2*(1+255*((-(e+1021+w/36028797018963968%64))/16%2))*
             (1+65535*((-(e+1021+w/36028797018963968%64))/32%2))*
             (1+255*((8-(e+1021+w/36028797018963968%64))/16%2))*
             (1+65535*((8-(e+1021+w/36028797018963968%64))/32%2))*
             (1+(-(e+1021+w/36028797018963968%64))%2)*
             (1+3*((-(e+1021+w/36028797018963968%64))/2%2))*
             (1+15*((-(e+1021+w/36028797018963968%64))/4%2))))%2))>
            (2*(1+255*((-(e+1021+w/36028797018963968%64))/16%2))*
             (1+65535*((-(e+1021+w/36028797018963968%64))/32%2))*
             (1+255*((8-(e+1021+w/36028797018963968%64))/16%2))*
             (1+65535*((8-(e+1021+w/36028797018963968%64))/32%2))*
             (1+(-(e+1021+w/36028797018963968%64))%2)*
             (1+3*((-(e+1021+w/36028797018963968%64))/2%2))*
             (1+15*((-(e+1021+w/36028797018963968%64))/4%2))) ? 1 : 0)) :
        (e+1021+w/36028797018963968%64)>2045 ? -1 :
        (e+1021+w/36028797018963968%64)*4503599627370496+(w%36028797018963968/4+
        (w%36028797018963968%4+
        (1-(1-sticky)*(1-w/2305843009213693952)*(1-w%36028797018963968/4%2))>2 ? 1 : 0))>9218868437227405311 ? -1 :
        (e+1021+w/36028797018963968%64)*4503599627370496+(w%36028797018963968/4+
        (w%36028797018963968%4+
        (1-(1-sticky)*(1-w/2305843009213693952)*(1-w%36028797018963968/4%2))>2 ? 1 : 0)));
}
proc realPack implements RealPack {
    [w] if (w==0) { [] return 0; }
    [realOffset,e,w] var offset=realOffset(e,w);
    [realEven,w,realQuantum,offset,sticky] var q=realEven(w,realQuantum(offset),sticky);
    [realJoin,offset,q] return realJoin(offset,q);
    // A zero word returns before computing the exponent and rounding.
    proof { split w at 1; }
}

// The product discards 50 bits. The ratio appends 56. Both scales
// must be representable by RealPack even at the subnormal endpoints.
intent RealScale(code:3..4, left:-51..2046, right:-51..2046) -> -2202..2041 {
    uses [];
    ensures result==(code==3 ? left+right-2100 : left-right-56);
}
fn realScale implements RealScale {
    return [code,left,right] = code==4 ? left-right-56 : left+right-2100;
}

// The complete finite domain is the same for inferred locals and
// the explicit declaration printed by the graph writer.
intent RealLocal<i64>(kind:1..2, floorCell[1]:-9223372036854775808..9223372036854775807,
                      roofCell[1]:-9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    updates floorCell[0]=kind==2 ? -5183643170566569984 : -9218868437227405311;
    updates roofCell[0]=kind==2 ? 5183643170566569984 : 9218868437227405311;
    ensures result==0;
}
proc realLocal implements RealLocal {
    [floorCell,kind] floorCell[0]=kind==2 ? -5183643170566569984 : -9218868437227405311;
    [roofCell,kind] roofCell[0]=kind==2 ? 5183643170566569984 : 9218868437227405311;
    [] return 0;
}

// Above 2^53 every binary32 rounding midpoint is a multiple of
// 2^29. Keep the side of each midpoint even when the exact input
// cannot be packed into binary64. A nonempty tail maps to bit 10.
intent SingleBridge<i64>(magnitude:0..9223372036854775807) -> 0..9223372036854775807 {
    uses [];
    ensures result==(magnitude<=9007199254740992 ? magnitude :
        magnitude/2048*2048+(magnitude%2048==0 ? 0 : 1024));
}
proc singleBridge implements SingleBridge {
    [magnitude] if (magnitude<=9007199254740992) { [magnitude] return magnitude; }
    [magnitude] return magnitude/2048*2048+(magnitude%2048==0 ? 0 : 1024);
}

// The sign on an output spelling distinguishes f32 from f64, while
// zero continues to mean an integer. Never print a signed text handle.
intent RealResultKind(spelling:-65535..65535) -> 0..2 {
    uses [];
    ensures result==(spelling<0 ? 2 : spelling>0 ? 1 : 0);
}
fn realResultKind implements RealResultKind {
    return [spelling] = spelling<0 ? 2 : spelling>0 ? 1 : 0;
}

// Source-level unsigned widths share the canonical integer interval,
// including its proof, graph, cache key and unit. No implicit wrap.
intent WordLimit<i64>(name:string) -> 0..4294967295 {
    uses [];
    ensures result==(name=="u8" ? 255 : name=="u16" ? 65535 : name=="u32" ? 4294967295 : 0);
}
fn wordLimit implements WordLimit {
    return [name] = name=="u8" ? 255 : name=="u16" ? 65535 : name=="u32" ? 4294967295 : 0;
}

// Reject any interval crossing either exponent-255 band. On each
// accepted interval the sign is fixed, including the two zero words.
intent SingleFinite<i64>(first:-9223372036854775808..9223372036854775807,
        last:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result==(first<=last && (first>=0 && last<=2139095039 ||
        first>=2147483648 && last<=4286578687) ? 1 : 0);
}
fn singleFinite implements SingleFinite {
    return [first,last] = first<=last && (first>=0 && last<=2139095039 ||
        first>=2147483648 && last<=4286578687) ? 1 : 0;
}

// Encode a signed binary64 key on the binary32 grid, including trial
// endpoints between grid values. The first midpoint rounds to zero,
// the last overflows. For normal binary32 the two biases differ by
// 896 and 29 fraction bits are discarded. Below the first normal,
// half a spacing in significand units is 2^(925-biased). For any
// half-spacing h, floor((s+h-1+(s/(2h))%2)/(2h)) rounds ties to even.
intent SinglePattern<i64>(key:-9223372036854775808..9223372036854775807) -> 0..9223372036854775807 {
    uses [];
    ensures result==(key<= -5183643170835005440 || key>=5183643170835005440 ? 9223372036854775807 :
        (key<0 ? -key : key)<=3931642474694443008 ? 0 :
        (key<0 ? 2147483648 : 0)+((key<0 ? -key : key)>=4039728865751334912 ?
        ((key<0 ? -key : key)-4035225266123964416+268435455+(key<0 ? -key : key)/536870912%2)/536870912 :
        ((4503599627370496+(key<0 ? -key : key)%4503599627370496)+
            (536870912*(1+65535*((896-(key<0 ? -key : key)/4503599627370496)/16%2)+255*((896-(key<0 ? -key : key)/4503599627370496)/8%2))*
            (1+(896-(key<0 ? -key : key)/4503599627370496)%2)*(1+3*((896-(key<0 ? -key : key)/4503599627370496)/2%2))*(1+15*((896-(key<0 ? -key : key)/4503599627370496)/4%2)))-1+
            (4503599627370496+(key<0 ? -key : key)%4503599627370496)/(2*
            (536870912*(1+65535*((896-(key<0 ? -key : key)/4503599627370496)/16%2)+255*((896-(key<0 ? -key : key)/4503599627370496)/8%2))*
            (1+(896-(key<0 ? -key : key)/4503599627370496)%2)*(1+3*((896-(key<0 ? -key : key)/4503599627370496)/2%2))*(1+15*((896-(key<0 ? -key : key)/4503599627370496)/4%2))))%2)/(2*
            (536870912*(1+65535*((896-(key<0 ? -key : key)/4503599627370496)/16%2)+255*((896-(key<0 ? -key : key)/4503599627370496)/8%2))*
            (1+(896-(key<0 ? -key : key)/4503599627370496)%2)*(1+3*((896-(key<0 ? -key : key)/4503599627370496)/2%2))*(1+15*((896-(key<0 ? -key : key)/4503599627370496)/4%2))))));
}
proc singlePattern implements SinglePattern {
    [key] if (key<= -5183643170835005440 || key>=5183643170835005440) { [] return 9223372036854775807; }
    [key] var mag=key<0 ? -key : key;
    [mag] if (mag<=3931642474694443008) { [] return 0; }
    [key] var signBit=key<0 ? 2147483648 : 0;
    [mag] if (mag>=4039728865751334912) {
        [signBit,mag] return signBit+(mag-4035225266123964416+268435455+mag/536870912%2)/536870912;
    }
    [mag] var d=896-mag/4503599627370496;
    [d] var half=536870912*(1+65535*(d/16%2)+255*(d/8%2))*
        (1+d%2)*(1+3*(d/2%2))*(1+15*(d/4%2));
    [mag] var s=4503599627370496+mag%4503599627370496;
    [signBit,s,half] return signBit+(s+half-1+s/(2*half)%2)/(2*half);
}

// Widen an IEEE word exactly. A subnormal of n bits has magnitude
// (word mod 2^31)*2^-149. Its biased exponent is n+873. Use
// n+872 to remove the hidden bit. Both signs of zero share key zero.
// Invalid words, including the overflow marker, stay invalid.
intent SingleImage<i64>(word:-9223372036854775808..9223372036854775807) -> -5183643170566569984..9223372036854775807 {
    uses [];
    ensures result==(word<0 || word>4286578687 || word%2147483648>=2139095040 ? 9223372036854775807 :
        (1-2*(word/2147483648))*
        (word%2147483648<32768 ? (word%2147483648<128 ? (word%2147483648<8 ? (word%2147483648<2 ? (word%2147483648<1 ? 0 :
                        873*4503599627370496+word%2147483648*4503599627370496) :
                    (word%2147483648<4 ? 874*4503599627370496+word%2147483648*2251799813685248 :
                        875*4503599627370496+word%2147483648*1125899906842624)) :
                (word%2147483648<32 ? (word%2147483648<16 ? 876*4503599627370496+word%2147483648*562949953421312 :
                        877*4503599627370496+word%2147483648*281474976710656) :
                    (word%2147483648<64 ? 878*4503599627370496+word%2147483648*140737488355328 :
                        879*4503599627370496+word%2147483648*70368744177664))) :
            (word%2147483648<2048 ? (word%2147483648<512 ? (word%2147483648<256 ? 880*4503599627370496+word%2147483648*35184372088832 :
                        881*4503599627370496+word%2147483648*17592186044416) :
                    (word%2147483648<1024 ? 882*4503599627370496+word%2147483648*8796093022208 :
                        883*4503599627370496+word%2147483648*4398046511104)) :
                (word%2147483648<8192 ? (word%2147483648<4096 ? 884*4503599627370496+word%2147483648*2199023255552 :
                        885*4503599627370496+word%2147483648*1099511627776) :
                    (word%2147483648<16384 ? 886*4503599627370496+word%2147483648*549755813888 :
                        887*4503599627370496+word%2147483648*274877906944)))) :
        (word%2147483648<8388608 ? (word%2147483648<524288 ? (word%2147483648<131072 ? (word%2147483648<65536 ? 888*4503599627370496+word%2147483648*137438953472 :
                        889*4503599627370496+word%2147483648*68719476736) :
                    (word%2147483648<262144 ? 890*4503599627370496+word%2147483648*34359738368 :
                        891*4503599627370496+word%2147483648*17179869184)) :
                (word%2147483648<2097152 ? (word%2147483648<1048576 ? 892*4503599627370496+word%2147483648*8589934592 :
                        893*4503599627370496+word%2147483648*4294967296) :
                    (word%2147483648<4194304 ? 894*4503599627370496+word%2147483648*2147483648 :
                        895*4503599627370496+word%2147483648*1073741824))) :
            word%2147483648*536870912+4035225266123964416)));
}
fn singleImage implements SingleImage {
    return [word] = (word<0 || word>4286578687 || word%2147483648>=2139095040 ? 9223372036854775807 :
        (1-2*(word/2147483648))*
        (word%2147483648<32768 ? (word%2147483648<128 ? (word%2147483648<8 ? (word%2147483648<2 ? (word%2147483648<1 ? 0 :
                        873*4503599627370496+word%2147483648*4503599627370496) :
                    (word%2147483648<4 ? 874*4503599627370496+word%2147483648*2251799813685248 :
                        875*4503599627370496+word%2147483648*1125899906842624)) :
                (word%2147483648<32 ? (word%2147483648<16 ? 876*4503599627370496+word%2147483648*562949953421312 :
                        877*4503599627370496+word%2147483648*281474976710656) :
                    (word%2147483648<64 ? 878*4503599627370496+word%2147483648*140737488355328 :
                        879*4503599627370496+word%2147483648*70368744177664))) :
            (word%2147483648<2048 ? (word%2147483648<512 ? (word%2147483648<256 ? 880*4503599627370496+word%2147483648*35184372088832 :
                        881*4503599627370496+word%2147483648*17592186044416) :
                    (word%2147483648<1024 ? 882*4503599627370496+word%2147483648*8796093022208 :
                        883*4503599627370496+word%2147483648*4398046511104)) :
                (word%2147483648<8192 ? (word%2147483648<4096 ? 884*4503599627370496+word%2147483648*2199023255552 :
                        885*4503599627370496+word%2147483648*1099511627776) :
                    (word%2147483648<16384 ? 886*4503599627370496+word%2147483648*549755813888 :
                        887*4503599627370496+word%2147483648*274877906944)))) :
        (word%2147483648<8388608 ? (word%2147483648<524288 ? (word%2147483648<131072 ? (word%2147483648<65536 ? 888*4503599627370496+word%2147483648*137438953472 :
                        889*4503599627370496+word%2147483648*68719476736) :
                    (word%2147483648<262144 ? 890*4503599627370496+word%2147483648*34359738368 :
                        891*4503599627370496+word%2147483648*17179869184)) :
                (word%2147483648<2097152 ? (word%2147483648<1048576 ? 892*4503599627370496+word%2147483648*8589934592 :
                        893*4503599627370496+word%2147483648*4294967296) :
                    (word%2147483648<4194304 ? 894*4503599627370496+word%2147483648*2147483648 :
                        895*4503599627370496+word%2147483648*1073741824))) :
            word%2147483648*536870912+4035225266123964416)));
    proof { split word at 0; }
}

// Trial keys between two binary32 values may round to an excluded
// endpoint. Select the other neighbour, retaining an exact hit.
// Positive words increase with the key, negative words decrease.
// A trial rounded to zero needs its own sign on the first step.
intent SingleAdjacent<i64>(trial:-9223372036854775808..9223372036854775807,
        nearest:-5183643170566569984..9223372036854775807, word:0..9223372036854775807)
        -> 0..9223372036854775807 {
    uses [];
    ensures result==(nearest==9223372036854775807 || word>4286578687 ? 9223372036854775807 :
        trial==nearest ? word : word==0 || word==2147483648 ? (trial<0 ? 2147483649 : 1) :
        word+(trial>nearest ? 1 : -1)*(word<2147483648 ? 1 : -1));
}
proc singleAdjacent implements SingleAdjacent {
    [nearest,word] if (nearest==9223372036854775807 || word>4286578687) { [] return 9223372036854775807; }
    [trial,nearest] if (trial==nearest) { [word] return word; }
    [word] if (word==0 || word==2147483648) { [trial] return trial<0 ? 2147483649 : 1; }
    [trial,nearest] var step=trial>nearest ? 1 : -1;
    [word,step] return word<2147483648 ? word+step : word-step;
}

// Unary real builtins never participate in paired arithmetic.
intent RealCast(kind:string) -> 0..20 {
    uses [];
    ensures result==(kind=="toF64" ? 6 : kind=="truncI64" ? 7 : kind=="toF32" ? 8 :
        kind=="i:f32" ? 9 : kind=="s:f64" ? 10 : kind=="sqrt" ? 17 : kind=="s:sqrt" ? 18 :
        kind=="f32Bits" ? 19 : kind=="fromBitsF32" ? 20 : 0);
}
fn realCast implements RealCast {
    return [kind] = kind=="toF64" ? 6 : kind=="truncI64" ? 7 : kind=="toF32" ? 8 :
        kind=="i:f32" ? 9 : kind=="s:f64" ? 10 : kind=="sqrt" ? 17 : kind=="s:sqrt" ? 18 :
        kind=="f32Bits" ? 19 : kind=="fromBitsF32" ? 20 : 0;
}

// The tag belongs to this expression. Floating use accumulates for the
// whole function even when a later comparison or cast returns an integer.
// A rejected narrow expression must leave both entries untouched.
intent Classify(expression[1]:0..2, floating[1]:0..1, kind:0..2, wideMode:0..1) -> -1..2 {
    uses [];
    updates expression[0] = kind!=0 && wideMode==0 ? expression[0] : kind;
    updates floating[0] = kind!=0 && wideMode==1 ? 1 : floating[0];
    ensures result==(kind!=0 && wideMode==0 ? -1 : kind);
}
proc classify implements Classify {
    [kind,wideMode] if (kind!=0 && wideMode==0) {
        [expression] expression[0]=expression[0];
        [floating] floating[0]=floating[0];
        [] return -1;
    }
    [expression,kind] expression[0]=kind;
    [floating,kind] floating[0]=kind==0 ? floating[0] : 1;
    [kind] return kind;
}

// Classify by input precision, including already normalized operators.
// Codes 6..10 are conversions, 17 and 18 are roots, 19 and 20 are
// binary32 bit transfers. Reject all other codes and operand pairs.
intent RealConversion(code:1..20, operand:0..2) -> -1..2 {
    uses [];
    ensures result==(operand==0 ? (code==6 ? 1 : code==8 || code==9 || code==20 ? 2 : -1) :
        operand==1 ? (code==7 ? 0 : code==8 ? 2 : code==17 ? 1 : -1) :
        code==6 || code==10 ? 1 : code==7 || code==19 ? 0 : code==17 || code==18 ? 2 : -1);
}
proc realConversion implements RealConversion {
    [operand] if (operand==0) {
        [code] return code==6 ? 1 : code==8 || code==9 || code==20 ? 2 : -1;
    }
    [operand] if (operand==1) { [code] return code==7 ? 0 : code==8 ? 2 : code==17 ? 1 : -1; }
    [code] return code==6 || code==10 ? 1 : code==7 || code==19 ? 0 : code==17 || code==18 ? 2 : -1;
}

// Select a spelling before interning it. On a repeated pass the
// normalized form already has the right spelling.
intent RealCastName(kind:string, operand:0..2) -> string {
    uses [];
    ensures result==(kind=="toF32" && operand==0 ? "i:f32" :
        kind=="toF64" && operand==2 ? "s:f64" : kind=="sqrt" && operand==2 ? "s:sqrt" : kind);
}
proc realCastName implements RealCastName {
    [operand] if (operand==0) { [kind] return kind=="toF32" ? "i:f32" : kind; }
    [operand] if (operand==2) {
        [kind] return kind=="sqrt" ? "s:sqrt" : kind=="toF64" ? "s:f64" : kind;
    }
    [kind] return kind;
}

// The integer interval is exact through 2^24 in binary32 and 2^53 in binary64.
intent RealExact<i64>(single:0..1, lowerKey:-9223372036854775808..9223372036854775807,
                      upperKey:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result==(lowerKey>= (single==1 ? -16777216 : -9007199254740992) &&
        lowerKey<=upperKey && upperKey<=(single==1 ? 16777216 : 9007199254740992) ? 1 : 0);
}
fn realExact implements RealExact {
    let limit [single] = single==1 ? 16777216 : 9007199254740992;
    return [lowerKey,upperKey,limit] = lowerKey>= -limit && lowerKey<=upperKey && upperKey<=limit ? 1 : 0;
}

// At magnitude 2^63 only the negative endpoint fits. No valid value
// can truncate to the positive failure marker. Smaller values retain
// the sign of the fraction in the signed remainder.
// With E = abs(key)/2^52, M = signed significand and E >= 1023,
// the integer is trunc(M * 2^(E-1075)). For a right shift d=1075-E,
// the factors below give 2*2^d (see RealQuantum). The two groups of
// eight-bit shifts use floor(d/16) and floor((d+8)/16). A left shift
// never exceeds ten. The final bound separates the marker from all
// successful results, including the exact negative endpoint.
intent RealIntegral<i64>(key:-9218868437227405311..9218868437227405311) -> -9223372036854775808..9223372036854775807 {
    uses [RealNone,RealQuantum];
    ensures result==(key== -4890909195324358656 ? -9223372036854775808 :
        key< -4890909195324358656 || key>=4890909195324358656 ? 9223372036854775807 :
        (key<0 ? -key : key)/4503599627370496<1023 ? 0 :
        (key<0 ? -key : key)/4503599627370496<1075 ?
        (key%4503599627370496+(key<0 ? -4503599627370496 : 4503599627370496))*2/(
            2*(1+255*((1075-(key<0 ? -key : key)/4503599627370496)/16%2))*
            (1+65535*((1075-(key<0 ? -key : key)/4503599627370496)/32%2))*
            (1+255*((1083-(key<0 ? -key : key)/4503599627370496)/16%2))*
            (1+65535*((1083-(key<0 ? -key : key)/4503599627370496)/32%2))*
            (1+(1075-(key<0 ? -key : key)/4503599627370496)%2)*
            (1+3*((1075-(key<0 ? -key : key)/4503599627370496)/2%2))*
            (1+15*((1075-(key<0 ? -key : key)/4503599627370496)/4%2))) :
        (key%4503599627370496+(key<0 ? -4503599627370496 : 4503599627370496))*(
            ((key<0 ? -key : key)/4503599627370496-1075)>=8 ?
            (((key<0 ? -key : key)/4503599627370496-1075)==10 ? 1024 :
             (((key<0 ? -key : key)/4503599627370496-1075)-7)*256) :
            (1+((key<0 ? -key : key)/4503599627370496-1075)%2)*
            (1+3*(((key<0 ? -key : key)/4503599627370496-1075)/2%2))*
            (1+15*(((key<0 ? -key : key)/4503599627370496-1075)/4%2)))) &&
        (key< -4890909195324358656 || key>=4890909195324358656 ?
            result==9223372036854775807 : result<=9223372036854774784);
}
proc realIntegral implements RealIntegral {
    [key] if (key== -4890909195324358656) { [] return -9223372036854775808; }
    [key] if (key< -4890909195324358656 || key>=4890909195324358656) { [realNone] return realNone(); }
    [key] var biased=(key<0 ? -key : key)/4503599627370496;
    [biased] if (biased<1023) { [] return 0; }
    [key] var mant=(key%4503599627370496+(key<0 ? -4503599627370496 : 4503599627370496));
    [biased] if (biased<1075) {
        [mant,realQuantum,biased] return mant*2/realQuantum(biased-1075);
    }
    [biased] var shift=biased-1075;
    [mant,shift] return mant*(shift>=8 ? (shift==10 ? 1024 : (shift-7)*256) :
        (1+shift%2)*(1+3*(shift/2%2))*(1+15*(shift/4%2)));
    proof { split key at 0; }
}

// A binary64 root >= 2^-511 dominates smaller magnitudes outright.
// Above this cutoff the rounded square is normal and sqrt(RN(x*x))
// rounds back to |x|. Nonnegative additions cannot lower that bound.
// Return -1 on a match, zero to stop, otherwise the remaining depth.
intent RealNormStep<i64>(budget:1..4, radius:0..9218868437227405311,
        plus:0..1, prefix:0..1, suffix:0..1, matchSquare:0..1) -> -1..3 {
    uses [];
    ensures result==(radius<2305843009213693952 ? 0 :
        matchSquare==1 && (plus==0 || prefix==1) ? -1 : plus==1 && suffix==1 ? budget-1 : 0);
}
proc realNormStep implements RealNormStep {
    [radius] if (radius<2305843009213693952) { [] return 0; }
    [matchSquare,plus,prefix] if (matchSquare==1 && (plus==0 || prefix==1)) { [] return -1; }
    [plus,suffix,budget] return plus==1 && suffix==1 ? budget-1 : 0;
}

// The unbiased exponent is biased-1023. An odd exponent needs
// one extra factor of two before extracting the root.
intent RealRootSource<i64>(mant:4503599627370496..9007199254740991,
                           biased:-51..2046) -> 4503599627370496..18014398509481982 {
    uses [];
    ensures result==(biased%2==0 ? mant*2 : mant);
}
fn realRootSource implements RealRootSource {
    return [mant,biased] = biased%2==0 ? mant*2 : mant;
}

// Read two bits at a time from the normalized significand. The
// leading pair is never zero. A zero weight supplies the 26 pairs
// of trailing zeroes of the 106-bit integer mant*2^52.
intent RealRootPair<i64>(mant:4503599627370496..18014398509481982,
                         weight:0..4503599627370496) -> 0..3 {
    uses [];
    ensures result==(weight==0 ? 0 : mant/weight%4) &&
        (weight!=4503599627370496 || result>=1);
}
proc realRootPair implements RealRootPair {
    [weight,mant] return weight==0 ? 0 : mant/weight%4;
    proof { split weight at 4503599627370496; }
}

// Each base-four digit appends two bits to q*q+r. Comparing the
// tail with 4*q avoids forming the square. A negative result carries
// the next root bit and encodes the new remainder as -1-result.
intent RealRootDigit<i64>(q:0..4503599627370495, r:0..9007199254740990,
                          pair:0..3) -> -18014398509481983..18014398509481980 {
    uses [];
    // For integral r and 0<=pair<=3, this is exactly r<=2*q:
    // 4*r+pair<=8*q+3. Keep the signed difference visible so the
    // upper bound can be applied to the encoded result.
    requires 4*q-(4*r+pair)>= -4*q-3;
    // If the bit is one, -1-(-4*q-3) = 2*(2*q+1).
    // If it is zero, the next remainder is at most 2*(2*q).
    ensures result==(4*r+pair>4*q ? 4*q-(4*r+pair) : 4*r+pair) &&
        result<=4*q && result>= -4*q-3 &&
        (result<0 ? 4*r+pair>4*q : 4*r+pair<=4*q) &&
        (result<0 ? -1-result<= -1-(-4*q-3) : result<=4*q);
}
proc realRootDigit implements RealRootDigit {
    [r,pair] var tail=4*r+pair;
    [tail,q] if (tail>4*q) {
        [tail,q] return 4*q-tail;
    }
    [tail] return tail;
}

// After 53 digits the exact square root lies in [q,q+1).
// An integer remainder cannot equal the halfway threshold q+1/4.
// A carry at the top bit automatically increments the result exponent.
intent RealRootRound<i64>(biased:-51..2046, q:4503599627370496..9007199254740991,
                          r:0..18014398509481982) -> 0..9218868437227405311 {
    uses [];
    requires r<=2*q;
    ensures result==((biased+1023)/2-1)*4503599627370496+q+(r>q ? 1 : 0);
}
fn realRootRound implements RealRootRound {
    return [biased,q,r] = ((biased+1023)/2-1)*4503599627370496+q+(r>q ? 1 : 0);
}

// A square root may halve every unit exponent only when each is even.
intent RealRootUnit(power:-32..32) -> -16..17 {
    uses [];
    ensures result==(power%2==0 ? power/2 : 17);
}
fn realRootUnit implements RealRootUnit {
    return [power] = power%2==0 ? power/2 : 17;
}

// IEEE 754 binary64 on ordered integer keys. A key is the sign and the
// 63 magnitude bits of one finite value: -0 is not a value, so integer
// order and equality of keys are exactly the order and equality of the
// numbers. Every operation rounds to nearest, ties to even. A result
// outside the finite range is reported and never represented.
// DecimalStep rejected a byte, or an earlier digit overflowed i64.
// Keep scanning an overflowing prefix (0), switch to a real spelling
// (1 as written, 2 with a separate minus), or reject the token (-1).
// Only graph forms 3 and 4 are quoted. Only digits after a sign count towards prior.
intent RealToken(mode:0..6, json:0..1, form:1..4, prior:0..1,
        c:0..255, next:0..255) -> -1..2 {
    uses [Digit];
    ensures result==(mode<4 || json==1 && form<=2 ? -1 :
        c==46 ? (next>=48 && next<=57 && prior==1 ? (form==2 ? 2 : 1) : -1) :
        c>=48 && c<=57 ? 0 : -1);
}
proc realToken implements RealToken {
    [mode] if (mode<4) { [] return -1; }
    [json,form] if (json==1 && form<=2) { [] return -1; }
    [c] if (c!=46) { [digit,c] return digit(c)-1; }
    [next,digit] if (digit(next)==0) { [] return -1; }
    [prior] if (prior==0) { [] return -1; }
    [form] return form==2 ? 2 : 1;
    // Integer modes reject decimal tokens before inspecting any digits.
    proof { split mode at 4; }
}
// Once a point is recognized, an overflow in the integer prefix is
// immaterial. In an unchecked body, preserve the spelling for a diagnostic
// at the first token (possibly the minus) without conversion or advance.
// -1 invalid, 0 integer, 1 decimal, 2 prepend minus, 3 reject unchecked.
intent RealWord<i64>(decision:-1..2, acc:-9223372036854775808..1, neg:0..1, quoted:0..1,
        json:0..1, head:0..1, rawMode:0..1) -> -1..3 {
    uses [JsonStringRequired];
    ensures result==(decision<0 ? -1 : decision>0 ? (rawMode==1 ? 3 : decision) :
        acc>0 || head==0 ||
        json==1 && (acc< -9007199254740991 && quoted==0 || acc>= -9007199254740991 && quoted==1) ||
        acc== -9223372036854775808 && neg==0 ? -1 : 0);
}
proc realWord implements RealWord {
    [decision] if (decision<0) { [] return -1; }
    [decision] if (decision>0) { [rawMode,decision] return rawMode==1 ? 3 : decision; }
    [acc,head] if (acc>0 || head==0) { [] return -1; }
    [json,quoteInteger,acc,quoted] if (json==1 && quoteInteger(acc)!=quoted) { [] return -1; }
    [neg,acc] return neg==0 && acc== -9223372036854775808 ? -1 : 0;
    proof { split acc at 1; }
}
// -1 marks a missing exponent digit. After reaching 10^7, retain
// the prefix as real_read does. Input length is less than 10^7 so no
// fractional prefix can cancel an exponent that has reached the cap.
intent RealExponentDigit(scale:-1..99999999, c:48..57) -> 0..99999999 {
    uses [];
    ensures result==(scale>=10000000 ? scale : scale<0 ? c-48 : scale*10+(c-48));
}
proc realExponentDigit implements RealExponentDigit {
    [scale] if (scale<0) { [c] return c-48; }
    [scale] if (scale>=10000000) { [scale] return scale; }
    [scale,c] return scale*10+c-48;
}

// The leading operand is exact at this scale. Retain three extra
// bits of the other signed significand. If alignment loses any bit,
// make the truncated quotient odd, moving away from zero even when
// a negative fraction truncated to zero. No shift or sign loop.
intent RealAdd<i64>(major:-9007199254740991..9007199254740991,
        minor:-9007199254740991..9007199254740991, divisor:1..72057594037927936)
        -> -144115188075855857..144115188075855857 {
    uses [];
    ensures result==major*8+minor*8/divisor+
        (minor*8%divisor!=0 && minor*8/divisor%2==0 ? (minor<0 ? -1 : 1) : 0);
}
fn realAdd implements RealAdd {
    return [major,minor,divisor] = major*8+minor*8/divisor+
        (minor*8%divisor!=0 && minor*8/divisor%2==0 ? (minor<0 ? -1 : 1) : 0);
}

// For normalized significands write a=A*B+x, b=C*B+y, B=2^25.
// Then a*b = A*C*B^2 + (A*y+x*C)*B + x*y. Return twice the
// quotient by B^2 plus one iff the remainder is nonzero. The high
// product fits 56 bits, the cross term 54 and the low sum 51.
intent RealMul<i64>(a:4503599627370496..9007199254740991,
                    b:4503599627370496..9007199254740991) -> 36028797018963968..144115188075855871 {
    uses [];
    ensures result==2*((a/33554432)*(b/33554432)+
        ((a/33554432)*(b%33554432)+(a%33554432)*(b/33554432))/33554432+
        ((a%33554432)*(b%33554432)+
            (((a/33554432)*(b%33554432)+(a%33554432)*(b/33554432))%33554432)*33554432)/1125899906842624)+
        (((a%33554432)*(b%33554432)+
            (((a/33554432)*(b%33554432)+(a%33554432)*(b/33554432))%33554432)*33554432)%1125899906842624==0 ? 0 : 1);
}
proc realMul implements RealMul {
    [a] var ah = a/33554432;
    [a] var al = a%33554432;
    [b] var bh = b/33554432;
    [b] var bl = b%33554432;
    [ah,bl,al,bh] var mid = ah*bl+al*bh;
    [al,bl,mid] var tail = al*bl+(mid%33554432)*33554432;
    [ah,bh,mid,tail] var q = ah*bh+mid/33554432+tail/1125899906842624;
    [q,tail] return q*2+(tail%1125899906842624==0 ? 0 : 1);
}

// Seven radix-256 digits give floor(a*2^56/b) and a sticky bit.
// After i digits a*256^i=q*b+r with 0<=r<b. Scaling r by 256
// fits 61 bits. The loose result interval allows 511 for every digit,
// but the equality below uses the exact remainders. Only the first
// digit can exceed 255. Bit zero records whether the cut was inexact.
intent RealDiv<i64>(a:4503599627370496..9007199254740991,
                    b:4503599627370496..9007199254740991) -> 72057594037927936..576460752303423487 {
    uses [];
    ensures result==2*(((((((a*256/b)*256+
        a*256%b*256/b)*256+
        a*256%b*256%b*256/b)*256+
        a*256%b*256%b*256%b*256/b)*256+
        a*256%b*256%b*256%b*256%b*256/b)*256+
        a*256%b*256%b*256%b*256%b*256%b*256/b)*256+
        a*256%b*256%b*256%b*256%b*256%b*256%b*256/b)+
        (a*256%b*256%b*256%b*256%b*256%b*256%b*256%b==0 ? 0 : 1);
}
proc realDiv implements RealDiv {
    [a] var t = a*256;
    [t,b] var q = t/b;
    [t,b] t = t%b*256;
    [q,t,b] q = q*256+t/b;
    [t,b] t = t%b*256;
    [q,t,b] q = q*256+t/b;
    [t,b] t = t%b*256;
    [q,t,b] q = q*256+t/b;
    [t,b] t = t%b*256;
    [q,t,b] q = q*256+t/b;
    [t,b] t = t%b*256;
    [q,t,b] q = q*256+t/b;
    [t,b] t = t%b*256;
    [q,t,b] q = q*256+t/b;
    [q,t,b] return 2*q+(t%b==0 ? 0 : 1);
}

// Scale one 30-bit limb by 10 (down==0) or divide by 10 (down==1).
// Preserves 0..2^30-1 limb range, 0..9 carry/remainder, and exact base-2^30 value.
intent RealLimbStep<i64>(limb[1]:0..1073741823, carry:0..9, down:0..1) -> 0..9 {
    uses [];
    updates limb[0] = (down==0 ? (limb[0]*10+carry)%1073741824 : (carry*1073741824+limb[0])/10);
    ensures result == (down==0 ? (limb[0]*10+carry)/1073741824 : (carry*1073741824+limb[0])%10) &&
        (down==0 ? result*1073741824+(limb[0]*10+carry)%1073741824==limb[0]*10+carry :
                   (carry*1073741824+limb[0])/10*10+result==carry*1073741824+limb[0]);
}
proc realLimbStep implements RealLimbStep {
    [down] if (down==0) {
        [limb,carry] var t = limb[0]*10+carry;
        [limb,t] limb[0] = t%1073741824;
        [t] return t/1073741824;
    }
    [carry,limb] var t = carry*1073741824+limb[0];
    [limb,t] limb[0] = t/10;
    [t] return t%10;
}

buffer realVar[28169]: 0..2;
buffer realText[262144]: 0..65535;
buffer realExpr[262144]: 0..2;
buffer realOutLow[1409]: -65535..65535;
buffer realUse[1409]: 0..1;

// Scratch integer for decimal conversion, in 30-bit limbs.
buffer realLimb[56]: 0..1073741823;
buffer realEdge[2]: -9223372036854775808..9223372036854775807;

intent RealNormWord<i64>(mant: 0..9223372036854775807) -> 0..4611686018427387903 {
    uses [RealNormalize];
    effects [];
    ensures result >= 0;
}
proc realNormWord implements RealNormWord {
    [realNormalize, mant] return realNormalize(mant);
}

intent RealPackWord<i64>(w: 0..4611686018427387903, e: -2304..2048,
        sticky: 0..1) -> -1..9218868437227405311 {
    uses [RealPack];
    effects [];
    ensures result >= -1;
}
proc realPackWord implements RealPackWord {
    [realPack, w, e, sticky] return realPack(w, e, sticky);
}

intent RealAlignWord<i64>(a: 1..2046, b: 1..2046) -> 1..72057594037927936 {
    uses [RealAlignment];
    effects [];
    ensures result >= 1;
}
proc realAlignWord implements RealAlignWord {
    [realAlignment, a, b] return realAlignment(a, b);
}

intent RealSigWord<i64>(key: -9218868437227405311..9218868437227405311)
        -> -9007199254740991..9007199254740991 {
    uses [RealSignificand];
    effects [];
    ensures result >= -9007199254740991;
}
proc realSigWord implements RealSigWord {
    [realSignificand, key] return realSignificand(key);
}

intent SinglePatternWord<i64>(key: -9223372036854775808..9223372036854775807)
        -> 0..9223372036854775807 {
    uses [SinglePattern];
    effects [];
    ensures result >= 0;
}
proc singlePatternWord implements SinglePatternWord {
    [singlePattern, key] return singlePattern(key);
}

intent SingleImageWord<i64>(word: -9223372036854775808..9223372036854775807)
        -> -5183643170566569984..9223372036854775807 {
    uses [SingleImage];
    effects [];
    ensures result >= -5183643170566569984;
}
proc singleImageWord implements SingleImageWord {
    [singleImage, word] return singleImage(word);
}

intent RealExpOf<i64>(key: -9218868437227405311..9218868437227405311) -> 1..2046 {
    uses [Absolute, RealExponent];
    effects [];
    ensures result >= 1;
}
proc realExpOf implements RealExpOf {
    [realExponent, abs, key] return realExponent(abs(key));
}

intent RealAddWord<i64>(major: -9007199254740991..9007199254740991,
        minor: -9007199254740991..9007199254740991, divisor: 1..72057594037927936)
        -> -144115188075855857..144115188075855857 {
    uses [RealAdd];
    effects [];
    ensures result >= -144115188075855857;
}
proc realAddWord implements RealAddWord {
    [realAdd, major, minor, divisor] return realAdd(major, minor, divisor);
}

intent RealSignedWord<i64>(mag: -1..9218868437227405311, minus: 0..1, nonzero: 0..1)
        -> -9218868437227405311..9223372036854775807 {
    uses [RealSigned];
    effects [];
    ensures result >= -9218868437227405311;
}
proc realSignedWord implements RealSignedWord {
    [realSigned, mag, minus, nonzero] return realSigned(mag, minus, nonzero);
}

intent RealApplySqrt<i64>(mant: 4503599627370496..9007199254740991, power: -51..2046)
        -> 0..9223372036854775807 {
    uses [RealRootSource, RealRootPair, RealRootDigit, RealRootRound, RealNone];
    effects [];
    ensures result >= 0;
}
proc realApplySqrt implements RealApplySqrt {
    [realRootSource, mant, power] var radicand: 4503599627370496..18014398509481982 = realRootSource(mant, power);
    [] var weight: 0..4503599627370496 = 4503599627370496;
    [] var remaining: 0..53 = 53;
    [] var root: 0..9007199254740991 = 0;
    [] var rem: 0..18014398509481982 = 0;
    [remaining] while (remaining > 0)
        invariant [remaining, weight, root, rem] remaining >= 0 && remaining <= 53 &&
            weight >= 0 && weight <= 4503599627370496 &&
            root >= 0 && root <= 9007199254740991 &&
            rem >= 0 && rem <= 18014398509481982;
        decreases [remaining] remaining;
    {
        [root, rem] if (root > 4503599627370495 || rem > 9007199254740990) { [realNone] return realNone(); }
        [realRootPair, radicand, weight] var pair: 0..3 = realRootPair(radicand, weight);
        [root, rem, pair] if (4 * root - (4 * rem + pair) < -4 * root - 3) { [realNone] return realNone(); }
        [realRootDigit, root, rem, pair] var step: -18014398509481983..18014398509481980 =
            realRootDigit(root, rem, pair);
        [weight] weight = weight / 4;
        [root, step] root = 2 * root + (step < 0 ? 1 : 0);
        [step] rem = step < 0 ? -1 - step : step;
        [remaining] remaining = remaining - 1;
    }
    [root, rem] if (root < 4503599627370496 || rem > 2 * root) { [realNone] return realNone(); }
    [realRootRound, power, root, rem] return realRootRound(power, root, rem);
}

intent RealApplyPackKey<i64>(code: 3..4,
        mant: 4503599627370496..9007199254740991, power: -51..2046,
        mb: 4503599627370496..9007199254740991, eb: -51..2046, neg: 0..1)
        -> -9218868437227405311..9223372036854775807 {
    uses [RealMul, RealDiv, RealScale, RealNormWord, RealPackWord, RealSigned];
    effects [];
    ensures result >= -9218868437227405311;
}
proc realApplyPackKey implements RealApplyPackKey {
    [code, realMul, realDiv, mant, mb] var packed: 36028797018963968..576460752303423487 =
        code == 3 ? realMul(mant, mb) : realDiv(mant, mb);
    [realScale, code, power, eb] var scale: -2202..2041 = realScale(code, power, eb);
    [realPackWord, realNormWord, packed, scale] var key: -1..9218868437227405311 =
        realPackWord(realNormWord(packed / 2), scale, packed % 2);
    [realSigned, key, neg] return realSigned(key, neg, 0);
}

intent RealApplyMulDivB<i64>(code: 3..4,
        mant: 4503599627370496..9007199254740991, power: -51..2046,
        aNeg: 0..1, b: -9218868437227405311..9218868437227405311)
        -> -9218868437227405311..9223372036854775807 {
    uses [RealNone, Absolute, RealSignificand, RealNormWord, RealExponent, RealApplyPackKey];
    effects [];
    ensures result >= -9218868437227405311;
}
proc realApplyMulDivB implements RealApplyMulDivB {
    [b] if (b == 0) { [realNone] return realNone(); }
    [abs, b] var ab: 0..9218868437227405311 = abs(b);
    [realSignificand, ab] var sb: -9007199254740991..9007199254740991 = realSignificand(ab);
    [sb] if (sb <= 0) { [realNone] return realNone(); }
    [realNormWord, sb] var right: 0..4611686018427387903 = realNormWord(sb);
    [right] var mb: 0..9007199254740991 = right % 36028797018963968 / 4;
    [realExponent, ab, right] var eb: -52..2056 = realExponent(ab) + right / 36028797018963968 % 64 - 53;
    [mb, eb] if (mb < 4503599627370496 || eb < -51 || eb > 2046) { [realNone] return realNone(); }
    [realApplyPackKey, code, mant, power, mb, eb, aNeg, b] return
        realApplyPackKey(code, mant, power, mb, eb, aNeg != (b < 0 ? 1 : 0) ? 1 : 0);
}

intent RealApplyMulDiv<i64>(code: 3..18,
        a: -9218868437227405311..9218868437227405311,
        b: -9218868437227405311..9218868437227405311)
        -> -9218868437227405311..9223372036854775807 {
    uses [RealNone, Absolute, RealSignificand, RealNormWord, RealExponent, RealApplyMulDivB, RealApplySqrt];
    effects [];
    ensures result >= -9218868437227405311;
}
proc realApplyMulDiv implements RealApplyMulDiv {
    [code] if (code != 3 && code != 4 && code != 17 && code != 18) { [realNone] return realNone(); }
    [code, a, b] if (code >= 17 && a < 0 || code == 4 && b == 0) { [realNone] return realNone(); }
    [a, code, b] if (a == 0 || code == 3 && b == 0) { [] return 0; }
    [abs, a] var aa: 0..9218868437227405311 = abs(a);
    [realSignificand, aa] var sa: -9007199254740991..9007199254740991 = realSignificand(aa);
    [sa] if (sa <= 0) { [realNone] return realNone(); }
    [realNormWord, sa] var left: 0..4611686018427387903 = realNormWord(sa);
    [left] var mant: 0..9007199254740991 = left % 36028797018963968 / 4;
    [realExponent, aa, left] var power: -52..2056 = realExponent(aa) + left / 36028797018963968 % 64 - 53;
    [mant, power] if (mant < 4503599627370496 || power < -51 || power > 2046) { [realNone] return realNone(); }
    [code] if (code <= 4) {
        [realApplyMulDivB, code, mant, power, a, b] return realApplyMulDivB(code, mant, power, a < 0 ? 1 : 0, b);
    }
    [realApplySqrt, mant, power] return realApplySqrt(mant, power);
}

intent RealApplyAddSub<i64>(code: 1..2,
        a: -9218868437227405311..9218868437227405311,
        b: -9218868437227405311..9218868437227405311)
        -> -9218868437227405311..9223372036854775807 {
    uses [Absolute, RealExpOf, RealSigWord, RealAlignWord, RealAddWord, RealNormWord, RealPackWord, RealSignedWord];
    effects [];
    ensures result >= -9218868437227405311;
}
proc realApplyAddSub implements RealApplyAddSub {
    [realExpOf, a] var leftPower: 1..2046 = realExpOf(a);
    [realExpOf, b] var rightPower: 1..2046 = realExpOf(b);
    [realSigWord, a] var leftMant: -9007199254740991..9007199254740991 = realSigWord(a);
    [realSigWord, code, b] var rightMant: -9007199254740991..9007199254740991 = realSigWord(code == 1 ? b : -b);
    [realAlignWord, leftPower, rightPower] var unit: 1..72057594037927936 = realAlignWord(leftPower, rightPower);
    [leftPower, rightPower, realAddWord, leftMant, rightMant, unit] var sum: -144115188075855857..144115188075855857 =
        leftPower >= rightPower ? realAddWord(leftMant, rightMant, unit) : realAddWord(rightMant, leftMant, unit);
    [leftPower, rightPower] var topPower: 1..2046 = leftPower >= rightPower ? leftPower : rightPower;
    [realSignedWord, realPackWord, realNormWord, abs, sum, topPower] return
        realSignedWord(realPackWord(realNormWord(abs(sum)), topPower - 1078, 0), sum < 0 ? 1 : 0, 0);
}

// Code 5 negates its second operand. Conversions use only the first.
intent RealApply<i64>(code: -9223372036854775808..9223372036854775807,
        a: -9223372036854775808..9223372036854775807,
        b: -9223372036854775808..9223372036854775807)
        -> -9223372036854775808..9223372036854775807 {
    uses [SinglePatternWord, SingleImageWord, SingleAdjacent, RealIntegral, RealNone, SingleBridge, Absolute, RealNormWord, RealPackWord, RealSigned, RealApplyAddSub, RealApplyMulDiv];
    effects [];
    ensures result >= -9223372036854775808;
}
proc realApply implements RealApply {
    [code] if (code == 19) { [singlePatternWord, a] return singlePatternWord(a); }
    [code] if (code == 20) { [singleImageWord, a] return singleImageWord(a); }
    [code] if (code == 16) {
        [singlePatternWord, a] var raw: 0..9223372036854775807 = singlePatternWord(a);
        [singleImageWord, singleAdjacent, a, raw] return singleImageWord(singleAdjacent(a, singleImageWord(raw), raw));
    }
    [code] if (code == 7) {
        [a] if (a < -9218868437227405311 || a > 9218868437227405311) { [realNone] return realNone(); }
        [realIntegral, a] return realIntegral(a);
    }
    [code] if (code == 10) { [a] return a; }
    // Narrow once per binary32 operation. For sqrt the binary32
    // radicand on [1,4) is at least 2^-48 from a squared midpoint,
    // so the 53-bit root cannot cross a binary32 rounding boundary.
    [code] var single: 0..1 = code >= 8 && code != 17 ? 1 : 0;
    [code] var opCode: -9223372036854775808..9223372036854775807 = code >= 11 && code <= 15 ? code - 10 : code;
    [a] var acc: -9223372036854775808..9223372036854775807 = a;
    [opCode] if (opCode == 5) {
        [b] if (b == -9223372036854775808) { [realNone] return realNone(); }
        [b] acc = -b;
    } else {
        [opCode] if (opCode == 6 || opCode == 9) {
            // The negative endpoint is exact at both precisions.
            [a] if (a == -9223372036854775808) { [] return -4890909195324358656; }
            [opCode, singleBridge, abs, a] var magnitude: 0..9223372036854775807 =
                opCode == 6 ? abs(a) : singleBridge(abs(a));
            [realSigned, realPackWord, realNormWord, magnitude, a]
                acc = realSigned(realPackWord(realNormWord(magnitude), 0, 0), a < 0 ? 1 : 0, 0);
        } else {
            [opCode] if (opCode == 1 || opCode == 2) {
                [a, b] if (a < -9218868437227405311 || a > 9218868437227405311 ||
                        b < -9218868437227405311 || b > 9218868437227405311) {
                    [realNone] return realNone();
                }
                [realApplyAddSub, opCode, a, b] acc = realApplyAddSub(opCode, a, b);
            } else {
                [opCode] if (opCode == 3 || opCode == 4 || opCode == 17 || opCode == 18) {
                    [a, b] if (a < -9218868437227405311 || a > 9218868437227405311 ||
                            b < -9218868437227405311 || b > 9218868437227405311) {
                        [realNone] return realNone();
                    }
                    [realApplyMulDiv, opCode, a, b] acc = realApplyMulDiv(opCode, a, b);
                }
            }
        }
    }
    [single, singleImageWord, singlePatternWord, acc] return single == 1 ? singleImageWord(singlePatternWord(acc)) : acc;
}

intent RealLimbMul10<i64>() -> 0..0 {
    uses [RealLimbStep];
    effects [realLimb];
    ensures result == 0;
}
proc realLimbMul10 implements RealLimbMul10 {
    [] var carry: 0..9 = 0;
    [] var j: 0..56 = 0;
    [j] while (j < 56)
        invariant [j, carry] j >= 0 && j <= 56 && carry >= 0 && carry <= 9;
        decreases [j] 56 - j;
    {
        [realLimbStep, realLimb, j, carry] carry = realLimbStep(realLimb[j, 1], carry, 0);
        [j] j = j + 1;
    }
    [] return 0;
}

intent RealLimbDiv10<i64>() -> 0..9 {
    uses [RealLimbStep];
    effects [realLimb];
    ensures result >= 0 && result <= 9;
}
proc realLimbDiv10 implements RealLimbDiv10 {
    [] var rem: 0..9 = 0;
    [] var j: 0..56 = 56;
    [j] while (j > 0)
        invariant [j, rem] j >= 0 && j <= 56 && rem >= 0 && rem <= 9;
        decreases [j] j;
    {
        [j] j = j - 1;
        [realLimbStep, realLimb, j, rem] rem = realLimbStep(realLimb[j, 1], rem, 1);
    }
    [rem] return rem;
}

intent RealParseScale<i64>(stepCount: 0..400, down: 0..1) -> 0..1 {
    uses [RealLimbMul10, RealLimbDiv10];
    effects [realLimb];
    ensures result >= 0 && result <= 1;
}
proc realParseScale implements RealParseScale {
    [stepCount] var rem: 0..400 = stepCount;
    [] var sticky: 0..1 = 0;
    [rem] while (rem > 0)
        invariant [rem, sticky] rem >= 0 && rem <= 400 && sticky >= 0 && sticky <= 1;
        decreases [rem] rem;
    {
        [down] if (down == 0) {
            [realLimbMul10] realLimbMul10();
        } else {
            [realLimbDiv10] var r: 0..9 = realLimbDiv10();
            [sticky, r] sticky = sticky != 0 || r != 0 ? 1 : 0;
        }
        [rem] rem = rem - 1;
    }
    [sticky] return sticky;
}

intent RealParsePack<i64>(shift: 0..1380, stickyIn: 0..1, minus: 0..1)
        -> -9218868437227405311..9223372036854775807 {
    uses [RealNormWord, RealPackWord, RealSigned];
    effects [realLimb];
    ensures result >= -9218868437227405311;
}
proc realParsePack implements RealParsePack {
    [] var limbTop: 0..55 = 55;
    [limbTop, realLimb] while (limbTop > 0 && realLimb[limbTop] == 0)
        invariant [limbTop] limbTop >= 0 && limbTop <= 55;
        decreases [limbTop] limbTop;
    {
        [limbTop] limbTop = limbTop - 1;
    }
    [realLimb, limbTop] var mant: 0..9223372036854775807 = realLimb[limbTop];
    [shift] var e2: -1410..1620 = -shift;
    [stickyIn] var sticky: 0..1 = stickyIn;
    [] var j: 0..55 = 0;
    [limbTop] if (limbTop >= 1) {
        [mant, realLimb, limbTop] mant = mant * 1073741824 + realLimb[limbTop - 1];
        [limbTop, shift] e2 = 30 * (limbTop - 1) - shift;
        [limbTop] j = limbTop - 1;
        [limbTop] if (limbTop >= 2) {
            [realLimb, limbTop] var rest: 0..1073741823 = realLimb[limbTop - 2];
            [] var p: 0..536870912 = 536870912;
            [] var bits: 0..30 = 30;
            [mant, p, bits] while (mant < 18014398509481984 && p > 0 && bits > 0)
                invariant [mant, rest, p, bits, e2]
                    mant >= 0 && mant <= 9223372036854775807 &&
                    rest >= 0 && rest <= 1073741823 &&
                    p >= 0 && p <= 536870912 &&
                    bits >= 0 && bits <= 30 &&
                    e2 >= -1410 + bits && e2 <= 1620;
                decreases [bits] bits;
            {
                [mant, rest, p] mant = mant * 2 + rest / p;
                [rest, p] rest = rest % p;
                [p] p = p / 2;
                [e2] e2 = e2 - 1;
                [bits] bits = bits - 1;
            }
            [sticky, rest] sticky = sticky != 0 || rest != 0 ? 1 : 0;
            [limbTop] j = limbTop - 2;
        }
        [j] while (j > 0)
            invariant [j, sticky] j >= 0 && j <= 55 && sticky >= 0 && sticky <= 1;
            decreases [j] j;
        {
            [j] j = j - 1;
            [sticky, realLimb, j] sticky = sticky != 0 || realLimb[j] != 0 ? 1 : 0;
        }
    }
    [realPackWord, realNormWord, mant, e2, sticky] var mag: -1..9218868437227405311 =
        realPackWord(realNormWord(mant), e2, sticky);
    [realSigned, mag, minus] return realSigned(mag, minus, 1);
}

intent RealParseExp<i64>(text: 0..65535, start: 0..2147483647, end: 0..2147483647)
        -> -100000000..99999999 {
    uses [RealExponentDigit];
    effects [byte];
    ensures result >= -100000000 && result <= 99999999;
}
proc realParseExp implements RealParseExp {
    [start, end] if (start >= end) { [] return -100000000; }
    [start] var i: 0..2147483647 = start + 1;
    [byte, text, i, end] var c: 0..255 = i < end ? byte(text, i) : 0;
    [c] var down: 0..1 = c == 45 ? 1 : 0;
    [c] if (c == 45 || c == 43) {
        [i, end] if (i >= end) { [] return -100000000; }
        [i] i = i + 1;
        [byte, text, i, end] c = i < end ? byte(text, i) : 0;
    }
    [] var scale: -1..99999999 = -1;
    [i, end, c] while (i < end && c >= 48 && c <= 57)
        invariant [i, end, c, scale]
            i >= 0 && i <= end && c >= 0 && c <= 255 &&
            scale >= -1 && scale <= 99999999;
        decreases [end, i] end - i;
    {
        [scale, c, realExponentDigit] scale = realExponentDigit(scale, c);
        [i] i = i + 1;
        [byte, text, i, end] c = i < end ? byte(text, i) : 0;
    }
    [i, end, scale] if (i != end || scale < 0) { [] return -100000000; }
    [down, scale] return down == 1 ? -scale : scale;
}

intent RealParseFinish<i64>(text: 0..65535, i: 0..2147483647, minus: 0..1,
        d: 0..999999999999999999, e10: -2147483648..2147483647)
        -> -9218868437227405311..9223372036854775807 {
    uses [RealNone, RealParseScale, RealParsePack];
    effects [realLimb, realEdge, capture, num, put, finish];
    ensures result >= -9218868437227405311;
}
proc realParseFinish implements RealParseFinish {
    [d, e10] if (d != 0 && (e10 > 400 || e10 < -400)) { [realNone] return realNone(); }
    // Graph numbers are quoted. If the original exceeds the string
    // limit, write its exact decimal coefficient and scale before rounding.
    [i] if (i > 4096) {
        [capture] capture();
        [num, minus, d] num(minus == 1 ? -d : d);
        [put] put(".0e");
        [num, d, e10] num(d != 0 ? e10 : 0);
        [realEdge, finish] realEdge[0] = finish();
    } else {
        [realEdge, text] realEdge[0] = text;
    }
    [d] if (d == 0) { [] return 0; }
    [] var j: 0..56 = 0;
    [j] while (j < 56)
        invariant [j] j >= 0 && j <= 56;
        decreases [j] 56 - j;
    {
        [realLimb, j] realLimb[j] = 0;
        [j] j = j + 1;
    }
    [] var sticky: 0..1 = 0;
    [] var shift: 0..1380 = 0;
    [e10] if (e10 >= 0) {
        [realLimb, d] realLimb[0] = d % 1073741824;
        [realLimb, d] realLimb[1] = d / 1073741824;
        [realParseScale, e10] sticky = realParseScale(e10, 0);
    } else {
        [realLimb, d] realLimb[46] = d % 1073741824;
        [realLimb, d] realLimb[47] = d / 1073741824;
        [] shift = 1380;
        [realParseScale, e10] sticky = realParseScale(-e10, 1);
    }
    [realParsePack, shift, sticky, minus] return realParsePack(shift, sticky, minus);
}

intent RealParseFrac<i64>(text: 0..65535, start: 0..2147483647, end: 0..2147483647,
        minus: 0..1, dIn: 0..999999999999999999, eIn: -2147483648..2147483647)
        -> -9218868437227405311..9223372036854775807 {
    uses [RealNone, RealParseExp, RealParseFinish];
    effects [realLimb, realEdge, byte, capture, num, put, finish];
    ensures result >= -9218868437227405311;
}
proc realParseFrac implements RealParseFrac {
    [start] var i: 0..2147483647 = start;
    [dIn] var d: 0..999999999999999999 = dIn;
    [eIn] var e10: -2147483648..2147483647 = eIn;
    [byte, text, i, end] var c: 0..255 = i < end ? byte(text, i) : 0;
    [c] if (c < 48 || c > 57) { [realNone] return realNone(); }
    [i, end, c] while (i < end && c >= 48 && c <= 57)
        invariant [i, end, c, d, e10]
            i >= 0 && i <= end && c >= 0 && c <= 255 &&
            d >= 0 && d <= 999999999999999999 &&
            e10 >= -2147483648 && e10 <= 2147483647;
        decreases [end, i] end - i;
    {
        [d] if (d < 100000000000000000) {
            [e10] if (e10 <= -2147483648) { [realNone] return realNone(); }
            [d, c] d = d * 10 + c - 48;
            [e10] e10 = e10 - 1;
        } else {
            [c] if (c != 48) { [realNone] return realNone(); }
        }
        [i] i = i + 1;
        [byte, text, i, end] c = i < end ? byte(text, i) : 0;
    }
    [c] if (c == 101 || c == 69) {
        [realParseExp, text, i, end] var expDelta: -100000000..99999999 = realParseExp(text, i, end);
        [expDelta] if (expDelta < -99999999) { [realNone] return realNone(); }
        [e10, expDelta] var nextE: -2247483647..2247483646 = e10 + expDelta;
        [nextE] if (nextE < -2147483648 || nextE > 2147483647) { [realNone] return realNone(); }
        [nextE] e10 = nextE;
        [end] i = end;
    }
    [i, end] if (i != end) { [realNone] return realNone(); }
    [realParseFinish, text, i, minus, d, e10] return realParseFinish(text, i, minus, d, e10);
}

// Decimal text: optional minus, digits, a point, digits and an optional
// exponent. At most 18 significant digits. The marker rejects malformed
// text, a magnitude outside the finite range, and a nonzero literal
// that would round to zero.
intent RealParse<i64>(text: 0..65535) -> -9218868437227405311..9223372036854775807 {
    uses [RealNone, RealParseFrac];
    effects [realLimb, realEdge, byte, len, capture, num, put, finish];
    ensures result >= -9218868437227405311;
}
proc realParse implements RealParse {
    [len, text] var end: 0..2147483647 = len(text);
    [byte, text] var minus: 0..1 = byte(text, 0) == 45 ? 1 : 0;
    [minus, end] if (minus >= end) { [realNone] return realNone(); }
    [minus] var i: 0..2147483647 = minus;
    [] var d: 0..999999999999999999 = 0;
    [] var e10: -2147483648..2147483647 = 0;
    [byte, text, i] var c: 0..255 = byte(text, i);
    [c] if (c < 48 || c > 57) { [realNone] return realNone(); }
    [i, end, c] while (i < end && c >= 48 && c <= 57)
        invariant [i, end, c, d, e10]
            i >= 0 && i <= end && c >= 0 && c <= 255 &&
            d >= 0 && d <= 999999999999999999 &&
            e10 >= -2147483648 && e10 <= 2147483647;
        decreases [end, i] end - i;
    {
        [d] if (d < 100000000000000000) {
            [d, c] d = d * 10 + c - 48;
        } else {
            [c, e10] if (c != 48 || e10 >= 2147483647) { [realNone] return realNone(); }
            [e10] e10 = e10 + 1;
        }
        [i] i = i + 1;
        [byte, text, i, end] c = i < end ? byte(text, i) : 0;
    }
    [c, i, end] if (c != 46 || i >= end) { [realNone] return realNone(); }
    [realParseFrac, text, i, end, minus, d, e10] return realParseFrac(text, i + 1, end, minus, d, e10);
}

// A binary64 literal is an integer node holding its key. The spelling
// marks the node and is short enough to quote. Declaration rows keep
// both spelled endpoints for the same reason.
// A local with a declared range. Other locals take the kind of their value.
buffer realTyped[28169];
buffer realLow[28169];
buffer realHigh[28169];
buffer realOutHigh[1409];
buffer realNode[45088];
// A function using binary64 needs an i64 contract and typed expressions.
// Keep its classification separate from the reusable expression rows.

// Binary64 arithmetic on keys. Rounding is monotone and each operation is
// monotone in each operand, so the corners of the operand intervals bound
// each result conservatively. A corner outside the finite range rejects the
// operation, as does a divisor interval that contains zero.
unverified proc realValue(e,frame,code,at) uses [singleFinite,realNormStep,realExact,copyVal,symbolic,child,lo,hi,realSpansZero,issue,realApply,min,realNone,interval,arithmeticTerm,op,sameTermOperand,productFloor,formRow,formKind,formA,formB,realWeight,realRadius,realExponent,max,abs,realEnvelope] {
    [symbolic,child,e,frame] var x = symbolic(child[e*8],frame,0);
    [code] var operation=code;
    [code] if (code>=11 && code<=15) { [code] code=code-10; }
    [code] if (code==7 || code==8 || code>=19) {
        [formRow,x] var source=formRow[x];
        [formA,source] var original=formA[source];
        [formKind,source] var kind=formKind[source];
        // Cancel inverse casts only on their exact domains. In particular
        // a word round trip must exclude the negative-zero bit pattern.
        [original,code,kind,hi,lo,realExact] if (original>0 && (
            code==20 && kind=="f32Bits" ||
            code==19 && kind=="fromBitsF32" && (hi[original]<2147483648 || lo[original]>2147483648) ||
            code==8 && kind=="s:f64" ||
            code==7 && (kind=="toF64" || kind=="i:f32") && realExact(kind=="i:f32",lo[original],hi[original]))) {
            [copyVal,original] return copyVal(original,0);
        }
        [code,singleFinite,lo,hi,x] if (code==20 && !singleFinite(lo[x],hi[x])) {
            [issue,at] issue(at,"f32-encoding","invalid word or exponent 255");
        }
    }
    [code,lo,x] if ((code==17 || code==18) && lo[x]<0) { [issue,at] issue(at,"sqrt-domain","negative input"); }
    [code,x,symbolic,child,e,frame] var y = code>=5 ? x : symbolic(child[e*8+1],frame,0);
    [code,realSpansZero,lo,y,hi] if (code==4 && realSpansZero(lo[y],hi[y])) {
        [issue,at,operation] issue(at,"division-by-zero",operation==14 ? "f32 divisor may be zero" : "f64 divisor may be zero");
    }
    // The same finite value subtracted from itself cannot overflow.
    [code,sameTermOperand,x,y] if (code==2 && sameTermOperand(x,y,-1)) { [interval] return interval(0,0,2); }
    [lo,x] var a=lo[x];
    [hi,x] var b=hi[x];
    // Subtraction pairs opposite endpoints. Sorting the images also
    // handles negation and the reversed order of negative f32 words.
    [realApply,operation,a,code,hi,y,lo] var first=realApply(operation,a,code==2 ? hi[y] : lo[y]);
    [realApply,operation,b,code,lo,y,hi] var last=realApply(operation,b,code==2 ? lo[y] : hi[y]);
    [min,first,last] var least=min(first,last);
    [max,first,last] var most=max(first,last);
    [code,a,b] if (code==19 && a<0 && b>=0) { [] least=0; }
    [code] if (code==3 || code==4) {
        [realApply,operation,a,hi,y] var p=realApply(operation,a,hi[y]);
        [realApply,operation,b,lo,y] var q=realApply(operation,b,lo[y]);
        [least,min,p,q] least=min(least,min(p,q));
        [most,max,p,q] most=max(most,max(p,q));
    }
    // The failure marker is greater than every successful result.
    [most,realNone] if (most==realNone()) { [issue,at,code,operation] issue(at,"overflow",operation>=8 ? "cannot prove finite f32 result" : code==7 ? "truncI64" : "cannot prove finite f64 result"); }
    // The original operations, including all four product corners, have
    // passed overflow checks. Only matching values can form a square.
    [code] if (code==3) {
        [productFloor,least,sameTermOperand,x,y] least = productFloor(least,sameTermOperand(x,y,-1));
    }
    // Only follow the actual left spine, never a reconstructed sum.
    // A right leaf contributes a bound only if its entire prefix is
    // nonnegative. Skipping a right operand needs its own sign check.
    [operation,formKind,formRow,y] if (operation==4 && formKind[formRow[y]]=="sqrt") {
        [formA,formRow,y] var radicand=formA[formRow[y]];
        [] var budget=4;
        [budget] while (budget>0) {
            [formRow,radicand] var sumRow=formRow[radicand];
            [formKind,sumRow] var plus=formKind[sumRow]=="f+";
            [formA,sumRow,radicand,plus] var prefix=plus ? formA[sumRow] : radicand;
            [formB,sumRow,radicand,plus] var suffix=plus ? formB[sumRow] : radicand;
            [formRow,suffix] var leaf=formRow[suffix];
            [formKind,leaf,sameTermOperand,x,formA,formB] var matched=formKind[leaf]=="f*" &&
                sameTermOperand(x,formA[leaf],-1) && sameTermOperand(x,formB[leaf],-1);
            [realNormStep,budget,lo,y,plus,prefix,suffix,matched] budget=
                realNormStep(budget,lo[y],plus,lo[prefix]>=0,lo[suffix]>=0,matched);
            [prefix] radicand=prefix;
        }
        [budget] if (budget<0) {
            [least,max] least=max(least,-4607182418800017408);
            [most,min] most=min(most,4607182418800017408);
        }
    }
    [] var rounded = 0;
    [] var centre = 0;
    [operation] if (operation==1) {
        // RN(RN(b-a)*t) lies between 0 and RN(b-a) when 0<=t<=1.
        // Thus a+product is bounded by a and b plus subtraction error.
        [formRow,y] var product = formRow[y];
        [formKind,product] if (formKind[product]=="f*") {
            [formA,product] var span = formA[product];
            [formB,product] var weight = formB[product];
            [formRow,span] var diff = formRow[span];
            [formKind,diff,realWeight,lo,weight,hi,sameTermOperand,x,formB] if (formKind[diff]=="f-" &&
                    realWeight(lo[weight],hi[weight]) && sameTermOperand(x,formB[diff],-1)) {
                [span] rounded = span;
                [formA,diff] centre = formA[diff];
            }
        }
    }
    [operation] if (operation==2) {
        // RN(a+c)-a is c plus the rounding error of the addition.
        [formRow,x] var sum = formRow[x];
        [formKind,sum] if (formKind[sum]=="f+") {
            [sameTermOperand,formA,sum,y,formB] centre = sameTermOperand(formA[sum],y,-1) ? formB[sum] :
                sameTermOperand(formB[sum],y,-1) ? formA[sum] : 0;
            [centre] if (centre) { [x] rounded = x; }
        }
    }
    [rounded] if (rounded) {
        [realRadius,realExponent,max,abs,lo,rounded,hi] var radius =
            realRadius(realExponent(max(abs(lo[rounded]),abs(hi[rounded]))));
        [realEnvelope,least,a,realApply,lo,centre,radius,code] least =
            realEnvelope(least,a,realApply(2,lo[centre],radius),code==1,0);
        [realEnvelope,most,b,realApply,hi,centre,radius,code] most =
            realEnvelope(most,b,realApply(1,hi[centre],radius),code==1,1);
    }
    [interval,least,most] var v = interval(least,most,0);
    [arithmeticTerm,v,op,e,x,y] return arithmeticTerm(v,op[e],x,y);
}
// Only proveLoop requests the entry probe (2), whose result is a bit.
unverified proc symbolic(e,frame,demand) uses [mSymLeafKind,mSymChoiceRow,mSymDemandLeft,containsRow,mSymCorner,mSymTextPred,mSymJoin,mSymSpan,paramUnit,extent,proveWindow,lower,upper,fnName,writeCount,outLo,outHi,builtinHi,builtinNames,groupForm,textChoiceReady,symBound,effectList,bindFlow,guardBasis,scalarAxis,delta,refineOrder,realCast,target,inRange,mRecords,mVariantMember,mProofSite,realOperator,realValue,loopPredicate,loopOperands,orderSign,decideRelation,widthBase,mergeRange,abs,prefixOrder,orderAnswer,joinSize,literalId,compareValues,narrow,textEndpoint,issue,joinText,max,textConsequence,termOp,addOrder,orderLeft,orderRight,orderDir,precedes,comparisonCode,relation,strings,orderCount,termCount,textRank,textBytes,len,byte,count,partialProduct,knownOrder,collectChoices,choiceTarget,pendingArms,formKind,formA,formB,choiceRows,formRow,sameTermOperand,divisionSource,quotientPair,rejoinParts,lo,hi,resolveRead,arithmeticTerm,readCell,chargeSteps,steps,error,loc,op,interval,val,checked,refine,copyVal,env,slot,symbolicCall,symbolic,child,add,multiply,divide,compareReads,collecting,pre,spec,currentFn,facts,arity,disjointCount,recordChoice,choiceInfo,choiceKind,direction,activeCall,recordDistinct,disjointLeft,disjointRight,corner,opaque,origin] {
    [op,e] var k = op[e];
    [slot,e] var mode = slot[e];
    [mode] var ordered = mode==2;
    [e] var e8 = e*8;
    [val,e] var ve = val[e];
    [target,e] var tg = target[e];
    [loc,e] var at = loc[e];
    [spec,currentFn] var curSpec = spec[currentFn[0]];
    [] var probe = 0;
    [demand] if (demand==2) {
        [loopPredicate,k,ordered] probe = loopPredicate(k,ordered);
        [probe,loopOperands,op,child,e8] if (probe<=0 || !loopOperands(op[child[e8]],op[child[e8+1]])) {
            [probe,lo,symbolic,e] return probe<0 && !lo[symbolic(e,0,0)];
        }
    } else {
        [mProofSite,at] mProofSite[0] = at;
        [chargeSteps,steps] var charged = chargeSteps(steps,1);
        [charged,error] if (!charged && error("proof-budget")) {}
    }
    [mSymLeafKind,k] var lk = mSymLeafKind(k);
    [lk] if (lk) {
        [lk,frame,checked,refine,copyVal,at,readCell,e,interval,effectList,curSpec,ve,textRank,len] return
            lk>2 ? (frame<0 && lk==3 ? checked(refine(copyVal(-frame,0),at),at) : readCell(e,frame,0,0)) :
            interval(lk==1 || effectList[curSpec] && !frame ? ve : textRank(len(ve),ve),0,2);
    }
    [k] if (k=="id") {
        [env,frame,mode] var sourceRow = env[frame+mode];
        [opaque,sourceRow,orderCount] if (opaque[sourceRow] && orderCount[0]) {
            [scalarAxis,sourceRow,mode,arity,currentFn,frame,collecting] var axis =
                scalarAxis(sourceRow,mode,arity[currentFn[0]],frame,collecting[0]);
            [axis,refineOrder,sourceRow] if (axis>=0 && refineOrder(-sourceRow)) {
                [guardBasis,origin,sourceRow,delta,axis,opaque,orderCount,lo,hi] guardBasis(
                    origin[sourceRow,1],delta[sourceRow*16+axis,1],opaque[sourceRow,1],orderCount[3,1],lo[sourceRow],hi[sourceRow]);
            }
        }
        [resolveRead,checked,refine,copyVal,sourceRow,at] return resolveRead(checked(refine(copyVal(sourceRow,0),at),at),at,1);
    }
    [k] if (k=="call") {
        [spec,tg] var cs = spec[tg];
        [tg,mode] if (!tg || mode>1) {
            [] var bj = 0;
            [bj,count,e] while (bj<count[e]) {
                [cs,bj] var p = cs*8+bj;
                [child,e8,bj] var callArg = child[e8+bj];
                [cs,extent,p,proveWindow,callArg,frame,symbolic,inRange,lower,paramUnit,upper,issue,at,fnName,tg] if (
                    cs && extent[p+16384] ? proveWindow(callArg,frame) :
                    !inRange(symbolic(callArg,frame,0),lower[p],paramUnit[p]=="$string" ? 65535 : upper[p]) &&
                    cs && issue(at,"argument-range",fnName[tg])) {}
                [bj] bj = bj+1;
            }
            [corner] corner[0] = 0;
            [cs,builtinNames,builtinHi,ve,len] var bhi = !cs && builtinNames[0] ? builtinHi(ve,len(ve),builtinNames) : 0;
            [cs,writeCount,bindFlow,effectList,curSpec,interval,symBound,mode,bhi,outLo,outHi] return
                cs && writeCount[cs] && bindFlow(-effectList[curSpec],-2,0,0,0,0) ? 0 :
                interval(cs ? outLo[cs] : symBound(bhi,1),cs ? (mode%2 ? 65535 : outHi[cs]) : bhi,1);
        }
        [symbolicCall,e,frame] var out = symbolicCall(e,frame);
        [bindFlow,effectList,cs,mode,interval,out] return bindFlow(-effectList[cs],-2,0,0,0,0) ? 0 :
            mode ? interval(0,65535,1) : out;
    }
    else {
        // Floating-point arithmetic takes no integer path below.
        [realOperator,realCast,k] var realCode = realOperator(k,1)+realCast(k);
        [realCode] if (realCode) { [realValue,e,frame,realCode,at] return realValue(e,frame,realCode,at); }
    }
    // Prove membership by containment before replaying alternatives.
    // Each row must be covered by a direct equality in this very query.
    [k,frame] if (k=="||" && frame>=0) {
        [collectChoices,child,e8,frame] var amount = collectChoices(child[e8],child[e8+1],frame,-1);
        [amount,choiceTarget] if (amount && choiceTarget[0]>=33) {
            [choiceTarget] var targetRow = choiceTarget[0];
            [containsRow,pendingArms,amount,targetRow] var matched = containsRow(pendingArms,amount,targetRow);
            [matched,formKind,targetRow] if (!matched && formKind[targetRow]=="choice") {
                [formA,targetRow] var tag = formA[targetRow];
                [tag,formB,targetRow] var covered = tag<=32 ? formB[targetRow] : 2;
                [] matched = 1;
                [covered,matched] while (covered && matched) {
                    [covered] covered = covered-1;
                    [containsRow,pendingArms,amount,mSymChoiceRow,tag,formB,targetRow,covered,choiceRows] matched =
                        containsRow(pendingArms,amount,mSymChoiceRow(tag,formB[targetRow],covered,choiceRows));
                }
            }
            [matched] if (matched) { [interval] return interval(1,0,2); }
        }
    }
    // Only a terminal rejection of the entry guard can discard a sign.
    // Evaluate both sides of arithmetic and the test of ?: without a demand.
    [symbolic,child,e8,frame,mSymDemandLeft,k,demand,probe] var x = symbolic(child[e8],frame,mSymDemandLeft(k,demand,probe));
    [k] if (k=="?:" || k=="&&" || k=="||") {
        [k,lo,x,symbolic,child,e8,frame,demand] return k!="?:" && (k=="&&")!=lo[x] ? x :
            symbolic(child[e8+(k=="?:" && !lo[x] ? 2 : 1)],frame,demand);
    }
    [k] if (k=="!" || k=="#") {
        // Length is monotone on ranks. Preserve the value identity on
        // repeated uses, but never infer equal contents from equal widths.
        [k,interval,lo,x,checked,arithmeticTerm,at] return k=="!" ? interval(!lo[x],0,2) : checked(arithmeticTerm(0,k,x,x),at);
    }
    [k] if (k=="neg") {
        [formKind,formRow,x] if (formKind[formRow[x]]=="neg") {
            [checked,refine,copyVal,formB,formRow,x,at] return checked(refine(copyVal(formB[formRow[x]],0),at),at);
        }
        [interval] var zero = interval(0,0,2);
        [checked,arithmeticTerm,add,zero,x,at,k] return checked(arithmeticTerm(add(zero,x,-1,at),k,zero,x),at);
    }
    [symbolic,child,e8,frame] var y = symbolic(child[e8+1],frame,0);
    // Check the payload itself before adding the case offset. A result
    // within the full packed interval could still designate the next case.
    [k,tg,inRange,y,mRecords,mVariantMember,issue,at] if (k=="+" && tg &&
            !inRange(y,0,mRecords[mVariantMember(tg,":")]-1) && issue(at,"variant-range",tg)) {}
    [probe] if (probe) {
        [decideRelation,probe,orderSign,lo,x,hi,y] var truth = decideRelation(probe,orderSign(lo[x],hi[y]),orderSign(hi[x],lo[y]));
        [truth,orderAnswer,probe,knownOrder,x,y] return !(truth==2 ? orderAnswer(probe,knownOrder(x,y,0)) : truth);
    }
    // Preserve the original operands for contents, error order and slices.
    [x] var leftWidth = x;
    [y] var rightWidth = y;
    [k,mode] var concat = k=="+" && mode==3;
    [formRow,x] var a = formRow[x];
    [formRow,y] var b = formRow[y];
    [formA,a] var fa = formA[a];
    [formKind,a] var ka = formKind[a];
    [formB,a] var endsA = formB[a];
    [formB,b] var endsB = formB[b];
    [formKind,b] var kb = formKind[b];
    [formA,b] var fb = formA[b];
    [concat] if (concat) {
        [hi,x] if (!hi[x]) { [y] return y; }
        [hi,y] if (!hi[y]) { [x] return x; }
        // Both children have been checked. Equal lengths or a common
        // endpoint alone cannot establish a contiguous sequence of bytes.
        [mSymSpan,ka,kb,sameTermOperand,fa,fb,formB,endsA,formA,endsB] if (
            mSymSpan(ka,kb,sameTermOperand(fa,fb,0),sameTermOperand(formB[endsA],formA[endsB],0))) {
            [readCell,e,frame,a,b] return readCell(e,frame,a,b);
        }
        [checked,arithmeticTerm,x,at] leftWidth = checked(arithmeticTerm(0,"#",x,x),at);
        [checked,arithmeticTerm,y,at] rightWidth = checked(arithmeticTerm(0,"#",y,y),at);
    }
    // Group two byte lengths before a fixed offset. The original inner
    // expression has already been checked. Each new partial sum is at
    // most 12288, including on a path where the requested join cannot fit.
    [] var grouped = 0;
    [k,hi,leftWidth,lo,rightWidth] if (k=="+" && hi[leftWidth]!=lo[leftWidth] && hi[rightWidth]!=lo[rightWidth]) {
        [formRow,leftWidth] var front = formRow[leftWidth];
        [groupForm,front,formKind,formRow,rightWidth] var group = groupForm(front,formKind[front],formRow[rightWidth],formKind[formRow[rightWidth]]);
        [group] if (group) {
            [formA,group] var p = formA[group];
            [formB,group] var q = formB[group];
            [widthBase,formKind,formRow,p,q,lo,hi] var keep = widthBase(
                formKind[formRow[p]]=="#",formKind[formRow[q]]=="#",lo[p],hi[p],lo[q],hi[q]);
            [keep] if (keep) {
                [checked,add,leftWidth,rightWidth,at] var priorSum =
                    checked(add(leftWidth,rightWidth,0,at),at);
                [checked,add,keep,p,q,group,front,rightWidth,leftWidth,at] grouped =
                    checked(add(checked(add(keep==1 ? p : q,group==front ? rightWidth : leftWidth,0,at),at),keep==1 ? q : p,0,at),at);
                // A remaining-capacity guard can mention the original pair.
                [narrow,lo,hi,grouped,priorSum] narrow(lo[grouped,1],hi[grouped,1],lo[priorSum],hi[priorSum]);
                [checked,grouped,at] checked(grouped,at);
            }
        }
    }
    // Joins and ordered comparisons share the same literal test.
    // An interned ID is usable only if its byte count also matches.
    [concat,ordered,literalId,lo,x,hi,strings] var firstId = concat || ordered ? literalId(lo[x],hi[x],strings[1]) : 0;
    [firstId,literalId,lo,y,hi,strings] var lastId = firstId ? literalId(lo[y],hi[y],strings[1]) : 0;
    [lastId,len,firstId,textBytes,lo,x,y] var literals = lastId &&
        len(firstId)==textBytes(lo[x]) && len(lastId)==textBytes(lo[y]);
    [concat] if (concat) {
        [grouped,checked,add,leftWidth,rightWidth,at] var total = grouped ? grouped :
            checked(add(leftWidth,rightWidth,0,at),at);
        [hi,total,compareValues,interval,at,e,issue] if (hi[total]>4096 && !compareValues(total,interval(4096,0,2),3,at,e,0) && issue(at,"string-length","cannot prove concatenation fits")) {}
        [narrow,lo,total,hi] narrow(lo[total,1],hi[total,1],0,4096);
        [checked,total,at] checked(total,at);
        [literals] if (literals) {
            [joinText,firstId,lastId] var literal = joinText(firstId,lastId);
            [strings,max,literal] strings[1] = max(strings[1],literal);
            [interval,textRank,len,literal] return interval(textRank(len(literal),literal),0,2);
        }
        // Store the exact width independently from the ordered pair.
        // Repeated doubling must never expand an expression tree.
        [interval,textEndpoint,lo,total,hi] var resultRow =
            interval(textEndpoint(lo[total],0),textEndpoint(hi[total],1),0);
        [joinSize,resultRow,total] joinSize[resultRow] = total;
        [checked,arithmeticTerm,resultRow,x,y,at] return checked(arithmeticTerm(resultRow,"join",x,y),at);
    }
    [k] if (k=="+" || k=="-") {
        [k,sameTermOperand,lo,hi,x,y,rejoinParts,at] var joined =
            k=="+" || (!sameTermOperand(x,y,-1) && (lo[y] || hi[y])) ? rejoinParts(k,x,y,at,0) : 0;
        [joined,grouped,checked,arithmeticTerm,add,x,y,k,at] return joined ? checked(joined,at) :
            grouped ? grouped : checked(arithmeticTerm(add(x,y,k=="+" ? 1 : -1,at),k,x,y),at);
    }
    [k] if (k=="*") {
        [ka] var leftQuotient = ka=="/";
        [kb] var rightQuotient = kb=="/";
        [leftQuotient,sameTermOperand,endsA,y] var matchedLeft = leftQuotient && sameTermOperand(endsA,y,0);
        [quotientPair,a,b,leftQuotient,rightQuotient,matchedLeft,sameTermOperand,endsB,x] var pair =
            quotientPair(a,b,leftQuotient,rightQuotient,matchedLeft,
                !matchedLeft && rightQuotient && sameTermOperand(endsB,x,0));
        [pair] if (pair) { [checked,rejoinParts,k,x,y,at,pair] return checked(rejoinParts(k,x,y,at,pair),at); }
        [leftQuotient,partialProduct,fa,lo,endsA,hi,y,knownOrder] var partial = leftQuotient ?
            partialProduct(fa,lo[endsA],hi[endsA],lo[y],hi[y],knownOrder(y,endsA,0)) : 0;
        [partial,rightQuotient,partialProduct,fb,lo,endsB,hi,x,knownOrder] partial = !partial && rightQuotient ?
            partialProduct(fb,lo[endsB],hi[endsB],lo[x],hi[x],knownOrder(x,endsB,0)) : partial;
        [checked,arithmeticTerm,multiply,x,y,at,partial,k] return checked(arithmeticTerm(multiply(x,y,at,partial),k,x,y),at);
    }
    [k] if (k=="/" || k=="%") {
        // Check the operation as written before using any whole-part law.
        [divide,e,x,y] var value = divide(e,x,y);
        [divisionSource,x,fa,ka,sameTermOperand,endsA,y,k] var original =
            divisionSource(x,fa,ka=="whole",ka=="whole" && sameTermOperand(endsA,y,0),k=="%");
        [original,interval,value,x,y,checked,arithmeticTerm,k,at] return !original ? interval(0,0,2) :
            checked(value<=x || value<=y ? value : arithmeticTerm(value,k,original,y),at);
    }
    [mode] if (mode) {
        [comparisonCode,byte,k] var predicate = comparisonCode(byte(k,0),byte(k,1));
        // Appending bytes cannot move a prefix backwards.
        [mSymJoin,ka,sameTermOperand,fa,y,endsA,kb,fb,x,endsB] var extension =
            mSymJoin(ka,sameTermOperand(fa,y,-1),endsA,kb,sameTermOperand(fb,x,-1),endsB);
        [extension] if (extension) {
            [checked,arithmeticTerm,abs,extension,at] var suffixSize = checked(arithmeticTerm(0,"#",abs(extension),abs(extension)),at);
            [orderAnswer,predicate,prefixOrder,extension,lo,suffixSize,hi] var verdict = orderAnswer(predicate,prefixOrder(extension<0,lo[suffixSize],hi[suffixSize]));
            [verdict] if (verdict!=2) { [interval,verdict] return interval(verdict,0,2); }
        }
        // Slices sharing an owner and start are ordered by their ends.
        // Without a shared prefix, orderAnswer leaves the result unknown.
        [] var sliceSide = 3;
        [mSymSpan,ka,kb,sameTermOperand,fa,fb,formA,endsA,endsB] if (mSymSpan(ka,kb,
            sameTermOperand(fa,fb,0),sameTermOperand(formA[endsA],formA[endsB],0))) {
            [knownOrder,formB,endsA,endsB] sliceSide = knownOrder(formB[endsA],formB[endsB],0);
        } else {
            [ka,hi,formA,endsA,sameTermOperand,fa,y] var leftPrefix =
                ka=="span" && !hi[formA[endsA]] && sameTermOperand(fa,y,0);
            [leftPrefix,kb,hi,formA,endsB,sameTermOperand,fb,x] if (leftPrefix ||
                kb=="span" && !hi[formA[endsB]] && sameTermOperand(fb,x,0)) {
                [leftPrefix,y,x] var whole = leftPrefix ? y : x;
                [mergeRange,leftPrefix,knownOrder,formB,endsA,endsB,checked,arithmeticTerm,whole,at] sliceSide =
                    mergeRange(leftPrefix ? -2 : 2,knownOrder(formB[leftPrefix ? endsA : endsB],checked(arithmeticTerm(0,"#",whole,whole),at),0),!leftPrefix);
            }
        }
        [orderAnswer,predicate,sliceSide] var sliceAnswer = orderAnswer(predicate,sliceSide);
        [sliceAnswer] if (sliceAnswer!=2) { [interval,sliceAnswer] return interval(sliceAnswer,0,2); }
        // Byte length encodings have no lexicographic meaning. Give each
        // string a separate position in the finite order of this proof path.
        // Zero belongs only to the empty string. Equal strings share a row.
        // A length or byte term alone cannot provide ordering evidence.
        [ordered,orderCount,termCount] var prior = !ordered && orderCount[0] ? termCount[0] : 0;
        [prior,termOp] while (prior && termOp[prior-1]!="lex") { [prior] prior = prior-1; }
        // An unconstrained text parameter can match the literal or miss
        // it on either side. Rank order is private to the verifier. Keep
        // only equality or a symmetric exclusion, never a directed sign.
        [textChoiceReady,ordered,prior,frame,demand,collecting,pre,curSpec,facts] if (textChoiceReady(ordered,prior,frame,demand,collecting[0],pre[curSpec],facts[0])) {
            [op,child,e8] var reverseText = op[child[e8]]=="text";
            [child,e8,reverseText] var subjectText = child[e8+reverseText];
            [mSymTextPred,op,subjectText,child,e8,reverseText,predicate,slot,arity,currentFn,disjointCount,lo,x,hi,y] if (mSymTextPred(
                    op[subjectText],op[child[e8+1-reverseText]],predicate,
                    slot[subjectText]<arity[currentFn[0]] ? disjointCount[0] : 32,lo[x],hi[x],lo[y],hi[y])) {
                [sameTermOperand,x,y] if (sameTermOperand(x,y,-2)) { [interval,relation,predicate] return interval(relation(predicate,1),0,2); }
                [knownOrder,x,y] if (knownOrder(x,y,0)==3) {
                    [facts] var nextText = facts[0]+1;
                    [recordChoice,facts,choiceInfo,nextText,choiceKind,direction,activeCall,e] recordChoice(
                        facts,choiceInfo[nextText*3,3],choiceKind[nextText,1],direction[nextText,1],activeCall[0]*262144+e,0,1,3);
                    [direction,nextText] if (direction[nextText]) {
                        [recordDistinct,disjointCount,disjointLeft,disjointRight,x,y] recordDistinct(
                            disjointCount,disjointLeft,disjointRight,x,y);
                    } else {
                        [addOrder,orderCount,orderLeft,orderRight,orderDir,x,y] addOrder(
                            orderCount,orderLeft,orderRight,orderDir,x,y,0,0);
                    }
                    // Keep a witness only when this choice contains the lower corner.
                    [mSymCorner,corner,opaque,x,y,origin,direction,nextText] mSymCorner(
                        corner,opaque[x],opaque[y],origin[x],origin[y],direction[nextText]);
                    [interval,relation,predicate,direction,nextText] return interval(relation(predicate,direction[nextText]),0,2);
                }
            }
        }
        [ordered,prior] if (ordered || prior) {
            [ordered] if (ordered) {
                [knownOrder,x,y] var ko = knownOrder(x,y,1);
                [ko,literals] if (!ko || literals) {
                    [interval,relation,predicate,ko,precedes,firstId,lastId] return interval(relation(predicate,!ko ? 0 : precedes(firstId,lastId) ? -1 : 1),0,2);
                }
            }
            [checked,arithmeticTerm,interval,lo,x,symBound,hi,at] var lx =
                checked(arithmeticTerm(interval(lo[x]>0,symBound(hi[x],0),0),"lex",x,x),at);
            [checked,arithmeticTerm,interval,lo,y,symBound,hi,at] var ly =
                checked(arithmeticTerm(interval(lo[y]>0,symBound(hi[y],0),0),"lex",y,y),at);
            [ordered] if (ordered) {
                [lx] x = lx;
                [ly] y = ly;
            } else {
                [knownOrder,lx,ly] var side = knownOrder(lx,ly,0);
                [side,abs] if (abs(side)<2) {
                    [interval,relation,predicate,side] return interval(relation(predicate,side),0,2);
                }
                // A rank equality must also connect both cached positions.
                // A disequality can strengthen an existing weak order.
                // Neither consequence creates a new path choice.
                [compareReads,x,y,k,at,e,demand] var answer = compareReads(x,y,k,at,e,demand);
                [textConsequence,side,answer,k] var derived = textConsequence(side,answer==(k=="=="));
                [derived,orderCount] if (derived!=3 && orderCount[1]<32) {
                    [addOrder,orderCount,orderLeft,orderRight,orderDir,lx,ly,derived]
                        addOrder(orderCount,orderLeft,orderRight,orderDir,lx,ly,derived,1);
                }
                [interval,answer] return interval(answer,0,2);
            }
        }
    }
    [interval,compareReads,x,y,k,at,e,demand] return interval(compareReads(x,y,k,at,e,demand),0,2);
}
