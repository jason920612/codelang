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
// Zero has one key, including after rounding a negative value to zero.
intent RealSigned<i64>(mag:-1..9218868437227405311, minus:0..1) -> -9218868437227405311..9223372036854775807 {
    uses [RealNone];
    ensures result==(mag<0 ? 9223372036854775807 : minus==1 ? -mag : mag);
}
proc realSigned implements RealSigned {
    [mag] if (mag<0) { [realNone] return realNone(); }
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

// Scratch integer for decimal conversion, in 30-bit limbs.
buffer realLimb[56];

// Code 5 negates its second operand. Conversions use only the first.
unverified proc realApply(code,a,b) uses [realApply,abs,realExponent,realAlignment,singlePattern,realNone,realSigned,realPack,realNormalize,realScale,singleImage,realSignificand,realMul,realDiv,realRootSource,realRootPair,realRootDigit,realRootRound,singleAdjacent,singleBridge,realAdd,max,realIntegral] {
    [code] if (code==19) { [singlePattern,a] return singlePattern(a); }
    [code] if (code==20) { [singleImage,a] return singleImage(a); }
    // sqrt on the binary32 grid has at most 24 input bits. Even the
    // closest nonzero distance to a squared midpoint is >= 2^-48 on
    // [1,4), so rounding the root first to 53 bits cannot cross a tie.
    [code] if (code==18) { [realApply,a] return realApply(8,realApply(17,a,0),0); }
    // Normal operands already have bit 52 set. For a subnormal with
    // n bits the effective exponent is 1-(53-n). Remove the two
    // guard bits, which are both zero after an exact left shift.
    [code] if (code==17 || code==3 || code==4) {
        [code,a,b] if (code==17 && a<0 || code==4 && !b) { [realNone] return realNone(); }
        [a,code,b] if (!a || code==3 && !b) { [] return 0; }
        [realSignificand,abs,a] var mant=realSignificand(abs(a));
        [realExponent,abs,a] var power=realExponent(abs(a));
        [mant] if (mant<4503599627370496) {
            [realNormalize,mant] var left=realNormalize(mant);
            [left] mant=left%36028797018963968/4;
            [left] power=left/36028797018963968-52;
        }
        [code] if (code!=17) {
            [realSignificand,abs,b] var mb=realSignificand(abs(b));
            [realExponent,abs,b] var eb=realExponent(abs(b));
            [mb] if (mb<4503599627370496) {
                [realNormalize,mb] var right=realNormalize(mb);
                [right] mb=right%36028797018963968/4;
                [right] eb=right/36028797018963968-52;
            }
            // Each normalized value is mant * 2^(power-1075).
            // The product discards 50 bits, the ratio appends 56.
            [code,realMul,realDiv,mant,mb] var packed=code==3 ? realMul(mant,mb) : realDiv(mant,mb);
            [realScale,code,power,eb] var scale=realScale(code,power,eb);
            [realPack,realNormalize,packed,scale] var key=realPack(realNormalize(packed/2),scale,packed%2);
            [realSigned,key,a,b] return realSigned(key,(a<0)!=(b<0));
        }
        // Normalize the radicand into [1,4), then extract 53 bits of
        // sqrt(mant * 2^52) without materializing the 106-bit product.
        [realRootSource,mant,power] var radicand=realRootSource(mant,power);
        [] var weight=4503599627370496;
        [] var remaining=53;
        [] var root=0;
        [] var rem=0;
        [remaining] while (remaining) {
            [realRootDigit,root,rem,realRootPair,radicand,weight] var step=
                realRootDigit(root,rem,realRootPair(radicand,weight));
            [weight] weight=weight/4;
            [root,step] root=2*root+(step<0);
            [step] rem=step<0 ? -1-step : step;
            [remaining] remaining=remaining-1;
        }
        [realRootRound,power,root,rem] return realRootRound(power,root,rem);
    }
    [code] if (code==16) {
        [singlePattern,a] var raw=singlePattern(a);
        [singleImage,singleAdjacent,a,raw] return singleImage(singleAdjacent(a,singleImage(raw),raw));
    }
    // Evaluate binary32 on exactly widened operands. The final narrowing
    // is part of every arithmetic operation, including intermediate ones.
    [code] if (code>=11) {
        [realApply,code,a,b] a=realApply(code-10,a,b);
        [] code=8;
    }
    [code] if (code==10) { [a] return a; }
    [code] if (code==9) {
        [a,realSigned,realPack,realNormalize,singleBridge,abs] a=a== -9223372036854775808 ? -4890909195324358656 :
            realSigned(realPack(realNormalize(singleBridge(abs(a))),0,0),a<0);
        [] code=8;
    }
    [code] if (code==8) { [singleImage,singlePattern,a] return singleImage(singlePattern(a)); }
    [code] if (code==1 || code==2) {
        [realExponent,abs,a] var leftPower=realExponent(abs(a));
        [realExponent,abs,b] var rightPower=realExponent(abs(b));
        [realSignificand,a] var leftMant=realSignificand(a);
        [realSignificand,code,b] var rightMant=realSignificand(code==1 ? b : -b);
        [realAlignment,leftPower,rightPower] var unit=realAlignment(leftPower,rightPower);
        [leftPower,rightPower,realAdd,leftMant,rightMant,unit] var sum=leftPower>=rightPower ?
            realAdd(leftMant,rightMant,unit) : realAdd(rightMant,leftMant,unit);
        [realSigned,realPack,realNormalize,abs,sum,max,leftPower,rightPower] return
            realSigned(realPack(realNormalize(abs(sum)),max(leftPower,rightPower)-1078,0),sum<0);
    }
    [code] if (code==6) {
        [a] if (a== -9223372036854775808) { [] return -4890909195324358656; }
        [realSigned,realPack,realNormalize,abs,a] return realSigned(realPack(realNormalize(abs(a)),0,0),a<0);
    }
    [code] if (code==7) { [realIntegral,a] return realIntegral(a); }
    [b] return -b;
}

// Decimal text: optional minus, digits, a point, digits and an optional
// exponent. At most 18 significant digits. The marker rejects malformed
// text, a magnitude outside the finite range, and a nonzero literal
// that would round to zero.
unverified proc realParse(text) uses [realExponentDigit,realDecimalDigit,byte,len,realLimb,realPack,realNormalize,realNone,realEdge,capture,num,put,finish] {
    [byte,text] var minus = byte(text,0)==45;
    [minus] var i = minus;
    [] var d = 0;
    // Scratch for the scale until the limb array is cleared below.
    [realLimb] realLimb[0] = 0;
    [] var fraction = 0;
    [byte,text,i] var c = byte(text,i);
    [fraction] while (fraction<2) {
        [c] if (c<48 || c>57) { [realNone] return realNone(); }
        [c] while (c>=48 && c<=57) {
            [realDecimalDigit,d,c,realLimb,fraction] d = realDecimalDigit(d,c,realLimb[0,1],fraction);
            [d] if (d<0) { [realNone] return realNone(); }
            [i] i = i+1;
            [byte,text,i] c = byte(text,i);
        }
        [fraction] if (!fraction) {
            [c] if (c!=46) { [realNone] return realNone(); }
            [i] i = i+1;
            [byte,text,i] c = byte(text,i);
        }
        [fraction] fraction = fraction+1;
    }
    [realLimb] var e10 = realLimb[0];
    [c] if (c==101 || c==69) {
        [i] i = i+1;
        [byte,text,i] c = byte(text,i);
        [c] var down = c==45;
        [c] if (c==45 || c==43) {
            [i] i = i+1;
            [byte,text,i] c = byte(text,i);
        }
        [] var scale = -1;
        [c] while (c>=48 && c<=57) {
            [scale,c,realExponentDigit] scale = realExponentDigit(scale,c);
            [i] i = i+1;
            [byte,text,i] c = byte(text,i);
        }
        [scale] if (scale<0) { [realNone] return realNone(); }
        [e10,down,scale] e10 = down ? e10-scale : e10+scale;
    }
    [i,len,text] if (i!=len(text)) { [realNone] return realNone(); }
    [d,e10] if (d && (e10>400 || e10< -400)) { [realNone] return realNone(); }
    // Graph numbers are quoted. If the original exceeds the string
    // limit, write its exact decimal coefficient and scale before rounding.
    [i] if (i>4096) {
        [capture] capture();
        [num,minus,d] num(minus ? -d : d);
        [put] put(".0e");
        [num,d,e10] num(d ? e10 : 0);
        [realEdge,finish] realEdge[0] = finish();
    } else { [realEdge,text] realEdge[0] = text; }
    [d] if (d==0) { [] return 0; }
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
    [realPack,realNormalize,mant,e2,sticky] var mag = realPack(realNormalize(mant),e2,sticky);
    [mag] if (mag<=0) { [realNone] return realNone(); }
    [minus,mag] return minus ? -mag : mag;
}

// A binary64 literal is an integer node holding its key. The spelling
// marks the node and is short enough to quote. Declaration rows keep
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
// A function using binary64 needs an i64 contract and typed expressions.
// Keep its classification separate from the reusable expression rows.
buffer realUse[1025];

// Binary64 arithmetic on keys. Rounding is monotone and each operation is
// monotone in each operand, so the corners of the operand intervals bound
// each result conservatively. A corner outside the finite range rejects the
// operation, as does a divisor interval that contains zero.
unverified proc realValue(e,frame,code,at) uses [singleFinite,realNormStep,realExact,copyVal,symbolic,child,lo,hi,realSpansZero,issue,realApply,min,realNone,interval,arithmeticTerm,op,sameTermOperand,productFloor,formRow,formKind,formA,formB,realWeight,realRadius,realExponent,max,abs,realEnvelope] {
    [symbolic,child,e,frame] var x = symbolic(child[e*8],frame,0);
    [code] var operation=code;
    [code] if (code>=11 && code<=15) { [code] code=code-10; }
    [code] if (code>=19) {
        [formRow,x] var origin32=formRow[x];
        [formA,origin32] var arg32=formA[origin32];
        [formKind,origin32] var kind32=formKind[origin32];
        // Read-after-write is exact on the f32 grid. Write-after-read
        // is exact only if the negative-zero bit pattern was excluded.
        [arg32,code,kind32,hi,lo] if (arg32 && (code==20 && kind32=="f32Bits" ||
                code==19 && kind32=="fromBitsF32" && (hi[arg32]<2147483648 || lo[arg32]>2147483648))) {
            [copyVal,arg32] return copyVal(arg32,0);
        }
        [code,singleFinite,lo,hi,x] if (code==20 && !singleFinite(lo[x],hi[x])) {
            [issue,at] issue(at,"f32-encoding","invalid word or exponent 255");
        }
    }
    [code,lo,x] if ((code==17 || code==18) && lo[x]<0) { [issue,at] issue(at,"sqrt-domain","negative input"); }
    [code] if (code==7 || code==8) {
        [formRow,x] var rowId=formRow[x];
        [formA,rowId] var original=formA[rowId];
        [formKind,rowId] var source=formKind[rowId];
        [code,source,original,realExact,lo,hi] if (original>0 && (code==8 && source=="s:f64" ||
            code==7 && (source=="toF64" || source=="i:f32") &&
            realExact(source=="i:f32",lo[original],hi[original]))) {
            [copyVal,original] return copyVal(original,0);
        }
    }
    [code,x,symbolic,child,e,frame] var y = code>=5 ? x : symbolic(child[e*8+1],frame,0);
    [code,realSpansZero,lo,y,hi] if (code==4 && realSpansZero(lo[y],hi[y])) {
        [issue,at,operation] issue(at,"division-by-zero",operation==14 ? "f32 divisor may be zero" : "f64 divisor may be zero");
    }
    // The same finite value subtracted from itself cannot overflow.
    [code,sameTermOperand,x,y] if (code==2 && sameTermOperand(x,y,-1)) { [interval] return interval(0,0,2); }
    [code,lo,x] var a = code==5 ? 0 : lo[x];
    [code,hi,x] var b = code==5 ? 0 : hi[x];
    // Negative words run opposite to numeric order. A numeric range
    // spanning zero has a zero lower word and its largest word at a.
    [code,a,b] if (code==19 && b<0 || code==20 && a>=2147483648) {
        [a] var oldLow=a;
        [b] a=b;
        [oldLow] b=oldLow;
    }
    // Subtraction and negation reverse the second operand.
    [realApply,operation,code,a,lo,hi,y] var least = realApply(operation,a,code==2 || code==5 ? hi[y] : lo[y]);
    [realApply,operation,code,b,lo,hi,y] var most = realApply(operation,b,code==2 || code==5 ? lo[y] : hi[y]);
    [code,a,b] if (code==19 && a<0 && b>=0) {
        [max,least,most] most=max(least,most);
        [] least=0;
    }
    [code] if (code==3 || code==4) {
        // The two diagonal corners were evaluated above.
        [realApply,operation,a,hi,y] var p = realApply(operation,a,hi[y]);
        [realApply,operation,b,lo,y] var q = realApply(operation,b,lo[y]);
        // A failed corner exceeds every finite key and survives in max.
        [min,least,most,p,q] var floor = min(min(least,most),min(p,q));
        [max,least,most,p,q] most = max(max(least,most),max(p,q));
        [floor] least = floor;
    }
    [least,most,realNone] if (least==realNone() || most==realNone()) { [issue,at,code,operation] issue(at,"overflow",operation>=8 ? "cannot prove finite f32 result" : code==7 ? "truncI64" : "cannot prove finite f64 result"); }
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
unverified proc symbolic(e,frame,demand) uses [guardBasis,scalarAxis,delta,refineOrder,realCast,target,inRange,mRecords,mVariantMember,mProofSite,realOperator,realValue,loopPredicate,loopOperands,orderSign,decideRelation,widthBase,mergeRange,abs,prefixOrder,orderAnswer,joinSize,literalId,compareValues,narrow,textEndpoint,issue,joinText,max,textConsequence,termOp,addOrder,orderLeft,orderRight,orderDir,precedes,comparisonCode,relation,strings,orderCount,termCount,textRank,textBytes,len,demandLeft,guardKind,byte,count,partialProduct,knownOrder,collectChoices,choiceTarget,containsRow,pendingArms,formKind,formA,formB,choiceCount,choiceRow,groupRow,choiceRows,groupOffset,formRow,sameTermOperand,divisionSource,quotientPair,rejoinParts,lo,hi,resolveRead,arithmeticTerm,readCell,chargeSteps,steps,error,loc,op,interval,val,checked,refine,copyVal,env,slot,symbolicCall,symbolic,child,add,multiply,divide,compareReads,collecting,pre,spec,currentFn,facts,arity,mergeSigns,disjointCount,recordChoice,choiceInfo,choiceKind,direction,choiceSite,activeCall,recordDistinct,disjointLeft,disjointRight,corner,opaque,origin] {
    [op,e] var k = op[e];
    [slot,e] var ordered = slot[e]==2;
    [] var probe = 0;
    [demand] if (demand==2) {
        [loopPredicate,k,ordered] probe = loopPredicate(k,ordered);
        [probe] if (probe<=0) { [probe,lo,symbolic,e] return probe<0 && !lo[symbolic(e,0,0)]; }
        [loopOperands,op,child,e] if (!loopOperands(op[child[e*8]],op[child[e*8+1]])) { [] return 0; }
    } else {
        [mProofSite,loc,e] mProofSite[0] = loc[e];
        [chargeSteps,steps] var charged = chargeSteps(steps,1);
        [charged] if (!charged) { [error] error("proof-budget"); }
    }
    [loc,e] var at = loc[e];
    [k] if (k=="num" || k=="text") {
        [interval,k,textRank,len,val,e] return interval(k=="text" ? textRank(len(val[e]),val[e]) : val[e],0,2);
    }
    // A restricted element expression has no free names or calls.
    // Its sole permitted read denotes the previous version of this cell.
    [frame,k] if (frame<0 && k=="at") { [checked,refine,copyVal,frame,at] return checked(refine(copyVal(-frame,0),at),at); }
    [k] if (k=="id") {
        [env,frame,slot,e] var sourceRow = env[frame+slot[e]];
        [opaque,sourceRow,orderCount] if (opaque[sourceRow] && orderCount[0]) {
            [scalarAxis,sourceRow,slot,e,arity,currentFn,frame,collecting] var axis =
                scalarAxis(sourceRow,slot[e],arity[currentFn[0]],frame,collecting[0]);
            [axis,refineOrder,sourceRow] if (axis>=0 && refineOrder(-sourceRow)) {
                [guardBasis,origin,sourceRow,delta,axis,opaque,orderCount,lo,hi] guardBasis(
                    origin[sourceRow,1],delta[sourceRow*16+axis,1],opaque[sourceRow,1],orderCount[3,1],lo[sourceRow],hi[sourceRow]);
            }
        }
        [resolveRead,checked,refine,copyVal,sourceRow,at] return resolveRead(checked(refine(copyVal(sourceRow,0),at),at),at,1);
    }
    [k] if (k=="call") { [symbolicCall,e,frame] return symbolicCall(e,frame); }
    else {
        // Floating-point arithmetic takes no integer path below.
        [realOperator,realCast,k] var realCode = realOperator(k,1)+realCast(k);
        [realCode] if (realCode) { [realValue,e,frame,realCode,at] return realValue(e,frame,realCode,at); }
    }
    // Prove membership by containment before replaying alternatives.
    // Each row must be covered by a direct equality in this very query.
    [k,frame] if (k=="||" && frame>=0) {
        [collectChoices,child,e,frame] var amount = collectChoices(child[e*8],child[e*8+1],frame,-1);
        [amount,choiceTarget] if (amount && choiceTarget[0]>=33) {
            [choiceTarget] var targetRow = choiceTarget[0];
            [containsRow,pendingArms,amount,targetRow] if (containsRow(pendingArms,amount,targetRow)) { [interval] return interval(1,0,2); }
            [formKind,targetRow] if (formKind[targetRow]=="choice") {
                [formA,targetRow] var tag = formA[targetRow];
                [formB,targetRow] var payload = formB[targetRow];
                [choiceCount,tag,payload] var options = choiceCount(tag,payload);
                [] var covered = 0;
                [] var matched = 1;
                [covered,options,matched] while (covered<options && matched) {
                    [options,choiceRow,targetRow,tag,payload,covered,groupRow,choiceRows,groupOffset] var candidate =
                        options==2 ? choiceRow(targetRow,tag,payload,covered) :
                        groupRow(choiceRows[groupOffset(tag),8],targetRow,options,covered);
                    [containsRow,pendingArms,amount,candidate] matched = containsRow(pendingArms,amount,candidate);
                    [covered] covered = covered+1;
                }
                [matched] if (matched) { [interval] return interval(1,0,2); }
            }
        }
    }
    [k] if (k=="at" || k=="span") { [readCell,e,frame] return readCell(e,frame,0,0); }
    // Only a terminal rejection of the entry guard can discard a sign.
    // Evaluate both sides of arithmetic and the test of ?: without a demand.
    [symbolic,child,e,frame,demand,probe,demandLeft,guardKind,byte,k,count] var x = symbolic(child[e*8],frame,
        demand && !probe ? demandLeft(guardKind(byte(k,0),byte(k,1),count[e]),demand) : 0);
    [k] if (k=="?:") { [symbolic,child,e,lo,x,frame,demand] return symbolic(child[e*8+(lo[x] ? 1 : 2)],frame,demand); }
    [k] if (k=="&&" || k=="||") {
        [k,lo,x] if ((k=="&&")!=lo[x]) { [x] return x; }
        [symbolic,child,e,frame,demand] return symbolic(child[e*8+1],frame,demand);
    }
    [k] if (k=="!") { [interval,lo,x] return interval(!lo[x],0,2); }
    [k] if (k=="#") {
        // Length is monotone on ranks. Preserve the value identity on
        // repeated uses, but never infer equal contents from equal widths.
        [checked,arithmeticTerm,k,x,at] return checked(arithmeticTerm(0,k,x,x),at);
    }
    [k] if (k=="neg") {
        [formRow,x] var inner = formRow[x];
        [formKind,inner] if (formKind[inner]=="neg") {
            [checked,refine,copyVal,formB,inner,at] return checked(refine(copyVal(formB[inner],0),at),at);
        }
        [interval] var zero = interval(0,0,2);
        [checked,arithmeticTerm,add,zero,x,at,k] return checked(arithmeticTerm(add(zero,x,-1,at),k,zero,x),at);
    }
    [symbolic,child,e,frame] var y = symbolic(child[e*8+1],frame,0);
    // Check the payload itself before adding the case offset. A result
    // within the full packed interval could still designate the next case.
    [k,target,e,inRange,y,mRecords,mVariantMember] if (k=="+" && target[e] &&
            !inRange(y,0,mRecords[mVariantMember(target[e],":")]-1)) {
        [issue,at,target,e] issue(at,"variant-range",target[e]);
    }
    [probe] if (probe) {
        [decideRelation,probe,orderSign,lo,x,hi,y] var truth = decideRelation(probe,orderSign(lo[x],hi[y]),orderSign(hi[x],lo[y]));
        [truth,orderAnswer,probe,knownOrder,x,y] return (truth==2 ? orderAnswer(probe,knownOrder(x,y,0)) : truth)==0;
    }
    // Preserve the original operands for contents, error order and slices.
    [x] var leftWidth = x;
    [y] var rightWidth = y;
    [k,slot,e] var concat = k=="+" && slot[e]==3;
    [formRow,x] var a = formRow[x];
    [formRow,y] var b = formRow[y];
    [formB,a] var endsA = formB[a];
    [formB,b] var endsB = formB[b];
    [concat] if (concat) {
        [hi,x] if (!hi[x]) { [y] return y; }
        [hi,y] if (!hi[y]) { [x] return x; }
        // Both children have been checked. Equal lengths or a common
        // endpoint alone cannot establish a contiguous sequence of bytes.
        [formKind,a,b,sameTermOperand,formA,formB,endsA,endsB] if (
            formKind[a]=="span" && formKind[b]=="span" &&
            sameTermOperand(formA[a],formA[b],0) &&
            sameTermOperand(formB[endsA],formA[endsB],0)) {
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
        [formRow,rightWidth] var back = formRow[rightWidth];
        [formKind,front,back] var group = formKind[front]=="+" && formKind[back]=="#" ? front :
            formKind[back]=="+" && formKind[front]=="#" ? back : 0;
        [group] if (group) {
            [formA,group] var p = formA[group];
            [formB,group] var q = formB[group];
            [widthBase,formKind,formRow,p,q,lo,hi] var keep = widthBase(
                formKind[formRow[p]]=="#",formKind[formRow[q]]=="#",lo[p],hi[p],lo[q],hi[q]);
            [keep] if (keep) {
                [checked,add,leftWidth,rightWidth,at] var priorSum =
                    checked(add(leftWidth,rightWidth,0,at),at);
                [checked,add,keep,p,q,group,front,rightWidth,leftWidth,at] var lengths =
                    checked(add(keep==1 ? p : q,group==front ? rightWidth : leftWidth,0,at),at);
                [checked,add,lengths,keep,p,q,at] grouped =
                    checked(add(lengths,keep==1 ? q : p,0,at),at);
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
        [hi,total,compareValues,interval,at,e] if (hi[total]>4096 && !compareValues(total,interval(4096,0,2),3,at,e,0)) {
            [issue,at] issue(at,"string-length","cannot prove concatenation fits");
        }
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
        [k,sameTermOperand,lo,hi,x,y] if (k=="+" || (!sameTermOperand(x,y,-1) && (lo[y]!=0 || hi[y]!=0))) {
            [rejoinParts,k,x,y,at] var joined = rejoinParts(k,x,y,at,0);
            [joined] if (joined) { [checked,joined,at] return checked(joined,at); }
        }
        [grouped] if (grouped) { [grouped] return grouped; }
        [checked,arithmeticTerm,add,x,y,k,at] return checked(arithmeticTerm(add(x,y,k=="+" ? 1 : -1,at),k,x,y),at);
    }
    [k] if (k=="*") {
        [formKind,a] var leftQuotient = formKind[a]=="/";
        [formKind,b] var rightQuotient = formKind[b]=="/";
        [leftQuotient,sameTermOperand,endsA,y] var matchedLeft = leftQuotient && sameTermOperand(endsA,y,0);
        [quotientPair,a,b,leftQuotient,rightQuotient,matchedLeft,sameTermOperand,endsB,x] var pair =
            quotientPair(a,b,leftQuotient,rightQuotient,matchedLeft,
                !matchedLeft && rightQuotient && sameTermOperand(endsB,x,0));
        [pair] if (pair) { [checked,rejoinParts,k,x,y,at,pair] return checked(rejoinParts(k,x,y,at,pair),at); }
        [] var partial = 0;
        [leftQuotient] if (leftQuotient) {
            [partialProduct,formA,a,lo,endsA,hi,y,knownOrder] partial =
                partialProduct(formA[a],lo[endsA],hi[endsA],lo[y],hi[y],knownOrder(y,endsA,0));
        }
        [partial,rightQuotient] if (!partial && rightQuotient) {
            [partialProduct,formA,b,lo,endsB,hi,x,knownOrder] partial =
                partialProduct(formA[b],lo[endsB],hi[endsB],lo[x],hi[x],knownOrder(x,endsB,0));
        }
        [checked,arithmeticTerm,multiply,x,y,at,partial,k] return checked(arithmeticTerm(multiply(x,y,at,partial),k,x,y),at);
    }
    [k] if (k=="/" || k=="%") {
        // Check the operation as written before using any whole-part law.
        [divide,e,x,y] var value = divide(e,x,y);
        [formKind,a] var whole = formKind[a]=="whole";
        [divisionSource,x,formA,a,whole,sameTermOperand,endsA,y,k] var original =
            divisionSource(x,formA[a],whole,whole && sameTermOperand(endsA,y,0),k=="%");
        [original] if (!original) { [interval] return interval(0,0,2); }
        [value,x,y] if (value<=x || value<=y) { [checked,value,at] return checked(value,at); }
        [checked,arithmeticTerm,value,k,original,y,at] return checked(arithmeticTerm(value,k,original,y),at);
    }
    [slot,e,ordered] if (slot[e]==1 || ordered) {
        [comparisonCode,byte,k] var predicate = comparisonCode(byte(k,0),byte(k,1));
        // Appending bytes cannot move a prefix backwards.
        [formKind,a,b,sameTermOperand,formA,y,x,endsA,endsB] var extension =
            formKind[a]=="join" && sameTermOperand(formA[a],y,-1) ? endsA :
            formKind[b]=="join" && sameTermOperand(formA[b],x,-1) ? -endsB : 0;
        [extension] if (extension) {
            [abs,extension] var suffix = abs(extension);
            [checked,arithmeticTerm,suffix,at] var suffixSize = checked(arithmeticTerm(0,"#",suffix,suffix),at);
            [prefixOrder,extension,lo,suffixSize,hi] var prefixSide = prefixOrder(extension<0,lo[suffixSize],hi[suffixSize]);
            [orderAnswer,predicate,prefixSide] var verdict = orderAnswer(predicate,prefixSide);
            [verdict] if (verdict!=2) { [interval,verdict] return interval(verdict,0,2); }
        }
        // Slices sharing an owner and start are ordered by their ends.
        [formKind,a] var sliceA = formKind[a]=="span";
        [formKind,b] var sliceB = formKind[b]=="span";
        // Without a shared prefix, orderAnswer leaves the result unknown.
        [] var sliceSide = 3;
        [sliceA,sliceB,sameTermOperand,formA,a,b,endsA,endsB] if (sliceA && sliceB &&
            sameTermOperand(formA[a],formA[b],0) && sameTermOperand(formA[endsA],formA[endsB],0)) {
            [knownOrder,formB,endsA,endsB] sliceSide = knownOrder(formB[endsA],formB[endsB],0);
        } else {
            [sliceA,hi,formA,endsA,sameTermOperand,a,y] var leftPrefix =
                sliceA && !hi[formA[endsA]] && sameTermOperand(formA[a],y,0);
            [leftPrefix,sliceB,hi,formA,endsB,sameTermOperand,b,x] if (leftPrefix ||
                sliceB && !hi[formA[endsB]] && sameTermOperand(formA[b],x,0)) {
                [leftPrefix,y,x] var whole = leftPrefix ? y : x;
                [leftPrefix,formB,endsA,endsB] var stop = leftPrefix ? formB[endsA] : formB[endsB];
                [checked,arithmeticTerm,whole,at] var limit = checked(arithmeticTerm(0,"#",whole,whole),at);
                [mergeRange,leftPrefix,knownOrder,stop,limit] sliceSide =
                    mergeRange(leftPrefix ? -2 : 2,knownOrder(stop,limit,0),!leftPrefix);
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
        [ordered,prior,frame,demand,collecting,pre,spec,currentFn,facts] if (!ordered && !prior &&
                !frame && !demand && !collecting[0] && !pre[spec[currentFn[0]]] && facts[0]<32) {
            [op,child,e] var reverseText = op[child[e*8]]=="text";
            [child,e,reverseText] var subjectText = child[e*8+reverseText];
            [op,subjectText,child,e,reverseText,slot,arity,currentFn,mergeSigns,predicate,ordered,collecting,orderSign,lo,x,hi,y,disjointCount] if (
                    op[subjectText]=="id" && op[child[e*8+1-reverseText]]=="text" && slot[subjectText]<arity[currentFn[0]] &&
                    mergeSigns(predicate,ordered,collecting[0],orderSign(lo[x],hi[y]),orderSign(hi[x],lo[y]),
                        lo[x]<hi[x] || lo[y]<hi[y],disjointCount[0])) {
                [sameTermOperand,x,y] if (sameTermOperand(x,y,-2)) { [interval,relation,predicate] return interval(relation(predicate,1),0,2); }
                [knownOrder,x,y] if (knownOrder(x,y,0)==3) {
                    [facts] var nextText = facts[0]+1;
                    [recordChoice,facts,choiceInfo,nextText,choiceKind,direction,choiceSite,activeCall,e] recordChoice(
                        facts,choiceInfo[nextText*3,3],choiceKind[nextText,1],direction[nextText,1],choiceSite(activeCall[0],e),0,1,3);
                    [direction,nextText] if (direction[nextText]) {
                        [recordDistinct,disjointCount,disjointLeft,disjointRight,x,y] recordDistinct(
                            disjointCount,disjointLeft,disjointRight,x,y);
                    } else {
                        [addOrder,orderCount,orderLeft,orderRight,orderDir,x,y] addOrder(
                            orderCount,orderLeft,orderRight,orderDir,x,y,0,0);
                    }
                    // Keep a witness only when this choice contains the lower corner.
                    [corner,opaque,x,y,origin,direction,nextText] corner[0] = corner[0] && !opaque[x] && !opaque[y] &&
                        (origin[x]!=origin[y])==direction[nextText];
                    [interval,relation,predicate,direction,nextText] return interval(relation(predicate,direction[nextText]),0,2);
                }
            }
        }
        [ordered,prior] if (ordered || prior) {
            [ordered] if (ordered) {
                [knownOrder,x,y] if (knownOrder(x,y,1)==0) {
                    [interval,relation,predicate] return interval(relation(predicate,0),0,2);
                }
                [literals] if (literals) {
                    [interval,relation,predicate,precedes,firstId,lastId] return interval(relation(predicate,precedes(firstId,lastId) ? -1 : 1),0,2);
                }
            }
            [checked,arithmeticTerm,interval,lo,x,hi,at] var lx =
                checked(arithmeticTerm(interval(lo[x]>0,hi[x]>0 ? 2147483647 : 0,0),"lex",x,x),at);
            [checked,arithmeticTerm,interval,lo,y,hi,at] var ly =
                checked(arithmeticTerm(interval(lo[y]>0,hi[y]>0 ? 2147483647 : 0,0),"lex",y,y),at);
            [ordered] if (ordered) {
                [lx] x = lx;
                [ly] y = ly;
            } else {
                [knownOrder,lx,ly] var side = knownOrder(lx,ly,0);
                [side] if (side>=-1 && side<=1) {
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
