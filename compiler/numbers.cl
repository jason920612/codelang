// Signed 64-bit arithmetic used by the symbolic checker. The result
// of comparing two endpoints never requires subtracting one from the other.
intent Minimum<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (a <= b ? a : b);
}
fn min implements Minimum {
    return [a,b] = b < a ? b : a;
}

intent Maximum<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (a >= b ? a : b);
}
fn max implements Maximum {
    return [a,b] = b > a ? b : a;
}

// The raw C boundary receives V, statically checked as exactly signed i64.
// A declared interval can reject an input iff at least one endpoint
// excludes a representable V. This says nothing about preconditions.
intent RangeGuard<i64>(left: -9223372036854775808..9223372036854775807,
                       right: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (left == -9223372036854775808 && right == 9223372036854775807 ? 0 : 1);
}
proc rangeGuard implements RangeGuard {
    [left] if (left > -9223372036854775808) { [] return 1; }
    [right] return right < 9223372036854775807 ? 1 : 0;
}

intent CompareEndpoints<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (a < b ? -1 : a == b ? 0 : 1);
}
fn orderSign implements CompareEndpoints {
    return [a,b] = b < a ? 1 : b > a ? -1 : 0;
}

intent Sign<i64>(x: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [CompareEndpoints];
    ensures result == (x == 0 ? 0 : x < 0 ? -1 : 1);
}
fn sign implements Sign {
    return [orderSign,x] = orderSign(x,0);
}

// The negation of the minimum integer is not representable. Only bounded
// affine coefficients use abs. Remainders have a separate, total bound.
intent Absolute<i64>(x: -9223372036854775807..9223372036854775807) -> 0..9223372036854775807 {
    uses [];
    ensures result == (x < 0 ? -x : x);
}
fn abs implements Absolute {
    return [x] = x >= 0 ? x : -x;
}

intent RemainderBound<i64>(t: -9223372036854775808..9223372036854775807) -> -1..9223372036854775807 {
    uses [];
    ensures result == (t < 0 ? -(t + 1) : t - 1);
}
fn remainderBound implements RemainderBound {
    return [t] = t >= 0 ? t - 1 : -(t + 1);
}

intent AffineBox<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (a >= -9007199254740992 && b <= 9007199254740992 ? 1 : 0);
}
fn smallBox implements AffineBox {
    return [a,b] = a < -9007199254740992 || b > 9007199254740992 ? 0 : 1;
}

intent JsonStringRequired<i64>(x: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (-9007199254740991 <= x && x <= 9007199254740991 ? 0 : 1);
}
fn quoteInteger implements JsonStringRequired {
    return [x] = x < -9007199254740991 || x > 9007199254740991 ? 1 : 0;
}

// The digit pairs run from 99 down to 00 and back to 99. For signed
// remainder r, pair |r| ends at the exclusive offset 200 + 2*r.
// The units digit is the last byte of its pair, even for INT64_MIN.
// For place P >= 10, q = x/P and B = 10^19/P satisfy |q| < B.
// ((q+B)%B + (B-1))/B is one iff q != 0. Add the two flags
// for P and 10*P to keep the significant suffix of that pair.
// For P = 10 and 1000 the guards already prove the low flag is one.
// Both sums fit i64. Never form 10^19 or negate x.
intent ShowNumber<i64>(x: -9223372036854775808..9223372036854775807, mode: 0..2, d: string) -> string {
    uses [];
    requires d == "99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899";
    ensures result == (x == 0 ? (mode == 2 ? "0LL" : "0") :
        mode == 2 && x == -9223372036854775808 ? "(-9223372036854775807LL - 1LL)" :
        (mode == 1 && (x < -9007199254740991 || x > 9007199254740991) ? "\"" : "") +
        (x < 0 ? "-" : "") +
        (x/10 == 0 ? "" :
            (x/1000 == 0 ? "" :
                d[2*(x/100000000000000000%100)+200-((((x/100000000000000000+100)%100+99)/100)+
                    (((x/1000000000000000000+10)%10+9)/10)):
                  2*(x/100000000000000000%100)+200] +
                d[2*(x/1000000000000000%100)+200-((((x/1000000000000000+10000)%10000+9999)/10000)+
                    (((x/10000000000000000+1000)%1000+999)/1000)):
                  2*(x/1000000000000000%100)+200] +
                d[2*(x/10000000000000%100)+200-((((x/10000000000000+1000000)%1000000+999999)/1000000)+
                    (((x/100000000000000+100000)%100000+99999)/100000)):
                  2*(x/10000000000000%100)+200] +
                d[2*(x/100000000000%100)+200-((((x/100000000000+100000000)%100000000+99999999)/100000000)+
                    (((x/1000000000000+10000000)%10000000+9999999)/10000000)):
                  2*(x/100000000000%100)+200] +
                d[2*(x/1000000000%100)+200-((((x/1000000000+10000000000)%10000000000+9999999999)/10000000000)+
                    (((x/10000000000+1000000000)%1000000000+999999999)/1000000000)):
                  2*(x/1000000000%100)+200] +
                d[2*(x/10000000%100)+200-((((x/10000000+1000000000000)%1000000000000+999999999999)/1000000000000)+
                    (((x/100000000+100000000000)%100000000000+99999999999)/100000000000)):
                  2*(x/10000000%100)+200] +
                d[2*(x/100000%100)+200-((((x/100000+100000000000000)%100000000000000+99999999999999)/100000000000000)+
                    (((x/1000000+10000000000000)%10000000000000+9999999999999)/10000000000000)):
                  2*(x/100000%100)+200] +
                d[2*(x/1000%100)+200-(1+(((x/10000+1000000000000000)%1000000000000000+999999999999999)/1000000000000000)):
                  2*(x/1000%100)+200]) +
            d[2*(x/10%100)+200-(1+(((x/100+100000000000000000)%100000000000000000+99999999999999999)/100000000000000000)):
              2*(x/10%100)+200]) +
        d[2*(x%10)+199:2*(x%10)+199+1] +
        (mode == 2 ? "LL" : (mode == 1 && (x < -9007199254740991 || x > 9007199254740991) ? "\"" : "")));
}
proc showNumber implements ShowNumber {
    [x,mode,d] return x == 0 ? (mode == 2 ? "0LL" : "0") :
        mode == 2 && x == -9223372036854775808 ? "(-9223372036854775807LL - 1LL)" :
        (mode == 1 && (x < -9007199254740991 || x > 9007199254740991) ? "\"" : "") +
        (x < 0 ? "-" : "") +
        (x/10 == 0 ? "" :
            (x/1000 == 0 ? "" :
                d[2*(x/100000000000000000%100)+200-((((x/100000000000000000+100)%100+99)/100)+
                    (((x/1000000000000000000+10)%10+9)/10)):
                  2*(x/100000000000000000%100)+200] +
                d[2*(x/1000000000000000%100)+200-((((x/1000000000000000+10000)%10000+9999)/10000)+
                    (((x/10000000000000000+1000)%1000+999)/1000)):
                  2*(x/1000000000000000%100)+200] +
                d[2*(x/10000000000000%100)+200-((((x/10000000000000+1000000)%1000000+999999)/1000000)+
                    (((x/100000000000000+100000)%100000+99999)/100000)):
                  2*(x/10000000000000%100)+200] +
                d[2*(x/100000000000%100)+200-((((x/100000000000+100000000)%100000000+99999999)/100000000)+
                    (((x/1000000000000+10000000)%10000000+9999999)/10000000)):
                  2*(x/100000000000%100)+200] +
                d[2*(x/1000000000%100)+200-((((x/1000000000+10000000000)%10000000000+9999999999)/10000000000)+
                    (((x/10000000000+1000000000)%1000000000+999999999)/1000000000)):
                  2*(x/1000000000%100)+200] +
                d[2*(x/10000000%100)+200-((((x/10000000+1000000000000)%1000000000000+999999999999)/1000000000000)+
                    (((x/100000000+100000000000)%100000000000+99999999999)/100000000000)):
                  2*(x/10000000%100)+200] +
                d[2*(x/100000%100)+200-((((x/100000+100000000000000)%100000000000000+99999999999999)/100000000000000)+
                    (((x/1000000+10000000000000)%10000000000000+9999999999999)/10000000000000)):
                  2*(x/100000%100)+200] +
                d[2*(x/1000%100)+200-(1+(((x/10000+1000000000000000)%1000000000000000+999999999999999)/1000000000000000)):
                  2*(x/1000%100)+200]) +
            d[2*(x/10%100)+200-(1+(((x/100+100000000000000000)%100000000000000000+99999999999999999)/100000000000000000)):
              2*(x/10%100)+200]) +
        d[2*(x%10)+199:2*(x%10)+199+1] +
        (mode == 2 ? "LL" : (mode == 1 && (x < -9007199254740991 || x > 9007199254740991) ? "\"" : ""));
}

// The bounds below use truncation towards zero. Each guarded subtraction
// and division must itself be safe for every input in the chosen branch.
intent AdditionFits<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (b > 0 ? (a <= 9223372036854775807 - b ? 1 : 0) :
                       b < 0 ? (a >= -9223372036854775808 - b ? 1 : 0) : 1);
}
proc additionFits implements AdditionFits {
    [b,a] if (b < 0 && a < -9223372036854775808 - b) { [] return 0; }
    [b,a] if (b > 0 && a > 9223372036854775807 - b) { [] return 0; }
    [] return 1;
}

intent SubtractionFits<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (b > 0 ? (a >= -9223372036854775808 + b ? 1 : 0) :
                       b < 0 ? (a <= 9223372036854775807 + b ? 1 : 0) : 1);
}
proc subtractionFits implements SubtractionFits {
    [b,a] if (b < 0 && a > 9223372036854775807 + b) { [] return 0; }
    [b,a] if (b > 0 && a < -9223372036854775808 + b) { [] return 0; }
    [] return 1;
}

intent ProductFits<i64>(a: -9223372036854775808..9223372036854775807, b: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (a == 0 ? 1 :
        a > 0 ? (b > 0 ? (a <= 9223372036854775807 / b ? 1 : 0) : (b >= -9223372036854775808 / a ? 1 : 0)) :
                (b > 0 ? (a >= -9223372036854775808 / b ? 1 : 0) : (b >= 9223372036854775807 / a ? 1 : 0)));
}
proc productFits implements ProductFits {
    [a] if (a < 0) {
        [b] if (b > 0) { [a,b] return a < -9223372036854775808 / b ? 0 : 1; }
        [a,b] return b < 9223372036854775807 / a ? 0 : 1;
    }
    [a] if (a > 0) {
        [b] if (b > 0) { [a,b] return a > 9223372036854775807 / b ? 0 : 1; }
        [a,b] return b < -9223372036854775808 / a ? 0 : 1;
    }
    [] return 1;
}

// Mode 0 reads an unsigned field, 1 follows a unary minus, 2 accepts a
// sign and 3 reads the graph version. Codes 1 and 2 are bare digits,
// 3 and 4 are quoted digits. Even codes represent negative literals.
// A minus outside a quoted string cannot be a second sign.
intent IntegerToken(mode: 0..3, json: 0..1, minus: 0..1, kind: 0..7, first: 0..255) -> 0..4 {
    uses [];
    ensures result == (kind == 2 ? (mode == 1 || mode == 2 && minus == 1 ? 2 : 1) :
        kind == 3 && json == 1 && mode == 2 && minus == 0 ? (first == 45 ? 4 : 3) : 0);
}
proc integerToken implements IntegerToken {
    [kind] if (kind == 2) {
        [mode] if (mode == 1) { [] return 2; }
        [mode,minus] return mode == 2 ? 1 + minus : 1;
    }
    [json,mode,kind,minus] if (json == 0 || mode != 2 || kind != 3 || minus == 1) { [] return 0; }
    [first] return first == 45 ? 4 : 3;
}

// Only the bare unsigned zero is canonical in a graph. Quoted zero
// is separately excluded by the exact-integer rule after accumulation.
intent IntegerHead(json: 0..1, neg: 0..1, digits: 0..2147483647, first: 0..255) -> 0..1 {
    uses [];
    ensures result == (digits > 0 && (json == 0 || first != 48 || neg == 0 && digits == 1) ? 1 : 0);
}
fn integerHead implements IntegerHead {
    return [digits,json,first,neg] = digits == 0 || json == 1 && first == 48 && (neg == 1 || digits > 1) ? 0 : 1;
}

// Read the byte directly. A positive result signals an invalid digit
// or overflow. Only a negative literal may reach the lower endpoint.
intent DecimalStep<i64>(x: -9223372036854775808..0, c: 0..255, neg: 0..1) -> -9223372036854775808..1 {
    uses [];
    ensures result == (c < 48 || c > 57 || x < -922337203685477580 ? 1 :
        x == -922337203685477580 && c >= 56 ?
        (c == 56 && neg == 1 ? -9223372036854775808 : 1) : x * 10 - (c - 48));
}
proc decimalStep implements DecimalStep {
    [x,c] if (x < -922337203685477580 || c < 48 || c > 57) { [] return 1; }
    [x,c] if (x == -922337203685477580 && c > 55) {
        [neg,c] if (neg == 0 || c == 57) { [] return 1; }
        [] return -9223372036854775808;
    }
    [x,c] return x * 10 - (c - 48);
}

intent DecimalValue<i64>(x: -9223372036854775808..0, neg: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    requires neg == 1 || x > -9223372036854775808;
    ensures result == (neg == 1 ? x : -x);
}
fn decimalValue implements DecimalValue {
    return [neg,x] = neg == 0 ? -x : x;
}

// A row has at most 16 spans and one constant of magnitude 2^54.
// Substitute fixed coordinates before elimination. Even the largest
// residual fits 17 * 2^54. Its products need not fit. Reserve MIN as
// "no candidate" throughout, including an exact MIN intermediate.
intent WitnessProduct<i64>(a: -306244774661193728..306244774661193728,
                           b: -306244774661193728..306244774661193728) -> -9223372036854775808..9223372036854775807 {
    uses [ProductFits];
    ensures result == ((a == 0 ? 1 :
        a > 0 ? (b > 0 ? (a <= 9223372036854775807 / b ? 1 : 0) : (b >= -9223372036854775808 / a ? 1 : 0)) :
                (b > 0 ? (a >= -9223372036854775808 / b ? 1 : 0) : (b >= 9223372036854775807 / a ? 1 : 0)))
        == 1 ? a*b : -9223372036854775808);
}
fn witnessProduct implements WitnessProduct {
    return [a,b,productFits] = productFits(a,b) == 1 ? a*b : -9223372036854775808;
}

intent WitnessDifference<i64>(a: -9223372036854775808..9223372036854775807,
                              b: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [SubtractionFits];
    ensures result == (a == -9223372036854775808 || b == -9223372036854775808 ||
        (b > 0 ? (a >= -9223372036854775808 + b ? 1 : 0) :
         b < 0 ? (a <= 9223372036854775807 + b ? 1 : 0) : 1) == 0 ? -9223372036854775808 : a-b);
}
fn witnessDifference implements WitnessDifference {
    return [a,b,subtractionFits] = a == -9223372036854775808 || b == -9223372036854775808 ||
        subtractionFits(a,b) == 0 ? -9223372036854775808 : a-b;
}

// An offset starts at the original coordinate's lower bound. A
// negative answer can never be a permitted offset. Exclude MIN before
// taking either a remainder or a quotient, even for divisor -1.
intent WitnessOffset<i64>(numerator: -9223372036854775808..9223372036854775807,
                          divisor: -9223372036854775808..9223372036854775807) -> -1..18014398509481984 {
    uses [];
    ensures result == (numerator == -9223372036854775808 || divisor == -9223372036854775808 ||
        divisor == 0 || numerator % divisor != 0 ||
        numerator / divisor < 0 || numerator / divisor > 18014398509481984 ? -1 : numerator / divisor);
}
proc witnessOffset implements WitnessOffset {
    [numerator,divisor] if (numerator == -9223372036854775808 || divisor == -9223372036854775808 ||
        divisor == 0 || numerator % divisor != 0) { [] return -1; }
    [numerator,divisor] var candidate = numerator / divisor;
    [candidate] if (candidate < 0 || candidate > 18014398509481984) { [] return -1; }
    [candidate] return candidate;
}

// Commit only a checked offset to the candidate box, never to a
// symbolic argument range.
intent PinCoordinate<i64>(lowerCell[1]: 0..18014398509481984, upperCell[1]: 0..18014398509481984,
                          offset[1]: 0..18014398509481984, chosen: 0..18014398509481984) -> 0..0 {
    uses [];
    requires lowerCell[0] <= chosen && chosen <= upperCell[0];
    updates lowerCell[0] = chosen;
    updates upperCell[0] = chosen;
    updates offset[0] = chosen;
    ensures result == 0;
}
proc pinCoordinate implements PinCoordinate {
    [lowerCell,chosen] lowerCell[0] = chosen;
    [upperCell,chosen] upperCell[0] = chosen;
    [offset,chosen] offset[0] = chosen;
    [] return 0;
}

// A rejected operation leaves the destination unchanged. Compute in i64.
// Narrow trials also reject MIN32 / -1 and MIN32 % -1 here, then check
// the result range in evaluateGuard along with other scalar expressions.
intent TryArithmetic<i64>(out[1]: -9223372036854775808..9223372036854775807, code: 1..5,
        a: -9223372036854775808..9223372036854775807,
        b: -9223372036854775808..9223372036854775807, isWide: 0..1) -> 0..1 {
    uses [AdditionFits,SubtractionFits,ProductFits];
    updates out[0] = (code == 1 ? (b > 0 ? (a <= 9223372036854775807 - b ? 1 : 0) :
                       b < 0 ? (a >= -9223372036854775808 - b ? 1 : 0) : 1) :
        code == 2 ? (b > 0 ? (a >= -9223372036854775808 + b ? 1 : 0) :
                       b < 0 ? (a <= 9223372036854775807 + b ? 1 : 0) : 1) :
        code == 3 ? (a == 0 ? 1 :
            a > 0 ? (b > 0 ? (a <= 9223372036854775807 / b ? 1 : 0) : (b >= -9223372036854775808 / a ? 1 : 0)) :
                (b > 0 ? (a >= -9223372036854775808 / b ? 1 : 0) : (b >= 9223372036854775807 / a ? 1 : 0))) :
        (b == 0 || (a == -9223372036854775808 || isWide == 0 && a == -2147483648) && b == -1 ? 0 : 1)) == 1 ?
        (code == 1 ? a + b : code == 2 ? a - b : code == 3 ? a * b : code == 4 ? a / b : a % b) : out[0];
    ensures result == (code == 1 ? (b > 0 ? (a <= 9223372036854775807 - b ? 1 : 0) :
                       b < 0 ? (a >= -9223372036854775808 - b ? 1 : 0) : 1) :
        code == 2 ? (b > 0 ? (a >= -9223372036854775808 + b ? 1 : 0) :
                       b < 0 ? (a <= 9223372036854775807 + b ? 1 : 0) : 1) :
        code == 3 ? (a == 0 ? 1 :
            a > 0 ? (b > 0 ? (a <= 9223372036854775807 / b ? 1 : 0) : (b >= -9223372036854775808 / a ? 1 : 0)) :
                (b > 0 ? (a >= -9223372036854775808 / b ? 1 : 0) : (b >= 9223372036854775807 / a ? 1 : 0))) :
        (b == 0 || (a == -9223372036854775808 || isWide == 0 && a == -2147483648) && b == -1 ? 0 : 1));
}
proc tryArithmetic implements TryArithmetic {
    [code] if (code == 1) {
        [additionFits,a,b] if (additionFits(a,b) == 0) { [out] out[0] = out[0]; [] return 0; }
        [out,a,b] out[0] = a + b;
        [] return 1;
    }
    [code] if (code == 2) {
        [subtractionFits,a,b] if (subtractionFits(a,b) == 0) { [out] out[0] = out[0]; [] return 0; }
        [out,a,b] out[0] = a - b;
        [] return 1;
    }
    [code] if (code == 3) {
        [productFits,a,b] if (productFits(a,b) == 0) { [out] out[0] = out[0]; [] return 0; }
        [out,a,b] out[0] = a * b;
        [] return 1;
    }
    [a,b,isWide] if (b == 0 || (a == -9223372036854775808 || isWide == 0 && a == -2147483648) && b == -1) {
        [out] out[0] = out[0];
        [] return 0;
    }
    [out,code,a,b] out[0] = code == 4 ? a / b : a % b;
    [] return 1;
}

intent ArithmeticError(code: 1..5) -> string {
    uses [];
    ensures result == (code == 1 ? "addition overflow" : code == 2 ? "subtraction overflow" :
        code == 3 ? "multiplication overflow" : code == 4 ? "invalid division" : "invalid remainder");
}
proc arithmeticError implements ArithmeticError {
    [code] if (code == 1) { [] return "addition overflow"; }
    [code] if (code == 2) { [] return "subtraction overflow"; }
    [code] if (code == 3) { [] return "multiplication overflow"; }
    [code] return code == 4 ? "invalid division" : "invalid remainder";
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

// The stored pattern keeps the magnitude and moves the sign to bit 63.
intent RealBits<i64>(key: -9218868437227405311..9218868437227405311) -> -9223372036854775807..9218868437227405311 {
    uses [];
    ensures result == (key >= 0 ? key : -9223372036854775807 - 1 - key);
}
fn realBits implements RealBits {
    return [key] = key < 0 ? -9223372036854775807 - 1 - key : key;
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

// Only the five renamed operators denote binary64 arithmetic.
intent RealOperator(kind: string) -> 0..5 {
    uses [];
    ensures result == (kind == "f+" ? 1 : kind == "f-" ? 2 : kind == "f*" ? 3 :
        kind == "f/" ? 4 : kind == "fneg" ? 5 : 0);
}
fn realOperator implements RealOperator {
    return [kind] = kind == "f+" ? 1 : kind == "f-" ? 2 : kind == "f*" ? 3 :
        kind == "f/" ? 4 : kind == "fneg" ? 5 : 0;
}

// Source and graph text keep the ordinary spelling of each operator.
intent RealSpelling(kind: string) -> string {
    uses [];
    ensures result == (kind == "f+" ? "+" : kind == "f-" ? "-" : kind == "f*" ? "*" :
        kind == "f/" ? "/" : kind == "fneg" ? "neg" : kind);
}
fn realSpelling implements RealSpelling {
    return [kind] = kind == "f+" ? "+" : kind == "f-" ? "-" : kind == "f*" ? "*" :
        kind == "f/" ? "/" : kind == "fneg" ? "neg" : kind;
}

// The type checker renames an operator once both operands are binary64.
// Remainder has no binary64 form. Zero rejects the operator.
intent RealRename(kind: string) -> string {
    uses [];
    ensures result == (kind == "+" || kind == "f+" ? "f+" : kind == "-" || kind == "f-" ? "f-" :
        kind == "*" || kind == "f*" ? "f*" : kind == "/" || kind == "f/" ? "f/" :
        kind == "neg" || kind == "fneg" ? "fneg" : "");
}
fn realRename implements RealRename {
    return [kind] = kind == "+" || kind == "f+" ? "f+" : kind == "-" || kind == "f-" ? "f-" :
        kind == "*" || kind == "f*" ? "f*" : kind == "/" || kind == "f/" ? "f/" :
        kind == "neg" || kind == "fneg" ? "fneg" : "";
}
