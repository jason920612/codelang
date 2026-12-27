// The symbolic operands are already checked for the active integer width.
// Reject a possible zero divisor first. Equal nonzero values cannot be
// MIN and -1, even when their intervals include both endpoints.
// -1 rejects zero, -2 rejects signed overflow. A positive answer handles
// equal operands (1) or two constants (2). Zero needs interval analysis.
intent DivisionSafety<i64>(xLo: -9223372036854775808..9223372036854775807,
                           xHi: -9223372036854775808..9223372036854775807,
                           yLo: -9223372036854775808..9223372036854775807,
                           yHi: -9223372036854775808..9223372036854775807,
                           same: 0..1, isWide: 0..1) -> -2..2 {
    uses [ExcludesZero];
    ensures result == (yLo <= 0 && yHi >= 0 ? -1 : same == 1 ? 1 :
        yLo <= -1 && yHi >= -1 && xLo == (isWide == 1 ? -9223372036854775808 : -2147483648) ? -2 :
        yLo == yHi && xLo == xHi ? 2 : 0);
}
proc divisionSafety implements DivisionSafety {
    [excludesZero,yLo,yHi] if (excludesZero(yLo,yHi) == 0) { [] return -1; }
    [same] if (same == 1) { [] return 1; }
    [yLo,yHi] if (yLo <= -1 && yHi >= -1) {
        [xLo,isWide] if (xLo == (isWide == 1 ? -9223372036854775808 : -2147483648)) { [] return -2; }
    }
    [yLo,yHi,xLo,xHi] return yLo == yHi && xLo == xHi ? 2 : 0;
}

// The nearest divisor endpoint determines the strict magnitude limit.
// For a negative endpoint use -(yHi + 1), which also works at INT64_MIN.
// Mode 3 means quotient zero and remainder x. Mode 4 bounds the remainder,
// 5 returns x for division by one, and 1 returns y for (y*y)/y. Only
// mode 0 needs both quotient bounds. The caller checks the square
// against the very same operand before setting the square flag.
intent DivisionMode<i64>(xLo: -9223372036854775808..9223372036854775807,
                         xHi: -9223372036854775808..9223372036854775807,
                         yLo: -9223372036854775808..9223372036854775807,
                         yHi: -9223372036854775808..9223372036854775807,
                         modulo: 0..1, square: 0..1) -> 0..5 {
    uses [RemainderBound,RemainderIsInput];
    requires yLo <= yHi && (yLo > 0 || yHi < 0);
    ensures result == (xLo >= -(yLo > 0 ? yLo - 1 : -(yHi + 1)) &&
                       xHi <=  (yLo > 0 ? yLo - 1 : -(yHi + 1)) ? 3 :
                       modulo == 1 ? 4 : yHi == 1 && yLo == 1 ? 5 : square);
}
proc divisionMode implements DivisionMode {
    [remainderBound,yLo,yHi] var limit: 0..9223372036854775807 = remainderBound(yLo > 0 ? yLo : yHi);
    [remainderIsInput,xLo,xHi,limit] if (remainderIsInput(xLo,xHi,limit) == 1) { [] return 3; }
    [modulo] if (modulo == 1) { [] return 4; }
    [yHi,yLo] if (yHi == 1 && yLo == 1) { [] return 5; }
    [square] return square;
    proof { split yLo at 1; }
}

// (a+b)/2 equals a when a == b. -1 denotes the exact zero remainder,
// zero means no deduction. Never form a+b again to decide this.
intent DoubleDivision<i64>(lowD: -9223372036854775808..9223372036854775807,
    highD: -9223372036854775808..9223372036854775807, equal: 0..1,
    modulo: 0..1, firstRow: 33..32767) -> -1..32767 {
    uses [];
    ensures result == (equal == 1 && lowD == 2 && highD == 2 ?
        (modulo == 1 ? -1 : firstRow) : 0);
}
proc doubleDivision implements DoubleDivision {
    [equal,highD,lowD] if (equal == 0 || highD != 2 || lowD != 2) { [] return 0; }
    [modulo,firstRow] return modulo == 0 ? firstRow : -1;
}

// Mode 0 returns the lower quotient, 2 the upper quotient. Mode 1
// returns the exact remainder of two constants. Divisors have one sign.
// Before truncation the order in x follows the sign of y. For y1 < y2,
// x/y1 - x/y2 = x*(y2-y1)/(y1*y2) has the sign of x. Truncation toward
// zero preserves weak order, so two corners give the exact quotient hull.
// If y includes -1 it must end there. Exclude MIN / -1 and MIN % -1.
intent DivisionEnd<i64>(xl: -9223372036854775808..9223372036854775807, xh: -9223372036854775808..9223372036854775807,
    yl: -9223372036854775808..9223372036854775807, yh: -9223372036854775808..9223372036854775807, mode: 0..2) -> -9223372036854775808..9223372036854775807 {
    uses [];
    requires xl <= xh && yl <= yh && (yl > 0 || yh < 0) && (xl > -9223372036854775808 || yh != -1) &&
        (mode != 1 || xl == xh && yl == yh);
    ensures result == (mode == 1 ? xl % yl :
        mode == 0 ? (yl > 0 ? xl / (xl < 0 ? yl : yh) : xh / (xh < 0 ? yl : yh)) :
        yl > 0 ? xh / (xh > 0 ? yl : yh) : xl / (xl > 0 ? yl : yh));
}
fn divisionEnd implements DivisionEnd {
    return [mode,xl,xh,yl,yh] = mode == 1 ? xl % yl :
        mode == 0 ? (yl > 0 ? xl / (xl < 0 ? yl : yh) : xh / (xh < 0 ? yl : yh)) :
        yl > 0 ? xh / (xh > 0 ? yl : yh) : xl / (xl > 0 ? yl : yh);
    proof { split xl at -9223372036854775807; }
}
