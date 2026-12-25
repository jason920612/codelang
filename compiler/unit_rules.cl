// Strings have one semantic type, independent of numeric units.
// Only matching string operands may be compared or selected.
// Operation 0 is a binding, 1 is equality, 2 is integer arithmetic.
intent StringRule(leftText: 0..1, rightText: 0..1, operation: 0..2) -> -1..1 {
    uses [];
    ensures result == (leftText == 0 && rightText == 0 ? 0 :
        leftText == 1 && rightText == 1 && operation != 2 ? 1 : -1);
}
proc stringRule implements StringRule {
    [leftText,rightText] if (leftText != rightText) { [] return -1; }
    [leftText] if (leftText == 0) { [] return 0; }
    [operation] return operation < 2 ? 1 : -1;
}

// Interned unit names are in 1..65535. Zero denotes an ordinary
// integer. The literal marker is outside both domains and can never
// appear in a declared type or a normalized product.
intent ConcreteUnit(tag: 0..65536) -> 0..65535 {
    uses [];
    ensures result == (tag == 65536 ? 0 : tag);
}
fn concreteUnit implements ConcreteUnit {
    return [tag] = tag < 65536 ? tag : 0;
}

// Mode zero asks for compatibility, 1 multiplies and -1 divides.
// -1 rejects a mismatch. -2 requests factor normalization. Only two
// literal alternatives can preserve the literal marker.
intent UnitRule(left: 0..65536, right: 0..65536, mode: -1..1) -> -2..65536 {
    uses [ConcreteUnit];
    ensures result == (mode == 0 ?
        (left == 65536 ? right : right == 65536 || left == right ? left : -1) :
        right == 0 || right == 65536 ? (left == 65536 ? 0 : left) :
        mode == 1 ? (left == 0 || left == 65536 ? right : -2) :
        left == right ? 0 : -2) &&
        (result != 65536 || mode == 0 && left == 65536 && right == 65536);
}
proc unitRule implements UnitRule {
    [mode] if (mode == 0) {
        [left] if (left == 65536) { [right] return right; }
        [left,right] if (left != right && right != 65536) { [] return -1; }
        [left] return left;
    }
    [concreteUnit,left] var a = concreteUnit(left);
    [concreteUnit,right] var b = concreteUnit(right);
    [b] if (b == 0) { [a] return a; }
    [mode] if (mode < 0) {
        [a,b] if (a == b) { [] return 0; }
    } else {
        [a] if (a == 0) { [b] return b; }
    }
    [] return -2;
}

// Each operand has at most 16 factors. Merge a single occurrence into
// an existing row before counting the factors that survive cancellation.
intent AddPower(power[1]: -32..32, change: -1..1) -> -32..32 {
    uses [];
    requires change != 0 && power[0] + change >= -32 && power[0] + change <= 32;
    updates power[0] = power[0] + change;
    ensures result == power[0] + change;
}
proc addPower implements AddPower {
    [power,change] var combined: -32..32 = power[0] + change;
    [power,combined] power[0] = combined;
    [combined] return combined;
}

// The two passes print opposite signs. Zero emits nothing on either pass.
intent FactorCopies(power: -32..32, side: -1..1) -> 0..32 {
    uses [];
    requires side != 0;
    ensures result == (side == 1 ? (power > 0 ? power : 0) : (power < 0 ? -power : 0));
}
proc factorCopies implements FactorCopies {
    [side] if (side < 0) { [power] return power < 0 ? -power : 0; }
    [power] return power < 0 ? 0 : power;
}

// The seventeenth surviving factor is an error. Never subtract a later
// denominator from this count: different rows have different names.
intent CountFactors(prior: 0..16, power: -32..32) -> -1..16 {
    uses [FactorCopies];
    ensures result == (prior + (power < 0 ? -power : power) > 16 ?
        -1 : prior + (power < 0 ? -power : power));
}
proc countFactors implements CountFactors {
    [factorCopies,power] var width: 0..32 = factorCopies(power,1) + factorCopies(power,-1);
    [prior,width] if (width > 16 - prior) { [] return -1; }
    [prior,width] return prior + width;
}
