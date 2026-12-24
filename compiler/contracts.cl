// Pure lexer predicates are checked before any sequential code is emitted.
intent Digit(c: 0..255) -> 0..1 {
    uses [];
    ensures result == (48 <= c && c <= 57 ? 1 : 0);
}
fn digit implements Digit {
    return [c] = c >= 48 && c <= 57 ? 1 : 0;
}

intent IdentifierStart(c: 0..255) -> 0..1 {
    uses [];
    ensures result == (c == 95 || (65 <= c && c <= 90) || (97 <= c && c <= 122) ? 1 : 0);
}
fn alpha implements IdentifierStart {
    return [c] = c == 95 || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) ? 1 : 0;
}

// Inputs occupy the first slots. The last node always holds the result.
intent ResultSlot(params: 0..8, nodes: 1..32) -> 0..39 {
    uses [];
    ensures result + 1 == params + nodes;
}
fn retSlot implements ResultSlot {
    return [params,nodes] = params + (nodes - 1);
}

// Peak live words after evaluating a child with earlier arguments saved.
// A result over 64 signals that the caller must reject the expression.
intent ScratchPeak(prior: 0..64, held: 0..7, needed: 0..64) -> 0..71 {
    uses [];
    ensures result >= prior && result >= held + needed &&
            (result == prior || result == held + needed);
}
fn peak implements ScratchPeak {
    let live [held,needed] = held + needed;
    return [live,prior] = live > prior ? live : prior;
}

// Operator bytes (zero tail for a single-character token). The contract
// lists operators by binding strength. The implementation decodes by suffix.
intent Precedence(a: 0..255, b: 0..255) -> 0..7 {
    uses [];
    ensures result == (
        a == 124 && b == 124 ? 2 :                                     // ||
        a == 38 && b == 38 ? 3 :                                       // &&
        (a == 61 || a == 33) && b == 61 ? 4 :                          // == !=
        (a == 60 || a == 62) && (b == 0 || b == 61) ? 5 :              // < > <= >=
        (a == 43 || a == 45) && b == 0 ? 6 :                           // + -
        (a == 42 || a == 47 || a == 37) && b == 0 ? 7 : 0);            // * / %
}
fn prec implements Precedence {
    let orderOp [a] = a == 60 || a == 62 ? 5 : 0;
    let single [a,orderOp] = a == 43 || a == 45 ? 6 :
        a == 42 || a == 47 || a == 37 ? 7 : orderOp;
    let equalSuffix [a,orderOp] = a == 33 || a == 61 ? 4 : orderOp;
    return [a,b,single,equalSuffix] = b == 0 ? single : b == 61 ? equalSuffix :
        b == 38 && a == 38 ? 3 : b == 124 && a == 124 ? 2 : 0;
}

// Use a disjoint interval per input. A 1 MiB file has at most 1048577 lines.
intent SourceBase(file: 0..64) -> 0..128000000 {
    uses [];
    ensures result == file * 2000000;
}
fn sourceBase implements SourceBase {
    return [file] = file * 2000000;
}

// A proof is reusable exactly when the body and all proof inputs match.
intent Reuse(bodyMatch: 0..1, own: 0..1, imported: 0..1) -> 0..1 {
    uses [];
    ensures result == (bodyMatch == 1 && own == 1 && imported == 1 ? 1 : 0);
}
fn canReuse implements Reuse {
    return [bodyMatch,own,imported] = bodyMatch == 0 || own == 0 || imported == 0 ? 0 : 1;
}

// Preserve the cold verifier's step limit across hits without overflowing.
intent RemainingSteps(used: 0..1000000, cost: 0..1000000) -> 0..1 {
    uses [];
    ensures result == (used + cost <= 1000000 ? 1 : 0);
}
fn withinBudget implements RemainingSteps {
    return [used,cost] = cost <= 1000000 - used ? 1 : 0;
}
