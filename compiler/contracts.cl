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

// Letters and underscores may start a name. Decimal digits may follow.
intent WordByte(c: 0..255) -> 0..1 {
    uses [IdentifierStart,Digit];
    ensures result == (c == 95 || 48 <= c && c <= 57 || 65 <= c && c <= 90 || 97 <= c && c <= 122 ? 1 : 0);
}
fn wordByte implements WordByte {
    return [c,alpha,digit] = alpha(c) == 1 ? 1 : digit(c);
}

// A source token or a unit factor stops before its delimiter. A quoted
// graph name must consume the entire spelling. Zero is the end sentinel.
// Positive results advance by one byte. -1 finishes the name, -2 rejects
// an invalid byte and -3 rejects an otherwise valid 64th name byte.
intent NameStep(used: 0..63, c: 0..255, quoted: 0..1) -> -3..63 {
    uses [IdentifierStart,WordByte];
    ensures result == (c == 95 || 65 <= c && c <= 90 || 97 <= c && c <= 122 ||
        used > 0 && 48 <= c && c <= 57 ? (used == 63 ? -3 : used + 1) :
        used == 0 || quoted == 1 && c != 0 ? -2 : -1);
}
fn nameStep implements NameStep {
    let valid [used,alpha,wordByte,c] = used == 0 ? alpha(c) : wordByte(c);
    return [valid,used,quoted,c] = valid == 1 ? (used < 63 ? used + 1 : -3) :
        used == 0 ? -2 : quoted == 0 || c == 0 ? -1 : -2;
}

// -1 admits the token, 0 starts a scan of a quoted identifier.
// NameStep uses -2 and -3 for invalid bytes and excess length.
// Wrong token kinds have distinct diagnostics before any cursor change.
intent WordMode(request: -2..65535, json: 0..2, kind: 0..7) -> -5..0 {
    uses [];
    ensures result == (request >= 0 ? -1 :
        request == -2 && json == 0 ? (kind == 1 ? -1 : -4) :
        kind != 3 ? -5 : request == -2 ? 0 : -1);
}
fn wordMode implements WordMode {
    return [request,json,kind] = request >= 0 ? -1 :
        json != 0 || request == -1 ? (kind == 3 ? (request == -1 ? -1 : 0) : -5) :
        kind != 1 ? -4 : -1;
}

// Positive values are the packed token kinds. LF advances the line,
// while space, horizontal tab and CR do not produce a token.
intent ScanKind(c: 0..255) -> -1..4 {
    uses [IdentifierStart,Digit];
    ensures result == (c == 10 ? -1 : c == 9 || c == 13 || c == 32 ? 0 :
        c == 34 ? 3 : 48 <= c && c <= 57 ? 2 :
        c == 95 || 65 <= c && c <= 90 || 97 <= c && c <= 122 ? 1 : 4);
}
fn scanKind implements ScanKind {
    return [alpha,digit,c] = alpha(c) == 1 ? 1 : digit(c) == 1 ? 2 :
        c == 32 || c == 9 || c == 13 ? 0 : c == 10 ? -1 : c == 34 ? 3 : 4;
}

// Called before the first token, including on each leading comment.
// A comment already committed the input to source. An opening brace
// after that must not switch the document back to graph mode.
intent DocumentMode(prior: 0..2, c: 0..255) -> 0..2 {
    uses [];
    ensures result == (c != 123 ? 1 : prior == 1 ? 0 : 2);
}
fn documentMode implements DocumentMode {
    return [prior,c] = c == 123 ? (prior == 1 ? 0 : 2) : 1;
}

// Zero starts a line comment. Negative rejects a graph comment or
// a minus not immediately followed by a digit. No text interning is
// needed to determine if a second byte belongs to an operator.
intent SymbolWidth(a: 0..255, b: 0..255, mode: 1..2) -> -1..2 {
    uses [];
    ensures result == (a == 47 && b == 47 ? (mode == 2 ? -1 : 0) :
        a == 45 && mode == 2 && (b < 48 || b > 57) ? -1 :
        (a == 61 || a == 33 || a == 60 || a == 62) && b == 61 ||
        a == 124 && b == 124 || a == 38 && b == 38 ||
        a == 46 && b == 46 || a == 45 && b == 62 ? 2 : 1);
}
fn symbolWidth implements SymbolWidth {
    return [a,b,mode] = a == 47 ? (b == 47 ? (mode == 1 ? 0 : -1) : 1) :
        a == 45 ? (mode == 2 && (b < 48 || b > 57) ? -1 : b == 62 ? 2 : 1) :
        a == 38 ? (b == 38 ? 2 : 1) : a == 46 ? (b == 46 ? 2 : 1) :
        a == 124 ? (b == 124 ? 2 : 1) :
        b == 61 && (a == 33 || a == 60 || a == 61 || a == 62) ? 2 : 1;
}

// One decoded byte consumes one raw byte or a two-byte escape.
// The closing quote is handled by the caller, even at full capacity.
intent LiteralWidth(c: 0..255, afterByte: 0..255, decoded: 0..4096) -> 0..2 {
    uses [];
    ensures result == (decoded == 4096 || c < 32 || c == 34 ? 0 : c != 92 ? 1 :
        afterByte == 34 || afterByte == 92 || afterByte == 110 || afterByte == 114 || afterByte == 116 ? 2 : 0);
}
fn literalWidth implements LiteralWidth {
    return [decoded,c,afterByte] = decoded >= 4096 || c <= 31 || c == 34 ? 0 :
        c == 92 ? (afterByte == 110 || afterByte == 114 || afterByte == 116 ||
            afterByte == 92 || afterByte == 34 ? 2 : 0) : 1;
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
    return [a,b] =
        a == 124 ? (b == 124 ? 2 : 0) :
        a == 38 ? (b == 38 ? 3 : 0) :
        a == 33 || a == 61 ? (b == 61 ? 4 : 0) :
        a == 60 || a == 62 ? (b == 0 || b == 61 ? 5 : 0) :
        b != 0 ? 0 : a == 43 || a == 45 ? 6 :
        a == 42 || a == 47 || a == 37 ? 7 : 0;
}

// Zero ends the current expression. The two arms of ?: start at
// precedence one. A binary operator admits only tighter operators
// into its right operand, so equal precedences associate to the left.
intent OperandFloor(priority: 0..7, threshold: 1..8, conditional: 0..1) -> 0..8 {
    uses [];
    requires priority != 1 && (conditional == 0 || priority == 0);
    ensures result == (priority >= threshold ? priority + 1 :
        conditional == 1 && threshold == 1 ? 1 : 0) &&
        (result <= 1 || result > threshold);
}
fn operandFloor implements OperandFloor {
    return [conditional,threshold,priority] =
        conditional == 1 ? (threshold == 1 ? 1 : 0) :
        priority < threshold ? 0 : priority + 1;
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
intent RemainingSteps(used: 0..10000000, cost: 0..10000000) -> 0..1 {
    uses [];
    ensures result == (used + cost <= 10000000 ? 1 : 0);
}
fn withinBudget implements RemainingSteps {
    return [used,cost] = cost <= 10000000 - used ? 1 : 0;
}
