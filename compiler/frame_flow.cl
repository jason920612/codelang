// A zero width denotes a scalar. On 0..1024 the quotient is one only
// at zero. The executable body needs neither a division nor a loop.
intent InputWidth(width: 0..1024) -> 1..1024 {
    uses [];
    ensures result == width + (1024 - width) / 1024;
}
fn inputWidth implements InputWidth {
    return [width] = width == 0 ? 1 : width;
}

// A function with a body owns a contiguous interval in the statement
// table. A negative cursor skips a definition with no body, a positive
// result is the exclusive end. Read only one next start at each step.
intent BodyStop(cursorId: 1..1024, total: 1..1024, following: 0..16383, rowTotal: 0..16383) -> -1024..16384 {
    uses [];
    requires cursorId <= total && following <= rowTotal && (cursorId < total || following == 0);
    ensures result == (cursorId == total ? rowTotal + 1 : following == 0 ? -cursorId - 1 : following)
        && (result > 0 ? result <= rowTotal + 1 : -result > cursorId && -result <= total);
}
proc bodyStop implements BodyStop {
    [following] if (following > 0) { [following] return following; }
    [cursorId,total] if (cursorId < total) { [cursorId] return -(cursorId + 1); }
    [rowTotal] return rowTotal + 1;
}

// Statements are numbered in source order. A backwards pass encodes
// each proof-only run as -1-next, with -1 denoting the end of a block.
// Live statements start at zero. Binding will supply their continuation.
intent MarkStatement(flowLink[1]: -16384..16383, here: 1..16383, following: 0..16383,
                     hint: -16384..0, kind: 1..65535, assertion: 1..65535,
                     sealKind: 1..65535, releaseKind: 1..65535) -> 0..0 {
    uses [];
    requires flowLink[0] == 0 && (following == 0 ? hint == 0 : following > here) &&
        (hint >= -1 || (-1 - hint > following && -1 - hint > here));
    updates flowLink[0] = kind == assertion || kind == sealKind || kind == releaseKind ?
        (hint < 0 ? hint : -1 - following) : 0;
    ensures result == 0;
}
proc markStatement implements MarkStatement {
    [kind,assertion,sealKind,releaseKind] var ghost = kind == assertion || kind == sealKind || kind == releaseKind ? 1 : 0;
    [hint,following] var skip = hint == 0 ? -1 - following : hint;
    [skip,here] assert skip == -1 || -1 - skip > here;
    [flowLink,ghost,skip] flowLink[0] = ghost == 0 ? 0 : skip;
    [] return 0;
}

// The interpreter, C emitter and incremental key use exactly the same
// first executable statement. A nonnegative continuation never skips it.
intent Executable(here: 0..16383, flowLink: -16384..16383) -> 0..16383 {
    uses [];
    requires here != 0 || flowLink == 0;
    ensures result == (flowLink < 0 ? -1 - flowLink : here);
}
fn executable implements Executable {
    return [flowLink,here] = flowLink >= 0 ? here : -flowLink - 1;
}

// Bind the normal exit of a statement. A loop body returns to its own
// header, but the false exit follows the next statement in the block.
intent PlanFlow(flowLink[1]: -16384..16383, here: 1..16383, next: 0..16383,
                tail: 0..16383, isLoop: 0..1) -> 0..16383 {
    uses [];
    requires flowLink[0] <= 0 && (next == 0 || next > here) && (isLoop == 0 || flowLink[0] == 0);
    updates flowLink[0] = flowLink[0] < 0 ? flowLink[0] : next == 0 ? tail : next;
    ensures result == (isLoop == 1 ? here : next == 0 ? tail : next);
}
proc planFlow implements PlanFlow {
    [next,tail] var continuation = next > 0 ? next : tail;
    [flowLink,continuation] flowLink[0] = flowLink[0] < 0 ? flowLink[0] : continuation;
    [isLoop,here,continuation] return isLoop == 1 ? here : continuation;
}
