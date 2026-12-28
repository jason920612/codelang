// A string rank carries length and identity, never byte order.
// Return -1 to evaluate an ordered string guard through the ordinary
// symbolic expression. Zero means the comparison shortcut is inapplicable.
intent LoopPredicate(kind: string, orderedText: 0..1) -> -1..6 @Predicate {
    uses [];
    ensures result == (kind == "==" ? 2 : kind == "!=" ? 5 :
        kind == "<" ? (orderedText == 1 ? -1 : 1) : kind == "<=" ? (orderedText == 1 ? -1 : 3) :
        kind == ">" ? (orderedText == 1 ? -1 : 4) : kind == ">=" ? (orderedText == 1 ? -1 : 6) : 0);
}
proc loopPredicate implements LoopPredicate {
    [kind] if (kind == "==") { [] return 2; }
    [kind] if (kind == "!=") { [] return 5; }
    [kind] if (kind != "<" && kind != "<=" && kind != ">" && kind != ">=") { [] return 0; }
    [orderedText] if (orderedText == 1) { [] return -1; }
    [kind] return kind == "<" ? 1 : kind == "<=" ? 3 : kind == ">" ? 4 : 6;
}

// A compound operand can introduce its own branches. Only a number
// or a bound name on both sides is eligible for the interval shortcut.
intent LoopOperands(left: string, right: string) -> 0..1 {
    uses [];
    ensures result == ((left == "num" || left == "id") && (right == "num" || right == "id") ? 1 : 0);
}
fn loopOperands implements LoopOperands {
    return [left,right] = left != "num" && left != "id" || right != "num" && right != "id" ? 0 : 1;
}

// A normal loop uses induction. A returning body cannot reach a
// back edge. If a borrowed output can change on a back edge we
// must enumerate the steps and check each declared write instead.
intent LoopPlan(before: 0..131071, afterBody: 0..131071, exits: 0..1) -> 0..2 {
    uses [];
    requires before <= afterBody;
    ensures result == (exits == 1 ? 1 : before == afterBody ? 0 : 2);
}
proc loopPlan implements LoopPlan {
    [exits] if (exits == 1) { [] return 1; }
    [afterBody,before] return afterBody > before ? 2 : 0;
}

// 0 exits, 1 proves a single induction or return step, 2 repeats.
// Remaining counts guard checks, including the final one at the limit.
// That last check can prove an exit but cannot authorize another body.
intent LoopTurn(mode: 0..2, remaining: 1..17, condition: 0..1) -> -1..2 {
    uses [];
    ensures result == (condition == 0 ? 0 : mode != 2 ? 1 : remaining == 1 ? -1 : 2);
}
proc loopTurn implements LoopTurn {
    [condition] if (condition == 0) { [] return 0; }
    [mode] if (mode < 2) { [] return 1; }
    [remaining] return remaining > 1 ? 2 : -1;
}

// Advance the loop region stamp and epoch counter together.
// Exhausting either counter leaves both cursors unchanged and returns zero.
intent BeginLoopEpoch(stamp[1]: 0..8191, epochCell[1]: 0..2147483647) -> 0..8191 {
    uses [];
    updates stamp[0] = stamp[0] < 8191 && epochCell[0] < 2147483647 ? stamp[0]+1 : stamp[0];
    updates epochCell[0] = stamp[0] < 8191 && epochCell[0] < 2147483647 ? epochCell[0]+1 : epochCell[0];
    ensures result == (stamp[0] < 8191 && epochCell[0] < 2147483647 ? stamp[0]+1 : 0);
}
proc beginLoopEpoch implements BeginLoopEpoch {
    [stamp,epochCell] if (stamp[0] < 8191 && epochCell[0] < 2147483647) {
        [stamp] var next: 1..8191 = stamp[0]+1;
        [stamp,next] stamp[0] = next;
        [epochCell] epochCell[0] = epochCell[0]+1;
        [next] return next;
    }
    [stamp] stamp[0] = stamp[0];
    [epochCell] epochCell[0] = epochCell[0];
    [] return 0;
}

// For any successful call the index satisfies both the argument range
// and the parameter declaration. Compare before clipping to the domain
// of offsets, even when one endpoint is the minimum signed integer.
intent WriteBound<i64>(actual: -9223372036854775808..9223372036854775807,
    formal: -9223372036854775808..9223372036854775807, known: 0..1,
    declared: 0..1, upperSide: 0..1) -> -1..1048575 {
    uses [LiteralOffset];
    ensures result == (known == 1 && (declared == 0 ||
        (upperSide == 0 ? actual >= formal : actual <= formal)) ?
        (actual >= 0 && actual < 1048576 ? actual : -1) :
        (declared == 1 && formal >= 0 && formal < 1048576 ? formal : -1));
}
proc writeBound implements WriteBound {
    [declared,known,upperSide,formal,actual] if (declared == 1 &&
        (known == 0 || (upperSide == 0 ? formal > actual : formal < actual))) {
        [literalOffset,formal] return literalOffset(1,formal);
    }
    [literalOffset,known,actual] return literalOffset(known,actual);
}

// A loop region stores the 20-bit first index and 21-bit limit.
// The exclusive end can equal 1048576. A forwarded assignment
// first selects a cell inside the fixed view, then shifts the region by
// the possible slice starts. Zero masks the whole owner.
intent ProjectRegion<i64>(startLow:-1..1048575, startHigh:-1..1048575, width:1..1024,
        firstIndex:0..1048575, pastIndex:0..1048576, cellLimit:1024..1048576) -> 0..2199022206976 {
    uses [];
    ensures result==(startLow<0 || startHigh<startLow || startHigh+width>cellLimit || startLow+width>cellLimit ? 0 :
        firstIndex<pastIndex && pastIndex<=width ?
            (startLow+firstIndex)*2097152+startHigh+pastIndex :
            startLow*2097152+startHigh+width)
        && (result==0 || result/2097152<result%2097152 && result%2097152<=1048576);
}
proc projectRegion implements ProjectRegion {
    [startLow,startHigh,width,cellLimit] if (startLow<0 || startLow>=startHigh+1 || startHigh>=cellLimit+1-width || startLow>=cellLimit+1-width) { [] return 0; }
    [firstIndex,pastIndex,width] if (firstIndex>=pastIndex || firstIndex>=width || pastIndex>width) {
        [startLow,startHigh,width] return startLow*2097152+(startHigh+width);
    }
    [startLow,firstIndex] var first:0..1048575 = startLow+firstIndex;
    [first,startHigh,startLow,pastIndex,firstIndex] var limit:1..1048576 =
        first+((startHigh-startLow)+(pastIndex-firstIndex));
    [first,limit] return first*2097152+limit;
    proof { split startLow at 0; }
}

// Loop records have their own bank. Keep the previous version above
// the two endpoints, without changing the ordinary store representation.
intent EncodeRegion<i64>(prior:-16383..131056, span:0..2199022206976) -> 2199023255552..324226187821842431 {
    uses [];
    requires span/2097152<span%2097152 && span%2097152<=1048576;
    ensures result==(prior+16384)*2199023255552+span &&
        result/2199023255552-16384==prior &&
        result%2199023255552==span &&
        result%2199023255552/2097152==span/2097152 &&
        result%2199023255552%2097152==span%2097152;
}
fn encodeRegion implements EncodeRegion {
    return [prior,span] = (prior+16384)*2199023255552+span;
}

intent MaskRegion<i64>(head[1]:-16383..131056, record[1]:0..324226187821842431,
        used[1]:0..8191, site:1..8191, span:0..2199022206976) -> 0..0 {
    uses [EncodeRegion];
    requires (head[0]<= -8193 || head[0]>= -used[0]) &&
        (span==0 || span/2097152<span%2097152 && span%2097152<=1048576);
    updates head[0] = span==0 || used[0]==8191 ? -8192-site : -1-used[0];
    updates record[0] = span==0 || used[0]==8191 ? record[0] : (head[0]+16384)*2199023255552+span;
    updates used[0] = span==0 || used[0]==8191 ? used[0] : used[0]+1;
    ensures result==0;
}
proc maskRegion implements MaskRegion {
    [span,used] var whole = span==0 || used[0]==8191 ? 1 : 0;
    [record,whole,head,span,encodeRegion] record[0] = whole==1 ? record[0] : encodeRegion(head[0],span);
    [head,whole,site,used] head[0] = whole==1 ? -8192-site : -1-used[0];
    [used,whole] used[0] = whole==1 ? used[0] : used[0]+1;
    [] return 0;
}

intent RegionParent<i64>(entry:2199023255552..324226187821842431) -> -16383..131056 {
    uses [];
    ensures result==entry/2199023255552-16384;
}
fn regionParent implements RegionParent {
    return [entry] = entry/2199023255552-16384;
}

// A mask can rule out an alias but cannot identify a stored value.
// Stay at this version for an overlap or an unusable index interval.
intent MaskMatch<i64>(left: -9223372036854775808..9223372036854775807,
        right: -9223372036854775808..9223372036854775807, entry: 2199023255552..324226187821842431) -> -1..0 {
    uses [];
    requires entry%2199023255552/2097152 < entry%2199023255552%2097152 && entry%2199023255552%2097152 <= 1048576;
    ensures result == (left < 0 || right > 1048575 || left > right ||
        left < entry%2199023255552%2097152 && right >= entry%2199023255552/2097152 ? -1 : 0);
}
proc maskMatch implements MaskMatch {
    [left,right] if (left < 0 || right > 1048575 || left > right) { [] return -1; }
    [entry] var span = entry%2199023255552;
    [left,right,span] return right < span/2097152 || left >= span%2097152 ? 0 : -1;
    proof { split left at 0; }
}

