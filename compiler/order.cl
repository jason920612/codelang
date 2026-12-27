// When only equality matters, -1 and +1 have the same truth value.
// Digit 0 retains equality. Digit 1 covers BOTH nonzero signs and
// may only publish a symmetric exclusion, never a directed edge.
intent MergeSigns(predicate: 1..6 @Predicate, ordered: 0..1, entry: 0..1,
                  first: -1..1, last: -1..1, varying: 0..1,
                  used: 0..32) -> 0..1 {
    uses [Relation];
    ensures result == (ordered == 0 && entry == 0 && first == -1 && last == 1 &&
        varying == 1 && used < 32 && (predicate == 2 || predicate == 5) ? 1 : 0);
}
proc mergeSigns implements MergeSigns {
    [ordered,entry,varying,used] if (ordered == 1 || entry == 1 || varying == 0 || used == 32) { [] return 0; }
    [first,last] if (first != -1 || last != 1) { [] return 0; }
    [predicate] if (predicate != 2 && predicate != 5) { [] return 0; }
    [relation,predicate] assert relation(predicate,-1) == relation(predicate,1) &&
        relation(predicate,0) != relation(predicate,1);
    [] return 1;
}

// A demand names the truth needed to enter a function. Zero keeps
// both outcomes. A discarded outcome must also end evaluation of the
// whole guard so that a later unsafe operation cannot be hidden.
intent DemandLeft(kind: 0..5, demand: -1..1) -> -1..1 {
    uses [];
    ensures result == (kind == 1 ? -demand : kind == 2 && demand == 1 ? 1 :
                       kind == 3 && demand == -1 ? -1 : 0);
}
proc demandLeft implements DemandLeft {
    [kind] if (kind == 1) { [demand] return -demand; }
    [kind,demand] if (kind == 2 && demand > 0 || kind == 3 && demand < 0) { [demand] return demand; }
    [] return 0;
}

// Advance each endpoint to the closest permitted comparison sign.
// The only possible interior sign is zero. Keep the original edge
// when no sign qualifies and let ordinary evaluation reject the path.
intent DemandEnd(nearSign: -1..1, other: -1..1, truth: 0..1, atEdge: 0..1,
                 atZero: 0..1, atOther: 0..1) -> -1..1 {
    uses [];
    ensures result == (atEdge == truth ? nearSign :
        atZero == truth && (nearSign == -1 && other == 1 || nearSign == 1 && other == -1) ? 0 :
        atOther == truth ? other : nearSign);
}
proc demandEnd implements DemandEnd {
    [atEdge,truth] if (atEdge == truth) { [nearSign] return nearSign; }
    [atZero,truth,nearSign,other] if (atZero == truth && (nearSign < 0 && other > 0 || nearSign > 0 && other < 0)) { [] return 0; }
    [atOther,truth,other,nearSign] return atOther == truth ? other : nearSign;
}

// Append two live symbolic rows at the same position. Earlier pairs
// remain intact, even when the last available slot is filled.
intent RecordDistinct(used[1]: 0..32, leftRows[32]: 0..32767,
                      rightRows[32]: 0..32767, a: 33..32767, b: 33..32767) -> 1..32 {
    uses [];
    requires used[0] < 32;
    updates leftRows[used[0]] = a;
    updates rightRows[used[0]] = b;
    updates used[0] = used[0] + 1;
    ensures result == used[0] + 1;
}
proc recordDistinct implements RecordDistinct {
    [leftRows,used,a] leftRows[used[0]] = a;
    [rightRows,used,b] rightRows[used[0]] = b;
    [used] used[0] = used[0] + 1;
    [used] return used[0];
}

// Each exclusion has four tests, in descending order. For (a,b) and
// (x,y) try a=x, b=y first, then a=y, b=x. Skip a second test after
// a failed first test. A match stops the search before any older pair.
// Only the selected record has to be live. The rest of either table
// may contain unused slots and records from an earlier path.
intent PairTarget<i64>(
        leftRows[32]: -9223372036854775808..9223372036854775807,
        rightRows[32]: -9223372036854775808..9223372036854775807,
        remaining: 1..128) -> 33..32767 {
    uses [];
    requires 33 <= leftRows[(remaining-1)/4] && leftRows[(remaining-1)/4] <= 32767 &&
        33 <= rightRows[(remaining-1)/4] && rightRows[(remaining-1)/4] <= 32767;
    ensures result == (remaining%4 == 0 || remaining%4 == 1 ?
        leftRows[(remaining-1)/4] : rightRows[(remaining-1)/4]);
}
proc pairTarget implements PairTarget {
    [remaining] var slotId: 0..31 = (remaining-1)/4;
    [remaining] if (remaining%4 == 0 || remaining%4 == 1) { [leftRows,slotId] return leftRows[slotId]; }
    [rightRows,slotId] return rightRows[slotId];
}

intent NextPairProbe(remaining: 1..128, matched: 0..1) -> -1..127 {
    uses [];
    ensures result == (remaining%2 == 0 ?
        (matched == 1 ? remaining-1 : remaining-2) :
        (matched == 1 ? -1 : remaining-1)) && result < remaining;
}
proc nextPairProbe implements NextPairProbe {
    [remaining] if (remaining%2 == 0) { [remaining,matched] return remaining-2+matched; }
    [remaining,matched] return matched == 1 ? -1 : remaining-1;
}

intent SamePair(a: 33..32767, b: 33..32767, x: 33..32767, y: 33..32767) -> 0..1 {
    uses [];
    ensures result == (a == x && b == y || a == y && b == x ? 1 : 0);
}
proc samePair implements SamePair {
    [a,x,b,y] if (a == x && b == y) { [] return 1; }
    [a,b,x,y] return b == x && a == y ? 1 : 0;
}

// An equality can pin one end of a previously excluded pair. Prefer
// x if both sides are fixed. The opposite row must be checked against
// the saved exclusion before dropping an endpoint of the target.
intent FixedEnd<i64>(x: 1..32767, y: 1..32767,
    loX: -9223372036854775808..9223372036854775807, hiX: -9223372036854775808..9223372036854775807,
    loY: -9223372036854775808..9223372036854775807, hiY: -9223372036854775808..9223372036854775807,
    lowEnd: -9223372036854775808..9223372036854775807, highEnd: -9223372036854775808..9223372036854775807) -> 0..32767 {
    uses [];
    ensures result == (lowEnd >= highEnd ? 0 :
        loX == hiX ? (loX == lowEnd || loX == highEnd ? x : 0) :
        loY == hiY && (loY == lowEnd || loY == highEnd) ? y : 0);
}
proc fixedEnd implements FixedEnd {
    [lowEnd,highEnd] if (lowEnd >= highEnd) { [] return 0; }
    [loX,hiX] if (loX == hiX) {
        [loX,lowEnd,highEnd,x] return loX != lowEnd && loX != highEnd ? 0 : x;
    }
    [loY,hiY] if (loY != hiY) { [] return 0; }
    [loY,lowEnd,highEnd,y] return loY == lowEnd || loY == highEnd ? y : 0;
}

// A later equality can fix the peer of a saved exclusion. Only an
// excluded endpoint may be dropped. An interior hole leaves the hull.
intent ExcludePoint<i64>(bottom[1]: -9223372036854775808..9223372036854775807,
                        ceiling[1]: -9223372036854775808..9223372036854775807,
                        point: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    requires bottom[0] < ceiling[0];
    updates bottom[0] = point == bottom[0] ? bottom[0] + 1 : bottom[0];
    updates ceiling[0] = point == ceiling[0] ? ceiling[0] - 1 : ceiling[0];
    ensures result == (point == bottom[0] || point == ceiling[0] ? 1 : 0);
}
proc excludePoint implements ExcludePoint {
    [bottom] var a = bottom[0];
    [ceiling] var b = ceiling[0];
    [bottom,point,a] bottom[0] = point == a ? a + 1 : a;
    [ceiling,point,b] ceiling[0] = point == b ? b - 1 : b;
    [point,a,b] return point == a || point == b ? 1 : 0;
}

// The six nonconstant comparison predicates. 1, 2 and 4 select the
// negative, zero and positive signs respectively. The token is decoded
// from bytes, never from the changing numeric handle of an interned word.
intent ComparisonCode(head: 0..255, tail: 0..255) -> 1..6 @Predicate {
    uses [];
    requires (head == 60 || head == 62) && (tail == 0 || tail == 61) ||
             (head == 61 || head == 33) && tail == 61;
    ensures result == (head == 60 ? (tail == 0 ? 1 : 3) :
                       head == 62 ? (tail == 0 ? 4 : 6) : head == 61 ? 2 : 5);
}
proc comparisonCode implements ComparisonCode {
    [tail] if (tail == 0) { [head] return head == 62 ? 4 : 1; }
    [head] if (head == 61) { [] return 2; }
    [head] if (head == 33) { [] return 5; }
    [head] return head == 60 ? 3 : 6;
}

// Dispatch by sign. The contract gives the conventional meaning of each
// operator, including the two non-monotone predicates == and !=.
intent Relation(predicate: 1..6 @Predicate, cmp: -1..1) -> 0..1 {
    uses [];
    ensures result == (predicate == 1 ? (cmp < 0 ? 1 : 0) :
                       predicate == 2 ? (cmp == 0 ? 1 : 0) :
                       predicate == 3 ? (cmp <= 0 ? 1 : 0) :
                       predicate == 4 ? (cmp > 0 ? 1 : 0) :
                       predicate == 5 ? (cmp != 0 ? 1 : 0) : (cmp >= 0 ? 1 : 0));
}
fn relation implements Relation {
    return [cmp,predicate] = cmp < 0 ? (predicate == 1 || predicate == 3 || predicate == 5 ? 1 : 0) :
        cmp > 0 ? (predicate >= 4 ? 1 : 0) : (predicate == 2 || predicate == 3 || predicate == 6 ? 1 : 0);
}

// On a zero replay digit, two distinct strings have exactly one
// strict order with the same truth value as the inclusive endpoint.
intent StrictSide(predicate: 1..6 @Predicate) -> -1..1 {
    uses [Relation];
    requires predicate != 2 && predicate != 5;
    ensures result == (predicate == 3 || predicate == 4 ? -1 : 1);
}
proc strictSide implements StrictSide {
    [predicate] var side: -1..1 = predicate == 1 || predicate == 6 ? 1 : -1;
    [relation,predicate,side] assert side != 0 && relation(predicate,side) == relation(predicate,0);
    [side] return side;
}

// Only >= and < are constant on [0,1], only <= and > on [-1,0].
// All six predicates vary on [-1,1], including == and != at zero.
// A result of 2 means the path must split.
intent DecideRelation(predicate: 1..6 @Predicate, first: -1..1, last: -1..1) -> 0..2 {
    uses [Relation];
    requires first <= last;
    ensures result == (first == last ? (predicate == 1 ? (first < 0 ? 1 : 0) :
        predicate == 2 ? (first == 0 ? 1 : 0) : predicate == 3 ? (first <= 0 ? 1 : 0) :
        predicate == 4 ? (first > 0 ? 1 : 0) : predicate == 5 ? (first != 0 ? 1 : 0) : (first >= 0 ? 1 : 0)) :
        first == 0 ? (predicate == 6 ? 1 : predicate == 1 ? 0 : 2) :
        last == 0 ? (predicate == 3 ? 1 : predicate == 4 ? 0 : 2) : 2);
}
proc decideRelation implements DecideRelation {
    [first,last] if (first == last) { [relation,predicate,first] return relation(predicate,first); }
    [first] if (first == 0) { [predicate] return predicate == 6 ? 1 : predicate == 1 ? 0 : 2; }
    [last] if (last == 0) { [predicate] return predicate == 3 ? 1 : predicate == 4 ? 0 : 2; }
    [] return 2;
}

// -1 and 1 encode strict inequalities, -2 and 2 permit equality.
// Zero denotes equality. Three means neither orientation is proved.
// A strict link suffices in a chain pointing in the same direction.
intent ComposeOrder(prefix: -2..2, suffix: -2..2) -> -2..3 {
    uses [];
    ensures result == (prefix == 0 ? suffix : suffix == 0 ? prefix :
        prefix < 0 && suffix < 0 ? (prefix == -1 || suffix == -1 ? -1 : -2) :
        prefix > 0 && suffix > 0 ? (prefix == 1 || suffix == 1 ? 1 : 2) : 3);
}
proc composeOrder implements ComposeOrder {
    [prefix] if (prefix == 0) { [suffix] return suffix; }
    [suffix] if (suffix == 0) { [prefix] return prefix; }
    [prefix,suffix] if (prefix < 0 && suffix > 0 || prefix > 0 && suffix < 0) { [] return 3; }
    [prefix] if (prefix == 1 || prefix == -1) { [prefix] return prefix; }
    [suffix] return suffix;
}

// A forward search remembers the direction of strict edges. Meeting
// that edge in the opposite direction is sufficient even when a
// shorter inclusive path consumed its neighbors first. A direct hit
// on the goal is oriented back toward the original query. Two opposing
// non-strict paths force equality. The prior answer is never decisive.
// On -2..3 a square of at least four selects exactly -2, 2 and 3.
// A product of -1 requires opposite strict edges, both of magnitude one.
intent MergeOrder(prior: -2..3, stamp: -1..2, side: -2..2,
                  joined: -2..2, reverse: 0..1, atGoal: 0..1) -> -2..3 {
    uses [];
    requires prior * prior >= 4 && (reverse == 1 || stamp == 0);
    ensures result == (stamp * side == -1 ? stamp : atGoal == 0 ? prior :
        reverse == 0 ? (prior == -joined ? 0 : joined) :
        prior == joined ? 0 : -joined);
}
proc mergeOrder implements MergeOrder {
    [stamp,side] if (side * stamp == -1) {
        [stamp] return stamp;
    }
    [atGoal] if (atGoal == 0) { [prior] return prior; }
    [reverse,joined] var answer = reverse == 1 ? -joined : joined;
    [prior,answer] if (prior == -answer) { [] return 0; }
    [answer] return answer;
}

// A non-strict order is compatible with two signs. Discharge a
// predicate only if both give the same answer. Two asks for a split.
intent OrderAnswer(predicate: 1..6 @Predicate, known: -2..3) -> 0..2 {
    uses [Relation,DecideRelation];
    ensures result == (known == 3 ? 2 :
        known == -2 ? (predicate == 3 ? 1 : predicate == 4 ? 0 : 2) :
        known == 2 ? (predicate == 6 ? 1 : predicate == 1 ? 0 : 2) :
        known == 0 ? (predicate == 2 || predicate == 3 || predicate == 6 ? 1 : 0) :
        known < 0 ? (predicate == 1 || predicate == 3 || predicate == 5 ? 1 : 0) :
        predicate >= 4 ? 1 : 0);
}
proc orderAnswer implements OrderAnswer {
    [known] if (known == 3) { [] return 2; }
    [known] if (known == -2) { [decideRelation,predicate] return decideRelation(predicate,-1,0); }
    [known] if (known == 2) { [decideRelation,predicate] return decideRelation(predicate,0,1); }
    [relation,predicate,known] return relation(predicate,known);
    proof { split known at 2; }
}

// Only these five comparisons supply a single directed premise.
// Disequality has no direction and cannot be registered as an edge.
intent ContractOrder(predicate: 1..6 @Predicate) -> -2..3 {
    uses [];
    ensures result == (predicate == 1 ? -1 : predicate == 2 ? 0 :
        predicate == 3 ? -2 : predicate == 4 ? 1 : predicate == 6 ? 2 : 3);
}
proc contractOrder implements ContractOrder {
    [predicate] if (predicate == 5) { [] return 3; }
    [predicate] if (predicate == 2) { [] return 0; }
    [predicate] if (predicate < 4) { [predicate] return predicate == 1 ? -1 : -2; }
    [predicate] return predicate == 4 ? 1 : 2;
}
// Each occurrence has an identity. Different identities can still be
// substituted for each other when both intervals fix the same integer.
intent SameValue<i64>(idA: 1..32767, idB: 1..32767,
    loA: -9223372036854775808..9223372036854775807,
    hiA: -9223372036854775808..9223372036854775807,
    loB: -9223372036854775808..9223372036854775807,
    hiB: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (idA == idB || (loA == hiA && loB == hiB && loA == loB) ? 1 : 0);
}
proc equalValue implements SameValue {
    [idA,idB] if (idA == idB) { [] return 1; }
    [loA,hiA,loB,hiB] if (loA != hiA || loB != hiB) { [] return 0; }
    [loA,loB] return loA != loB ? 0 : 1;
}

// Equality probes never derive a sign from a gap. A direct identity
// match takes precedence even on an infeasible path.
intent InitialOrder<i64>(idA: 1..32767, idB: 1..32767,
    loA: -9223372036854775808..9223372036854775807, hiA: -9223372036854775808..9223372036854775807,
    loB: -9223372036854775808..9223372036854775807, hiB: -9223372036854775808..9223372036854775807,
    equalityOnly: 0..1) -> -1..3 {
    uses [SameValue];
    ensures result == (idA == idB || (loA == hiA && loB == hiB && loA == loB) ? 0 :
        equalityOnly == 1 ? 3 : hiA < loB ? -1 : loA > hiB ? 1 : 3);
}
proc initialOrder implements InitialOrder {
    [equalValue,idA,idB,loA,hiA,loB,hiB] if (equalValue(idA,idB,loA,hiA,loB,hiB) == 1) { [] return 0; }
    [equalityOnly] if (equalityOnly == 1) { [] return 3; }
    [hiA,loB] if (hiA < loB) { [] return -1; }
    [loA,hiB] return loA > hiB ? 1 : 3;
}

// Compare a completed sum or difference against one operand. A zero
// step gives equality. Touching zero on one side proves only an
// inclusive relation (+/-2). Crossing zero gives no evidence (3).
// Each sign flip contributes 1 - 2*bit. Only addition can exchange operands.
intent StepOrder<i64>(minus: 0..1, matchX: 0..1, matchY: 0..1, reverse: 0..1,
    loX: -9223372036854775808..9223372036854775807, hiX: -9223372036854775808..9223372036854775807,
    loY: -9223372036854775808..9223372036854775807, hiY: -9223372036854775808..9223372036854775807) -> -2..3 {
    uses [];
    ensures result == (loX > hiX || loY > hiY ? 3 :
        matchX == 1 ? (loY > 0 ? (1 - 2*minus)*(1 - 2*reverse) :
                       hiY < 0 ? -((1 - 2*minus)*(1 - 2*reverse)) :
                       loY == 0 ? (hiY == 0 ? 0 : 2*((1 - 2*minus)*(1 - 2*reverse))) :
                       hiY == 0 ? -2*((1 - 2*minus)*(1 - 2*reverse)) : 3) :
        minus < matchY ? (loX > 0 ? 1 - 2*reverse :
                        hiX < 0 ? -(1 - 2*reverse) :
                        loX == 0 ? (hiX == 0 ? 0 : 2*(1 - 2*reverse)) :
                        hiX == 0 ? -2*(1 - 2*reverse) : 3) : 3);
}
proc stepOrder implements StepOrder {
    [loX,hiX,loY,hiY] if (loX > hiX || loY > hiY) { [] return 3; }
    [reverse] var orientation = 1 - 2*reverse;
    [matchX] if (matchX == 1) {
        [minus,orientation] var stepDirection = (1 - 2*minus)*orientation;
        [loY,hiY,stepDirection] return loY > 0 ? stepDirection : hiY < 0 ? -stepDirection :
            loY == 0 ? (hiY == 0 ? 0 : 2*stepDirection) : hiY == 0 ? -2*stepDirection : 3;
    }
    [minus,matchY] if (minus >= matchY) { [] return 3; }
    [loX,hiX,orientation] return loX > 0 ? orientation : hiX < 0 ? -orientation :
        loX == 0 ? (hiX == 0 ? 0 : 2*orientation) : hiX == 0 ? -2*orientation : 3;
}

// Return only the exact signed unit, with no negation of an input.
intent UnitStep<i64>(lowEnd: -9223372036854775808..9223372036854775807,
    highEnd: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (lowEnd == 1 && highEnd == 1 ? 1 :
        lowEnd == -1 && highEnd == -1 ? -1 : 0);
}
proc unitStep implements UnitStep {
    [lowEnd,highEnd] if (lowEnd != highEnd) { [] return 0; }
    [lowEnd] return lowEnd == 1 ? 1 : lowEnd == -1 ? -1 : 0;
}

// Pick the other operand only for an exact unit step. The magnitude
// identifies its row, the sign says whether to add one or subtract one.
intent AdjacentRow(k: -1..1, x: 33..32767, y: 33..32767,
                   stepX: -1..1, stepY: -1..1) -> -32767..32767 {
    uses [];
    ensures result == (stepY != 0 ? k * stepY * x : k == 1 ? stepX * y : 0);
}
proc adjacentRow implements AdjacentRow {
    [stepY] if (stepY == 0) { [k,stepX,y] return k == 1 ? stepX * y : 0; }
    [k,stepY,x] return k * stepY * x;
}

// Over integers, x < y implies x+1 <= y. A weak bound alone
// gives no such conclusion when moving toward the other endpoint.
intent AdjacentOrder(step: -1..1, prior: -2..3) -> -2..3 {
    uses [];
    ensures result == (prior == 3 || step == 0 ? 3 :
        step == 1 ? (prior >= 0 ? 1 : prior == -1 ? -2 : 3) :
        prior <= 0 ? -1 : prior == 1 ? 2 : 3);
}
proc adjacentOrder implements AdjacentOrder {
    [step,prior] if (step == 0 || prior == 3) { [] return 3; }
    [step,prior] if (prior == -step) { [step] return -2 * step; }
    [step,prior] return step * prior >= 0 ? step : 3;
}

// Prefer the original orientation when both ends match. Zero is
// reserved for a miss and cannot name a value row.
intent OrderEndpoint(oriented[1]: -2..2, x: 1..32767, y: 1..32767,
    side: -2..2, matchX: 0..1, matchY: 0..1) -> 0..32767 {
    uses [];
    updates oriented[0] = matchX == 0 && matchY == 1 ? -side : side;
    ensures result == (matchX == 1 ? y : matchY == 1 ? x : 0);
}
proc orderEndpoint implements OrderEndpoint {
    [oriented,matchX,matchY,side] oriented[0] = matchX == 1 || matchY == 0 ? side : -side;
    [matchX] if (matchX == 1) { [y] return y; }
    [matchY,x] return matchY == 0 ? 0 : x;
}

// A reverse equality path would need a last edge incident to A.
// Numeric comparisons can instead cross a gap from the B side.
intent NextWalk(reverse: 0..1, fromB: 0..1, equalityOnly: 0..1, tail: 0..96) -> 1..2 {
    uses [];
    ensures result == (reverse == 0 && fromB == 1 && (equalityOnly == 0 || tail > 0) ? 1 : 2);
}
fn nextWalk implements NextWalk {
    return [reverse,fromB,equalityOnly,tail] = reverse == 1 || fromB == 0 || equalityOnly == 1 && tail == 0 ? 2 : 1;
}

// A miss has no orientation. Matching the right operand reverses
// the edge, including the tie where both identities are the same.
intent OrderRoute(id: 1..32767, x: 1..32767, y: 1..32767) -> -1..1 {
    uses [];
    ensures result == (id == y ? -1 : id == x ? 1 : 0);
}
fn orderRoute implements OrderRoute {
    return [id,x,y] = id != y ? (id != x ? 0 : 1) : -1;
}

// X < Y gives an upper bound for X, X > Y gives a lower bound.
// At a strict extreme, no representable tighter endpoint exists.
// Keep the prior endpoint and let the path checker handle infeasibility.
intent OrderBound<i64>(prior: -9223372036854775808..9223372036854775807,
    opposite: -9223372036854775808..9223372036854775807,
    side: -2..2, upperEnd: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (side == -2 ? (upperEnd == 1 && opposite < prior ? opposite : prior) :
        side == 2 ? (upperEnd == 0 && opposite > prior ? opposite : prior) : upperEnd == 1 ?
        (side == 1 || side == -1 && opposite == -9223372036854775808 ? prior :
         opposite + side < prior ? opposite + side : prior) :
        (side == -1 || side == 1 && opposite == 9223372036854775807 ? prior :
         opposite + side > prior ? opposite + side : prior));
}
proc orderBound implements OrderBound {
    [side] if (side == -2) { [upperEnd,opposite,prior] return upperEnd == 1 && opposite < prior ? opposite : prior; }
    [side] if (side == 2) { [upperEnd,opposite,prior] return upperEnd == 0 && opposite > prior ? opposite : prior; }
    [upperEnd] if (upperEnd == 1) {
        [side,opposite] if (side > 0 || side < 0 && opposite == -9223372036854775808) {
            [prior] return prior;
        }
        [opposite,side,prior] return opposite + side < prior ? opposite + side : prior;
    }
    [side,opposite] if (side < 0 || side > 0 && opposite == 9223372036854775807) {
        [prior] return prior;
    }
    [opposite,side,prior] return opposite + side > prior ? opposite + side : prior;
}

// Apply both endpoint rules to one row. The caller repeats its sweep
// only if some row changed. An empty intersection stays empty.
intent ApplyOrder<i64>(bottom[1]: -9223372036854775808..9223372036854775807,
    ceiling[1]: -9223372036854775808..9223372036854775807,
    lowPeer: -9223372036854775808..9223372036854775807,
    highPeer: -9223372036854775808..9223372036854775807,
    side: -2..2) -> 0..1 {
    uses [OrderBound];
    updates bottom[0] = side == 2 ? (lowPeer > bottom[0] ? lowPeer : bottom[0]) :
        side < 0 || (side == 1 && lowPeer == 9223372036854775807) ? bottom[0] :
        lowPeer + side > bottom[0] ? lowPeer + side : bottom[0];
    updates ceiling[0] = side == -2 ? (highPeer < ceiling[0] ? highPeer : ceiling[0]) :
        side > 0 || (side == -1 && highPeer == -9223372036854775808) ? ceiling[0] :
        highPeer + side < ceiling[0] ? highPeer + side : ceiling[0];
    ensures result == (side == 2 ? (lowPeer > bottom[0] ? 1 : 0) : side == -2 ? (highPeer < ceiling[0] ? 1 : 0) :
        side != -1 && (side != 1 || lowPeer != 9223372036854775807) && lowPeer + side > bottom[0] ||
        side != 1 && (side != -1 || highPeer != -9223372036854775808) && highPeer + side < ceiling[0] ? 1 : 0);
}
proc applyOrder implements ApplyOrder {
    [bottom] var lowOld = bottom[0];
    [ceiling] var highOld = ceiling[0];
    [bottom,orderBound,lowOld,lowPeer,side] bottom[0] = orderBound(lowOld,lowPeer,side,0);
    [ceiling,orderBound,highOld,highPeer,side] ceiling[0] = orderBound(highOld,highPeer,side,1);
    [bottom,lowOld,ceiling,highOld] return bottom[0] != lowOld || ceiling[0] != highOld ? 1 : 0;
}

// The search has proved X prefix Y. If X < Y, then Y <= Z suffices
// even at a shared endpoint. Otherwise touching intervals prove
// only a weak relation. Strict integer links also cover a one-unit
// gap in the opposite direction. Guard the shift at each signed limit.
intent FollowRange<i64>(prefix: -2..2,
    loY: -9223372036854775808..9223372036854775807, hiY: -9223372036854775808..9223372036854775807,
    loZ: -9223372036854775808..9223372036854775807, hiZ: -9223372036854775808..9223372036854775807) -> -2..3 {
    uses [];
    ensures result == (prefix == -1 && hiY <= loZ || prefix <= 0 && hiY < loZ ? -1 :
                       prefix == 1 && loY >= hiZ || prefix >= 0 && loY > hiZ ? 1 :
                       prefix <= 0 && hiY == loZ ||
                           prefix == -1 && hiY > -9223372036854775808 && hiY-1 == loZ ? -2 :
                       prefix >= 0 && loY == hiZ ||
                           prefix == 1 && loY < 9223372036854775807 && loY+1 == hiZ ? 2 : 3);
}
proc followRange implements FollowRange {
    [hiY,loZ,prefix] if (hiY < loZ && prefix <= 0 || hiY == loZ && prefix == -1) { [] return -1; }
    [loY,hiZ,prefix] if (loY > hiZ && prefix >= 0 || loY == hiZ && prefix == 1) { [] return 1; }
    [hiY,loZ,prefix] if (hiY == loZ && prefix <= 0) { [] return -2; }
    [loY,hiZ,prefix] if (loY == hiZ && prefix >= 0) { [] return 2; }
    [prefix,hiY,loZ] if (prefix == -1 && hiY != -9223372036854775808 && hiY-1 == loZ) { [] return -2; }
    [prefix,loY,hiZ] if (prefix == 1 && loY != 9223372036854775807 && loY+1 == hiZ) { [] return 2; }
    [] return 3;
}

// With equal coefficients, the order between two forms is entirely
// determined by their origins. Equal origins preserve the whole prefix.
// A strict prefix can absorb one opposing integer step, but never two.
intent FollowAffine<i64>(prefix: -2..2,
    baseY: -9223372036854775808..9223372036854775807,
    baseZ: -9223372036854775808..9223372036854775807, equalityOnly: 0..1) -> -2..3 {
    uses [FollowRange];
    ensures result == (baseY == baseZ ? prefix : equalityOnly == 1 ? 3 :
        prefix <= 0 && baseY < baseZ ? -1 : prefix >= 0 && baseY > baseZ ? 1 :
        prefix == -1 && baseY > -9223372036854775808 && baseY-1 == baseZ ? -2 :
        prefix == 1 && baseY < 9223372036854775807 && baseY+1 == baseZ ? 2 : 3);
}
proc followAffine implements FollowAffine {
    [baseY,baseZ] if (baseY == baseZ) { [prefix] return prefix; }
    [equalityOnly] if (equalityOnly == 1) { [] return 3; }
    [followRange,prefix,baseY,baseZ] return followRange(prefix,baseY,baseY,baseZ,baseZ);
}

// Preserve a decisive graph answer. Reverse only actual evidence,
// never the unknown sentinel. Opposite weak bounds imply equality.
intent MergeRange(prior: -2..3, inferred: -2..3, reverse: 0..1) -> -2..3 {
    uses [MergeOrder];
    ensures result == (prior >= -1 && prior <= 1 || inferred == 3 ? prior :
        reverse == 0 ? (prior == -inferred ? 0 : inferred) : prior == inferred ? 0 : -inferred);
}
proc mergeRange implements MergeRange {
    [prior] if (prior >= -1 && prior <= 1) { [prior] return prior; }
    [inferred] if (inferred == 3) { [prior] return prior; }
    [mergeOrder,prior,inferred,reverse] return mergeOrder(prior,0,0,inferred,reverse,1);
}

// One stamp per premise suffices for both passes. Zero is untouched,
// +/-1 records a forward strict edge, 2 any other forward visit and
// -2 a reverse visit. The composed prefix cannot stand in for the edge.
intent Enqueue(seenCell[1]: -2..2, nodeCell[1]: 0..32767, relationCell[1]: -2..2,
               tail: 0..95, dest: 1..32767, joined: -2..2, side: -2..2, reverse: 0..1) -> 1..96 {
    uses [];
    requires reverse == 0 ? seenCell[0] == 0 : seenCell[0] != -2;
    updates seenCell[0] = reverse == 1 ? -2 : (side == 1 || side == -1 ? side : 2);
    updates nodeCell[0] = dest;
    updates relationCell[0] = joined;
    ensures result == tail + 1;
}
proc enqueue implements Enqueue {
    [seenCell,reverse,side] seenCell[0] = reverse == 1 ? -2 : side == -1 ? -1 : side == 1 ? 1 : 2;
    [nodeCell,dest] nodeCell[0] = dest;
    [relationCell,joined] relationCell[0] = joined;
    [tail] return tail + 1;
}

// A comparison of two arithmetic results may keep only the unequal
// operands. Codes 1,2 remove matching left or right operands. Codes 3,4
// remove crossed operands, which requires a commutative operator.
// For division and remainder this is a congruence rule only. Matching
// one input leaves the other to prove equal in its original position.
// The separate order comparison permits only +, - and *.
intent SharedOperand(head: 0..255, firstPair: 0..1, lastPair: 0..1,
                     crossed: 0..1, oppositePair: 0..1) -> 0..4 {
    uses [];
    ensures result == (head != 43 && head != 45 && head != 42 && head != 47 && head != 37 ? 0 :
        firstPair == 1 ? 1 : lastPair == 1 ? 2 : head != 42 && head != 43 ? 0 :
        crossed == 1 ? 3 : oppositePair == 1 ? 4 : 0);
}
proc sharedOperand implements SharedOperand {
    [head] if (head != 42 && head != 43 && head != 45 && head != 47 && head != 37) { [] return 0; }
    [firstPair] if (firstPair == 1) { [] return 1; }
    [lastPair] if (lastPair == 1) { [] return 2; }
    [head] if (head == 45 || head == 47 || head == 37) { [] return 0; }
    [crossed,oppositePair] return crossed == 1 ? 3 : oppositePair != 0 ? 4 : 0;
}

// Select the shared operands (0 and 2) or the remaining operands
// (+1 and -1). The exclusive limit for an unrestricted lookup is 32768.
// When substituting an operand, pass its parent so every step descends.
intent OperandRow(pair: 1..4, selector: -1..2, limit: 33..32768,
                  a: 33..32767, b: 33..32767, c: 33..32767, d: 33..32767) -> 0..32767 {
    uses [];
    ensures result < limit && result == (selector == 2 ?
        (pair == 1 || pair == 4 ? (c < limit ? c : 0) : (d < limit ? d : 0)) : selector == -1 ?
        (pair == 1 || pair == 4 ? (d < limit ? d : 0) : (c < limit ? c : 0)) : selector == 0 ?
        (pair == 1 || pair == 3 ? (a < limit ? a : 0) : (b < limit ? b : 0)) :
        (pair == 1 || pair == 3 ? (b < limit ? b : 0) : (a < limit ? a : 0)));
}
proc operandRow implements OperandRow {
    [pair,selector,a,b,c,d] var picked = selector == 2 ? (pair == 2 || pair == 3 ? d : c) :
        selector == -1 ? (pair == 1 || pair == 4 ? d : c) :
        selector == 0 ? (pair == 1 || pair == 3 ? a : b) : (pair == 1 || pair == 3 ? b : a);
    [picked,limit] return picked < limit ? picked : 0;
}

// A signed row represents +v or -v in a difference of two expressions.
// Peel just one constant. A constant on the left of a subtraction
// reverses the sign of the remaining variable. Zero stops this walk.
intent ShiftRow(parent: -32767..32767, minus: 0..1, first: 33..32767,
                second: 33..32767, fixedFirst: 0..1, fixedSecond: 0..1) -> -32767..32767 {
    uses [];
    ensures result == (fixedFirst == fixedSecond ? 0 :
        fixedSecond == 1 ?
            (parent > first ? first : parent < -first ? -first : 0) :
            (parent > second ? (minus == 1 ? -second : second) :
             parent < -second ? (minus == 1 ? second : -second) : 0)) &&
        (result == 0 || (parent > 0 ? -parent < result && result < parent :
            parent < result && result < -parent));
}
proc shiftRow implements ShiftRow {
    [fixedFirst,fixedSecond] if (fixedFirst == fixedSecond) { [] return 0; }
    [first,second,fixedSecond] var rest = fixedSecond == 1 ? first : second;
    [parent,rest] if (parent >= -rest && parent <= rest) { [] return 0; }
    [parent,rest] var oriented = parent < 0 ? -rest : rest;
    [oriented,minus,fixedFirst] return minus == 1 && fixedFirst == 1 ? -oriented : oriented;
}

// The difference only supports a proof. Overflow or an exact minimum
// disables the optional reduction without changing program arithmetic.
intent ShiftTotal<i64>(prior: -9223372036854775808..9223372036854775807,
        amount: -9223372036854775808..9223372036854775807,
        subtract: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [AdditionFits,SubtractionFits];
    ensures result == (subtract == 1 ?
        (amount > 0 && prior < -9223372036854775808+amount ||
         amount < 0 && prior > 9223372036854775807+amount ? -9223372036854775808 : prior-amount) :
        (amount > 0 && prior > 9223372036854775807-amount ||
         amount < 0 && prior < -9223372036854775808-amount ? -9223372036854775808 : prior+amount));
}
proc shiftTotal implements ShiftTotal {
    [subtract] if (subtract == 1) {
        [prior,amount,subtractionFits] return subtractionFits(prior,amount) == 1 ? prior-amount : -9223372036854775808;
    }
    [prior,amount,additionFits] return additionFits(prior,amount) == 1 ? prior+amount : -9223372036854775808;
}

// One completed shift uses one optional probe, even when its sum
// overflows. At the limit return the same sentinel without charging.
intent AdvanceShift<i64>(used[1]: 0..84192,
        prior: -9223372036854775808..9223372036854775807,
        amount: -9223372036854775808..9223372036854775807,
        subtract: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [ShiftTotal];
    updates used[0] = used[0] < 65536 ? used[0]+1 : used[0];
    ensures result == (used[0] >= 65536 ? -9223372036854775808 : subtract == 1 ?
        (amount > 0 && prior < -9223372036854775808+amount ||
         amount < 0 && prior > 9223372036854775807+amount ? -9223372036854775808 : prior-amount) :
        (amount > 0 && prior > 9223372036854775807-amount ||
         amount < 0 && prior < -9223372036854775808-amount ? -9223372036854775808 : prior+amount));
}
proc advanceShift implements AdvanceShift {
    [used] var full: 0..1 = used[0] >= 65536 ? 1 : 0;
    [used,full] used[0] = full == 1 ? used[0] : used[0]+1;
    [full] if (full == 1) { [] return -9223372036854775808; }
    [shiftTotal,prior,amount,subtract] return shiftTotal(prior,amount,subtract);
}

// The constant on the right of a subtraction contributes its opposite.
// A negative row inverts this choice once more.
intent SubtractShift(parent: -32767..32767, minus: 0..1, fixedSecond: 0..1) -> 0..1 {
    uses [];
    ensures result == (parent < 0 ? (minus == 1 && fixedSecond == 1 ? 0 : 1) :
        (minus == 1 && fixedSecond == 1 ? 1 : 0));
}
proc subtractShift implements SubtractShift {
    [minus,fixedSecond] var negative = minus == 1 ? fixedSecond : 0;
    [parent,negative] return parent < 0 ? 1-negative : negative;
}

// Each signed row contributes one base to a difference. Accept only
// opposite signs and a strictly smaller pair. Requests 0 and 1 ask
// for zero and negative shifts. Request 2 preserves the sign as
// 1/2/3 for negative/zero/positive. Later equality checks preserve
// that result. Zero always means no evidence.
// Squaring preserves the order of magnitudes. Only bounded row numbers
// enter products (at most 32767 squared), never the signed displacement.
intent ShiftPair<i64>(leftRow: 33..32767, rightRow: 33..32767,
    first: -32767..32767, second: -32767..32767,
    request: 0..2, total: -9223372036854775808..9223372036854775807, prior: 1..3) -> 0..3 {
    uses [];
    ensures result == ((request == 2 || request == 1 && total < 0 || request == 0 && total == 0) &&
        total != -9223372036854775808 &&
        first * second < 0 &&
        first*first <= leftRow*leftRow && second*second <= rightRow*rightRow &&
        (first*first < leftRow*leftRow || second*second < rightRow*rightRow) ?
        (request != 2 ? prior : total < 0 ? 1 : total == 0 ? 2 : 3) : 0);
}
proc shiftPair implements ShiftPair {
    [total,request] if (request == 0 && total != 0 || request == 1 && total >= 0) { [] return 0; }
    [total] if (total == -9223372036854775808) { [] return 0; }
    [first,second] if (second * first >= 0) { [] return 0; }
    [first] var x = first * first;
    [second] var y = second * second;
    [leftRow] var leftLimit = leftRow * leftRow;
    [rightRow] var rightLimit = rightRow * rightRow;
    [x,leftLimit,y,rightLimit] if (x > leftLimit || y > rightLimit || x == leftLimit && y == rightLimit) {
        [] return 0;
    }
    [request,total,prior] return request < 2 ? prior : total > 0 ? 3 : total < 0 ? 1 : 2;
}

// Positive slope preserves the order, negative slope reverses it.
// A potentially zero or sign-changing scale licenses neither rewrite.
// Compare signs directly so INT64_MIN is never negated.
intent OrderSlope<i64>(head: 0..255, pair: 1..4,
        left: -9223372036854775808..9223372036854775807,
        right: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (head == 43 ? 1 : head == 45 ? (pair == 1 ? -1 : pair == 2 ? 1 : 0) :
        head == 42 && left <= right ? (left > 0 ? 1 : right < 0 ? -1 : 0) : 0);
}
proc orderSlope implements OrderSlope {
    [head] if (head == 43) { [] return 1; }
    [head] if (head == 45) { [pair] return pair > 2 ? 0 : pair == 2 ? 1 : -1; }
    [head,left,right] if (head != 42 || right < left) { [] return 0; }
    [right,left] return right < 0 ? -1 : left > 0 ? 1 : 0;
}

// For an opaque entry comparison, merge the two true signs of <=
// or >= into one inclusive premise. A later query can still separate
// equality from strict inequality. A nonzero marker replaces only the
// zero choice. Affine comparisons retain all their exact signed rows.
intent EntryOrder(predicate: 1..6 @Predicate, collectingGuard: 0..1,
    linear: 0..1, first: -1..1, last: -1..1) -> -2..2 {
    uses [];
    ensures result == (collectingGuard == 1 && linear == 0 && first == -1 && last == 1 ?
        (predicate == 3 ? -2 : predicate == 6 ? 2 : 0) : 0);
}
proc entryOrder implements EntryOrder {
    [linear,collectingGuard] if (linear == 1 || collectingGuard == 0) { [] return 0; }
    [first,last] if (first != -1 || last != 1) { [] return 0; }
    [predicate] return predicate == 6 ? 2 : predicate == 3 ? -2 : 0;
}

// Choices can contribute up to 64 edges. The other 32 slots hold
// callee guarantees and text comparisons imported without a new choice.
// total[0] counts all entries, total[1] counts only imported entries.
// total[2] is zero until the first equality on this path.
// total[3] records a recovered scalar basis and survives edge insertion.
intent AddOrder(total[4]: 0..96, leftRows[97]: 0..32767,
                rightRows[97]: 0..32767, signs[97]: -2..2,
                a: 33..32767, b: 33..32767, side: -2..2, imported: 0..1) -> 1..96 {
    uses [];
    requires total[1] <= total[0] && total[1] + imported <= 32 &&
        total[0] - total[1] < 64 + imported;
    updates leftRows[total[0]+1] = a;
    updates rightRows[total[0]+1] = b;
    updates signs[total[0]+1] = side;
    updates total[2] = side == 0 ? 1 : total[2];
    updates total[1] = total[1]+imported;
    updates total[0] = total[0]+1;
    ensures result == total[0]+1 && result - (total[1]+imported) <= 64;
}
proc addOrder implements AddOrder {
    [total] var dest: 1..96 = total[0]+1;
    [leftRows,dest,a] leftRows[dest] = a;
    [rightRows,dest,b] rightRows[dest] = b;
    [signs,dest,side] signs[dest] = side;
    [total,side] total[2] = side == 0 ? 1 : total[2];
    [total,imported] total[1] = total[1]+imported;
    [total,dest] total[0] = dest;
    [total] return total[0];
}

// Only multiplication by the singleton 2 can use a repeated operand
// as the key of a sum. 1 repeats the left row, 2 repeats the right.
intent DoubleOperand<i64>(product: 0..1,
    lowA: -9223372036854775808..9223372036854775807,
    highA: -9223372036854775808..9223372036854775807,
    lowB: -9223372036854775808..9223372036854775807,
    highB: -9223372036854775808..9223372036854775807) -> 0..2 {
    uses [];
    ensures result == (product == 0 ? 0 : lowB == 2 && highB == 2 ? 1 :
                       lowA == 2 && highA == 2 ? 2 : 0);
}
proc doubleOperand implements DoubleOperand {
    [product] if (product == 0) { [] return 0; }
    [lowB,highB] if (highB == 2 && lowB == 2) { [] return 1; }
    [lowA,highA] return lowA != 2 || highA != 2 ? 0 : 2;
}

// On a hit the older row already denotes the same checked expression.
// Equality permits substitution under every operation, but swapping
// the two arguments is valid only for multiplication and addition.
intent ShareTerm(ids[1]: 33..32767, previous: 33..32767, stored: 1..65535,
                 requested: 1..65535, head: 0..255, aligned: 0..1, crossed: 0..1) -> 0..1 {
    uses [Exchangeable];
    requires previous < ids[0];
    updates ids[0] = stored == requested && (aligned == 1 ||
        crossed == 1 && (head == 43 || head == 42)) ? previous : ids[0];
    ensures result == (stored == requested && (aligned == 1 ||
        crossed == 1 && (head == 43 || head == 42)) ? 1 : 0);
}
proc shareTerm implements ShareTerm {
    [stored,requested,aligned,crossed,exchangeable,head] var match =
        stored == requested && (aligned == 1 || crossed == 1 && exchangeable(head) == 1) ? 1 : 0;
    [ids,match,previous] ids[0] = match == 1 ? previous : ids[0];
    [match] return match;
}

// A key describes a signed value plus an offset. Zero means that
// no translation is available. Composition through c-x reverses the
// child's sign. A failed checked addition cannot publish a key.
intent ShiftBase<i64>(source: -32767..32767, base: -32767..32767,
    offset: -9223372036854775808..9223372036854775807) -> -32767..32767 {
    uses [];
    ensures result == (source == 0 || offset == -9223372036854775808 ? 0 :
        source < 0 ? -base : base);
}
proc shiftBase implements ShiftBase {
    [offset] if (offset == -9223372036854775808) { [] return 0; }
    [source] if (source == 0) { [] return 0; }
    [source,base] return source > 0 ? base : -base;
}

// Only negative evidence is used. A missing or unrelated key must
// never stand in for a comparison of the actual ordered operands.
intent DifferentShifts<i64>(x: -32767..32767, y: -32767..32767,
    first: -9223372036854775808..9223372036854775807,
    second: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (x == y && x != 0 && first != second ? 1 : 0);
}
proc differentShifts implements DifferentShifts {
    [x,y] if (x == 0 || x != y) { [] return 0; }
    [first,second] return first == second ? 0 : 1;
}

// Only a fresh owner can publish a key. Both children must predate it.
intent StoreTerm(operators[1]: 0..65535, firstRows[1]: 0..32767,
                 secondRows[1]: 0..32767, owners[1]: 0..32767,
                 token: 1..65535, a: 33..32767, b: 33..32767, v: 33..32767) -> 33..32767 {
    uses [];
    requires a < v && b < v;
    updates operators[0] = token;
    updates firstRows[0] = a;
    updates secondRows[0] = b;
    updates owners[0] = v;
    ensures result == v;
}
proc storeTerm implements StoreTerm {
    [operators,token] operators[0] = token;
    [firstRows,a] firstRows[0] = a;
    [secondRows,b] secondRows[0] = b;
    [owners,v] owners[0] = v;
    [v] return v;
}

// An optional equality query depends only on the current path. One
// charge is at most two walks of 97 vertices over 96 edges, one unit
// for the query and at most 32 premises. The global step meter still
// rejects any actual traversal that would cross its hard limit.
intent ProbeLimit(used: 0..84192, equality: 0..1) -> 0..1 {
    uses [];
    ensures result == (used < 65536 && equality == 1 ? 1 : 0) &&
        (result == 0 || used + 2*97*96 + 1 + 32 <= 84192);
}
fn probeLimit implements ProbeLimit {
    return [used,equality] = equality == 0 || used >= 65536 ? 0 : 1;
}
intent ChargeProbe(used[1]: 0..84192, work: 0..18624,
                   premises: 0..32) -> 1..84192 {
    uses [];
    requires used[0] < 65536;
    updates used[0] = used[0] + work + 1 + premises;
    ensures result == used[0] + work + 1 + premises;
}
proc chargeProbe implements ChargeProbe {
    [used,work,premises] used[0] = used[0] + work + 1 + premises;
    [used] return used[0];
}


// 0 stops, 1 compares completed forms, 2 also checks known equality,
// 3 also allows the existing affine difference probe. A step query
// may use only the first two outcomes, even when equalities exist.
// A queue match (-4) may use a proved affine identity, but must never
// enter another order search or traverse the arithmetic cache.
intent OperandProbe(request: -4..0, entries: 0..96, used: 0..84192, equality: 0..1, linear: 0..1) -> 0..3 {
    uses [ProbeLimit];
    requires request <= -3 || request == 0;
    ensures result == (request == -4 || used >= 65536 ? 0 : request == -3 ? (entries == 96 ? 1 : 0) :
        equality == 1 ? 2+linear : 1-linear);
}
proc operandProbe implements OperandProbe {
    [request] if (request == -4) { [] return 0; }
    [probeLimit,used] if (probeLimit(used,1) == 0) { [] return 0; }
    [request] if (request == -3) { [entries] return entries < 96 ? 0 : 1; }
    [equality] if (equality == 0) { [linear] return linear == 0 ? 1 : 0; }
    [linear] return linear == 0 ? 2 : 3;
}
