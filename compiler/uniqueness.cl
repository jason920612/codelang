// Given the previously established multiple, compare the next two
// coefficients without ever forming a product. Zero means no nonzero
// coordinate yet. M+1 is outside the set of possible exact quotients.
intent RatioStep<i64>(prior: -18014398509481984..18014398509481984,
                      fact: -18014398509481984..18014398509481984,
                      wanted: -18014398509481984..18014398509481984)
    -> -18014398509481984..18014398509481985 {
    uses [];
    ensures result == (wanted == 0 ? (fact == 0 ? prior : 18014398509481985) :
        fact != 0 && fact % wanted == 0 && (prior == 0 || prior == fact / wanted)
        ? fact / wanted : 18014398509481985);
}
proc ratioStep implements RatioStep {
    [wanted] if (wanted == 0) { [fact,prior] return fact == 0 ? prior : 18014398509481985; }
    [fact,wanted] if (fact == 0 || fact % wanted != 0) { [] return 18014398509481985; }
    [fact,wanted] var quotient: -18014398509481984..18014398509481984 = fact / wanted;
    [prior,quotient] if (prior != 0 && quotient != prior) { [] return 18014398509481985; }
    [quotient] return quotient;
}

// Test fact = scale * wanted on the 16 coefficients without multiplying.
// For M = 2^54, the quotient difference has magnitude <= 2M and the
// remainder has magnitude < M. With B = 2^56, each (x+B)%B is in [0,B)
// and vanishes exactly when x=0. Normalize separately to prevent
// cancellation. Even 32 terms sum to less than 2^61. Test the first
// four coordinates before reading the remaining twelve.
intent ZeroMultiple<i64>(scale: -18014398509481984..18014398509481984,
                         fact[16]: -18014398509481984..18014398509481984,
                         wanted[16]: -18014398509481984..18014398509481984) -> 0..1 {
    uses [];
    requires scale != 0;
    ensures result == (((fact[0] / scale - wanted[0] + 72057594037927936) % 72057594037927936 +
         (fact[0] % scale + 72057594037927936) % 72057594037927936 +
         (fact[1] / scale - wanted[1] + 72057594037927936) % 72057594037927936 +
         (fact[1] % scale + 72057594037927936) % 72057594037927936 +
         (fact[2] / scale - wanted[2] + 72057594037927936) % 72057594037927936 +
         (fact[2] % scale + 72057594037927936) % 72057594037927936 +
         (fact[3] / scale - wanted[3] + 72057594037927936) % 72057594037927936 +
         (fact[3] % scale + 72057594037927936) % 72057594037927936 == 0) &&
        ((fact[4] / scale - wanted[4] + 72057594037927936) % 72057594037927936 +
         (fact[4] % scale + 72057594037927936) % 72057594037927936 +
         (fact[5] / scale - wanted[5] + 72057594037927936) % 72057594037927936 +
         (fact[5] % scale + 72057594037927936) % 72057594037927936 +
         (fact[6] / scale - wanted[6] + 72057594037927936) % 72057594037927936 +
         (fact[6] % scale + 72057594037927936) % 72057594037927936 +
         (fact[7] / scale - wanted[7] + 72057594037927936) % 72057594037927936 +
         (fact[7] % scale + 72057594037927936) % 72057594037927936 +
         (fact[8] / scale - wanted[8] + 72057594037927936) % 72057594037927936 +
         (fact[8] % scale + 72057594037927936) % 72057594037927936 +
         (fact[9] / scale - wanted[9] + 72057594037927936) % 72057594037927936 +
         (fact[9] % scale + 72057594037927936) % 72057594037927936 +
         (fact[10] / scale - wanted[10] + 72057594037927936) % 72057594037927936 +
         (fact[10] % scale + 72057594037927936) % 72057594037927936 +
         (fact[11] / scale - wanted[11] + 72057594037927936) % 72057594037927936 +
         (fact[11] % scale + 72057594037927936) % 72057594037927936 +
         (fact[12] / scale - wanted[12] + 72057594037927936) % 72057594037927936 +
         (fact[12] % scale + 72057594037927936) % 72057594037927936 +
         (fact[13] / scale - wanted[13] + 72057594037927936) % 72057594037927936 +
         (fact[13] % scale + 72057594037927936) % 72057594037927936 +
         (fact[14] / scale - wanted[14] + 72057594037927936) % 72057594037927936 +
         (fact[14] % scale + 72057594037927936) % 72057594037927936 +
         (fact[15] / scale - wanted[15] + 72057594037927936) % 72057594037927936 +
         (fact[15] % scale + 72057594037927936) % 72057594037927936 == 0) ? 1 : 0);
}
fn zeroMultiple implements ZeroMultiple {
    return [scale,fact,wanted] =
        ((fact[0] / scale - wanted[0] + 72057594037927936) % 72057594037927936 +
         (fact[0] % scale + 72057594037927936) % 72057594037927936 +
         (fact[1] / scale - wanted[1] + 72057594037927936) % 72057594037927936 +
         (fact[1] % scale + 72057594037927936) % 72057594037927936 +
         (fact[2] / scale - wanted[2] + 72057594037927936) % 72057594037927936 +
         (fact[2] % scale + 72057594037927936) % 72057594037927936 +
         (fact[3] / scale - wanted[3] + 72057594037927936) % 72057594037927936 +
         (fact[3] % scale + 72057594037927936) % 72057594037927936 == 0) &&
        ((fact[4] / scale - wanted[4] + 72057594037927936) % 72057594037927936 +
         (fact[4] % scale + 72057594037927936) % 72057594037927936 +
         (fact[5] / scale - wanted[5] + 72057594037927936) % 72057594037927936 +
         (fact[5] % scale + 72057594037927936) % 72057594037927936 +
         (fact[6] / scale - wanted[6] + 72057594037927936) % 72057594037927936 +
         (fact[6] % scale + 72057594037927936) % 72057594037927936 +
         (fact[7] / scale - wanted[7] + 72057594037927936) % 72057594037927936 +
         (fact[7] % scale + 72057594037927936) % 72057594037927936 +
         (fact[8] / scale - wanted[8] + 72057594037927936) % 72057594037927936 +
         (fact[8] % scale + 72057594037927936) % 72057594037927936 +
         (fact[9] / scale - wanted[9] + 72057594037927936) % 72057594037927936 +
         (fact[9] % scale + 72057594037927936) % 72057594037927936 +
         (fact[10] / scale - wanted[10] + 72057594037927936) % 72057594037927936 +
         (fact[10] % scale + 72057594037927936) % 72057594037927936 +
         (fact[11] / scale - wanted[11] + 72057594037927936) % 72057594037927936 +
         (fact[11] % scale + 72057594037927936) % 72057594037927936 +
         (fact[12] / scale - wanted[12] + 72057594037927936) % 72057594037927936 +
         (fact[12] % scale + 72057594037927936) % 72057594037927936 +
         (fact[13] / scale - wanted[13] + 72057594037927936) % 72057594037927936 +
         (fact[13] % scale + 72057594037927936) % 72057594037927936 +
         (fact[14] / scale - wanted[14] + 72057594037927936) % 72057594037927936 +
         (fact[14] % scale + 72057594037927936) % 72057594037927936 +
         (fact[15] / scale - wanted[15] + 72057594037927936) % 72057594037927936 +
         (fact[15] % scale + 72057594037927936) % 72057594037927936 == 0) ? 1 : 0;
}

// Only + and * permit reordering a pair of symbolic operands. Numeric
// token handles depend on parse order, so use the single operator byte.
intent Exchangeable(head: 0..255) -> 0..1 {
    uses [];
    ensures result == (head == 43 || head == 42 ? 1 : 0);
}
fn exchangeable implements Exchangeable {
    return [head] = head >= 42 && head <= 43 ? 1 : 0;
}

// Equality can shed a shared operand only for injective operations.
// In subtraction the shared operand has to stay on the same side.
intent Cancellation(head: 0..255, nonzero: 0..1) -> 0..2 {
    uses [Exchangeable];
    ensures result == (head == 45 ? 1 : head == 43 || head == 42 && nonzero == 1 ? 2 : 0);
}
proc cancellation implements Cancellation {
    [head] if (head == 45) { [] return 1; }
    [head,nonzero] if (head == 42 && nonzero == 0) { [] return 0; }
    [exchangeable,head] return exchangeable(head) * 2;
}

// Literal or declared factor bounds are fixed across all call sites.
// A guard is usable only when it applies to the very same parameter.
intent ExcludesZero<i64>(left: -9223372036854775808..9223372036854775807,
                         right: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (left <= 0 && right >= 0 ? 0 : 1);
}
fn excludesZero implements ExcludesZero {
    return [left,right] = left > 0 || right < 0 ? 1 : 0;
}

// Only a direct reference to an input or one of its cells can
// borrow that input's bounds. An unused slot cannot lend a proof.
intent GuardInput<i64>(direct: 0..1, position: 0..63, total: 0..8,
                       lowInput[8]: -9223372036854775808..9223372036854775807,
                       highInput[8]: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [ExcludesZero];
    ensures result == (direct == 1 && position < total &&
        (lowInput[position] > 0 || highInput[position] < 0) ? 1 : 0);
}
proc guardInput implements GuardInput {
    [direct,position,total] if (direct == 0 || position >= total) { [] return 0; }
    [excludesZero,lowInput,position,highInput] return excludesZero(lowInput[position],highInput[position]);
}

// A mandatory comparison excludes zero exactly when substituting zero
// for the factor falsifies it. Compare directly, even at signed extrema.
intent GuardExcludesZero<i64>(predicate: 1..6 @Predicate, literalFirst: 0..1,
                             threshold: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [CompareEndpoints,Relation];
    ensures result == (predicate == 2 ? (threshold != 0 ? 1 : 0) :
        predicate == 5 ? (threshold == 0 ? 1 : 0) :
        literalFirst == 1 ?
            (predicate == 1 && threshold >= 0 || predicate == 3 && threshold > 0 ||
             predicate == 4 && threshold <= 0 || predicate == 6 && threshold < 0 ? 1 : 0) :
            (predicate == 1 && threshold <= 0 || predicate == 3 && threshold < 0 ||
             predicate == 4 && threshold >= 0 || predicate == 6 && threshold > 0 ? 1 : 0));
}
proc guardExcludesZero implements GuardExcludesZero {
    [literalFirst,orderSign,threshold] var side: -1..1 =
        literalFirst == 1 ? orderSign(threshold,0) : orderSign(0,threshold);
    [relation,predicate,side] return relation(predicate,side) == 0 ? 1 : 0;
}

// The guard walker consumes only typed Boolean nodes. Codes 1..4
// denote !, &&, ||, ?: and 5 dispatches the six integer comparisons.
intent GuardKind(head: 0..255, tail: 0..255, width: 0..8) -> 0..5 {
    uses [];
    ensures result == (head == 33 && tail == 0 && width == 1 ? 1 :
        head == 38 && tail == 38 && width == 2 ? 2 :
        head == 124 && tail == 124 && width == 2 ? 3 :
        head == 63 && tail == 58 && width == 3 ? 4 :
        width == 2 && ((head == 60 || head == 62) && (tail == 0 || tail == 61) ||
        (head == 33 || head == 61) && tail == 61) ? 5 : 0);
}
proc guardKind implements GuardKind {
    [head,tail] if (head == 33 && tail == 0) { [width] return width == 1 ? 1 : 0; }
    [head,tail] if (head == 38 && tail == 38) { [width] return width == 2 ? 2 : 0; }
    [head,tail] if (head == 124 && tail == 124) { [width] return width == 2 ? 3 : 0; }
    [head,tail] if (head == 63 && tail == 58) { [width] return width == 3 ? 4 : 0; }
    [width] if (width != 2) { [] return 0; }
    [head,tail] return (head == 60 || head == 62) && (tail == 0 || tail == 61) ||
        (head == 33 || head == 61) && tail == 61 ? 5 : 0;
}

// Zero is the absent or irrelevant edge. Every recursive descent
// follows an actual earlier node in the same postorder expression.
intent GuardChild(operands[3]: 0..65535, parentId: 1..65535, kind: 1..5,
                  position: 0..2, test: -1..1) -> 0..65534 {
    uses [];
    requires operands[position] < parentId && (operands[position] > 0 ||
        position == 1 && kind == 1 || position == 2 && kind != 4);
    ensures result < parentId && result == (position == 0 ? operands[0] :
        position == 1 && (kind == 5 || (kind == 2 || kind == 4) && test != -1 ||
        kind == 3 && test != 1) ? operands[1] :
        position == 2 && kind == 4 && test != 1 ? operands[2] : 0);
}
proc guardChild implements GuardChild {
    [position] if (position == 0) { [operands] return operands[0]; }
    [position] if (position == 2) { [kind,test,operands] return kind == 4 && test <= 0 ? operands[2] : 0; }
    [kind] if (kind == 1) { [] return 0; }
    [kind,test] if (kind == 3 && test == 1 || (kind == 2 || kind == 4) && test == -1) { [] return 0; }
    [operands] return operands[1];
}

// Truth of a guard under the hypothesis that the multiplier is zero.
// -1 means false, 0 is unknown, 1 means true. If the test is unknown,
// only agreement of both branches can force a value.
intent GuardTruth(test: -1..1, positive: -1..1, negative: -1..1) -> -1..1 {
    uses [];
    ensures result == (test == 1 ? positive : test == -1 ? negative :
                       positive == negative ? positive : 0);
}
proc guardTruth implements GuardTruth {
    [positive,negative] if (positive == negative) { [positive] return positive; }
    [test,negative,positive] return test < 0 ? negative : test > 0 ? positive : 0;
}

// A false conjunction and a true disjunction are final regardless
// of the second truth. Unselected arguments may be left unknown.
intent GuardBranch(kind: 1..4, test: -1..1, second: -1..1, third: -1..1) -> -1..1 {
    uses [GuardTruth];
    ensures result == (kind == 1 ? -test :
        kind == 2 ? (test < second ? test : second) :
        kind == 3 ? (test > second ? test : second) :
        test == 1 ? second : test == -1 ? third : second == third ? second : 0);
}
proc guardBranch implements GuardBranch {
    [kind] if (kind == 1) { [guardTruth,test] return guardTruth(test,-1,1); }
    [kind] if (kind == 2) { [guardTruth,test,second] return guardTruth(test,second,-1); }
    [kind] if (kind == 3) { [guardTruth,test,second] return guardTruth(test,1,second); }
    [guardTruth,test,second,third] return guardTruth(test,second,third);
}

// If a-b is zero, either orientation of a comparison of a and b
// has order zero. Otherwise a matched comparison against a literal
// uses the checked result of substituting zero. No match gives no fact.
intent ZeroPredicate(predicate: 1..6 @Predicate, paired: 0..1,
                     matched: 0..1, rulesOut: 0..1) -> -1..1 {
    uses [Relation];
    ensures result == (paired == 1 ?
        (predicate == 2 || predicate == 3 || predicate == 6 ? 1 : -1) :
        matched == 0 ? 0 : rulesOut == 1 ? -1 : 1);
}
proc zeroPredicate implements ZeroPredicate {
    [paired] if (paired == 1) {
        [relation,predicate] return 2 * relation(predicate,0) - 1;
    }
    [matched,rulesOut] return matched == 0 ? 0 : rulesOut == 0 ? 1 : -1;
}

// A negative answer proves uniqueness but supplies no expression to a
// caller. Only positive indices name a term in the contract. The two
// sides of && must both hold, so either one may determine the result.
intent Conjoined(left: -1..65535, right: -1..65535) -> -1..65535 {
    uses [];
    ensures result == (left > 0 ? left : right > 0 ? right : left == -1 || right == -1 ? -1 : 0);
}
proc conjoined implements Conjoined {
    [left] if (left > 0) { [left] return left; }
    [right] if (right != 0) { [right] return right; }
    [left] return left;
}

// Map a callee's proof result to the information visible to its caller.
// -1 permits only the checked result range. Zero permits unconditional
// guarantees. A positive row is a proven expression on the entry state.
intent CallEvidence(skipped: 0..1, solved: -1..65535) -> -1..65535 {
    uses [];
    ensures result == (skipped == 1 ? -1 : solved > 0 ? solved : 0);
}
proc callEvidence implements CallEvidence {
    [skipped] if (skipped != 0) { [] return -1; }
    [solved] return solved < 0 ? 0 : solved;
}

// In a direct result equality either operand may name the result.
// A non-identifier is -1. Only the first eight slots can be inputs.
intent ChoiceInput(left: -1..39, right: -1..39, ret: 0..39) -> -1..7 {
    uses [];
    ensures result == (left == ret && right >= 0 && right < ret && right < 8 ? right :
        right == ret && left >= 0 && left < ret && left < 8 ? left : -1);
}
proc choiceInput implements ChoiceInput {
    [left,right,ret] if (left != ret && right != ret) { [] return -1; }
    [left,right,ret] var position = left == ret ? right : left;
    [position,ret] if (position >= ret || position >= 8) { [] return -1; }
    [position] return position;
}

// Expanding a disjunction replaces just the current arm with its
// left child and appends the right one. Start the first pair at 0,1.
intent ExpandChoice(nodes[8]: 0..65535, position: 0..6, amount: 1..7,
                    left: 1..65535, right: 1..65535) -> 2..8 {
    uses [];
    requires position < amount;
    updates nodes[position] = left;
    updates nodes[amount] = right;
    ensures result == amount + 1 && position < result && amount < result;
}
proc expandChoice implements ExpandChoice {
    [nodes,position,left] nodes[position] = left;
    [nodes,amount,right] nodes[amount] = right;
    [amount] return amount + 1;
}

// Only the first equality can introduce a candidate. Once an arm
// eliminates it, the zero row cannot match a later valid endpoint.
// The output cell can be a consumed expression ID (up to 65535).
intent ChoicePeer(left: 0..32767, right: 0..32767, prior: 0..32767,
                  position: 0..7, peer[1]: 0..65535) -> 0..32767 {
    uses [];
    updates peer[0] = left < 33 || right < 33 ? 0 :
        position == 0 || prior == left ? right : prior == right ? left : 0;
    ensures result == (left < 33 || right < 33 ? 0 : position == 0 ? left :
        prior == left || prior == right ? prior : 0);
}
proc choicePeer implements ChoicePeer {
    [position,left,prior] var anchor = position == 0 ? left : prior;
    [left,right,anchor] var other = left < 33 || right < 33 ? 0 :
        anchor == left ? right : anchor == right ? left : 0;
    [peer,other] peer[0] = other;
    [anchor,other] return other == 0 ? 0 : anchor;
}

// A choice row follows its inputs in symbolic order. On a tie keep
// the first column. A failed earlier scan can leave expression IDs in
// the unused suffix of peers. Never publish those cells as input rows.
intent SelectPeers(first: 0..32767, second: 0..32767, winner[1]: 0..32767,
                   entries[8]: 0..65535, peers[8]: 0..65535, amount: 2..8) -> 2..8 {
    uses [];
    updates winner[0] = first >= second ? first : second;
    updates entries[0] = second > first ? peers[0] : entries[0];
    updates entries[1] = second > first ? peers[1] : entries[1];
    updates entries[2] = second > first && amount > 2 ? peers[2] : entries[2];
    updates entries[3] = second > first && amount > 3 ? peers[3] : entries[3];
    updates entries[4] = second > first && amount > 4 ? peers[4] : entries[4];
    updates entries[5] = second > first && amount > 5 ? peers[5] : entries[5];
    updates entries[6] = second > first && amount > 6 ? peers[6] : entries[6];
    updates entries[7] = second > first && amount > 7 ? peers[7] : entries[7];
    ensures result == amount;
}
proc selectPeers implements SelectPeers {
    [first,second,winner] winner[0] = first >= second ? first : second;
    [] var i: 0..8 = 0;
    [i] while (i < 8)
        invariant [i] i <= 8;
        decreases [i] 8-i;
    {
        [second,first,i,amount,entries,peers] entries[i] =
            second > first && i < amount ? peers[i] : entries[i];
        [i] i = i+1;
    }
    [amount] return amount;
}

// Both alternatives name existing input rows. A proof step may only
// descend to one of them and always moves to an earlier row.
intent ChoiceRow(current: 33..32767, left: 33..32767, right: 33..32767,
                 selected: 0..1) -> 33..32767 {
    uses [];
    requires left < current && right < current;
    ensures result < current && result == (selected == 0 ? left : right);
}
fn choiceRow implements ChoiceRow {
    return [selected,left,right] = selected == 1 ? right : left;
}

// Two candidates fit directly in the operand fields. Wider choices use
// one private group of eight entry rows. Tags 1..32 never name a value
// (symbolic values start at 33). Unused cells cannot be selected.
intent ChoiceCount(tag: 1..32767, payload: 3..32767) -> 2..8 {
    uses [];
    requires tag < 33 && payload <= 8 || tag >= 33 && payload >= 33;
    ensures result == (tag >= 33 ? 2 : payload);
}
fn choiceCount implements ChoiceCount {
    return [tag,payload] = tag <= 32 ? payload : 2;
}

intent GroupOffset(groupId: 1..32) -> 0..248 {
    uses [];
    ensures result + 8 == groupId * 8 && result + 8 <= 256;
}
fn groupOffset implements GroupOffset {
    return [groupId] = (groupId - 1) * 8;
}

intent StoreChoices(entries[8]: 0..32767, rows[8]: 0..32767,
                    tag[1]: -1024..32767, width[1]: 0..32767,
                    groupId: 1..32, amount: 3..8,
                    opCell[1]: 0..65535, token: 1..65535) -> 1..32 {
    uses [];
    requires tag[0] == 0 && width[0] == 0 && opCell[0] == 0;
    updates opCell[0] = token;
    updates rows[0] = entries[0];
    updates rows[1] = entries[1];
    updates rows[2] = entries[2];
    updates rows[3] = entries[3];
    updates rows[4] = entries[4];
    updates rows[5] = entries[5];
    updates rows[6] = entries[6];
    updates rows[7] = entries[7];
    updates tag[0] = groupId;
    updates width[0] = amount;
    ensures result == groupId;
}
proc storeChoices implements StoreChoices {
    [entries,rows] rows[0] = entries[0];
    [entries,rows] rows[1] = entries[1];
    [entries,rows] rows[2] = entries[2];
    [entries,rows] rows[3] = entries[3];
    [entries,rows] rows[4] = entries[4];
    [entries,rows] rows[5] = entries[5];
    [entries,rows] rows[6] = entries[6];
    [entries,rows] rows[7] = entries[7];
    [tag,groupId] tag[0] = groupId;
    [width,amount] width[0] = amount;
    [opCell,token] opCell[0] = token;
    [groupId] return groupId;
}

intent GroupRow(rows[8]: 0..32767, current: 33..32767, amount: 3..8,
                selected: 0..7) -> 33..32767 {
    uses [];
    requires selected < amount && rows[selected] >= 33 && rows[selected] < current;
    ensures result == rows[selected] && result < current;
}
proc groupRow implements GroupRow {
    [rows,selected] return rows[selected];
}

// Compare identities in blocks of four. A partial block contributes
// only its live prefix. A nonpositive remaining count excludes it.
intent ContainsRow(rows[4]: 0..32767, remaining: -2..8, rowId: 33..32767) -> 0..1 {
    uses [];
    ensures result == (remaining > 0 && rows[0] == rowId ||
        remaining > 1 && rows[1] == rowId || remaining > 2 && rows[2] == rowId ||
        remaining > 3 && rows[3] == rowId ? 1 : 0);
}
proc containsRow implements ContainsRow {
    [remaining] if (remaining <= 0) { [] return 0; }
    [rows,rowId] if (rows[0] == rowId) { [] return 1; }
    [remaining] if (remaining == 1) { [] return 0; }
    [rows,rowId] if (rows[1] == rowId) { [] return 1; }
    [remaining] if (remaining == 2) { [] return 0; }
    [rows,rowId] if (rows[2] == rowId) { [] return 1; }
    [remaining] if (remaining == 3) { [] return 0; }
    [rows,rowId] return rows[3] == rowId ? 1 : 0;
}

// A maximum is an input dominating every candidate, a minimum an
// input dominated by them all. Two admissible answers therefore bound
// one another. The orientation is relative to the result, irrespective
// of which side of the comparison contains it. Zero is missing evidence.
intent ResultBound(left: 0..39, right: 0..39, ret: 0..39, greater: 0..1,
                   boundSlots[8]: 0..2, position: 0..7) -> 1..2 {
    uses [];
    requires (left == ret && right == position || right == ret && left == position) && position < ret;
    updates boundSlots[position] = (left == ret ? (greater == 1 ? 1 : 2) : (greater == 1 ? 2 : 1));
    ensures result == ((right == ret && greater == 0 || left == ret && greater == 1) ? 1 : 2);
}
proc resultBound implements ResultBound {
    [left,ret,greater] var side = left == ret ? (greater == 0 ? 2 : 1) : (greater == 0 ? 1 : 2);
    [boundSlots,position,side] boundSlots[position] = side;
    [side] return side;
}

// A bound belongs only to the current contract. The shared candidate list
// may still contain symbolic row numbers from the previous proof.
intent ResetExtreme(sides[8]: 0..2, ids[8]: 0..32767) -> 0..0 {
    uses [];
    updates sides[0] = 0;
    updates sides[1] = 0;
    updates sides[2] = 0;
    updates sides[3] = 0;
    updates sides[4] = 0;
    updates sides[5] = 0;
    updates sides[6] = 0;
    updates sides[7] = 0;
    updates ids[0] = 0;
    updates ids[1] = 0;
    updates ids[2] = 0;
    updates ids[3] = 0;
    updates ids[4] = 0;
    updates ids[5] = 0;
    updates ids[6] = 0;
    updates ids[7] = 0;
    ensures result == 0;
}
proc resetExtreme implements ResetExtreme {
    [] var i: 0..8 = 0;
    [i] while (i < 8)
        invariant [i] i <= 8;
        decreases [i] 8-i;
    {
        [ids,i] ids[i] = 0;
        [sides,i] sides[i] = 0;
        [i] i = i+1;
    }
    [] return 0;
}

// All eight slots now hold valid positions. CommonExtreme considers only
// the active prefix, so any unused zero simply selects an ignored value.
intent ProjectSides(sides[8]: 0..2, ids[8]: 0..7) -> 0..0 {
    uses [];
    updates ids[0] = sides[ids[0]];
    updates ids[1] = sides[ids[1]];
    updates ids[2] = sides[ids[2]];
    updates ids[3] = sides[ids[3]];
    updates ids[4] = sides[ids[4]];
    updates ids[5] = sides[ids[5]];
    updates ids[6] = sides[ids[6]];
    updates ids[7] = sides[ids[7]];
    ensures result == 0;
}
proc projectSides implements ProjectSides {
    [] var i: 0..8 = 0;
    [i] while (i < 8)
        invariant [i] i <= 8;
        decreases [i] 8-i;
    {
        [ids,sides,i] ids[i] = sides[ids[i]];
        [i] i = i+1;
    }
    [] return 0;
}

intent CommonExtreme(sides[8]: 0..2, amount: 2..8) -> -1..0 {
    uses [];
    ensures result == (sides[0] != 0 && sides[0] == sides[1] &&
        (amount <= 2 || sides[2] == sides[0]) &&
        (amount <= 3 || sides[3] == sides[0]) &&
        (amount <= 4 || sides[4] == sides[0]) &&
        (amount <= 5 || sides[5] == sides[0]) &&
        (amount <= 6 || sides[6] == sides[0]) &&
        (amount <= 7 || sides[7] == sides[0]) ? -1 : 0);
}
proc commonExtreme implements CommonExtreme {
    [sides] var first = sides[0];
    [first,sides] if (first == 0 || sides[1] != first) { [] return 0; }
    [amount] if (amount == 2) { [] return -1; }
    [sides,first] if (sides[2] != first) { [] return 0; }
    [amount] if (amount == 3) { [] return -1; }
    [sides,first] if (sides[3] != first) { [] return 0; }
    [amount] if (amount == 4) { [] return -1; }
    [sides,first] if (sides[4] != first) { [] return 0; }
    [amount] if (amount == 5) { [] return -1; }
    [sides,first] if (sides[5] != first) { [] return 0; }
    [amount] if (amount == 6) { [] return -1; }
    [sides,first] if (sides[6] != first) { [] return 0; }
    [amount] if (amount == 7) { [] return -1; }
    [sides,first] if (sides[7] != first) { [] return 0; }
    [] return -1;
}

// If other <= actual and every candidate for actual is <= other, then
// other == actual. The reverse orientation is symmetric. A comparison
// against a single candidate may discharge only that candidate.
intent OpposingBound(prior: -2..3, against: -2..3) -> 0..1 {
    uses [];
    ensures result == (against == 0 ? 1 :
        (prior == -1 || prior == -2) && (against == 1 || against == 2) ? 1 :
        (prior == 1 || prior == 2) && (against == -1 || against == -2) ? 1 : 0);
}
proc opposingBound implements OpposingBound {
    [against] if (against == 0) { [] return 1; }
    [prior,against] if (prior == 3 || against == 3) { [] return 0; }
    [prior,against] return prior < 0 && against > 0 || prior > 0 && against < 0 ? 1 : 0;
}

// Squaring is one-to-one on either side of zero. It is only valid to
// substitute the other root when both operands are on the same side.
intent SquareSide<i64>(loR: -9223372036854775808..9223372036854775807,
                       hiR: -9223372036854775808..9223372036854775807,
                       loX: -9223372036854775808..9223372036854775807,
                       hiX: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (loR < 0 && hiR > 0 ? 0 :
        loR >= 0 && loX >= 0 || hiR <= 0 && hiX <= 0 ? 1 : -1);
}
proc squareSide implements SquareSide {
    [loR,loX] if (loR >= 0 && loX >= 0) { [] return 1; }
    [hiR,hiX] if (hiR <= 0 && hiX <= 0) { [] return 1; }
    [loR,hiR] return loR >= 0 || hiR <= 0 ? -1 : 0;
}

// A checked procedure may use the same expression proof as a pure
// function only for a single return on the unchanged entry state.
// Zero explicitly selects full postcondition verification.
intent ReturnExpression(head: 0..16383, isReturn: 0..1, next: 0..16383,
    value: 0..65535, nodeValue: 0..65535, writes: 0..16) -> 0..65535 {
    uses [];
    ensures result == (head == 0 ? nodeValue :
        isReturn == 1 && next == 0 && writes == 0 ? value : 0);
}
proc returnExpression implements ReturnExpression {
    [head] if (head == 0) { [nodeValue] return nodeValue; }
    [isReturn,next,writes] if (isReturn == 0 || next != 0 || writes != 0) { [] return 0; }
    [value] return value;
}

// Only a literal equality of result with the entire opposite operand
// can use the by-definition shortcut. A nested solution still requires
// the original arithmetic checks. A non-identifier has slot -1.
intent DirectPost(left: 1..65535, right: 1..65535,
                  leftSlot: -1..63, rightSlot: -1..63, ret: 0..63,
                  solved: -1..65535) -> 0..1 {
    uses [];
    ensures result == (leftSlot == ret && right == solved ||
                       rightSlot == ret && left == solved ? 1 : 0);
}
proc directPost implements DirectPost {
    [leftSlot,ret,right,solved] if (leftSlot == ret && right == solved) { [] return 1; }
    [rightSlot,ret,left,solved] return rightSlot == ret && left == solved ? 1 : 0;
}

// An upper or lower product limit can be divided by a strictly
// signed factor. A negative factor reverses the comparison. If the
// interval contains zero, no single division can justify the bound.
intent ProductSense<i64>(left: -9223372036854775808..9223372036854775807,
                         right: -9223372036854775808..9223372036854775807,
                         side: -1..1) -> -1..1 {
    uses [ExcludesZero];
    ensures result == (left > 0 ? side : right < 0 ? -side : 0);
}
proc productSense implements ProductSense {
    [excludesZero,left,right] if (excludesZero(left,right) == 0) { [] return 0; }
    [left,side] return left > 0 ? side : -side;
}

