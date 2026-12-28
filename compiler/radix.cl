// When d divides the signed offset exactly, (n*d +/- offset)/d
// equals n +/- offset/d for either sign of d. A zero result offers
// no adjustment. The caller still tests for a true truncated remainder.
// Never evaluate MIN % -1, even when only the original sum is divided.
intent DigitShift<i64>(dLow: -9223372036854775808..9223372036854775807,
        dHigh: -9223372036854775808..9223372036854775807,
        lowDigit: -9223372036854775808..9223372036854775807,
        highDigit: -9223372036854775808..9223372036854775807,
        matched: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (dLow == 0 || dLow < 0 && dHigh >= 0 ? 0 :
        matched == 1 ? 1 : dLow != dHigh || lowDigit != highDigit ||
        lowDigit == -9223372036854775808 && dLow == -1 ? 0 :
        lowDigit % dLow == 0 ? lowDigit / dLow : 0);
}
fn digitShift implements DigitShift {
    return [dLow,dHigh,matched,lowDigit,highDigit] = dLow == 0 || dLow < 0 && dHigh >= 0 ? 0 :
        matched == 1 ? 1 : dLow != dHigh || lowDigit != highDigit ||
        lowDigit == -9223372036854775808 && dLow == -1 ? 0 :
        lowDigit % dLow == 0 ? lowDigit / dLow : 0;
}

// A guard can constrain the product without narrowing the saved
// factor. An optional shift may only use safe signed endpoints.
// Otherwise keep the ordinary quotient hull for the checked dividend.
intent SignedShift<i64>(amount: -9223372036854775808..9223372036854775807,
        subtracting: 0..1, lowFactor: -9223372036854775808..9223372036854775807,
        highFactor: -9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [AdditionFits];
    ensures result == (subtracting == 1 && amount == -9223372036854775808 ? 0 :
        (subtracting == 1 ? -amount : amount) > 0 &&
            highFactor > 9223372036854775807 - (subtracting == 1 ? -amount : amount) ||
        (subtracting == 1 ? -amount : amount) < 0 &&
            lowFactor < -9223372036854775808 - (subtracting == 1 ? -amount : amount) ? 0 :
        (subtracting == 1 ? -amount : amount));
}
proc signedShift implements SignedShift {
    [amount,subtracting] if (subtracting == 1 && amount == -9223372036854775808) { [] return 0; }
    [amount,subtracting] var deltaValue = subtracting == 1 ? -amount : amount;
    [additionFits,deltaValue,lowFactor,highFactor] return
        additionFits(deltaValue > 0 ? highFactor : lowFactor,deltaValue)==1 ? deltaValue : 0;
}

// With truncation toward zero, a residual r belongs to p + r only
// when |r| < |d| and the nonzero product p and residual do not have
// opposite signs. A zero product permits either sign. The limit is the
// smallest possible |d|-1, including INT64_MIN as a divisor.
intent ResidualFits<i64>(lowPart: -9223372036854775808..9223372036854775807,
    highPart: -9223372036854775808..9223372036854775807,
    lowDigit: -9223372036854775808..9223372036854775807,
    highDigit: -9223372036854775808..9223372036854775807,
    limit: 0..9223372036854775807, subtracting: 0..1) -> 0..1 {
    uses [];
    ensures result == (lowPart < 0 && (subtracting == 0 ? highDigit > 0 : lowDigit < 0) ||
        highPart > 0 && (subtracting == 0 ? lowDigit < 0 : highDigit > 0) ||
        lowDigit < -limit || highDigit > limit ? 0 : 1);
}
proc residualFits implements ResidualFits {
    [lowPart,highPart,subtracting,lowDigit,highDigit,limit] return
        lowPart < 0 && (subtracting == 0 ? highDigit > 0 : lowDigit < 0) ||
        highPart > 0 && (subtracting == 0 ? lowDigit < 0 : highDigit > 0) ||
        lowDigit < -limit || highDigit > limit ? 0 : 1;
}

// Truncation toward zero gives |trunc(x/d)*m| <= |x| whenever
// 0 <= m <= d or d <= m <= 0. In either case the nonzero result
// has the dividend's sign. Order compares m against d, never x.
// A return value of zero supplies no bound on the product.
intent PartialProduct<i64>(source: 33..32767,
    dLo: -9223372036854775808..9223372036854775807,
    dHi: -9223372036854775808..9223372036854775807,
    mLo: -9223372036854775808..9223372036854775807,
    mHi: -9223372036854775808..9223372036854775807,
    side: -2..3) -> 0..32767 {
    uses [];
    ensures result == (dLo > 0 && mLo >= 0 && (mHi <= dLo || side <= 0) ||
        dHi < 0 && mHi <= 0 && (mLo >= dHi || side >= 0 && side <= 2) ? source : 0);
}
proc partialProduct implements PartialProduct {
    [dLo,mLo,mHi,side,dHi,source] return
        dLo > 0 && mLo >= 0 && (mHi <= dLo || side <= 0) ||
        dHi < 0 && mHi <= 0 && (mLo >= dHi || side >= 0 && side <= 2)
        ? source : 0;
    proof { split mHi at 1; }
}

// With a nonzero divisor interval the greatest possible |d|-1
// comes from the endpoint farther from zero. Avoid negating MIN.
intent RemainderRange<i64>(endpoint: -9223372036854775808..9223372036854775807,
    dLo: -9223372036854775808..9223372036854775807,
    dHi: -9223372036854775808..9223372036854775807,
    upperEnd: 0..1) -> -9223372036854775807..9223372036854775807 {
    uses [RemainderBound,RemainderEdge];
    requires dLo <= dHi && (dLo > 0 || dHi < 0);
    ensures result == (upperEnd == 1 ?
        (endpoint <= 0 ? 0 : dLo > 0 ? (endpoint > dHi-1 ? dHi-1 : endpoint) :
            (endpoint > -(dLo+1) ? -(dLo+1) : endpoint)) :
        (endpoint >= 0 ? 0 : dLo > 0 ? (endpoint < -(dHi-1) ? -(dHi-1) : endpoint) :
            (endpoint < dLo+1 ? dLo+1 : endpoint)));
}
proc remainderRange implements RemainderRange {
    [dLo,dHi,remainderBound] var limit: 0..9223372036854775807 = remainderBound(dLo < 0 ? dLo : dHi);
    [remainderEdge,endpoint,limit,upperEnd] return remainderEdge(endpoint,limit,upperEnd);
}

// For p = (x/d)*d, truncation moves x toward zero by at most |d|-1.
// This uses neither abs(INT64_MIN) nor any out-of-range endpoint.
intent WholeEdge<i64>(endpoint: -9223372036854775808..9223372036854775807,
        limit: 0..9223372036854775807, upperEdge: 0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (upperEdge == 1 ?
        (endpoint >= 0 ? endpoint : endpoint >= -limit ? 0 : endpoint + limit) :
        (endpoint <= 0 ? endpoint : endpoint <= limit ? 0 : endpoint - limit));
}
proc wholeEdge implements WholeEdge {
    [upperEdge] if (upperEdge == 0) {
        [endpoint,limit] if (endpoint > limit) { [endpoint,limit] return endpoint - limit; }
        [endpoint] return endpoint < 0 ? endpoint : 0;
    }
    [endpoint,limit] if (endpoint < -limit) { [endpoint,limit] return endpoint + limit; }
    [endpoint] return endpoint > 0 ? endpoint : 0;
}

// Every arithmetic row points strictly backward to two complete operands.
// An identity denotes the same integer for the lifetime of a proof path.
intent RecordOperands(leftCell[1]: -1024..32767, rightCell[1]: 0..32767,
                      rowId: 33..32767, leftId: 33..32767, rightId: 33..32767,
                      rootCell[1]: 0..32767, opCell[1]: 0..65535, token: 1..65535) -> 33..32767 {
    uses [];
    requires leftCell[0] == 0 && rightCell[0] == 0 && opCell[0] == 0 &&
        leftId < rowId && rightId < rowId;
    updates rootCell[0] = rowId;
    updates opCell[0] = token;
    updates leftCell[0] = leftId;
    updates rightCell[0] = rightId;
    ensures result == rowId;
}
proc recordOperands implements RecordOperands {
    [leftCell,leftId] leftCell[0] = leftId;
    [rightCell,rightId] rightCell[0] = rightId;
    [rootCell,rowId] rootCell[0] = rowId;
    [opCell,token] opCell[0] = token;
    [rowId] return rowId;
}

// A negative backlink denotes a saved read. Zero is a freshly allocated
// row. Positive values belong to arithmetic operands. The forward and
// reverse links are installed together before publishing the new count.
intent ReadSlot(backlink: -1024..32767, active: 0..1024) -> -1..1023 {
    uses [];
    ensures result == (backlink >= -active && backlink < 0 ? -1 - backlink : -1) && result < active;
}
proc readSlot implements ReadSlot {
    [backlink,active] if (backlink >= 0 || -backlink > active) { [] return -1; }
    [backlink] return -backlink - 1;
}

// A gap excludes an alias. Overlap alone never proves one.
// A negative answer requires further evidence about the two indices.
intent IndexBounds<i64>(loA: -9223372036854775808..9223372036854775807,
                        hiA: -9223372036854775808..9223372036854775807,
                        loB: -9223372036854775808..9223372036854775807,
                        hiB: -9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result == (hiA < loB || hiB < loA ? 0 :
        loA == hiA && loB == hiB && loA == loB ? 1 : -1);
}
proc indexBounds implements IndexBounds {
    [loA,hiA,loB,hiB] if (loA == hiA && loB == hiB) {
        [loA,loB] return loA == loB ? 1 : 0;
    }
    [loA,hiA,loB,hiB] return loA > hiB || loB > hiA ? 0 : -1;
}

// Only an exact order settles equality. With an inclusive or unknown
// order, -2 authorizes a lookup of both live roots and -1 skips it.
intent IndexOrder(side: -2..3, leftId: 1..32767, rightId: 1..32767, last: 32..32767) -> -2..1 {
    uses [];
    ensures result == (side == 0 ? 1 : side == -1 || side == 1 ? 0 :
        leftId >= 33 && rightId >= 33 && leftId <= last && rightId <= last ? -2 : -1);
}
proc indexOrder implements IndexOrder {
    [side] if (side >= -1 && side <= 1) { [side] return side == 0 ? 1 : 0; }
    [leftId,rightId,last] return leftId < 33 || rightId < 33 || leftId > last || rightId > last ? -1 : -2;
    proof { split side at 2; }
}

// Both backlinks must belong to the live read prefix. Return their
// two ten-bit slots, or -1 if no snapshot comparison is possible.
intent ReadPair(active: 0..1024, leftId: 1..32767, rightId: 1..32767,
                a: -1024..32767, b: -1024..32767) -> -1..1048575 {
    uses [ReadSlot];
    ensures result == (active >= 2 && leftId != rightId &&
        a >= -active && a < 0 && b >= -active && b < 0 ? (-1-a)*1024+(-1-b) : -1) &&
        (result == -1 || result/1024 == -1-a && result%1024 == -1-b &&
            result/1024 < active && result%1024 < active);
}
proc readPair implements ReadPair {
    [active,leftId,rightId] if (active < 2 || leftId == rightId) { [] return -1; }
    [readSlot,a,active] var x = readSlot(a,active);
    [x] if (x < 0) { [] return -1; }
    [readSlot,b,active] var y = readSlot(b,active);
    [x,y] return y < 0 ? -1 : x*1024+y;
    proof { split active at 2; }
}

// The caller compares indices only for two reads of the same snapshot.
// An unresolved pair can be separated only by an answer that rules out
// equality. This works for each of the six predicates.
intent ReadExclusion(alignment: -1..1, used: 0..32, predicate: 1..6 @Predicate, answer: 0..1) -> 0..1 {
    uses [Relation];
    ensures result == (alignment == -1 && used < 32 &&
        (predicate == 2 || predicate == 3 || predicate == 6 ? answer == 0 : answer == 1) ? 1 : 0);
}
proc readExclusion implements ReadExclusion {
    [alignment,used] if (alignment >= 0 || used == 32) { [] return 0; }
    [answer,relation,predicate] return answer != relation(predicate,0) ? 1 : 0;
}

// A store selects stores[head]. A loop region selects
// regionHistory[-1-head]. Zero and whole-array masks end the chain.
intent LiveHistory(head: -1000000..131056) -> 0..1 {
    uses [];
    ensures result == (head >= 1 || (-1-head >= 0 && -1-head < 8191) ? 1 : 0);
}
fn liveHistory implements LiveHistory {
    return [head] = head != 0 && head > -8192 ? 1 : 0;
}

// Only a different identity can replace a saved value. Copy before
// intersecting if either endpoint of that source would change.
intent CopyRead<i64>(original: 1..32767, candidate: 1..32767,
    oldLo: -9223372036854775808..9223372036854775807,
    oldHi: -9223372036854775808..9223372036854775807,
    newLo: -9223372036854775808..9223372036854775807,
    newHi: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (original == candidate || newLo >= oldLo && newHi <= oldHi ? 0 : 1);
}
proc copyRead implements CopyRead {
    [original,candidate] if (original == candidate) { [] return 0; }
    [newLo,oldLo,newHi,oldHi] return newLo < oldLo || newHi > oldHi ? 1 : 0;
}

// A hint is only an address to try. Index 64 means no hint. Mixing
// the array owner keeps adjacent arrays with equal indices apart.
intent ReadBucket<i64>(owner: 1..24583, minimum: -9223372036854775808..9223372036854775807,
                        maximum: -9223372036854775808..9223372036854775807) -> 0..64 {
    uses [];
    ensures result == (minimum == maximum && minimum >= 0 && minimum <= 1023 ? (owner*17 + minimum) % 64 : 64);
}
proc readBucket implements ReadBucket {
    [minimum,maximum] if (minimum != maximum || minimum < 0 || minimum > 1023) { [] return 64; }
    [minimum,owner] return (owner*17 + minimum) % 64;
}

// A slot in a later, possibly symbolic, suffix must never preempt the
// original search. The hint may be stale or belong to a different path.
// A version above the running maximum cannot be in the active prefix.
// Return the exclusive end in that case, even when the table is full.
intent ReadCandidate(hint: 0..1024, bucket: 0..64, version: -1000000..131056,
                     reads[3]: 0..131056) -> 0..1024 {
    uses [];
    requires reads[0] <= 1024;
    ensures result == (version > reads[2] ? reads[0] :
        bucket < 64 && hint > 0 && hint <= reads[1] && hint <= reads[0] ? hint-1 : 0) &&
        result <= reads[0] && (reads[0] == 0 || result < reads[0] || version > reads[2]);
}
proc readCandidate implements ReadCandidate {
    [version,reads] if (version > reads[2]) { [reads] return reads[0]; }
    [bucket,hint,reads] return bucket == 64 || hint == 0 || hint > reads[1] || hint > reads[0] ? 0 : hint-1;
}

// A zero start always performs the original scan. A hint is usable
// only with the same array, version, and an equal singleton index.
intent ReadStart<i64>(position: 1..1023, ownerA: 1..24583, versionA: -1000000..131056,
    ownerB: 1..24583, versionB: -1000000..131056, wanted: 0..1023,
    minimum: -9223372036854775808..9223372036854775807,
    maximum: -9223372036854775808..9223372036854775807) -> 0..1023 {
    uses [SameSnapshot];
    ensures result == (ownerA == ownerB && versionA == versionB &&
        minimum == wanted && maximum == wanted ? position : 0);
}
proc readStart implements ReadStart {
    [minimum,maximum,wanted] if (minimum != wanted || maximum != wanted) { [] return 0; }
    [sameSnapshot,ownerA,versionA,ownerB,versionB,position] return
        sameSnapshot(ownerA,versionA,ownerB,versionB) == 1 ? position : 0;
}

// Only a charged slot strictly below the published end may be read.
// Its successor is positive, at most 1024, and consumes exactly one
// position. Zero refuses the lookup without spending any steps.
intent ProbeRead(meter[1]: 0..10000000, position: 0..1024, reads[3]: 0..131056) -> 0..1024 {
    uses [ChargeSteps];
    requires reads[0] <= 1024;
    updates meter[0] = position < reads[0] && meter[0] < 10000000 ? meter[0]+1 : meter[0];
    ensures result == (position < reads[0] && meter[0] < 10000000 ? position+1 : 0) &&
        (result == 0 || position < 1024 && result <= reads[0] && reads[0]-result < reads[0]-position);
}
proc probeRead implements ProbeRead {
    [position,reads] if (position >= reads[0]) { [meter] meter[0] = meter[0]; [] return 0; }
    [chargeSteps,meter] var ok = chargeSteps(meter,1);
    [ok,position] return ok == 1 ? position+1 : 0;
}

// Publish the snapshot only after both links and the fixed prefix
// have been prepared. No other read may run between the two calls.
// The third cell bounds every published version, including older reads
// resolved later. A negative loop version cannot lower this maximum.
intent PublishRead(owners[1]: 0..24583, indices[1]: 0..32767, versions[1]: -1000000..131056,
    active[3]: 0..131056, owner: 1..24583, index: 33..32767, version: -1000000..131056,
    nextCount: 1..1024) -> 0..0 {
    uses [];
    requires nextCount == active[0]+1 && active[1] <= nextCount;
    updates owners[0] = owner;
    updates indices[0] = index;
    updates versions[0] = version;
    updates active[2] = version > active[2] ? version : active[2];
    updates active[0] = nextCount;
    ensures result == 0;
}
proc publishRead implements PublishRead {
    [owners,owner] owners[0] = owner;
    [indices,index] indices[0] = index;
    [versions,version] versions[0] = version;
    [active,version] active[2] = active[2] >= version ? active[2] : version;
    [active,nextCount] active[0] = nextCount;
    [] return 0;
}

intent RecordRead(forward[1]: 0..32767, backlink[1]: -1024..32767,
                  position: 0..1023, rowId: 33..32767, fixed[1]: 0..1024,
                  hint[1]: 0..1024, bucket: 0..64) -> 1..1024 {
    uses [ReadSlot];
    requires backlink[0] == 0 && fixed[0] <= position;
    updates forward[0] = rowId;
    updates backlink[0] = -1 - position;
    updates fixed[0] = fixed[0] == position && bucket < 64 ? position+1 : fixed[0];
    updates hint[0] = fixed[0] == position && bucket < 64 ? position+1 : hint[0];
    ensures result == position + 1;
}
proc recordRead implements RecordRead {
    [forward,rowId] forward[0] = rowId;
    [backlink,position] backlink[0] = -position - 1;
    [readSlot,backlink,position] assert readSlot(backlink[0],position+1) == position;
    [fixed,position,bucket] var publish = fixed[0] == position && bucket < 64 ? 1 : 0;
    [fixed,publish,position] fixed[0] = publish == 1 ? position+1 : fixed[0];
    [hint,publish,position] hint[0] = publish == 1 ? position+1 : hint[0];
    [position] return position + 1;
}

// Keep the division itself for recomposition. Only digit extraction may
// look through it to a strictly older owner of exactly the same value.
// No search, chain of rewrites or additional table is needed.
intent DigitForm(direct: 33..32767, owner: 33..32767, directId: 33..32767,
                 ownerId: 33..32767, kind: string) -> 33..32767 {
    uses [];
    ensures result == ((kind == "/" || kind == "%") && owner < direct && directId == owner &&
                       ownerId == owner ? owner : direct) && result <= direct;
}
proc digitForm implements DigitForm {
    [kind,owner,direct,directId,ownerId] if (kind != "/" && kind != "%" || owner >= direct ||
        directId != owner || ownerId != owner) { [direct] return direct; }
    [owner] return owner;
}

// The caller proves which operand equals the divisor. Either order is
// allowed in a product. A zero result means no cancellation is justified.
intent RemainingFactor(leftId: 33..32767, rightId: 33..32767,
                       rightMatches: 0..1, leftMatches: 0..1) -> 0..32767 {
    uses [];
    ensures result == (rightMatches == 1 ? leftId : leftMatches == 1 ? rightId : 0);
}
proc remainingFactor implements RemainingFactor {
    [rightMatches] if (rightMatches == 1) { [leftId] return leftId; }
    [leftMatches,rightId] return leftMatches == 0 ? 0 : rightId;
}

// A matched quotient times its own divisor is the whole part. Unlike
// ordinary multiplication, the selected row denotes the quotient itself.
intent QuotientPair(leftId: 33..32767, rightId: 33..32767, leftQuotient: 0..1,
                    rightQuotient: 0..1, leftMatches: 0..1, rightMatches: 0..1) -> 0..32767 {
    uses [];
    ensures result == (leftQuotient == 1 && leftMatches == 1 ? leftId :
                       rightQuotient == 1 && rightMatches == 1 ? rightId : 0);
}
proc quotientPair implements QuotientPair {
    [leftQuotient,leftMatches] if (leftQuotient == 1 && leftMatches == 1) { [leftId] return leftId; }
    [rightQuotient,rightMatches,rightId] return rightQuotient == 0 || rightMatches == 0 ? 0 : rightId;
}

// After checking the actual division, (x - x%d) / d has the same
// quotient as x / d, and (x - x%d) % d is zero. Only use an earlier
// dividend with a matching divisor. Zero denotes the exact remainder.
intent DivisionSource(current: 33..32767, original: -1024..32767, whole: 0..1,
                      sameDivisor: 0..1, modulo: 0..1) -> 0..32767 {
    uses [];
    ensures result == (whole == 1 && sameDivisor == 1 && original >= 33 && original < current ?
                       (modulo == 1 ? 0 : original) : current) && result <= current;
}
proc divisionSource implements DivisionSource {
    [whole,sameDivisor,original,current] if (whole == 0 || sameDivisor == 0 ||
        original < 33 || original >= current) { [current] return current; }
    [modulo,original] return modulo == 0 ? original : 0;
}

// Cancel one operand of an already checked sum or difference. Order
// matters for subtraction. In particular z-(a-b) recovers b only for
// z==a. There is no cancellation rule for z-(a+b) or (a-b)-z.
intent ReverseSum(firstId: 33..32767, secondId: 33..32767, innerAdd: 0..1,
                  outerAdd: 0..1, reversed: 0..1, matchFirst: 0..1, matchSecond: 0..1) -> 0..32767 {
    uses [];
    ensures result == (innerAdd == 1 ?
        (outerAdd == 1 || reversed == 1 ? 0 : matchSecond == 1 ? firstId : matchFirst == 1 ? secondId : 0) :
        outerAdd == 1 ? (matchSecond == 1 ? firstId : 0) :
        reversed == 1 && matchFirst == 1 ? secondId : 0);
}
proc reverseSum implements ReverseSum {
    [innerAdd] if (innerAdd == 1) {
        [reversed,outerAdd] if (reversed == 1 || outerAdd == 1) { [] return 0; }
        [matchSecond] if (matchSecond == 1) { [firstId] return firstId; }
        [matchFirst,secondId] return matchFirst == 0 ? 0 : secondId;
    }
    [outerAdd] if (outerAdd == 0) {
        [reversed,matchFirst,secondId] return reversed == 0 || matchFirst == 0 ? 0 : secondId;
    }
    [matchSecond,firstId] return matchSecond == 0 ? 0 : firstId;
}


// The same truncated division supplies both the whole part and the
// remainder. No step needs to negate the smallest signed dividend.
intent MultipleRange<i64>(endpoints[2]: -9223372036854775808..9223372036854775807,
    minimum: -9223372036854775808..9223372036854775807,
    maximum: -9223372036854775808..9223372036854775807,
    limit: 0..9223372036854775807, residue: 0..1) -> 0..0 {
    uses [WholeEdge,RemainderEdge];
    updates endpoints[0] = residue == 1 ? (minimum < -limit ? -limit : minimum > 0 ? 0 : minimum) :
        (minimum <= 0 ? minimum : minimum <= limit ? 0 : minimum - limit);
    updates endpoints[1] = residue == 1 ? (maximum > limit ? limit : maximum < 0 ? 0 : maximum) :
        (maximum >= 0 ? maximum : maximum >= -limit ? 0 : maximum + limit);
    ensures result == 0;
}
proc multipleRange implements MultipleRange {
    [residue] if (residue == 1) {
        [endpoints,remainderEdge,minimum,limit] endpoints[0] = remainderEdge(minimum,limit,0);
        [endpoints,remainderEdge,maximum,limit] endpoints[1] = remainderEdge(maximum,limit,1);
    } else {
        [endpoints,wholeEdge,minimum,limit] endpoints[0] = wholeEdge(minimum,limit,0);
        [endpoints,wholeEdge,maximum,limit] endpoints[1] = wholeEdge(maximum,limit,1);
    }
    [] return 0;
    proof { split maximum at 0; }
}

// A bit per eligible inner operand. Probe the second before the first
// to preserve the preferred result when the operands are known equal.
intent ReversePlan(innerAdd: 0..1, innerSubtract: 0..1, outerAdd: 0..1, reversed: 0..1) -> 0..3 {
    uses [];
    ensures result == (innerAdd == 1 ?
        (outerAdd == 0 && reversed == 0 ? 3 : 0) :
        innerSubtract == 0 ? 0 : outerAdd == 1 ? 2 : reversed);
}
proc reversePlan implements ReversePlan {
    [innerAdd] if (innerAdd == 1) {
        [outerAdd,reversed] return outerAdd == 1 || reversed == 1 ? 0 : 3;
    }
    [innerSubtract] if (innerSubtract == 0) { [] return 0; }
    [outerAdd,reversed] return outerAdd == 0 ? reversed : 2;
}

// A new entry witness needs a nonconstant read made while collecting
// the precondition. Repeated reads cannot claim another coordinate.
intent ReadAxis<i64>(tracking: 0..1, position: 0..16, before: 0..1024, afterRead: 0..1024,
        minimum: -9223372036854775808..9223372036854775807,
        maximum: -9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (tracking == 1 && position < 16 && before < afterRead && minimum != maximum ? 1 : 0);
}
proc readAxis implements ReadAxis {
    [tracking,position] if (tracking == 0 || position == 16) { [] return 0; }
    [before,afterRead,minimum,maximum] return afterRead <= before || minimum == maximum ? 0 : 1;
}
