// Only a fixed, positive rank can name a literal. The last rank of
// each block has remainder zero, outside the nonempty handle range.
// The caller must still match the byte length before using the handle.
intent LiteralId<i64>(lowCode: -9223372036854775808..9223372036854775807,
                      highCode: -9223372036854775808..9223372036854775807, known: 0..65535) -> 0..65535 {
    uses [];
    ensures result == (lowCode == highCode && lowCode > 0 && lowCode <= 536870912 &&
        lowCode % 131072 <= known ? lowCode % 131072 : 0) && result <= known;
}
proc literalId implements LiteralId {
    [lowCode,highCode] if (lowCode != highCode || lowCode <= 0 || lowCode > 536870912) { [] return 0; }
    [lowCode] var candidate = lowCode % 131072;
    [candidate,known] return candidate > known ? 0 : candidate;
}

// Ranks model equality and length. Zero is empty. Each
// nonzero length owns a disjoint interval with room for every literal
// plus all independent input classes, including ones unseen at compile time.
intent TextRank(sizeInBytes: 0..4096, symbol: 0..65535) -> 0..536870912 {
    uses [LiteralId,TextBytes];
    requires sizeInBytes == 0 && symbol == 0 || sizeInBytes > 0 && symbol > 0;
    ensures result == (sizeInBytes == 0 ? 0 : (sizeInBytes - 1) * 131072 + symbol) &&
        result <= sizeInBytes * 131072 && (sizeInBytes == 0 || result > (sizeInBytes - 1) * 131072);
}
proc textRank implements TextRank {
    [symbol] if (symbol == 0) {
        [literalId,symbol] assert literalId(0,0,0) == symbol;
        [textBytes,sizeInBytes] assert textBytes(0) == sizeInBytes;
        [] return 0;
    }
    [sizeInBytes,symbol] var code = (sizeInBytes - 1) * 131072 + symbol;
    [literalId,code,symbol] assert literalId(code,code,symbol) == symbol;
    // Align the numerator of TextBytes with a full block of 131072.
    [code,sizeInBytes,symbol] assert code == sizeInBytes * 131072 + (symbol - 1) - 131071;
    [textBytes,sizeInBytes,symbol] assert textBytes(sizeInBytes * 131072 + (symbol - 1) - 131071) == sizeInBytes;
    [code] return code;
}

intent TextBytes(code: 0..536870912) -> 0..4096 {
    uses [];
    ensures result == (code + 131071) / 131072;
}
fn textBytes implements TextBytes {
    return [code] = (code + 131071) / 131072;
}

// Inverse bounds are inclusive and clipped at the empty string.
intent TextEndpoint(sizeInBytes: 0..4096, upperBound: 0..1) -> 0..536870912 {
    uses [];
    ensures result == (upperBound == 1 ? sizeInBytes * 131072 :
        sizeInBytes == 0 ? 0 : (sizeInBytes - 1) * 131072 + 1);
}
proc textEndpoint implements TextEndpoint {
    [sizeInBytes] if (sizeInBytes == 0) { [] return 0; }
    [sizeInBytes,upperBound] return sizeInBytes * 131072 - (upperBound == 0 ? 131071 : 0);
}

// Only zero has the same meaning in a string's rank, byte count
// and lexicographic position. Return a comparison against zero:
// 1 means positive, -2 at most zero, 2 at least zero (no new fact).
intent TextPresence(side: -2..2, peerPositive: 0..1, peerEmpty: 0..1) -> -2..2 {
    uses [];
    ensures result == (side == 1 || side >= 0 && peerPositive == 1 ? 1 :
                       side <= 0 && peerEmpty == 1 ? -2 : 2);
}
proc textPresence implements TextPresence {
    [side,peerPositive,peerEmpty] return
        side == 1 || side >= 0 && peerPositive == 1 ? 1 :
        side <= 0 && peerEmpty == 1 ? -2 : 2;
}

// Strengthen an existing weak comparison only if equality was
// excluded on this path. An unordered pair remains unordered.
intent TextConsequence(prior: -2..3, equal: 0..1) -> -1..3 {
    uses [];
    requires prior == -2 || prior >= 2;
    ensures result == (equal == 1 ? 0 : prior == 3 ? 3 : prior < 0 ? -1 : 1);
}
proc textConsequence implements TextConsequence {
    [equal] if (equal == 1) { [] return 0; }
    [prior] if (prior == 2) { [] return 1; }
    [prior] return prior == -2 ? -1 : 3;
}

// Compare an extension with its exact prefix. The suffix's byte
// count determines equality. A weak order admits both possibilities.
intent PrefixOrder(reverse: 0..1, least: 0..4096, most: 0..4096) -> -2..2 {
    uses [];
    requires least <= most;
    ensures result == (most == 0 ? 0 :
        reverse == 1 ? (least > 0 ? -1 : -2) : (least > 0 ? 1 : 2));
}
proc prefixOrder implements PrefixOrder {
    [most] if (most == 0) { [] return 0; }
    [least] var strength: 1..2 = least == 0 ? 2 : 1;
    [reverse,strength] return reverse == 0 ? strength : -strength;
}

// Pick the strongest known lower bound for a concrete string trial.
// A strict bound wins a tie. An upper bound or unknown direction is
// never a lower bound. 0 keeps the old choice, 1 includes the candidate,
// 2 asks for its proper extension.
intent ChoosePrefix(best: string, candidate: string, strict: 0..1, side: -2..3) -> 0..2 {
    uses [];
    ensures result == (side < 0 || side == 3 || candidate < best ||
        candidate == best && (strict == 1 || side != 1) ? 0 : side == 1 ? 2 : 1);
}
proc choosePrefix implements ChoosePrefix {
    [side] if (side < 0 || side > 2) { [] return 0; }
    [candidate,best] if (candidate == best) {
        [strict,side] return strict == 0 && side == 1 ? 2 : 0;
    }
    [best,candidate] if (best > candidate) { [] return 0; }
    [side] return side == 1 ? 2 : 1;
}

// A concrete precondition witness can fill a fixed byte from the
// printable ASCII table. A miss leaves the proposed input unchanged.
intent PrintableOffset<i64>(index: -9223372036854775808..9223372036854775807,
    width: 0..4096, first: -9223372036854775808..9223372036854775807,
    last: -9223372036854775808..9223372036854775807) -> -1..94 {
    uses [];
    ensures result == (index < 0 || index >= width || first > last || first > 126 || last < 32 ?
        -1 : first <= 32 ? 0 : first - 32);
}
proc printableOffset implements PrintableOffset {
    [index,width] if (index < 0 || index >= width) { [] return -1; }
    [first,last] if (first > last || last < 32 || first > 126) { [] return -1; }
    [first] if (first < 32) { [] return 0; }
    [first] return first - 32;
}

// Binary expressions use the same tag for type checking, evaluation
// and emission. A string operand requires a string on the other side.
intent StringRule(leftText: 0..1, rightText: 0..1, operation: string) -> -1..3 {
    uses [];
    ensures result == (leftText == 0 && rightText == 0 ? 0 :
        leftText != rightText ? -1 :
        operation == "==" || operation == "!=" ? 1 :
        operation == "<" || operation == "<=" || operation == ">" || operation == ">=" ? 2 :
        operation == "+" ? 3 : -1);
}
proc stringRule implements StringRule {
    [leftText,rightText] if (leftText != rightText) { [] return -1; }
    [leftText] if (leftText == 0) { [] return 0; }
    [operation] if (operation == "+") { [] return 3; }
    [operation] if (operation == "==" || operation == "!=") { [] return 1; }
    [operation] return operation == "<" || operation == ">" || operation == "<=" || operation == ">=" ? 2 : -1;
}

// One child must be a byte length and the other a fixed, small offset.
// Code 1 keeps the first child. Code 2 keeps the second child.
intent WidthBase<i64>(widthA: 0..1, widthB: 0..1,
    lowA: -9223372036854775808..9223372036854775807,
    highA: -9223372036854775808..9223372036854775807,
    lowB: -9223372036854775808..9223372036854775807,
    highB: -9223372036854775808..9223372036854775807) -> 0..2 {
    uses [];
    ensures result == (widthA == 1 && lowA != highA && lowB == highB && 0 < lowB && lowB <= 4096 ? 1 :
        widthB == 1 && lowB != highB && lowA == highA && 0 < lowA && lowA <= 4096 ? 2 : 0);
}
proc widthBase implements WidthBase {
    [lowA,highA] if (lowA == highA) {
        [widthB,lowB,highB,lowA] return widthB == 0 || lowB == highB || lowA <= 0 || lowA > 4096 ? 0 : 2;
    }
    [widthA,lowB,highB] return widthA == 0 || lowB != highB || lowB <= 0 || lowB > 4096 ? 0 : 1;
}

// Total byte count, with a separate failure result. Every valid
// output has room for a trailing zero in a 4097-byte object.
intent JoinedSize(a: 0..4096, b: 0..4096) -> -1..4096 {
    uses [];
    ensures result == (a + b <= 4096 ? a + b : -1);
}
proc joinedSize implements JoinedSize {
    [a,b] if (b > 4096 - a) { [] return -1; }
    [a,b] return a + b;
}

// These routines return a value. They never capture the output stream
// or intern a partially assembled string.
intent JoinText(a: string, b: string) -> string {
    uses [];
    requires #a + #b <= 4096;
    ensures result == a + b && #result == #a + #b &&
        result[0:#a] == a && result[#a:#result] == b &&
        (#a == 0 || result[0:1] == a[0:1]) &&
        (#b == 0 || result[#a:#a+1] == b[0:1]);
}
proc joinText implements JoinText {
    [a,b] return a + b;
}

// The byte for an entry trial is already encoded. Keep the prefix and
// suffix in order without allocating a second permanent string handle.
intent AssembleText(a: string, b: string, c: string) -> string {
    uses [];
    requires #a + #b <= 4096 && #a + #b + #c <= 4096;
    ensures result == (a + b) + c && #result == #a + #b + #c &&
        result[0:#a] == a && result[#a:#a+#b] == b && result[#a+#b:#result] == c;
}
proc assembleText implements AssembleText {
    [a,b,c] return (a + b) + c;
}

// Specify complete output for both C targets. The implementation
// assembles the shared prefix and suffix around the native-only guard.
// The C checker independently verifies the two loops and terminator.
intent EmitJoin(needed: 0..1, module: 0..1) -> string {
    uses [];
    ensures result == (needed == 0 ? "" : module == 1 ?
        "#ifndef CL_STRING_DEFINED\n#define CL_STRING_DEFINED\nstruct cl_string { char data[4097]; };\n#endif\n#ifndef CL_JOIN_DEFINED\n#define CL_JOIN_DEFINED\nstatic inline struct cl_string cl_text_join(const char *a, const char *b) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (n < 4096 && *a) out.data[n++] = *a++;\n    while (n < 4096 && *b) out.data[n++] = *b++;\n    out.data[n] = 0;\n    return out;\n}\n#endif\n" :
        "#ifndef CL_STRING_DEFINED\n#define CL_STRING_DEFINED\nstruct cl_string { char data[4097]; };\n#endif\n#ifndef CL_JOIN_DEFINED\n#define CL_JOIN_DEFINED\nstatic inline struct cl_string cl_text_join(const char *a, const char *b) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (n < 4096 && *a) out.data[n++] = *a++;\n    while (n < 4096 && *b) out.data[n++] = *b++;\n    if (*a || *b) abort();\n    out.data[n] = 0;\n    return out;\n}\n#endif\n");
}
proc emitJoin implements EmitJoin {
    [needed] if (needed == 0) { [] return ""; }
    [module] return "#ifndef CL_STRING_DEFINED\n#define CL_STRING_DEFINED\nstruct cl_string { char data[4097]; };\n#endif\n#ifndef CL_JOIN_DEFINED\n#define CL_JOIN_DEFINED\nstatic inline struct cl_string cl_text_join(const char *a, const char *b) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (n < 4096 && *a) out.data[n++] = *a++;\n    while (n < 4096 && *b) out.data[n++] = *b++;\n"
        + (module == 0 ? "    if (*a || *b) abort();\n" : "")
        + "    out.data[n] = 0;\n    return out;\n}\n#endif\n";
}

// Intersect the legal start interval with both end constraints
// shifted by the literal's width. Choose the last feasible start.
// This only suggests a concrete input. It cannot certify a path.
intent SpanPosition(beginLo: 0..4096, beginHi: 0..4096, endLo: 0..4096,
                    endHi: 0..4096, width: 0..4096, sizeInBytes: 0..4096) -> -1..4096 {
    uses [];
    ensures result == ((endHi < width ? endHi : width) > beginHi + sizeInBytes ?
        (beginHi < beginLo || beginHi + sizeInBytes < endLo ? -1 : beginHi) :
        endHi < width ?
          (endHi - sizeInBytes < beginLo || endHi < endLo ? -1 : endHi - sizeInBytes) :
          (width - sizeInBytes < beginLo || width < endLo ? -1 : width - sizeInBytes)) &&
        (result == -1 || (beginLo <= result && result <= beginHi &&
            endLo <= result + sizeInBytes && result + sizeInBytes <= (endHi < width ? endHi : width)));
}
proc spanPosition implements SpanPosition {
    [endHi,width] var last = endHi < width ? endHi : width;
    [last,sizeInBytes] var start = last - sizeInBytes;
    [start,beginHi] if (start > beginHi) { [beginHi] start = beginHi; }
    [start,beginLo,sizeInBytes,endLo] if (start < beginLo || start + sizeInBytes < endLo) { [] return -1; }
    [start] return start;
}

// A concrete guard trial may still carry arbitrary signed i64 endpoints.
// Compare before subtracting or reading, including on rejected trials.
intent SpanFits<i64>(begin: -9223372036854775808..9223372036854775807,
    end: -9223372036854775808..9223372036854775807, width: 0..4096) -> 0..1 {
    uses [];
    ensures result == (begin >= 0 && begin <= end && end <= width ? 1 : 0);
}
proc spanFits implements SpanFits {
    [begin,end] if (begin < 0 || end < begin) { [] return 0; }
    [width,end] return width < end ? 0 : 1;
}

// The same operation is used by the interpreter, the verifier's
// constant evaluator, and construction of concrete entry witnesses.
intent SpanText(text: string, begin: 0..4096, end: 0..4096) -> string {
    uses [];
    requires begin <= end && end <= #text;
    ensures result == text[begin:end] && #result == end - begin &&
        text[0:begin] + result + text[end:#text] == text;
}
proc spanText implements SpanText {
    [text,begin,end] return text[begin:end];
}

// The endpoints are exclusive at the right, so empty ranges at
// either boundary never read a byte. The native loop has a separate
// induction proof over its source cursor and destination prefix.
intent EmitSpan(needed: 0..1) -> string {
    uses [];
    ensures result == (needed == 1 ? "#ifndef CL_SPAN_DEFINED\n#define CL_SPAN_DEFINED\nstatic inline struct cl_string cl_text_span(const char *s, long long start, long long end) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (start < end) out.data[n++] = s[start++];\n    out.data[n] = 0;\n    return out;\n}\n#endif\n" : "");
}
proc emitSpan implements EmitSpan {
    [needed] if (needed == 0) { [] return ""; }
    [] return "#ifndef CL_SPAN_DEFINED\n#define CL_SPAN_DEFINED\nstatic inline struct cl_string cl_text_span(const char *s, long long start, long long end) {\n    struct cl_string out = {{0}};\n    int n = 0;\n    while (start < end) out.data[n++] = s[start++];\n    out.data[n] = 0;\n    return out;\n}\n#endif\n";
}

// Exact matches (-1 and 1) require both endpoints. A search hint
// (-2 or 2) can only select a subtree to inspect, never prove a match.
// Zero stops the search without discarding the original span.
intent JoinedPart(fromBase: 0..1, toSplit: 0..1, fromSplit: 0..1,
                  toEnd: 0..1, hint: -1..1) -> -2..2 {
    uses [];
    ensures result == (fromBase == 1 && toSplit == 1 ? -1 :
        fromSplit == 1 && toEnd == 1 ? 1 :
        toSplit == 1 || fromBase == 1 ? -2 :
        fromSplit == 1 || toEnd == 1 ? 2 : hint * 2);
}
proc joinedPart implements JoinedPart {
    [toSplit,fromBase] if (toSplit == 1 && fromBase == 1) { [] return -1; }
    [toEnd,fromSplit] if (toEnd == 1 && fromSplit == 1) { [] return 1; }
    [fromBase,toSplit] if (fromBase == 1 || toSplit == 1) { [] return -2; }
    [toEnd,fromSplit] if (toEnd == 1 || fromSplit == 1) { [] return 2; }
    [hint] return hint + hint;
}

// A proved weak order suffices even when the intervals overlap.
// Disjoint or touching intervals also prove the comparison directly.
intent SpanOrdered<i64>(leftHigh: -9223372036854775808..9223372036854775807,
                         rightLow: -9223372036854775808..9223372036854775807,
                         side: -2..3) -> 0..1 {
    uses [];
    ensures result == (side <= 0 || leftHigh <= rightLow ? 1 : 0);
}
proc spanOrdered implements SpanOrdered {
    [side] if (side <= 0) { [] return 1; }
    [leftHigh,rightLow] return leftHigh > rightLow ? 0 : 1;
}

// After cancelling the same split, keep both local endpoints inside
// the string domain. The order flags belong to start <= end <= size.
intent RelativeSpan<i64>(firstLow: -9223372036854775808..9223372036854775807,
                         lastHigh: -9223372036854775808..9223372036854775807,
                         ordered: 0..1, within: 0..1) -> 0..1 {
    uses [];
    ensures result == (0 <= firstLow && firstLow <= lastHigh && lastHigh <= 4096 &&
        ordered == 1 && within == 1 ? 1 : 0);
}
proc relativeSpan implements RelativeSpan {
    [ordered,within] if (ordered == 0 || within == 0) { [] return 0; }
    [firstLow,lastHigh] return firstLow < 0 || lastHigh < firstLow || lastHigh > 4096 ? 0 : 1;
}

// The split lies in the closed interval [0,#text]. For ranges crossing
// it, establish order without requiring a separate comparison with #text.
intent AcrossJoin(prior: -2..3, firstToCut: -2..3, lastToCut: -2..3,
                  endsAtWidth: 0..1) -> -2..3 {
    uses [];
    ensures result == (prior == 3 && firstToCut <= 0 &&
        (endsAtWidth == 1 || lastToCut >= 0 && lastToCut < 3) ? -2 : prior);
}
proc acrossJoin implements AcrossJoin {
    [prior,firstToCut] if (prior != 3 || firstToCut > 0) { [prior] return prior; }
    [endsAtWidth] if (endsAtWidth == 1) { [] return -2; }
    [lastToCut] return lastToCut < 0 || lastToCut == 3 ? 3 : -2;
}

// A known strict order points into the left part. Equality with
// its length designates the first byte of the right part.
intent JoinedSide(side: -2..3) -> -1..1 {
    uses [];
    ensures result == (side == -1 ? -1 : side == -2 || side == 3 ? 0 : 1);
}
proc joinedSide implements JoinedSide {
    [side] if (side >= 0 && side < 3) { [] return 1; }
    [side] return side == -1 ? -1 : 0;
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

// Mode 0 binds, 1 multiplies and -1 divides. A text operand always
// takes precedence over integer literal adaptation. Negative results
// denote a unit mismatch (-1), normalization (-2) or type error (-3).
intent UnitRule(left: 0..65536, right: 0..65536, mode: -1..1, textTag: 1..65535) -> -3..65536 {
    uses [];
    ensures result == (left == textTag || right == textTag ?
        (mode == 0 ? (left == right ? textTag : -3) : -3) :
        mode == 0 ? (left == 65536 ? right : right == 65536 || left == right ? left : -1) :
        right == 0 || right == 65536 ? (left == 65536 ? 0 : left) :
        mode == 1 ? (left == 0 || left == 65536 ? right : -2) :
        left == right ? 0 : -2) &&
        (result != 65536 || mode == 0 && left == 65536 && right == 65536);
}
proc unitRule implements UnitRule {
    [left,right,textTag] if (left == textTag || right == textTag) {
        [left,right,mode] return mode == 0 && left == right ? left : -3;
    }
    [mode] if (mode == 0) {
        [left] if (left == 65536) { [right] return right; }
        [left,right] return left == right || right == 65536 ? left : -1;
    }
    [left,right,mode] return
        right == 0 || right == 65536 ? (left == 65536 ? 0 : left) :
        mode == 1 ? (left == 0 || left == 65536 ? right : -2) :
        left == right ? 0 : -2;
}

// At offset zero a leading "1/" starts a reciprocal. A positive
// offset follows a nonempty factor. Zero ends the product, 2 rejects
// a malformed separator. Only -1 and 1 may reach exponent arithmetic.
intent FactorSign(text: string, offset: 0..4096, scaleBy: -1..1) -> -1..2 {
    uses [];
    requires scaleBy != 0 && offset <= #text;
    ensures result == (offset == 0 ?
        (#text >= 2 && text[0] == 49 && text[1] == 47 ? -scaleBy : scaleBy) :
        offset == #text ? 0 : text[offset] == 42 ? scaleBy :
        text[offset] == 47 ? -scaleBy : 2);
}
proc factorSign implements FactorSign {
    [offset] if (offset == 0) {
        [text] if (#text >= 2 && text[0] == 49 && text[1] == 47) { [scaleBy] return -scaleBy; }
        [scaleBy] return scaleBy;
    }
    [offset,text] if (offset == #text) { [] return 0; }
    [text,offset] var mark: 1..255 = text[offset];
    [mark] if (mark == 47) { [scaleBy] return -scaleBy; }
    [mark,scaleBy] return mark == 42 ? scaleBy : 2;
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

// A nonzero scale starts a new product and resets all per-input fields.
// Zero continues from the separator. The accumulated row count survives.
intent BeginFactor(scan[6]: -32..4096, scaleBy: -1..1, mark: -1..2) -> -1..2 {
    uses [];
    requires scaleBy != 0 || (scan[3] >= 0 && (scan[3] < 4096 || mark == 0));
    updates scan[1] = scaleBy == 0 ? scan[3] + (mark == 0 ? 0 : 1) : mark == scaleBy ? 0 : 2;
    updates scan[2] = 0;
    updates scan[3] = scaleBy == 0 ? scan[3] + (mark == 0 ? 0 : 1) : mark == scaleBy ? 0 : 2;
    updates scan[4] = scaleBy == 0 ? scan[4] : 0;
    updates scan[5] = mark;
    ensures result == mark;
}
proc beginFactor implements BeginFactor {
    [scaleBy,scan,mark] var pos: 0..4096 = scaleBy == 0 ? scan[3] + (mark == 0 ? 0 : 1) : mark == scaleBy ? 0 : 2;
    [scan,pos] scan[1] = pos;
    [scan] scan[2] = 0;
    [scan,pos] scan[3] = pos;
    [scan,scaleBy] scan[4] = scaleBy == 0 ? scan[4] : 0;
    [scan,mark] scan[5] = mark;
    [mark] return mark;
}

// NameStep returns a positive width or one of three stop codes.
// A bad name takes precedence over the limit on completed factors.
intent ScanFactor(scan[6]: -32..4096, signal: -3..63) -> -3..1 {
    uses [];
    requires scan[4] >= 0 && scan[4] < 17 && scan[3] >= 0 &&
        (signal < 0 || signal > 0 && scan[3] < 4096);
    updates scan[2] = signal > 0 ? signal : scan[2];
    updates scan[4] = signal == -1 && scan[4] < 16 ? scan[4] + 1 : scan[4];
    updates scan[3] = scan[3] + (signal > 0 ? 1 : 0);
    ensures result == (signal == -2 ? -2 : signal > 0 ? 0 : signal == -3 || scan[4] >= 16 ? -3 : 1);
}
proc scanFactor implements ScanFactor {
    [scan] var used: 0..16 = scan[4];
    [scan,signal] scan[2] = signal > 0 ? signal : scan[2];
    [scan,signal,used] scan[4] = signal == -1 && used < 16 ? used + 1 : used;
    [scan,signal] scan[3] = scan[3] + (signal > 0 ? 1 : 0);
    [signal,used] return signal == -2 ? -2 : signal > 0 ? 0 : signal == -3 || used >= 16 ? -3 : 1;
}

// Advance one sorted position. The return value carries the displaced
// name, scan[5] its exponent. A zero return ends insertion. Existing
// rows have distinct names, so only the original +/-1 may reach AddPower.
intent InsertFactor(scan[6]: -32..4096, entry[1]: 0..65535, power[1]: -32..32, j: 0..31,
                    name: 1..65535, before: 0..1) -> 0..65535 {
    uses [AddPower];
    requires scan[5] < 33 && j < scan[0]+1 && scan[0] < 32 &&
        (j == scan[0] || entry[0] != 0 && (entry[0] != name ||
        (scan[5] == -1 || scan[5] == 1) && power[0] + scan[5] >= -32 && power[0] + scan[5] < 33));
    updates scan[0] = scan[0] + (j == scan[0] ? 1 : 0);
    updates entry[0] = j == scan[0] ? name : entry[0] == name || before == 1 ? entry[0] : name;
    updates power[0] = j == scan[0] ? scan[5] : entry[0] == name ? power[0] + scan[5] : before == 1 ? power[0] : scan[5];
    updates scan[5] = j == scan[0] || entry[0] == name ? 0 : before == 1 ? scan[5] : power[0];
    ensures result == (j == scan[0] || entry[0] == name ? 0 : before == 1 ? name : entry[0]);
}
proc insertFactor implements InsertFactor {
    [entry] var previous: 0..65535 = entry[0];
    [power] var prior: -32..32 = power[0];
    [j,scan] if (j == scan[0]) {
        [scan] scan[0] = scan[0] + 1;
        [entry,name] entry[0] = name;
        [power,scan] power[0] = scan[5];
        [scan] scan[5] = 0;
        [] return 0;
    }
    [scan] scan[0] = scan[0];
    [previous,name] if (previous == name) {
        [entry,previous] entry[0] = previous;
        [addPower,power,scan] var merged: -32..32 = addPower(power,scan[5]);
        [scan] scan[5] = 0;
        [] return 0;
    }
    [before] if (before == 1) {
        [entry,previous] entry[0] = previous;
        [power,prior] power[0] = prior;
        [scan] scan[5] = scan[5];
        [name] return name;
    }
    [entry,name] entry[0] = name;
    [power,scan] power[0] = scan[5];
    [scan,prior] scan[5] = prior;
    [previous] return previous;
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

// Bytewise lexicographic order for contract names and unit factors.
// A reversed non-strict comparison must agree with strict precedence.
intent Precedes(a: string, b: string) -> 0..1 {
    uses [];
    ensures result == (a < b ? 1 : 0);
}
proc precedes implements Precedes {
    [a,b] return a < b ? 1 : 0;
}

// Accept only a non-exempt, single-result string contract. Zero is
// the missing-function sentinel. Raw procedures follow the checked set.
intent StreamTarget(callee: 0..1024, limit: 0..1024, skipped: 0..1,
                    relationOnly: 0..1, textResult: 0..1) -> 0..1 {
    uses [];
    ensures result == (callee > 0 && callee <= limit && skipped == 0 &&
        relationOnly == 0 && textResult == 1 ? 1 : 0);
}
proc streamTarget implements StreamTarget {
    [callee,limit] if (callee == 0 || callee > limit) { [] return 0; }
    [skipped,relationOnly,textResult] return skipped == 1 || relationOnly == 1 ? 0 : textResult;
}

// All fragments are compiler literals. The name has already passed
// the source or graph identifier check. Keep both components intact.
intent CName(prefix: string, name: string) -> string {
    uses [];
    requires #prefix <= 12 && #name > 0 && #name <= 63;
    ensures result == prefix + name && #result == #prefix + #name && #result <= 75 &&
        result[0:#prefix] == prefix && result[#prefix:#result] == name;
}
proc cname implements CName {
    [prefix,name] return prefix + name;
}

// Statement indentation covers the outer level plus at most 48
// nested blocks. Beyond eight levels add only one space per level.
intent Indent(depth: 0..49) -> 0..73 {
    uses [];
    ensures result == (depth <= 8 ? 4 * depth : 32 + (depth - 8));
}
proc indent implements Indent {
    [depth] if (depth > 8) { [depth] return depth + 24; }
    [depth] return depth * 4;
}

// A single module can expose up to eight array parameters. The
// spelling is shared by declarations, signatures and returned arrays.
intent ArgType(name: string, position: 0..7, digits: string) -> string {
    uses [];
    requires digits == "0123456789" && #name > 0 && #name <= 63;
    ensures result == "struct cl_arg_" + name + "_" + digits[position:position+1] &&
        #result == 14 + #name + 2 && #result <= 79;
}
proc argType implements ArgType {
    [name,position,digits] return "struct cl_arg_" + name + "_" + digits[position:position+1];
}

// Keep printable ASCII except for C delimiters and possible trigraphs.
// A zero byte marks the end of the last literal span.
intent LiteralCode(c: 0..255) -> -1..255 {
    uses [];
    ensures result == (c < 32 || c >= 127 || c == 34 || c == 63 || c == 92 ? c : -1);
}
proc literalCode implements LiteralCode {
    [c] return c >= 32 && c <= 126 && c != 34 && c != 63 && c != 92 ? -1 : c;
}

// NUL closes the literal. Every other boundary takes exactly three
// octal digits so the next byte cannot extend the escape.
intent LiteralEnd(c: 0..255, digits: string) -> string {
    uses [];
    requires digits == "01234567";
    ensures result == (c == 0 ? "\"" : "\\" + digits[c/64:c/64+1] +
        digits[c/8%8:c/8%8+1] + digits[c%8:c%8+1]) && #result == (c == 0 ? 1 : 4);
}
proc literalEnd implements LiteralEnd {
    [c] if (c == 0) { [] return "\""; }
    [digits,c] return "\\" + digits[c/64:c/64+1] + digits[c/8%8:c/8%8+1] + digits[c%8:c%8+1];
}

// Stream the original bytes without allocating an interned substring.
intent LiteralRun(text: string, first: 0..4095, end: 1..4096) -> string {
    uses [];
    requires first < end && end <= #text;
    ensures result == text[first:end] && #result == end-first;
}
proc literalRun implements LiteralRun {
    [text,first,end] return text[first:end];
}

// Source and C calls share their argument list. Only C prefixes the name.
intent CallHead(name: string, native: 0..1) -> string {
    uses [];
    requires #name > 0 && #name <= 63;
    ensures result == (native == 1 ? "f_" : "") + name + "(" && #result <= 66;
}
proc callHead implements CallHead {
    [native,name] return (native == 1 ? "f_" : "") + name + "(";
}

// Emit the infix operator, or compare the signed string-order result with zero.
intent OperatorText(kind: string, comparison: 0..1) -> string {
    uses [];
    requires #kind > 0 && #kind <= 2;
    ensures result == (comparison == 1 ? ")" + kind + "0)" :
        kind == "?:" ? " ? " : " " + kind + " ") && #result <= 5;
}
proc operatorText implements OperatorText {
    [comparison,kind] return comparison == 1 ? ")" + kind + "0)" :
        kind == "?:" ? " ? " : " " + kind + " ";
}

// Sixteen 63-byte names and their separators, with a leading 1 if
// all factors are in the denominator. Canonical names need no escaping.
intent ShowUnit(unit: string, json: 0..1) -> string {
    uses [];
    requires #unit <= 1025;
    ensures result == (#unit == 0 ? "" : json == 1 ? ",\"" + unit + "\"" : " @" + unit) &&
        #result == (#unit == 0 ? 0 : #unit + (json == 1 ? 3 : 2));
}
proc showUnit implements ShowUnit {
    [unit] if (#unit == 0) { [] return ""; }
    [json] if (json == 1) { [unit] return ",\"" + unit + "\""; }
    [unit] return " @" + unit;
}

// For 0 <= n <= 1024, (n + 1024 - place) / 1024 is exactly n >= place.
// A zero-length slice drops a leading digit. The thousands digit, if
// present, is always 1. The implementation still branches on the width.
intent WidthText<i64>(digits: string, width: 0..1024) -> string {
    uses [];
    requires digits == "0123456789";
    ensures result == digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1] &&
        #result >= 1 && #result <= 4;
}
proc widthText implements WidthText {
    [digits,width] return (width < 100 ? "" : width >= 1000 ? "10" : digits[width/100:width/100+1]) +
        (width < 10 ? "" : digits[width/10%10:width/10%10+1]) + digits[width%10:width%10+1];
}

// Source (0) and contract JSON (1) retain units for arrays.
intent ShowView<i64>(digits: string, width: 0..1024, unit: string, mode: 0..1) -> string {
    uses [WidthText,ShowUnit];
    requires digits == "0123456789" && #unit <= 1025;
    ensures result == (width == 0 ? "" :
        (mode == 0 ? "[" : ",[") + (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
        digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) +
        (#unit == 0 ? "" : mode == 1 ? ",\"" + unit + "\"" : " @" + unit) + "]") &&
        #result <= 1035;
}
proc showView implements ShowView {
    [width] if (width == 0) { [] return ""; }
    [width,unit] if (width == 1 && #unit == 0) {
        [mode] return mode == 0 ? "[1]" : ",[1]";
    }
    [digits,width,widthText] var decimal: string = widthText(digits,width);
    [decimal,mode,showUnit,unit] return (mode == 0 ? "[" : ",[") + decimal + showUnit(unit,mode) + "]";
}
