// Row zero accumulates all reachable buffers. Function rows are 1..512
// and column zero is unused in each 513-cell row.
intent EffectIndex(owner: 0..512, buf: 1..512) -> 1..263168 {
    uses [];
    ensures result == owner * 513 + buf;
}
fn effectIndex implements EffectIndex {
    return [owner,buf] = owner * 513 + buf;
}

// A function is unseen (0), scanning its next declared edge (positive),
// or already scheduled (-1). A root has no parent.
intent StartVisit(scanCell[1]: -1..65535, callerCell[1]: 0..512,
                  caller: 0..512, callee: 1..512, firstEdge: 1..65535) -> 1..512 {
    uses [];
    requires caller != callee && scanCell[0] == 0 && callerCell[0] == 0;
    updates scanCell[0] = firstEdge;
    updates callerCell[0] = caller;
    ensures result == callee;
}
proc startVisit implements StartVisit {
    [scanCell,firstEdge] scanCell[0] = firstEdge;
    [callerCell,caller] callerCell[0] = caller;
    [callee] return callee;
}

// Every nonempty list has a trailing zero, including the last list.
intent AdvanceVisit(scanCell[1]: 1..65535) -> 1..65534 {
    uses [];
    requires scanCell[0] < 65535;
    updates scanCell[0] = scanCell[0] + 1;
    ensures result == scanCell[0];
}
proc advanceVisit implements AdvanceVisit {
    [scanCell] var priorEdge: 1..65534 = scanCell[0];
    [scanCell,priorEdge] scanCell[0] = priorEdge + 1;
    [priorEdge] return priorEdge;
}

intent FinishVisit(scanCell[1]: -1..65535, callerCell[1]: 0..512,
                   orderCell[1]: 0..512, totalCell[1]: 0..512, current: 1..512) -> 0..512 {
    uses [];
    requires scanCell[0] > 0 && callerCell[0] != current && orderCell[0] == 0 && totalCell[0] < 512;
    updates scanCell[0] = -1;
    updates callerCell[0] = 0;
    updates orderCell[0] = current;
    updates totalCell[0] = totalCell[0] + 1;
    ensures result == callerCell[0];
}
proc finishVisit implements FinishVisit {
    [callerCell] var resumeAt: 0..512 = callerCell[0];
    [scanCell] scanCell[0] = -1;
    [callerCell] callerCell[0] = 0;
    [orderCell,current] orderCell[0] = current;
    [totalCell] totalCell[0] = totalCell[0] + 1;
    [resumeAt] return resumeAt;
}

// Borrow just the visited flag and the next queue slot. Each of the
// 512 functions may be enqueued once, including the initial entry.
intent PushEffect(seenCell[1]: 0..1, queueSlot[1]: 0..512,
                  tail: 0..511, callee: 1..512) -> 1..512 {
    uses [];
    requires seenCell[0] == 0;
    updates seenCell[0] = 1;
    updates queueSlot[0] = callee;
    ensures result == tail + 1;
}
proc pushEffect implements PushEffect {
    [seenCell] seenCell[0] = 1;
    [queueSlot,callee] queueSlot[0] = callee;
    [tail] return tail + 1;
}

// A rejected charge leaves the counter at its last valid value. Fresh
// proof work, interpreter steps and restored proofs use the same bound.
intent ChargeSteps(meter[1]: 0..1000000, cost: 0..1000000) -> 0..1 {
    uses [RemainingSteps];
    updates meter[0] = meter[0] + cost <= 1000000 ? meter[0] + cost : meter[0];
    ensures result == (meter[0] + cost <= 1000000 ? 1 : 0);
}
proc chargeSteps implements ChargeSteps {
    [withinBudget,meter,cost] var accepted = withinBudget(meter[0],cost);
    [accepted,meter,cost] meter[0] = accepted == 1 ? meter[0] + cost : meter[0];
    [accepted] return accepted;
}

// The radix exceeds the full step budget by one. A proof records only
// its own cost, independent of the order of unrelated functions.
intent PackProof(totalPaths: 1..1024, start: 0..1000000, end: 0..1000000) -> 1000001..1025001024 {
    uses [];
    requires end >= start;
    ensures result == totalPaths * 1000001 + (end - start) &&
            result / 1000001 == totalPaths && result % 1000001 == end - start;
}
fn packProof implements PackProof {
    return [totalPaths,start,end] = totalPaths * 1000001 + (end - start);
}

// Only the terminal edge completes an import scan. A missed interface
// (including an unvisited producer) or a mismatched binding stops it.
intent NextImport(position: 1..65535, requested: 0..65535, binding: 0..512,
                  registered: 0..65535, matched: 0..1) -> -1..65535 {
    uses [];
    ensures result == (requested == 0 && binding == 0 ? 0 :
        requested != 0 && position < 65535 && binding != 0 &&
        requested == registered && matched == 1 ? position + 1 : -1);
}
proc nextImport implements NextImport {
    [requested] if (requested == 0) { [binding] return binding == 0 ? 0 : -1; }
    [matched,binding,registered,requested] if (matched == 0 || binding == 0 || registered != requested) { [] return -1; }
    [position] return position == 65535 ? -1 : position + 1;
}

// Returning 0 requests a fresh proof. Only a valid hit consumes its
// recorded cost. A hit over budget returns -1 without charging it.
// Callers see this function's interface even if its body needs a proof.
intent RestoreProof(savedPaths[1]: 0..1024, budget[1]: 0..1000000, hits[1]: 0..512,
                    published[1]: 0..1, own: 0..1, imports: -1..0, packed: 0..1025001024) -> -1..1 {
    uses [Reuse,RemainingSteps];
    requires savedPaths[0] == 0 && hits[0] < 512 && published[0] == 0 &&
        (packed == 0 || packed >= 1000001);
    updates savedPaths[0] = packed != 0 && own == 1 && imports == 0 && budget[0] + packed % 1000001 <= 1000000 ?
        packed / 1000001 : 0;
    updates budget[0] = packed != 0 && own == 1 && imports == 0 && budget[0] + packed % 1000001 <= 1000000 ?
        budget[0] + packed % 1000001 : budget[0];
    updates hits[0] = packed != 0 && own == 1 && imports == 0 && budget[0] + packed % 1000001 <= 1000000 ?
        hits[0] + 1 : hits[0];
    updates published[0] = own == 1 && (packed == 0 || imports != 0 ||
        budget[0] + packed % 1000001 <= 1000000) ? 1 : 0;
    ensures result == (packed == 0 || own == 0 || imports != 0 ? 0 :
        budget[0] + packed % 1000001 <= 1000000 ? 1 : -1);
}
proc restoreProof implements RestoreProof {
    [canReuse,packed,own,imports] var eligible = canReuse(packed != 0 ? 1 : 0,own,imports == 0 ? 1 : 0);
    [packed] var cost: 0..1000000 = packed % 1000001;
    [eligible,withinBudget,budget,cost] var accepted = eligible == 1 ? withinBudget(budget[0],cost) : 0;
    [accepted,savedPaths,packed] savedPaths[0] = accepted == 1 ? packed / 1000001 : 0;
    [accepted,budget,cost] budget[0] = accepted == 1 ? budget[0] + cost : budget[0];
    [accepted,hits] hits[0] = accepted == 1 ? hits[0] + 1 : hits[0];
    [published,eligible,accepted,own] published[0] = eligible == 1 && accepted == 0 ? 0 : own;
    [savedPaths,cost,packed,accepted] assert accepted == 0 || savedPaths[0] * 1000001 + cost == packed;
    [eligible,accepted] return eligible == 0 ? 0 : accepted == 1 ? 1 : -1;
}

intent SourceFile(position: 0..129048577) -> 0..64 {
    uses [];
    ensures result == position / 2000000;
}
fn sourceFile implements SourceFile {
    return [position] = position / 2000000;
}

intent SourceLine(position: 0..129048577) -> 0..1999999 {
    uses [];
    ensures result == position % 2000000;
}
fn sourceLine implements SourceLine {
    return [position] = position % 2000000;
}

// A 1 MiB member contributes at most 1048576 newlines. Prove that
// decoding every valid location recovers the original file and line.
intent SourcePosition(file: 0..64, lineIndex: 1..1048577) -> 1..129048577 {
    uses [SourceBase,SourceFile,SourceLine];
    ensures result == file * 2000000 + lineIndex &&
        result / 2000000 == file && result % 2000000 == lineIndex;
}
proc sourcePosition implements SourcePosition {
    [sourceBase,file,lineIndex] var encoded: 1..129048577 = sourceBase(file) + lineIndex;
    [sourceFile,encoded,file] assert sourceFile(encoded) == file;
    [sourceLine,encoded,lineIndex] assert sourceLine(encoded) == lineIndex;
    [encoded] return encoded;
}

// A token is a location, a kind (including EOF), and an interned
// spelling. The low 16 bits select the spelling. The next three bits
// distinguish empty strings (kind 3, spelling 0) from file ends.
intent TokenHeader(position: 1..129048577, category: 0..4) -> 8..1032388620 {
    uses [];
    ensures result == position * 8 + category &&
        result / 8 == position && result % 8 == category;
}
fn tokenHeader implements TokenHeader {
    return [position,category] = 8 * position + category;
}
intent PackToken<i64>(header: 8..1032388620, spelling: 0..65535) -> 524288..67658620665855 {
    uses [];
    ensures result == header * 65536 + spelling &&
        result % 65536 == spelling && result / 65536 == header;
}
fn packToken implements PackToken {
    return [header,spelling] = header * 65536 + spelling;
}
intent TokenText<i64>(word: 524288..67658620665855) -> 0..65535 {
    uses [];
    ensures result == word % 65536;
}
fn tokenText implements TokenText {
    return [word] = word % 65536;
}
intent TokenKind<i64>(word: 524288..67658620665855) -> 0..7 {
    uses [];
    ensures result == (word / 65536) % 8;
}
fn tokenKind implements TokenKind {
    return [word] = word / 65536 % 8;
}
intent TokenPosition<i64>(word: 524288..67658620665855) -> 1..129048577 {
    uses [];
    ensures result == word / 65536 / 8;
}
fn tokenPosition implements TokenPosition {
    return [word] = word / 65536 / 8;
}

// Check the actual readers, not just the two independent multiplications.
// Both ordinary tokens and the EOF sentinel go through this contract.
intent EncodeToken<i64>(position: 1..129048577, category: 0..4,
                        spelling: 0..65535) -> 524288..67658620665855 {
    uses [TokenHeader,PackToken,TokenPosition,TokenKind,TokenText];
    ensures result == (position * 8 + category) * 65536 + spelling &&
            result / 65536 / 8 == position && (result / 65536) % 8 == category &&
            result % 65536 == spelling;
}
proc encodeToken implements EncodeToken {
    [packToken,tokenHeader,position,category,spelling] var word = packToken(tokenHeader(position,category),spelling);
    [tokenPosition,word,position] assert tokenPosition(word) == position;
    [tokenKind,word,category] assert tokenKind(word) == category;
    [tokenText,word,spelling] assert tokenText(word) == spelling;
    [word] return word;
}

// The parser holds one current token. Lookahead stops at this member's
// sentinel, including the final slot in the physical table.
intent NextToken<i64>(position[1]: 0..1048575, current[1]: 524288..67658620665855) -> 0..1048575 {
    uses [TokenKind];
    ensures result == ((current[0] / 65536) % 8 == 0 || position[0] == 1048575 ?
                       position[0] : position[0] + 1);
}
proc nextToken implements NextToken {
    [tokenKind,current] if (tokenKind(current[0]) == 0) { [position] return position[0]; }
    [position] if (position[0] == 1048575) { [position] return position[0]; }
    [position] return position[0] + 1;
}

// Initially the current slot is zero. On a pop, the result must describe
// the word before the cursor moves, including a quoted empty string.
intent SetToken<i64>(position[1]: 0..1048575, current[1]: 0..67658620665855,
                    index: 0..1048575, word: 524288..67658620665855) -> 0..65535 {
    uses [];
    updates position[0] = index;
    updates current[0] = word;
    ensures result == current[0] % 65536;
}
proc setToken implements SetToken {
    [current] var previous: 0..65535 = current[0] % 65536;
    [position,index] position[0] = index;
    [current,word] current[0] = word;
    [previous] return previous;
}

intent Row<i64>(current[1]: 524288..67658620665855) -> 1..129048577 {
    uses [TokenPosition];
    ensures result == current[0] / 65536 / 8;
}
proc row implements Row {
    [tokenPosition,current] return tokenPosition(current[0]);
}

// Quoted strings are never syntax, even if their spelling is a keyword.
intent Peek<i64>(current[1]: 524288..67658620665855, marker: 1..65535) -> 0..65535 {
    uses [TokenKind,TokenText];
    ensures result == ((current[0] / 65536) % 8 == 3 ? marker : current[0] % 65536);
}
proc peek implements Peek {
    [tokenKind,current] if (tokenKind(current[0]) == 3) { [marker] return marker; }
    [tokenText,current] return tokenText(current[0]);
}
