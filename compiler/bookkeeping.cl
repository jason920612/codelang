// Pass 0 reads without clearing. Pass 1 reports the write bit and clears.
// Pass 2 discards both bits from a filtered site without emitting an ID.
intent TakeAccess(modeCell[1]: 0..3, writing: 0..2) -> 0..1 {
    uses [];
    updates modeCell[0] = writing == 0 ? modeCell[0] : 0;
    ensures result == (writing == 0 ? modeCell[0] % 2 : writing == 1 ? modeCell[0] / 2 : 0);
}
proc takeAccess implements TakeAccess {
    [modeCell] var bits: 0..3 = modeCell[0];
    [modeCell,writing,bits] modeCell[0] = writing == 0 ? bits : 0;
    [writing,bits] return writing == 2 ? 0 : writing == 0 ? bits % 2 : bits / 2;
}

// The first two lists show direct accesses. A reachable report adds
// builtins and exemptions. A diagnostic lists exemptions and relations.
intent ReportLimit(entry: -1..1408) -> 2..6 {
    uses [];
    ensures result == (entry == -1 ? 6 : entry == 0 ? 2 : 4);
}
fn reportLimit implements ReportLimit {
    return [entry] = entry > 0 ? 4 : entry == 0 ? 2 : 6;
}

intent ReportSize(section: 0..5, buffers: 0..512, builtins: 0..21, definitions: 0..1408) -> 0..1408 {
    uses [];
    ensures result == (section < 2 ? buffers : section == 2 ? builtins : definitions);
}
fn reportSize implements ReportSize {
    return [section,buffers,builtins,definitions] = section > 2 ? definitions : section == 2 ? builtins : buffers;
}

intent AccessPrefix<i64>(digits: string, entry: -1..1408, section: 0..5, total: 0..1408) -> string {
    uses [];
    requires digits == "0123456789" && (entry == -1 ? section >= 4 : entry == 0 ? section < 2 : section < 4);
    ensures result == (section == 5 ? "" : section == 4 ?
        "{\"ok\":true,\"contracted\":" + (digits[1:1+total/1000] + digits[total/100%10:total/100%10+(total+1900)/2000] +
        digits[total/10%10:total/10%10+(total+1990)/2000] + digits[total%10:total%10+1]) + ",\"exemptions\":[" :
        section == 3 ? "],\"exemptions\":[" : section == 2 ? "],\"builtins\":[" :
        section == 1 ? "],\"writes\":[" : entry > 0 ? ",\"reachableEffects\":{\"reads\":[" : "],\"reads\":[");
}
proc accessPrefix implements AccessPrefix {
    [section] if (section == 0) {
        [entry] return entry == 0 ? "],\"reads\":[" : ",\"reachableEffects\":{\"reads\":[";
    }
    [section] if (section == 1) { [] return "],\"writes\":["; }
    [section] if (section == 2) { [] return "],\"builtins\":["; }
    [section] if (section == 3) { [] return "],\"exemptions\":["; }
    [section] if (section == 4) {
        [digits,total] return "{\"ok\":true,\"contracted\":" + (digits[1:1+total/1000] + digits[total/100%10:total/100%10+(total+1900)/2000] + digits[total/10%10:total/10%10+(total+1990)/2000] + digits[total%10:total%10+1]) + ",\"exemptions\":[";
    }
    [] return "";
}

// Only writing the second list consumes a buffer's access flags.
// Other lists use the empty slot zero and must leave it empty.
intent ReportMember(section: 0..5, modeCell[1]: 0..3, active: 0..1, definition: 1..1408,
                    contractsEnd: 0..1408, optedOut: 0..1, multiple: 0..1) -> 0..1 {
    uses [TakeAccess,StrictViolation];
    requires section < 2 || modeCell[0] == 0;
    updates modeCell[0] = section == 1 ? 0 : modeCell[0];
    ensures result == (section == 0 ? modeCell[0] % 2 : section == 1 ? modeCell[0] / 2 :
        section == 2 ? 1 : definition > contractsEnd || optedOut == 1 ?
        (section == 4 ? 1 : section == 3 ? active : 0) : section == 5 ? multiple : 0);
}
proc reportMember implements ReportMember {
    [takeAccess,modeCell,section] var bit = takeAccess(modeCell,section == 1 ? 1 : 0);
    [section] if (section < 2) { [bit] return bit; }
    [section] if (section == 2) { [] return 1; }
    [strictViolation,definition,contractsEnd,optedOut,multiple] var fault =
        strictViolation(definition,contractsEnd,optedOut,multiple);
    [section] if (section == 5) { [fault] return fault == 2 ? 1 : 0; }
    [fault,section,active] return fault == 1 && (section == 4 || active == 1) ? 1 : 0;
}

// No relations key is emitted when the list is empty.
intent ReportLabel(name: string, found: 0..1, section: 0..5) -> string {
    uses [ArgumentLabel];
    requires #name > 0 && #name <= 63;
    ensures result == (found == 1 ? ",\"" : section == 5 ? "],\"relations\":[\"" : "\"") + name + "\"";
}
proc reportLabel implements ReportLabel {
    [section,found] if (section == 5 && found == 0) {
        [name] return "],\"relations\":[\"" + name + "\"";
    }
    [argumentLabel,name,found] return argumentLabel(name,found,0,1);
}

// A function is unseen (0), scanning its next declared edge (positive),
// or already scheduled (-1). A root has no parent.
intent StartVisit(scanCell[1]: -1..65535, callerCell[1]: 0..1408,
                  caller: 0..1408, callee: 1..1408, firstEdge: 1..65535) -> 1..1408 {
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

// A scheduled edge must resolve in both directions to the same intent.
// The last cell is always a terminator, so a real edge can advance once.
intent AdvanceVisit(scanCell[1]: 1..65535, declared: 1..65535, binding: 0..1408,
                    mappedIntent: 0..1408, mappedName: 0..65535, callee: 0..1408) -> 0..1408 {
    uses [];
    requires scanCell[0] < 65535;
    updates scanCell[0] = scanCell[0] + 1;
    ensures result == (binding != 0 && mappedIntent == binding && mappedName == declared ? callee : 0);
}
proc advanceVisit implements AdvanceVisit {
    [scanCell] var priorEdge: 1..65534 = scanCell[0];
    [scanCell,priorEdge] scanCell[0] = priorEdge + 1;
    [binding,mappedIntent] if (binding == 0 || binding != mappedIntent) { [] return 0; }
    [mappedName,declared,callee] return mappedName == declared ? callee : 0;
}

// Only one callee frame is active at a time. An already scheduled
// child contributes its final peak just like a newly completed child.
// The root has no caller and must leave slot zero unchanged.
intent IncludePeak(caller: 0..1408, prior: 0..1048576 @Cells, calleePeak: 0..1048576 @Cells) -> 0..1048576 @Cells {
    uses [];
    ensures result == (caller != 0 && calleePeak > prior ? calleePeak : prior);
}
fn includePeak implements IncludePeak {
    return [caller,prior,calleePeak] = caller == 0 || prior >= calleePeak ? prior : calleePeak;
}

// Before publishing the next function, at most 1023 completed frames
// can contribute to a nested peak. Each frame has at most 1024 cells.
intent FinishVisit(scanCell[1]: -1..65535, callerCell[1]: 0..1408,
                   orderCell[1]: 0..1408, totalCell[1]: 0..1408, current: 1..1408,
                   ownPeak[1]: 0..1048576 @Cells, parentPeak[1]: 0..1048576 @Cells,
                   localSize: 0..1024 @Cells) -> 0..1408 {
    uses [IncludePeak];
    requires scanCell[0] > 0 && callerCell[0] != current && orderCell[0] == 0 && totalCell[0] < 1408 &&
        ownPeak[0] <= 1047552;
    updates scanCell[0] = -1;
    updates callerCell[0] = 0;
    updates orderCell[0] = current;
    updates totalCell[0] = totalCell[0] + 1;
    updates ownPeak[0] = ownPeak[0] + localSize;
    updates parentPeak[0] = callerCell[0] == 0 || parentPeak[0] >= ownPeak[0] + localSize ?
        parentPeak[0] : ownPeak[0] + localSize;
    ensures result == callerCell[0];
}
proc finishVisit implements FinishVisit {
    [callerCell] var resumeAt: 0..1408 = callerCell[0];
    [scanCell] scanCell[0] = -1;
    [callerCell] callerCell[0] = 0;
    [orderCell,current] orderCell[0] = current;
    [totalCell] totalCell[0] = totalCell[0] + 1;
    [ownPeak,localSize] ownPeak[0] = ownPeak[0] + localSize;
    [parentPeak,includePeak,resumeAt,ownPeak] parentPeak[0] = includePeak(resumeAt,parentPeak[0],ownPeak[0]);
    [resumeAt] return resumeAt;
}

// Contracted callers declare intent names, raw callers declare names
// directly. An intent must resolve to an implementation even if its
// spelling also names a different function or a buffer.
intent CalledFunction(ownerSpec: 0..1408, bound: 0..1408, named: 0..1408) -> 0..1408 {
    uses [];
    requires ownerSpec == 0 || bound > 0;
    ensures result == (ownerSpec == 0 ? named : bound);
}
fn calledFunction implements CalledFunction {
    return [ownerSpec,bound,named] = ownerSpec > 0 ? bound : named;
}

// pending[1024] is a spare slot. A back edge at full capacity
// still checks the visited flag and leaves the spare slot empty.
intent PushEffect(seenCell[1]: 0..1, queueSlot[1]: 0..1408,
                  tail: 0..1408, callee: 1..1408) -> 1..1408 {
    uses [];
    requires queueSlot[0] == 0 && (seenCell[0] == 0 ? tail < 1408 : tail > 0);
    updates seenCell[0] = 1;
    updates queueSlot[0] = seenCell[0] == 0 ? callee : 0;
    ensures result == (seenCell[0] == 0 ? tail + 1 : tail);
}
proc pushEffect implements PushEffect {
    [seenCell] var prior: 0..1 = seenCell[0];
    [seenCell] seenCell[0] = 1;
    [queueSlot,callee,prior] queueSlot[0] = prior == 1 ? 0 : callee;
    [tail,prior] return prior == 1 ? tail : tail + 1;
}

// Raw procedures follow all contracted definitions. A contracted
// function can opt out independently. A closure selects only its members.
intent IsExempt(selected: 0..1, definition: 1..1408, contractsEnd: 0..1408, optedOut: 0..1) -> 0..1 {
    uses [];
    ensures result == (selected == 1 && (definition > contractsEnd || optedOut == 1) ? 1 : 0);
}
fn isExempt implements IsExempt {
    return [selected,definition,contractsEnd,optedOut] = definition <= contractsEnd && optedOut == 0 ? 0 : selected;
}

// The first error for a definition wins. A raw or opted-out body
// takes priority over a non-unique contract on the same definition.
intent StrictViolation(definition: 1..1408, contractsEnd: 0..1408, optedOut: 0..1, multiple: 0..1) -> 0..2 {
    uses [IsExempt];
    ensures result == (definition > contractsEnd || optedOut == 1 ? 1 : multiple == 1 ? 2 : 0);
}
proc strictViolation implements StrictViolation {
    [isExempt,definition,contractsEnd,optedOut] if (isExempt(1,definition,contractsEnd,optedOut) == 1) { [] return 1; }
    [multiple] return multiple == 0 ? 0 : 2;
}

// Check project contracts and effects before explicit requirements.
// Preview only skips the project's pair. Identical paths of the same
// kind are checked once, at the explicit requirement's position.
intent BaselinePath(position: 0..3, previewing: 0..1, declared[2]: 0..65535,
                    requested: 0..65535, requestedEffects: 0..65535) -> 0..65535 {
    uses [];
    ensures result == (position == 2 ? requested : position == 3 ? requestedEffects : previewing == 1 ? 0 :
        position == 0 ? (declared[0] == requested ? 0 : declared[0]) :
        (declared[1] == requestedEffects ? 0 : declared[1]));
}
proc baselinePath implements BaselinePath {
    [position,requested,requestedEffects] var extra = position == 0 || position == 2 ? requested : requestedEffects;
    [position] if (position >= 2) { [extra] return extra; }
    [previewing,declared,position,extra] if (previewing == 1 || declared[position] == extra) { [] return 0; }
    [declared,position] return declared[position];
}

// A rejected charge leaves the counter at its last valid value. Fresh
// proof work, interpreter steps and restored proofs use the same bound.
intent ChargeSteps(meter[1]: 0..10000000, cost: 0..10000000) -> 0..1 {
    uses [RemainingSteps];
    updates meter[0] = meter[0] + cost <= 10000000 ? meter[0] + cost : meter[0];
    ensures result == (meter[0] + cost <= 10000000 ? 1 : 0);
}
proc chargeSteps implements ChargeSteps {
    [withinBudget,meter,cost] var accepted = withinBudget(meter[0],cost);
    [accepted,meter,cost] meter[0] = accepted == 1 ? meter[0] + cost : meter[0];
    [accepted] return accepted;
}

// The radix exceeds the full step budget by one. A proof records only
// its own cost, independent of the order of unrelated functions.
intent PackProof<i64>(totalPaths: 1..1024, start: 0..10000000, end: 0..10000000) -> 10000001..10250001024 {
    uses [];
    requires end >= start;
    ensures result == totalPaths * 10000001 + (end - start) &&
            result / 10000001 == totalPaths && result % 10000001 == end - start;
}
fn packProof implements PackProof {
    return [totalPaths,start,end] = totalPaths * 10000001 + (end - start);
}

// Only the terminal edge completes an import scan. A missed interface
// (including an unvisited producer) or a mismatched binding stops it.
intent NextImport(position: 1..65535, requested: 0..65535, binding: 0..1408,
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
intent RestoreProof<i64>(savedPaths[1]: 0..1024, budget[1]: 0..10000000, hits[1]: 0..1408,
                    published[1]: 0..1, own: 0..1, imports: -1..0, packed: 0..10250001024) -> -1..1 {
    uses [Reuse,RemainingSteps];
    requires savedPaths[0] == 0 && hits[0] < 1408 && published[0] == 0 &&
        (packed == 0 || packed >= 10000001);
    updates savedPaths[0] = packed != 0 && own == 1 && imports == 0 && budget[0] + packed % 10000001 <= 10000000 ?
        packed / 10000001 : 0;
    updates budget[0] = packed != 0 && own == 1 && imports == 0 && budget[0] + packed % 10000001 <= 10000000 ?
        budget[0] + packed % 10000001 : budget[0];
    updates hits[0] = packed != 0 && own == 1 && imports == 0 && budget[0] + packed % 10000001 <= 10000000 ?
        hits[0] + 1 : hits[0];
    updates published[0] = own == 1 && (packed == 0 || imports != 0 ||
        budget[0] + packed % 10000001 <= 10000000) ? 1 : 0;
    ensures result == (packed == 0 || own == 0 || imports != 0 ? 0 :
        budget[0] + packed % 10000001 <= 10000000 ? 1 : -1);
}
proc restoreProof implements RestoreProof {
    [canReuse,packed,own,imports] var eligible = canReuse(packed != 0 ? 1 : 0,own,imports == 0 ? 1 : 0);
    [packed] var cost: 0..10000000 = packed % 10000001;
    [eligible,withinBudget,budget,cost] var accepted = eligible == 1 ? withinBudget(budget[0],cost) : 0;
    [accepted,savedPaths,packed] savedPaths[0] = accepted == 1 ? packed / 10000001 : 0;
    [accepted,budget,cost] budget[0] = accepted == 1 ? budget[0] + cost : budget[0];
    [accepted,hits] hits[0] = accepted == 1 ? hits[0] + 1 : hits[0];
    [published,eligible,accepted,own] published[0] = eligible == 1 && accepted == 0 ? 0 : own;
    [savedPaths,cost,packed,accepted] assert accepted == 0 || savedPaths[0] * 10000001 + cost == packed;
    [eligible,accepted] return eligible == 0 ? 0 : accepted == 1 ? 1 : -1;
    proof { split packed at 10000001; }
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

// Named lengths and the string type must be identifiers in source and
// quoted words in a graph. Zero accepts any spelling of that kind.
intent TypeToken<i64>(current[1]: 524288..67658620665855, json: 0..1, keyword: 0..65535) -> 0..1 {
    uses [TokenKind,TokenText];
    ensures result == ((current[0] / 65536) % 8 == (json == 1 ? 3 : 1) &&
        (keyword == 0 || current[0] % 65536 == keyword) ? 1 : 0);
}
proc typeToken implements TypeToken {
    [tokenKind,current,json] if (tokenKind(current[0]) != (json == 1 ? 3 : 1)) { [] return 0; }
    [keyword,tokenText,current] return keyword == 0 || tokenText(current[0]) == keyword ? 1 : 0;
}

// A failed name scan returns its diagnostic without consuming input.
// Nonpositive requests take the original spelling, including empty text.
// A syntax probe returns zero on mismatch. EOF prevents an advance.
intent Pop<i64>(position[1]: 0..1048575, current[1]: 524288..67658620665855,
                following: 524288..67658620665855, expected: -2..65535, scan: -5..-1) -> -5..65535 {
    uses [NextToken,TokenKind,TokenText];
    updates position[0] = (scan < -1 || (current[0] / 65536) % 8 == 0 || position[0] == 1048575 ||
        expected > 0 && ((current[0] / 65536) % 8 == 3 || current[0] % 65536 != expected)) ?
        position[0] : position[0] + 1;
    updates current[0] = (scan < -1 || (current[0] / 65536) % 8 == 0 || position[0] == 1048575 ||
        expected > 0 && ((current[0] / 65536) % 8 == 3 || current[0] % 65536 != expected)) ?
        current[0] : following;
    ensures result == (scan < -1 ? scan :
        expected > 0 && ((current[0] / 65536) % 8 == 3 || current[0] % 65536 != expected) ? 0 :
        (current[0] / 65536) % 8 == 0 || position[0] == 1048575 ? -1 :
        expected <= 0 ? current[0] % 65536 : 1);
}
proc pop implements Pop {
    [scan] if (scan < -1) {
        [position] position[0] = position[0];
        [current] current[0] = current[0];
        [scan] return scan;
    }
    [tokenText,current] var prior: 0..65535 = tokenText(current[0]);
    [expected,tokenKind,current,prior] var matched: 0..1 =
        expected <= 0 || tokenKind(current[0]) != 3 && prior == expected ? 1 : 0;
    [nextToken,position,current] var next: 0..1048575 = nextToken(position,current);
    [matched,next,position] var moved: 0..1 = matched == 1 && next != position[0] ? 1 : 0;
    [position,moved,next] position[0] = moved == 1 ? next : position[0];
    [current,moved,following] current[0] = moved == 1 ? following : current[0];
    [matched] if (matched == 0) { [] return 0; }
    [moved] if (moved == 0) { [] return -1; }
    [expected,prior] return expected <= 0 ? prior : 1;
}

// A typed declaration publishes all three cells together. A rejected
// interval must not replace any part of the previous declaration.
intent StoreBounds<i64>(lowCell[1]: -9223372036854775808..9223372036854775807,
    highCell[1]: -9223372036854775808..9223372036854775807, unitCell[1]: 0..65535,
    lowValue: -9223372036854775808..9223372036854775807, highValue: -9223372036854775808..9223372036854775807,
    tag: 0..65535, fullWidth: 0..1) -> 0..1 {
    uses [];
    updates lowCell[0] = lowValue <= highValue && (fullWidth == 1 || lowValue >= -2147483648 && highValue <= 2147483647) ? lowValue : lowCell[0];
    updates highCell[0] = lowValue <= highValue && (fullWidth == 1 || lowValue >= -2147483648 && highValue <= 2147483647) ? highValue : highCell[0];
    updates unitCell[0] = lowValue <= highValue && (fullWidth == 1 || lowValue >= -2147483648 && highValue <= 2147483647) ? tag : unitCell[0];
    ensures result == (lowValue <= highValue && (fullWidth == 1 || lowValue >= -2147483648 && highValue <= 2147483647) ? 1 : 0);
}
proc storeBounds implements StoreBounds {
    [lowValue,highValue,fullWidth] var valid: 0..1 =
        lowValue > highValue || fullWidth == 0 && (lowValue < -2147483648 || highValue > 2147483647) ? 0 : 1;
    [lowCell,valid,lowValue] lowCell[0] = valid == 1 ? lowValue : lowCell[0];
    [highCell,valid,highValue] highCell[0] = valid == 1 ? highValue : highCell[0];
    [unitCell,valid,tag] unitCell[0] = valid == 1 ? tag : unitCell[0];
    [valid] return valid;
}

// Only scan a quoted member after checking its full extension. Zero
// denotes failure. A valid relative name is longer than the suffix.
intent MemberLength(name: string, baseline: 0..1) -> 0..4096 {
    uses [];
    ensures result == (baseline == 1 ?
        (#name > 5 && name[#name-5:#name] == ".json" ? #name : 0) :
        (#name > 3 && name[#name-3:#name] == ".cl" ? #name : 0));
}
proc memberLength implements MemberLength {
    [baseline] if (baseline == 0) {
        [name] if (#name <= 3) { [] return 0; }
        [name] return name[#name-3:#name] != ".cl" ? 0 : #name;
    }
    [name] if (#name <= 5) { [] return 0; }
    [name] return name[#name-5:#name] != ".json" ? 0 : #name;
}

// 1 starts a component, 0 continues it, -1 rejects the whole name.
intent MemberStep(first: 0..1, c: 0..255) -> -1..1 {
    uses [];
    ensures result == (c < 32 || c == 58 || c == 92 ||
        first == 1 && (c == 46 || c == 47) ? -1 : c == 47 ? 1 : 0);
}
proc memberStep implements MemberStep {
    [c] if (c == 47) { [first] return first == 0 ? 1 : -1; }
    [c] if (c <= 31 || c == 92 || c == 58) { [] return -1; }
    [first,c] return first == 1 && c == 46 ? -1 : 0;
}

// Select only an input slot of this implementation. A missing request
// returns -1, an unresolved or out-of-scope parameter returns -2.
intent BeginProof(initial[1]: 0..10000000, active[1]: 0..1, found[1]: -1..1,
                  used: 0..10000000, width: 0..1, requested: 0..65535,
                  position: -1..63, params: 0..8) -> -2..7 {
    uses [];
    updates initial[0] = used;
    updates active[0] = width;
    updates found[0] = 0;
    ensures result == (requested == 0 ? -1 :
        position < 0 || position >= params ? -2 : position);
}
proc beginProof implements BeginProof {
    [initial,used] initial[0] = used;
    [active,width] active[0] = width;
    [found] found[0] = 0;
    [requested] if (requested == 0) { [] return -1; }
    [position,params] if (position >= params) { [] return -2; }
    [position] return position < 0 ? -2 : position;
}

// Copy the entire parameter frame, including unused slots. No earlier
// split can narrow the starting interval of a different function.
intent LoadDomain<i64>(lowCell[8]: -9223372036854775808..9223372036854775807,
                       highCell[8]: -9223372036854775808..9223372036854775807,
                       lowInput[8]: -9223372036854775808..9223372036854775807,
                       highInput[8]: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    updates lowCell[0] = lowInput[0];
    updates lowCell[1] = lowInput[1];
    updates lowCell[2] = lowInput[2];
    updates lowCell[3] = lowInput[3];
    updates lowCell[4] = lowInput[4];
    updates lowCell[5] = lowInput[5];
    updates lowCell[6] = lowInput[6];
    updates lowCell[7] = lowInput[7];
    updates highCell[0] = highInput[0];
    updates highCell[1] = highInput[1];
    updates highCell[2] = highInput[2];
    updates highCell[3] = highInput[3];
    updates highCell[4] = highInput[4];
    updates highCell[5] = highInput[5];
    updates highCell[6] = highInput[6];
    updates highCell[7] = highInput[7];
    ensures result == 0;
}
proc loadDomain implements LoadDomain {
    [lowCell,lowInput] lowCell[0] = lowInput[0];
    [lowCell,lowInput] lowCell[1] = lowInput[1];
    [lowCell,lowInput] lowCell[2] = lowInput[2];
    [lowCell,lowInput] lowCell[3] = lowInput[3];
    [lowCell,lowInput] lowCell[4] = lowInput[4];
    [lowCell,lowInput] lowCell[5] = lowInput[5];
    [lowCell,lowInput] lowCell[6] = lowInput[6];
    [lowCell,lowInput] lowCell[7] = lowInput[7];
    [highCell,highInput] highCell[0] = highInput[0];
    [highCell,highInput] highCell[1] = highInput[1];
    [highCell,highInput] highCell[2] = highInput[2];
    [highCell,highInput] highCell[3] = highInput[3];
    [highCell,highInput] highCell[4] = highInput[4];
    [highCell,highInput] highCell[5] = highInput[5];
    [highCell,highInput] highCell[6] = highInput[6];
    [highCell,highInput] highCell[7] = highInput[7];
    [] return 0;
}

// Only scalars with two nonempty integer intervals may be split.
// Rejection preserves the upper bound even for an i64 minimum cut.
intent FirstBox<i64>(ceiling[1]: -9223372036854775808..9223372036854775807,
                     floor: -9223372036854775808..9223372036854775807,
                     point: -9223372036854775808..9223372036854775807,
                     length: 0..1024) -> 0..1 {
    uses [];
    updates ceiling[0] = length == 0 && floor < point && point <= ceiling[0] ?
        point - 1 : ceiling[0];
    ensures result == (length == 0 && floor < point && point <= ceiling[0] ? 1 : 0);
}
proc firstBox implements FirstBox {
    [ceiling] var original = ceiling[0];
    [length,point,floor,ceiling] var valid = length == 0 && point > floor && point <= ceiling[0] ? 1 : 0;
    [ceiling,point,valid] ceiling[0] = valid == 1 ? point - 1 : ceiling[0];
    // Establish the complete precondition of secondBox and the exact cut.
    [valid,floor,ceiling,original,point] assert valid == 0 ||
        floor <= ceiling[0] && ceiling[0] < original && ceiling[0] + 1 == point;
    [valid] return valid;
}

// The second interval starts exactly one integer after the last input
// of the first. Its other end is the original declared upper bound.
intent SecondBox<i64>(leftCell[1]: -9223372036854775808..9223372036854775807,
                      rightCell[1]: -9223372036854775808..9223372036854775807,
                      original: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    requires leftCell[0] <= rightCell[0] && rightCell[0] < original;
    updates leftCell[0] = rightCell[0] + 1;
    updates rightCell[0] = original;
    ensures result == 0;
}
proc secondBox implements SecondBox {
    [rightCell] var previous = rightCell[0];
    [leftCell,previous] leftCell[0] = previous + 1;
    [rightCell,original] rightCell[0] = original;
    [previous,leftCell,rightCell] assert leftCell[0] - 1 == previous && leftCell[0] <= rightCell[0];
    [] return 0;
}

// Stop the first pass at EOF, a buffer or an unverified procedure.
// A quoted word cannot introduce a source declaration.
intent SourceSection<i64>(current[1]: 524288..67658620665855, following: 524288..67658620665855,
    bufferKey: 1..65535, skipKey: 1..65535, procKey: 1..65535) -> 0..1 {
    uses [TokenKind,TokenText];
    ensures result == ((current[0]/65536)%8 == 3 || current[0]%65536 != 0 &&
        current[0]%65536 != bufferKey && (current[0]%65536 != skipKey || following%65536 != procKey) ? 1 : 0);
}
proc sourceSection implements SourceSection {
    [tokenKind,current] if (tokenKind(current[0]) == 3) { [] return 1; }
    [tokenText,current] var key = tokenText(current[0]);
    [key,bufferKey] if (key == 0 || key == bufferKey) { [] return 0; }
    [key,skipKey,tokenText,following,procKey] return key == skipKey && tokenText(following) == procKey ? 0 : 1;
}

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
intent BodyStop(cursorId: 1..1408, total: 1..1408, following: 0..16383, rowTotal: 0..16383) -> -1408..16384 {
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
    proof { split following at 1; }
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
