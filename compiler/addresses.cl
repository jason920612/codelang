// One cell per nonempty literal occurrence, numbered within its procedure.
// The expression arena bounds the number of allocations in any one body.
intent LiteralSlot(used[1]: 0..131071) -> 0..131070 {
    uses [];
    requires used[0] < 131071;
    updates used[0] = used[0] + 1;
    ensures result == used[0];
}
proc literalSlot implements LiteralSlot {
    [used] var position: 0..131070 = used[0];
    [used,position] used[0] = position + 1;
    [position] return position;
}

// The slice case is bound separately. Calls and eager binary operators
// retain their operands until all siblings have been evaluated.
intent SaveOperands(kind: string, width: 0..8) -> 0..1 {
    uses [];
    ensures result == (kind == "call" || width == 2 && kind != "&&" && kind != "||" && kind != "slice" ? 1 : 0);
}
proc saveOperands implements SaveOperands {
    [kind] if (kind == "call") { [] return 1; }
    [width] if (width != 2) { [] return 0; }
    [kind] return kind == "&&" || kind == "||" || kind == "slice" ? 0 : 1;
}

// Raw target rows hold function IDs up to 1024 for nested calls and
// buffer IDs up to 512 for whole buffers. Only the latter omit a save.
// One past the final slot is legal only when no new slot is needed.
intent AdvanceTemp(priorSlot: 0..64, identifier: 0..1, binding: 0..1408) -> 0..64 {
    uses [];
    requires (identifier == 0 || binding <= 512) &&
        (priorSlot < 64 || identifier == 1 && binding != 0);
    ensures result == (identifier == 1 && binding != 0 ? priorSlot : priorSlot + 1);
}
proc advanceTemp implements AdvanceTemp {
    [identifier,binding] if (identifier == 1 && binding != 0) { [priorSlot] return priorSlot; }
    [priorSlot] return priorSlot + 1;
}

// ScratchPeak counts the child's workspace and the live prefix. Saving
// the child's result can require one more word when it needed no workspace.
// A negative result reports exhaustion before any C is emitted.
intent TempUse(peakWords: 0..71, retained: 0..8) -> -1..64 {
    uses [];
    requires retained <= peakWords + 1;
    ensures result == (peakWords > 64 ? -1 : retained > peakWords ? retained : peakWords);
}
proc tempUse implements TempUse {
    [peakWords,retained] if (peakWords < retained) { [retained] return retained; }
    [peakWords] return peakWords <= 64 ? peakWords : -1;
}

// A whole buffer (window zero) has one legal start only for an exact
// match. A slice uses the same number of starts as cl_index in emitted C.
intent ViewStarts(physical: 1..1048576, window: 0..1024, expected: 1..1024) -> 0..1048576 {
    uses [SliceLimit];
    ensures result == (window == 0 ? (physical == expected ? 1 : 0) :
        window == expected && window <= physical ? physical - window + 1 : 0);
}
proc viewStarts implements ViewStarts {
    [window] if (window == 0) { [physical,expected] return physical == expected ? 1 : 0; }
    [window,expected] if (window != expected) { [] return 0; }
    [sliceLimit,physical,expected] return sliceLimit(physical,expected) + 1;
}

// Eight arguments give at most 28 unordered pairs. The high field
// is the later argument and the low field the earlier one. Code 8
// starts at (0,1). Code 64 is just beyond the last row.
intent NextLoanPair(i:0..6, j:1..7) -> 16..64 {
    uses [];
    requires i < j;
    ensures result==(i+1==j ? (j+1)*8 : j*8+(i+1)) &&
        result>j*8+i && result%8==(i+1==j ? 0 : i+1) && result/8==(i+1==j ? j+1 : j) &&
        result%8<result/8 && result%8+(result/8-j)*j==i+1;
}
proc nextLoanPair implements NextLoanPair {
    [i,j] if (i+1==j) { [j] return (j+1)*8; }
    [i,j] return j*8+(i+1);
}

// Only two array arguments with the same owner and at least one
// writer need separation. A whole view aliases any such peer. Return
// both symbolic start rows only for two valid slices. Scalar arguments
// can contain any value row and must not be decoded as bindings.
intent LoanOffsets(leftWidth:0..1024, rightWidth:0..1024,
    leftWrites:0..16, rightWrites:0..16, left:0..922140383, right:0..922140383) -> -1..1073741823 {
    uses [];
    ensures result==(leftWidth==0 || rightWidth==0 || leftWrites+rightWrites==0 ? 0 :
        left<32736 || right<32736 ? -1 : left/32736!=right/32736 ? 0 :
        left%32736==0 || right%32736==0 ? -1 : (left%32736+32)*32768+(right%32736+32)) &&
        (result<=0 || result/32768==left%32736+32 && result%32768==right%32736+32 &&
        result/32768>=33 && result%32768>=33);
}
proc loanOffsets implements LoanOffsets {
    [leftWidth,rightWidth,leftWrites,rightWrites] if (leftWidth==0 || rightWidth==0 || leftWrites+rightWrites==0) { [] return 0; }
    [left,right] if (left<32736 || right<32736) { [] return -1; }
    [left,right] if (left/32736!=right/32736) { [] return 0; }
    [left] var x=left%32736;
    [right] var y=right%32736;
    [x,y] if (x==0 || y==0) { [] return -1; }
    [x,y] return (x+32)*32768+(y+32);
}

// A forwarded output must preserve both ends of the element range.
// A failed check cannot reserve a borrowed write in the enclosing loop.
intent OutputAccess<i64>(tally[1]:0..131071, descriptor:1..28168, declared:0..16, stateCode:0..3,
        actualLow:-9223372036854775808..9223372036854775807, actualHigh:-9223372036854775808..9223372036854775807,
        formalLow:-9223372036854775808..9223372036854775807, formalHigh:-9223372036854775808..9223372036854775807) -> 0..2 {
    uses [WriteAccess];
    requires tally[0]<131071;
    updates tally[0]=descriptor>=16384 && descriptor<27656 && declared>0 && actualLow==formalLow && actualHigh==formalHigh ?
        tally[0]+1 : tally[0];
    ensures result==((descriptor<16384 ? stateCode!=1 : descriptor<27656 && declared==0) ? 0 :
        actualLow!=formalLow || actualHigh!=formalHigh ? 2 : 1);
}
proc outputAccess implements OutputAccess {
    [] var loan[1]:0..131071=0;
    [requireWrite,loan,descriptor,declared,stateCode] var allowed=requireWrite(loan,descriptor,declared,stateCode);
    [actualLow,actualHigh,formalLow,formalHigh] if (actualLow!=formalLow || actualHigh!=formalHigh) {
        [tally] tally[0]=tally[0];
        [allowed] return allowed*2;
    }
    [tally,loan] tally[0]=tally[0]+loan[0];
    [allowed] return allowed;
    proof { split descriptor at 16384; }
}

// A whole array overlaps every other view of it. Only a pair of
// slices may wait for path facts. Scalar arguments are never loans.
intent WholeConflict<i64>(writer:0..7, other:0..7, width:0..1024, owner:1..28168,
        peer:-9223372036854775808..9223372036854775807, firstKind:string, secondKind:string) -> 0..1 {
    uses [];
    ensures result==(writer!=other && width>0 && owner==peer &&
        (firstKind!="slice" || secondKind!="slice") ? 1 : 0);
}
proc wholeConflict implements WholeConflict {
    [writer,other,width,owner,peer] if (writer==other || width==0 || owner!=peer) { [] return 0; }
    [firstKind,secondKind] return firstKind=="slice" && secondKind=="slice" ? 0 : 1;
}

// A caller can supply at most eight arguments, hence at most 28 pairs.
// Visit pairs in reverse when packing. The lowest bit then describes
// the first pair the emitter visits; dividing by two restores the rest.
intent AppendGuard(saved: 0..134217727, needed: 0..1) -> 0..268435455 {
    uses [];
    ensures result == saved * 2 + needed && result / 2 == saved && result % 2 == needed;
}
fn appendGuard implements AppendGuard {
    return [saved,needed] = saved * 2 + needed;
}

// The emitter reads the mask by expression. The incremental key scans
// statements through the last guarded site. Publish both views together
// and never shorten the scan if declarations are visited out of order.
intent PublishGuards(siteCell[1]: 0..16383, pairCell[1]: 0..268435455,
                     lastCell[1]: 0..16383, site: 1..16383, mask: 0..268435455) -> 0..16383 {
    uses [];
    requires siteCell[0] == 0 && pairCell[0] == 0;
    updates siteCell[0] = mask == 0 ? 0 : site;
    updates pairCell[0] = mask;
    updates lastCell[0] = mask != 0 && site > lastCell[0] ? site : lastCell[0];
    ensures result == (mask == 0 ? 0 : site);
}
proc publishGuards implements PublishGuards {
    [mask,site] var entry: 0..16383 = mask > 0 ? site : 0;
    [entry,siteCell] siteCell[0] = entry;
    [mask,pairCell] pairCell[0] = mask;
    [lastCell,entry] lastCell[0] = entry > lastCell[0] ? entry : lastCell[0];
    [entry] return entry;
}

// -1 rejects visible overlap, 0 needs no guard, 1 requires a runtime check.
intent LoanGuard(firstOwner: 1..512, secondOwner: 1..512, writes: 0..16,
        capacityLimit: 1..1048576, leftWidth: 0..1024, rightWidth: 0..1024,
        left: -1..1048575, right: -1..1048575) -> -1..1 {
    uses [KnownAlias];
    ensures result == (firstOwner != secondOwner || writes == 0 ? 0 :
        leftWidth * rightWidth == 0 ? -1 :
        left == -1 || right == -1 || left + leftWidth > capacityLimit || right + rightWidth > capacityLimit ? 1 :
        left + leftWidth <= right || right + rightWidth <= left ? 0 : -1);
}
proc loanGuard implements LoanGuard {
    [firstOwner,secondOwner,writes] if (firstOwner != secondOwner || writes == 0) { [] return 0; }
    [knownAlias,capacityLimit,leftWidth,rightWidth,left,right] if (
        knownAlias(capacityLimit,leftWidth,rightWidth,left,right) == 1) { [] return -1; }
    [left,right,leftWidth,rightWidth,capacityLimit] return left == -1 || right == -1 ||
        left > capacityLimit - leftWidth || right > capacityLimit - rightWidth ? 1 : 0;
}

// Only literal offsets that could name a cell in some raw buffer
// participate in static overlap checks. All other cases keep cl_index.
intent LiteralOffset<i64>(literal: 0..1, offset: -9223372036854775808..9223372036854775807) -> -1..1048575 {
    uses [];
    ensures result == (literal == 1 && offset >= 0 && offset < 1048576 ? offset : -1);
}
proc literalOffset implements LiteralOffset {
    [literal] if (literal == 0) { [] return -1; }
    [offset] if (offset < 0 || offset > 1048575) { [] return -1; }
    [offset] return offset;
}

// A zero width denotes a whole buffer. Products fit in 1024 squared.
// Only -1 denotes an unknown offset. For two in-bounds slices,
// compare the gap between starts with the width of the earlier slice.
intent KnownAlias(capacityLimit: 1..1048576, leftWidth: 0..1024, rightWidth: 0..1024,
    left: -1..1048575, right: -1..1048575) -> 0..1 {
    uses [];
    ensures result == (leftWidth * rightWidth == 0 ? 1 :
        left == -1 || right == -1 || left + leftWidth > capacityLimit || right + rightWidth > capacityLimit ? 0 :
        left + leftWidth <= right || right + rightWidth <= left ? 0 : 1);
}
proc knownAlias implements KnownAlias {
    [leftWidth,rightWidth] if (leftWidth * rightWidth == 0) { [] return 1; }
    [left,leftWidth,right,rightWidth,capacityLimit] if (left == -1 || right == -1 ||
        left + leftWidth > capacityLimit || right + rightWidth > capacityLimit) { [] return 0; }
    [left,leftWidth,right,rightWidth] return right - left >= leftWidth || left - right >= rightWidth ? 0 : 1;
}

// A nonzero origin identifies an immutable scalar value for the duration
// of argument evaluation. Recover only id, id +/- k and k + id. The
// caller supplies -1 for nonliteral or unsupported constant operands.
intent LoanShift(originCell[1]: 0..65535, direct: 0..65535, signOp: -1..1,
                 firstKey: 0..65535, secondKey: 0..65535,
                 left: -1..1048575, right: -1..1048575) -> -1048575..1048575 {
    uses [];
    updates originCell[0] = direct != 0 ? direct :
        signOp != 0 && firstKey != 0 && right >= 0 ? firstKey :
        signOp == 1 && secondKey != 0 && left >= 0 ? secondKey : 0;
    ensures result == (direct != 0 ? 0 :
        signOp != 0 && firstKey != 0 && right >= 0 ? (signOp == 1 ? right : -right) :
        signOp == 1 && secondKey != 0 && left >= 0 ? left : 0);
}
proc loanShift implements LoanShift {
    [direct] var key: 0..65535 = direct;
    [] var amount: -1048575..1048575 = 0;
    [direct,signOp] if (direct == 0 && signOp != 0) {
        [firstKey,right] if (firstKey > 0 && right != -1) {
            [firstKey] key = firstKey;
            [signOp,right] amount = signOp < 0 ? -right : right;
        } else {
            [signOp,secondKey,left] if (signOp > 0 && secondKey > 0 && left != -1) {
                [secondKey] key = secondKey;
                [left] amount = left;
            }
        }
    }
    [originCell,key] originCell[0] = key;
    [amount] return amount;
}

// Both evaluated offsets still pass through cl_index. When the two
// local bases are identical, only the displacement difference matters.
// An unknown origin or a possible overlap must keep the dynamic guard.
intent RelativeGuard(firstKey: 0..65535, secondKey: 0..65535,
                     left: -1048575..1048575, right: -1048575..1048575,
                     leftWidth: 1..1024, rightWidth: 1..1024) -> 0..1 {
    uses [];
    ensures result == (firstKey != 0 && firstKey == secondKey &&
        (left + leftWidth <= right || right + rightWidth <= left) ? 0 : 1);
}
proc relativeGuard implements RelativeGuard {
    [firstKey,secondKey] if (firstKey == 0 || firstKey != secondKey) { [] return 1; }
    [right,left,leftWidth,rightWidth] return right - left >= leftWidth || left - right >= rightWidth ? 0 : 1;
}

// Declaration IDs 16384..16391 belong to the unused signature zero.
// Borrowed views must still point into an ancestor or the entry block.
// The shared subscript check also rejects every index when width is zero.
// ViewAddress prevents the far end from spilling into the next frame.
intent ElementAt(owner: 1..28168, baseFrame: 0..65472, startCell: 0..1049599,
    width: 0..1024, subscript: -2147483648..2147483647) -> -1..1049599 {
    uses [CellAddress,ViewAddress];
    requires baseFrame % 64 == 0 && (owner > 16391 || owner < 16384 && startCell < 1024);
    ensures result == (subscript < 0 || subscript >= width ? -1 :
        owner < 16384 ? (startCell + width <= 1024 ? baseFrame * 16 + startCell + subscript : -1) :
        (startCell < baseFrame * 16 || startCell >= 1048576) &&
            startCell + width <= 1049600 && startCell % 1024 + width <= 1024 ? startCell + subscript : -1);
}
proc elementAt implements ElementAt {
    [width,subscript] if (subscript <= -1 || subscript >= width) { [] return -1; }
    [owner] if (owner < 16384) {
        [cellAddress,baseFrame,startCell,width,subscript] return cellAddress(baseFrame,startCell,width,subscript);
    }
    [startCell,baseFrame] if (startCell >= baseFrame * 16 && startCell < 1048576) { [] return -1; }
    [viewAddress,startCell,width,subscript] return viewAddress(startCell,width,subscript);
}

// Only the final region of the logical address space belongs to the
// entry arguments. Its physical array has no overlap with a local frame.
intent EntrySlot(address: 1048576..1049599) -> 0..1023 {
    uses [];
    ensures result + 1048576 == address;
}
fn entrySlot implements EntrySlot {
    return [address] = address - 1048576;
}
