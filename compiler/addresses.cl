// One cell per nonempty literal occurrence, numbered within its procedure.
// The expression arena bounds the number of allocations in any one body.
intent LiteralSlot(used[1]: 0..65535) -> 0..65534 {
    uses [];
    requires used[0] < 65535;
    updates used[0] = used[0] + 1;
    ensures result == used[0];
}
proc literalSlot implements LiteralSlot {
    [used] var position: 0..65534 = used[0];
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
intent AdvanceTemp(priorSlot: 0..64, identifier: 0..1, binding: 0..1024) -> 0..64 {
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

// The end cursor is valid for planning, never for an emitted access.
intent TempSlot<i64>(position: -9223372036854775808..9223372036854775807, allocated: 0..64) -> -1..63 {
    uses [];
    ensures result == (position >= 0 && position < allocated ? position : -1);
}
proc tempSlot implements TempSlot {
    [position,allocated] if (position < 0 || allocated <= position) { [] return -1; }
    [position] return position;
}

// C decimal subscripts must have no leading zero. A position is a live
// slot, never the one-past cursor permitted by AdvanceTemp.
intent Tmp<i64>(digits: string, position: 0..63, allocated: 1..64) -> string {
    uses [TempSlot];
    requires digits == "0123456789" && position < allocated;
    ensures result == "t[" + (position/10 == 0 ? "" : digits[position/10:position/10+1]) +
        digits[position%10:position%10+1] + "]" && #result == (position/10 == 0 ? 4 : 5);
}
proc tmp implements Tmp {
    [tempSlot,position,allocated] var index: 0..63 = tempSlot(position,allocated);
    // A scalar binary operation at the root always uses slots 0 and 1.
    // Avoid constructing those two references from substrings.
    [index] if (index < 2) { [index] return index == 0 ? "t[0]" : "t[1]"; }
    [digits,index] return "t[" + (index/10 == 0 ? "" : digits[index/10:index/10+1]) +
        digits[index%10:index%10+1] + "]";
}

// cl_index has checked both starts. Adding the first width stays
// within its buffer. Adjacent half-open slices may share an endpoint.
intent EmitBefore<i64>(digits: string, allocated: 1..64, left: 0..63,
                       width: 1..1024, right: 0..63) -> string {
    uses [Tmp];
    requires digits == "0123456789" && left < allocated && right < allocated;
    ensures result ==
        "t[" + (left/10 == 0 ? "" : digits[left/10:left/10+1]) + digits[left%10:left%10+1] + "]" + "+" +
        ((width < 1000 ? "" : digits[width/1000:width/1000+1]) +
         (width < 100 ? "" : digits[width/100%10:width/100%10+1]) +
         (width < 10 ? "" : digits[width/10%10:width/10%10+1]) + digits[width%10:width%10+1]) + "<=" +
        ("t[" + (right/10 == 0 ? "" : digits[right/10:right/10+1]) + digits[right%10:right%10+1] + "]") &&
        #result >= 12 && #result <= 17;
}
proc emitBefore implements EmitBefore {
    [digits,width] var decimal: string =
        (width < 1000 ? "" : digits[width/1000:width/1000+1]) +
        (width < 100 ? "" : digits[width/100%10:width/100%10+1]) +
        (width < 10 ? "" : digits[width/10%10:width/10%10+1]) + digits[width%10:width%10+1];
    [tmp,digits,left,allocated,decimal,right] return tmp(digits,left,allocated) + "+" +
        decimal + "<=" + tmp(digits,right,allocated);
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
        leftWidth == 0 || rightWidth == 0 ||
        left >= 0 && right >= 0 && left + leftWidth <= capacityLimit &&
        right + rightWidth <= capacityLimit &&
        left + leftWidth > right && right + rightWidth > left ? -1 :
        left >= 0 && right >= 0 && left + leftWidth <= capacityLimit &&
        right + rightWidth <= capacityLimit ? 0 : 1);
}
proc loanGuard implements LoanGuard {
    [firstOwner,secondOwner,writes] if (firstOwner != secondOwner || writes == 0) { [] return 0; }
    [knownAlias,capacityLimit,leftWidth,rightWidth,left,right] if (
        knownAlias(capacityLimit,leftWidth,rightWidth,left,right) == 1) { [] return -1; }
    [left,right] if (left < 0 || right < 0) { [] return 1; }
    [left,right,leftWidth,rightWidth,capacityLimit] return
        left <= capacityLimit - leftWidth && right <= capacityLimit - rightWidth ? 0 : 1;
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

// A zero width denotes a whole buffer. For two in-bounds slices,
// compare the gap between starts with the width of the earlier slice.
intent KnownAlias(capacityLimit: 1..1048576, leftWidth: 0..1024, rightWidth: 0..1024,
    left: -1..1048575, right: -1..1048575) -> 0..1 {
    uses [];
    ensures result == (leftWidth == 0 || rightWidth == 0 ? 1 :
        left >= 0 && right >= 0 &&
        left <= capacityLimit - leftWidth && right <= capacityLimit - rightWidth &&
        left + leftWidth > right && right + rightWidth > left ? 1 : 0);
}
proc knownAlias implements KnownAlias {
    [leftWidth,rightWidth] if (leftWidth == 0 || rightWidth == 0) { [] return 1; }
    [left,right] if (left < 0 || right < 0) { [] return 0; }
    [left,leftWidth,right,rightWidth,capacityLimit] if (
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
// ViewAddress prevents the far end from spilling into the next frame.
intent ElementAt(owner: 1..24583, baseFrame: 0..65472, startCell: 0..1049599,
    width: 0..1024, subscript: -2147483648..2147483647) -> -1..1049599 {
    uses [CellAddress,ViewAddress];
    requires baseFrame % 64 == 0 && (owner >= 16392 || owner < 16384 && startCell <= 1023);
    ensures result == (width == 0 ? -1 :
        owner < 16384 ? (subscript >= 0 && subscript < width && startCell + width <= 1024 ?
            baseFrame * 16 + startCell + subscript : -1) :
        (startCell < baseFrame * 16 || startCell >= 1048576) &&
            startCell + width <= 1049600 && startCell % 1024 + width <= 1024 &&
            subscript >= 0 && subscript < width ? startCell + subscript : -1);
}
proc elementAt implements ElementAt {
    [width] if (width == 0) { [] return -1; }
    [owner] if (owner < 16384) {
        [cellAddress,baseFrame,startCell,width,subscript] return cellAddress(baseFrame,startCell,width,subscript);
    }
    [startCell,baseFrame] if (startCell >= baseFrame * 16 && startCell < 1048576) { [] return -1; }
    [viewAddress,startCell,width,subscript] return viewAddress(startCell,width,subscript);
}

// Entry arrays have a separate region even when all 1024 frames are live.
// The output path checks the stored base again before printing updates.
intent EntryCell(startCell: 1048576..1049599, width: 1..1024, position: 0..1023) -> 1048576..1049599 {
    uses [];
    requires startCell + width <= 1049600 && position < width;
    ensures result == startCell + position && result < startCell + width;
}
fn entryCell implements EntryCell {
    return [startCell,position] = startCell + position;
}

// A full region admits a one-past cursor, never an address for a load.
intent EntryEnd(startCell: 1048576..1049599, width: 1..1024) -> 1048577..1049600 {
    uses [EntryCell];
    requires startCell + width <= 1049600;
    ensures result == startCell + width;
}
fn entryEnd implements EntryEnd {
    return [entryCell,startCell,width] = entryCell(startCell,width,width - 1) + 1;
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
