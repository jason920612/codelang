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
    uses [Tmp,WidthText];
    requires digits == "0123456789" && left < allocated && right < allocated;
    ensures result ==
        "t[" + (left/10 == 0 ? "" : digits[left/10:left/10+1]) + digits[left%10:left%10+1] + "]" + "+" +
        (digits[1:1+width/1000] + digits[width/100%10:width/100%10+(width+924)/1024] +
         digits[width/10%10:width/10%10+(width+1014)/1024] + digits[width%10:width%10+1]) + "<=" +
        ("t[" + (right/10 == 0 ? "" : digits[right/10:right/10+1]) + digits[right%10:right%10+1] + "]") &&
        #result >= 12 && #result <= 17;
}
proc emitBefore implements EmitBefore {
    [tmp,digits,left,allocated,widthText,width,right] return tmp(digits,left,allocated) + "+" +
        widthText(digits,width) + "<=" + tmp(digits,right,allocated);
}
