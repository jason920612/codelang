// Arithmetic model of the three bounded operations in mStrings.
// The first NUL is at offset n. A value of 4097 represents a miss.
intent ScannedLength(n:0..4097) -> -1..4096 {
    uses [];
    ensures result==(n>4096 ? -1 : n);
}
proc scannedLength implements ScannedLength {
    [n] if (n==4097) { [] return -1; }
    [n] var remaining=4097-(n+1);
    [remaining] assert remaining>=0 && remaining<=4096;
    [remaining] return 16*256-remaining;
}

// The right copy consumes its terminating byte. The left one does not.
intent JoinExtent<i64>(left:0..4096, right:0..4096) -> -1..4096 {
    uses [];
    ensures result==(left>4096-right ? -1 : left+right);
}
proc joinExtent implements JoinExtent {
    [left,right] var countBytes=left+right;
    [countBytes] assert countBytes<=4294967295;
    [countBytes] if (countBytes>4096) { [] return -1; }
    [right] var tailCount=right+1;
    [left,tailCount,countBytes] assert left+tailCount<=4097 && left+tailCount-1==countBytes;
    [countBytes] return countBytes;
}

// A negative signed operand compares above every valid unsigned length.
// Check the two comparisons before subtracting. Neither subtraction nor
// the subsequent 32-bit count needs to represent an invalid span.
intent SpanExtent<i64>(n:0..4096, first:-9223372036854775808..9223372036854775807,
        last:-9223372036854775808..9223372036854775807) -> -1..4096 {
    uses [];
    ensures result==(first>=0 && first<=last && last<=n ? last-first : -1);
}
proc spanExtent implements SpanExtent {
    [n,last] if (last<0 || last>n) { [] return -1; }
    [last,first] if (first<0 || first>last) { [] return -1; }
    [first,last] var countBytes=last-first;
    [first,countBytes,n] assert countBytes>=0 && countBytes<=4294967295 &&
        first+countBytes<=n && countBytes+1<=4097;
    [countBytes] return countBytes;
}
