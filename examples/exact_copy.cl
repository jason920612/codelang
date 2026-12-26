// Start with the expected byte length. Charge only acknowledged bytes.
// A length mismatch rejects the new file, including an early EOF.
intent ExactCopy<i64>(left[1]:0..9223372036854775807,written:0..768,block[768]:u8,count:-8..768) -> -8..768 {
    uses [];
    updates left[0]=written<=left[0] ? left[0]-written : 0;
    ensures result==(count<0 ? count : written>left[0] || count>left[0]-written ||
        count==0 && left[0]!=written ? -8 : count);
}
proc exactCopy implements ExactCopy {
    [left] var before=left[0];
    [left,written,before] left[0]=written<=before ? before-written : 0;
    [count] if (count<0) { [count] return count; }
    [written,before,count] if (written>before || count>before-written || count==0 && before!=written) { [] return -8; }
    [count] return count;
}
