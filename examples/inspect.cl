// Print the valid length, first byte and final byte as one decimal
// number. Zero and negative counts report termination or host errors.
intent Inspect(block[1024]:u8,count:-4..1024) -> -4..1024255255 {
    uses [];
    ensures result==(count>0 ? count*1000000+block[0]*1000+block[count-1] : count);
}
proc inspect implements Inspect {
    [count] if (count<=0) {
        [count] return count;
    }
    [count,block] return count*1000000+block[0]*1000+block[count-1];
}
