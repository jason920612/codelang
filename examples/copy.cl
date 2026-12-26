// Write exactly the valid prefix. The following event acknowledges
// progress. A failed write may still have transferred some bytes.
intent CopyFile(written:0..768,block[768]:u8,count:-8..768) -> -8..768 {
    uses [];
    ensures result==count;
}
fn copyFile implements CopyFile {
    return [count] = count;
}
