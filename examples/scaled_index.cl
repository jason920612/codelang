// Each pair has two entries. The last legal pair starts at offset 98.
intent Second(data[100]: 0..999, x: 0..100, y: 0..100) -> 0..999 {
    uses [];
    requires x+y < 50;
    ensures result == data[2*x+2*y+1];
}
proc second implements Second {
    [data,x,y] return data[2*x+2*y+1];
}
