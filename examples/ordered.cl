// A message occupies a half-open slice [start, stop) of a packet.
// The index is relative to the packet. The slice may end at its boundary.
intent MarkByte(length: 1..64 @Byte, start: 0..63 @Byte, stop: 1..64 @Byte,
                index: 0..63 @Byte, value: 0..255) -> 0..255 {
    uses [];
    requires start <= index && index < stop && stop <= length;
    ensures result == value;
}
proc markByte implements MarkByte {
    [length] var packet[length @Byte]: 0..255 = 0;
    [packet,index,value] packet[index] = value;
    [packet] seal packet;
    [packet,index] return packet[index];
}

// Never compute last - first. The distance can exceed the signed range.
intent Ordered<i64>(first: -9223372036854775808..9223372036854775807,
                    middle: -9223372036854775808..9223372036854775807,
                    last: -9223372036854775808..9223372036854775807) -> 1..1 {
    uses [];
    requires first < middle && middle <= last;
    ensures result == 1;
}
proc ordered implements Ordered {
    [first,last] assert first < last;
    [] return 1;
}
