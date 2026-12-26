// ARM64 instructions and Mach-O fields are unsigned words. Literal and
// template bytes carry a separate tag above the 32-bit word range.
// Place a marker after the last byte, including trailing zero bytes.
intent MacPacket<i64>(value:0..4294967551, position:0..2097151) -> 256..8589934591 {
    uses [];
    requires position<=2097148 || value>=4294967296;
    ensures result == (value<4294967296 ? 4294967296+value : 256+value-4294967296);
}
fn macPacket implements MacPacket {
    return [value] = value<4294967296 ? 4294967296+value : 256+value-4294967296;
}

intent MacPut<i64>(cell[1]:0..255,cursorCell[2]:0..2097152,packet:256..8589934591) -> 1..33554431 {
    uses [];
    requires cursorCell[0]<2097152;
    updates cell[0] = packet%256;
    updates cursorCell[0] = cursorCell[0]+1;
    ensures result == packet/256;
}
proc macPut implements MacPut {
    [cell,packet] cell[0] = packet%256;
    [cursorCell] cursorCell[0] = cursorCell[0]+1;
    [packet] return packet/256;
}

// One image per invocation. The two banks hold one byte per cell.
buffer mImage[1048576];
buffer mImage2[1048576];
// Image position and relocation count.
buffer mPos[2];
buffer mBias[1];
buffer mNext[1];
buffer mSymbols[262144];
buffer mRefs[524288];
buffer mZero[1];
buffer mLiteral[65536];
buffer mValues[65536];
buffer mValueCount[1];
buffer mDataBytes[1];
buffer mPage[1];

// Select a bank for each byte. An unaligned word can cross the boundary.
unverified proc mByte(value) uses [macPacket,mPos,mImage,mImage2,macPut] {
    [macPacket,value,mPos] var packet = macPacket(value,mPos[0]);
    [packet] while (packet!=1) {
        [mPos] if (mPos[0]<1048576) {
            [packet,macPut,mImage,mPos] packet = macPut(mImage[mPos[0],1],mPos,packet);
        } else {
            [packet,macPut,mImage2,mPos] packet = macPut(mImage2[mPos[0]-1048576,1],mPos,packet);
        }
    }
    [] return 0;
}
