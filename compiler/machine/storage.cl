// MOVN inverts every bit. Taking the one's complement of a negative
// immediate avoids negating INT64_MIN.
intent A64Bits<i64>(value:-9223372036854775808..9223372036854775807) -> 0..9223372036854775807 {
    uses [];
    ensures result == (value<0 ? -1-value : value);
}
fn a64Bits implements A64Bits {
    return [value] = value<0 ? -1-value : value;
}

// For a new MOV lane use 2^(16*phase). A partially emitted instruction
// needs no shift, so the divisor stays at one.
intent A64Scale<i64>(phase:0..83886079) -> 1..281474976710656 {
    uses [];
    ensures result == (phase==1 ? 65536 : phase==2 ? 4294967296 : phase==3 ? 281474976710656 : 1);
}
fn a64Scale implements A64Scale {
    return [phase] = phase==1 ? 65536 : phase==2 ? 4294967296 : phase==3 ? 281474976710656 : 1;
}

// A pending word precedes a marker for the next halfword lane. Marker
// four finishes the sequence. Values below four skip an unchanged lane.
intent A64Packet<i64>(reg:-1..30, value:-9223372036854775808..9223372036854775807,
                      phase:0..83886079, bits:0..9223372036854775807,
                      scale:1..281474976710656) -> 1..21474836479 {
    uses [];
    requires (phase<4 || phase>=256) && (reg>=0 || value>=0 && value<=4294967551) &&
        bits==(value<0 ? -1-value : value) &&
        scale==(phase==1 ? 65536 : phase==2 ? 4294967296 : phase==3 ? 281474976710656 : 1);
    ensures result == (phase>=256 ? phase : reg<0 ?
        (value<4294967296 ? 17179869184+value : 1024+value-4294967296) :
        bits/scale>=65536 && bits/scale%65536==0 ? phase+1 :
        (bits/scale<65536 ? 4 : phase+1)*4294967296+
        2097152*phase+reg+
        (bits%scale==0 ? (value<0 ? 2457862144 : 3531603968)+32*(bits/scale%65536) :
          4068474880+32*(value<0 ? 65535-bits/scale%65536 : bits/scale%65536)));
}
proc a64Packet implements A64Packet {
    [phase] if (phase>=256) { [phase] return phase; }
    [reg] if (reg<0) {
        [value] return value<4294967296 ? 17179869184+value : 1024+value-4294967296;
    }
    [bits,scale,phase,reg,value] return bits/scale>=65536 && bits/scale%65536==0 ? phase+1 :
        (bits/scale<65536 ? 4 : phase+1)*4294967296+
        2097152*phase+reg+
        (bits%scale==0 ? (value<0 ? 2457862144 : 3531603968)+32*(bits/scale%65536) :
          4068474880+32*(value<0 ? 65535-bits/scale%65536 : bits/scale%65536));
}

// A new 32-bit instruction must fit before writing its first byte.
// Both views use the offset within a bank. Select one bank per byte
// so that even an unaligned word can cross the boundary.
intent MacPut<i64>(loCell[1]:0..255,hiCell[1]:0..255,
                  cursorCell[2]:0..2097152,packet:256..21474836479) -> 1..83886079 {
    uses [];
    requires cursorCell[0]<2097152 &&
        (packet<4294967296 || cursorCell[0]<=2097148);
    updates loCell[0] = cursorCell[0]<1048576 ? packet%256 : loCell[0];
    updates hiCell[0] = cursorCell[0]>=1048576 ? packet%256 : hiCell[0];
    updates cursorCell[0] = cursorCell[0]+1;
    ensures result == packet/256;
}
proc macPut implements MacPut {
    [loCell,packet,cursorCell] loCell[0] = cursorCell[0]<1048576 ? packet%256 : loCell[0];
    [hiCell,packet,cursorCell] hiCell[0] = cursorCell[0]>=1048576 ? packet%256 : hiCell[0];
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
// Literal byte cursor and number of distinct values.
buffer mDataBytes[2];
buffer mPage[1];

// Nonnegative operations load an immediate into that register. -1 emits
// a word or a byte tagged with 2^32. Skip unchanged lanes without
// advancing the cursor. Zero and -1 still need an initializing word.
unverified proc mImm(reg,value) uses [a64Packet,a64Bits,a64Scale,mPos,mImage,mImage2,macPut] {
    [] var packet = 0;
    [packet] while (packet!=4) {
        [a64Packet,reg,value,packet,a64Bits,a64Scale] packet = a64Packet(reg,value,packet,a64Bits(value),a64Scale(packet));
        [packet] if (packet>=256) {
            [packet,macPut,mImage,mImage2,mPos] packet = macPut(
                mImage[mPos[0]%1048576,1],mImage2[mPos[0]%1048576,1],mPos,packet);
        }
    }
    [] return 0;
}
