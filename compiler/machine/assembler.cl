// A leading 1 above the last octet preserves zero bytes at either end.
// In memory the least significant byte comes first. At most seven bytes
// fit together with this marker in a positive signed 64-bit integer.
intent MachineWriteOctet<i64>(cell[1]:0..255, cursorCell[1]:0..8388608,
                               packet:256..144115188075855871) -> 1..562949953421311 {
    uses [];
    requires cursorCell[0]<2097152;
    updates cell[0] = packet%256;
    updates cursorCell[0] = cursorCell[0]+1;
    ensures result==packet/256 && result*256+packet%256==packet;
}
proc mWriteOctet implements MachineWriteOctet {
    [cell,packet] cell[0] = packet%256;
    [cursorCell] cursorCell[0] = cursorCell[0]+1;
    // The tail is strictly smaller for every possible encoded length.
    [packet] assert packet<65536 ? packet/256<256 :
        packet<16777216 ? packet/256<65536 :
        packet<4294967296 ? packet/256<16777216 :
        packet<1099511627776 ? packet/256<4294967296 :
        packet<281474976710656 ? packet/256<1099511627776 :
        packet<72057594037927936 ? packet/256<281474976710656 : packet/256<72057594037927936;
    [packet] return packet/256;
}

// The high three bits of the file offset choose the byte plane.
// Recombining them with the common index must recover the same byte.
intent MachineImageIndex(position:0..8388607) -> 0..1048575 {
    uses [];
    ensures result==position%1048576 && position/1048576*1048576+result==position;
}
fn mImageIndex implements MachineImageIndex {
    return [position] = position%1048576;
}

// Derive the plane from the cursor. Earlier self-hosting generations
// also use the name mWritePlane to select the eight-MiB publisher.
// The two borrowed cells are at the same offset in their banks.
// Write only the selected byte. All other bits of both banks survive a
// relocation, even when the image has reached the seventh plane.
intent MachineWritePlane<i64>(head[1]:0..255, packed[1]:0..72057594037927935,
        at[1]:0..8388608, packet:256..144115188075855871) -> 1..562949953421311 {
    uses [MachineWriteOctet];
    requires at[0]<8388608;
    updates head[0] = at[0]<1048576 ? packet%256 : head[0];
    updates packed[0] = at[0]<1048576 ? packed[0] :
        at[0]/1048576==1 ? packed[0]/256*256 + packet%256 :
        at[0]/1048576==2 ? packed[0]/65536*65536 + packed[0]%256 + packet%256*256 :
        at[0]/1048576==3 ? packed[0]/16777216*16777216 + packed[0]%65536 + packet%256*65536 :
        at[0]/1048576==4 ? packed[0]/4294967296*4294967296 + packed[0]%16777216 + packet%256*16777216 :
        at[0]/1048576==5 ? packed[0]/1099511627776*1099511627776 + packed[0]%4294967296 + packet%256*4294967296 :
        at[0]/1048576==6 ? packed[0]/281474976710656*281474976710656 + packed[0]%1099511627776 + packet%256*1099511627776 :
        packed[0]%281474976710656 + packet%256*281474976710656;
    updates at[0] = at[0]+1;
    ensures result==packet/256 && result*256+packet%256==packet;
}
proc mWritePlane implements MachineWritePlane {
    [at] if (at[0]<1048576) {
        [packed] packed[0]=packed[0];
        [mWriteOctet,head,at,packet] return mWriteOctet(head,at,packet);
    }
    [head] head[0]=head[0];
    [packed,packet,at] packed[0] = at[0]<2097152 ? packed[0]/256*256 + packet%256 :
        at[0]<3145728 ? packed[0]/65536*65536 + packed[0]%256 + packet%256*256 :
        at[0]<4194304 ? packed[0]/16777216*16777216 + packed[0]%65536 + packet%256*65536 :
        at[0]<5242880 ? packed[0]/4294967296*4294967296 + packed[0]%16777216 + packet%256*16777216 :
        at[0]<6291456 ? packed[0]/1099511627776*1099511627776 + packed[0]%4294967296 + packet%256*4294967296 :
        at[0]<7340032 ? packed[0]/281474976710656*281474976710656 + packed[0]%1099511627776 + packet%256*1099511627776 :
        packed[0]%281474976710656 + packet%256*281474976710656;
    [at] at[0]=at[0]+1;
    [packet] return packet/256;
}

// A marker by itself is the empty packet. A larger packet must have a
// high byte of one, even when its payload is all zeros. For every valid
// nonempty size, division by 256 leaves the next shorter marker intact.
intent MachinePacketSize<i64>(packet:-9223372036854775808..9223372036854775807) -> -1..7 {
    uses [];
    ensures result==(packet==1 ? 0 :
        packet>=256 && packet<=511 ? 1 :
        packet>=65536 && packet<=131071 ? 2 :
        packet>=16777216 && packet<=33554431 ? 3 :
        packet>=4294967296 && packet<=8589934591 ? 4 :
        packet>=1099511627776 && packet<=2199023255551 ? 5 :
        packet>=281474976710656 && packet<=562949953421311 ? 6 :
        packet>=72057594037927936 && packet<=144115188075855871 ? 7 : -1);
}
proc mPacketSize implements MachinePacketSize {
    [packet] if (packet<256) { [packet] return packet==1 ? 0 : -1; }
    [packet] if (packet<65536) {
        [packet] if (packet>=512) { [] return -1; }
        [packet] assert packet/256==1;
        [] return 1;
    }
    [packet] if (packet<16777216) {
        [packet] if (packet>=131072) { [] return -1; }
        [packet] assert packet/256/256==1;
        [] return 2;
    }
    [packet] if (packet<4294967296) {
        [packet] if (packet>=33554432) { [] return -1; }
        [packet] assert packet/256/65536==1;
        [] return 3;
    }
    [packet] if (packet<1099511627776) {
        [packet] if (packet>=8589934592) { [] return -1; }
        [packet] assert packet/256/16777216==1;
        [] return 4;
    }
    [packet] if (packet<281474976710656) {
        [packet] if (packet>=2199023255552) { [] return -1; }
        [packet] assert packet/256/4294967296==1;
        [] return 5;
    }
    [packet] if (packet<72057594037927936) {
        [packet] if (packet>=562949953421312) { [] return -1; }
        [packet] assert packet/256/1099511627776==1;
        [] return 6;
    }
    [packet] if (packet>=144115188075855872) { [] return -1; }
    [packet] assert packet/256/281474976710656==1;
    [] return 7;
    proof { split packet at 4294967296; }
}

// Subtraction on the bounded width keeps even a malformed cursor out
// of the address calculation. A full image only admits an empty packet.
intent MachinePacketRoom<i64>(position:-9223372036854775808..9223372036854775807,
        width:-1..7) -> 0..1 {
    uses [];
    ensures result==(width>=0 && position>=0 && position<=8388608-width ? 1 : 0) &&
        (result==0 || position+width<=8388608 && (width==0 || position<8388608));
}
proc mPacketRoom implements MachinePacketRoom {
    [position,width] if (width<0 || position<0 || position>8388608) { [] return 0; }
    [position,width] return position+width<=8388608 ? 1 : 0;
}

intent MachineReadPlane<i64>(word:0..72057594037927935, plane:1..7) -> 0..255 {
    uses [];
    ensures result==(plane==1 ? word%256 :
        plane==2 ? word/256%256 :
        plane==3 ? word/65536%256 :
        plane==4 ? word/16777216%256 :
        plane==5 ? word/4294967296%256 :
        plane==6 ? word/1099511627776%256 :
        word/281474976710656%256);
}
fn mReadPlane implements MachineReadPlane {
    return [word,plane] = plane==1 ? word%256 :
        plane==2 ? word/256%256 :
        plane==3 ? word/65536%256 :
        plane==4 ? word/16777216%256 :
        plane==5 ? word/4294967296%256 :
        plane==6 ? word/1099511627776%256 :
        word/281474976710656%256;
}

// REX.W, opcode, register-direct ModR/M.
intent MachineRegisters<i64>(opcode:0..255, dst:0..15, src:0..15) -> 16777216..33554431 {
    uses [];
    ensures result==((256+(192+8*(src%8)+dst%8))*256+opcode)*256+(72+4*(src/8)+dst/8);
}
proc mRR implements MachineRegisters {
    [src,dst] var rex = 72+4*(src/8)+dst/8;
    [src,dst] var modrm = 192+8*(src%8)+dst%8;
    [modrm,opcode,rex] var encoding = ((256+modrm)*256+opcode)*256+rex;
    [encoding,rex,opcode,modrm] assert encoding%256==rex && encoding/256%256==opcode &&
        encoding/256/256==256+modrm;
    [encoding] return encoding;
}

// REX.B is required only for R8 through R15.
intent MachinePush(reg:0..15) -> 336..87873 {
    uses [];
    ensures result==(reg<8 ? 256+80+reg : (256+80+reg%8)*256+65);
}
proc mPush implements MachinePush {
    [reg] if (reg<8) { [reg] return 256+80+reg; }
    [reg] var lastByte = 256+80+reg%8;
    [lastByte] return lastByte*256+65;
}

intent MachinePop(reg:0..15) -> 344..89921 {
    uses [];
    ensures result==(reg<8 ? 256+88+reg : (256+88+reg%8)*256+65);
}
proc mPop implements MachinePop {
    [reg] if (reg<8) { [reg] return 256+88+reg; }
    [reg] var lastByte = 256+88+reg%8;
    [lastByte] return lastByte*256+65;
}

// SETcc AL followed by MOVZX EAX,AL. This clears the rest of RAX.
intent MachineBoolean<i64>(cc:0..15) -> 281474976710656..562949953421311 {
    uses [];
    ensures result==(((((256+192)*256+182)*256+15)*256+192)*256+144+cc)*256+15;
}
proc mBool implements MachineBoolean {
    [cc] var opByte = 144+cc;
    [opByte] return (((((256+192)*256+182)*256+15)*256+192)*256+opByte)*256+15;
}

// The displacement follows the two bytes of Jcc or the three bytes
// of a RIP-relative memory instruction. It is linked separately.
intent MachineBranch(cc:0..15) -> 98319..102159 {
    uses [];
    ensures result==(256+128+cc)*256+15;
}
proc mBranch implements MachineBranch {
    [cc] var opByte = 128+cc;
    [opByte] return (256+opByte)*256+15;
}

intent MachineRipHead<i64>(opcode:0..255, reg:0..15) -> 16777216..33554431 {
    uses [];
    ensures result==((256+(5+8*(reg%8)))*256+opcode)*256+(72+4*(reg/8));
}
proc mRipHead implements MachineRipHead {
    [reg] var rex = 72+4*(reg/8);
    [reg] var modrm = 5+8*(reg%8);
    [modrm,opcode,rex] var encoding = ((256+modrm)*256+opcode)*256+rex;
    [encoding,rex,opcode,modrm] assert encoding%256==rex && encoding/256%256==opcode &&
        encoding/256/256==256+modrm;
    [encoding] return encoding;
}

// MOV sign-extends an imm32. Other values require the imm64 opcode.
intent MachineMoveHead<i64>(reg:0..15, value:-9223372036854775808..9223372036854775807) -> 65536..33554431 {
    uses [];
    ensures result==(value>= -2147483648 && value<=2147483647 ?
        ((256+(192+reg%8))*256+199)*256+(72+reg/8) : (256+(184+reg%8))*256+(72+reg/8))
        && (value>= -2147483648 && value<=2147483647 ? result>=16777216 : result<=131071);
}
proc mMoveHead implements MachineMoveHead {
    [reg] var rex = 72+reg/8;
    [reg] var bits = reg%8;
    [value] if (value>= -2147483648 && value<=2147483647) {
        [bits,rex] return ((256+(192+bits))*256+199)*256+rex;
    }
    [bits,rex] return (256+(184+bits))*256+rex;
}

// Splitting a negative value via -1-value keeps INT64_MIN in range.
// The upper word is signed. mWordPacket encodes its low 32 bits.
intent MachineUpperWord<i64>(value:-9223372036854775808..9223372036854775807) -> -2147483648..2147483647 {
    uses [];
    ensures result==(value<0 ? -1-((-1-value)/4294967296) : value/4294967296) &&
        (value<0 ? (-1-result)*4294967296+(-1-value)%4294967296== -1-value :
                    result*4294967296+value%4294967296==value);
}
proc mUpperWord implements MachineUpperWord {
    [value] if (value<0) {
        [value] var inverted = -1-value;
        [inverted] return -1-inverted/4294967296;
    }
    [value] return value/4294967296;
}

// The numeric postconditions specify complete little-endian packets,
// including the length marker. Compute each from the instruction fields.
// Unknown names yield zero, checked by mRipPacket before emission.
intent MachineControl<i64>(name:string) -> 0..125385 {
    uses [MachineBranch];
    ensures result==(name=="call" ? 488 :
        name=="jmp" ? 489 :
        name=="leave jmp" ? 125385 :
        name=="je" ? 99343 :
        name=="jne" ? 99599 :
        name=="ja" ? 100111 :
        name=="jae" ? 99087 :
        name=="jb" ? 98831 :
        name=="jbe" ? 99855 :
        name=="js" ? 100367 :
        name=="jns" ? 100623 :
        name=="jo" ? 98319 :
        name=="jl" ? 101391 :
        name=="jle" ? 101903 :
        name=="jg" ? 102159 :
        name=="jno" ? 98575 :
        name=="jp" ? 100879 :
        name=="jnp" ? 101135 :
        name=="jge" ? 101647 :
        0);
}
proc mControl implements MachineControl {
    [name] if (name=="call") { [] return 256+232; }
    [name] if (name=="jmp") { [] return 256+233; }
    [name] if (name=="leave jmp") { [] return (256+233)*256+201; }
    [name] if (name=="je") { [mBranch] return mBranch(4); }
    [name] if (name=="jne") { [mBranch] return mBranch(5); }
    [name] if (name=="ja") { [mBranch] return mBranch(7); }
    [name] if (name=="jae") { [mBranch] return mBranch(3); }
    [name] if (name=="jb") { [mBranch] return mBranch(2); }
    [name] if (name=="jbe") { [mBranch] return mBranch(6); }
    [name] if (name=="js") { [mBranch] return mBranch(8); }
    [name] if (name=="jns") { [mBranch] return mBranch(9); }
    [name] if (name=="jo") { [mBranch] return mBranch(0); }
    [name] if (name=="jl") { [mBranch] return mBranch(12); }
    [name] if (name=="jle") { [mBranch] return mBranch(14); }
    [name] if (name=="jg") { [mBranch] return mBranch(15); }
    [name] if (name=="jno") { [mBranch] return mBranch(1); }
    [name] if (name=="jp") { [mBranch] return mBranch(10); }
    [name] if (name=="jnp") { [mBranch] return mBranch(11); }
    [name] if (name=="jge") { [mBranch] return mBranch(13); }
    [] return 0;
}

intent MachineMemoryOp<i64>(name:string) -> 0..33554431 {
    uses [MachineRipHead];
    ensures result==(name=="lea rax" ? 17141064 :
        name=="lea rcx" ? 17665352 :
        name=="lea rdx" ? 18189640 :
        name=="lea rbx" ? 18713928 :
        name=="lea rsi" ? 20286792 :
        name=="lea rdi" ? 20811080 :
        name=="lea r8" ? 17141068 :
        name=="lea r10" ? 18189644 :
        name=="lea r11" ? 18713932 :
        name=="lea r12" ? 19238220 :
        name=="lea r14" ? 20286796 :
        name=="lea r15" ? 20811084 :
        name=="load rax" ? 17140552 :
        name=="cmp rax" ? 17120072 :
        name=="load rcx" ? 17664840 :
        name=="load rdx" ? 18189128 :
        name=="load rbx" ? 18713416 :
        name=="load rdi" ? 20810568 :
        name=="load r8" ? 17140556 :
        name=="load r10" ? 18189132 :
        name=="load r11" ? 18713420 :
        name=="load r12" ? 19237708 :
        name=="store rax" ? 17140040 :
        name=="store rcx" ? 17664328 :
        name=="store rdi" ? 20810056 :
        name=="store r8" ? 17140044 :
        name=="store r10" ? 18188620 :
        name=="store r12" ? 19237196 :
        name=="inc" ? 17170248 :
        name=="dec" ? 17694536 :
        0);
}
proc mMemoryOp implements MachineMemoryOp {
    [name] if (name=="lea rax") { [mRipHead] return mRipHead(141,0); }
    [name] if (name=="lea rcx") { [mRipHead] return mRipHead(141,1); }
    [name] if (name=="lea rdx") { [mRipHead] return mRipHead(141,2); }
    [name] if (name=="lea rbx") { [mRipHead] return mRipHead(141,3); }
    [name] if (name=="lea rsi") { [mRipHead] return mRipHead(141,6); }
    [name] if (name=="lea rdi") { [mRipHead] return mRipHead(141,7); }
    [name] if (name=="lea r8") { [mRipHead] return mRipHead(141,8); }
    [name] if (name=="lea r10") { [mRipHead] return mRipHead(141,10); }
    [name] if (name=="lea r11") { [mRipHead] return mRipHead(141,11); }
    [name] if (name=="lea r12") { [mRipHead] return mRipHead(141,12); }
    [name] if (name=="lea r14") { [mRipHead] return mRipHead(141,14); }
    [name] if (name=="lea r15") { [mRipHead] return mRipHead(141,15); }
    [name] if (name=="load rax") { [mRipHead] return mRipHead(139,0); }
    [name] if (name=="cmp rax") { [mRipHead] return mRipHead(59,0); }
    [name] if (name=="load rcx") { [mRipHead] return mRipHead(139,1); }
    [name] if (name=="load rdx") { [mRipHead] return mRipHead(139,2); }
    [name] if (name=="load rbx") { [mRipHead] return mRipHead(139,3); }
    [name] if (name=="load rdi") { [mRipHead] return mRipHead(139,7); }
    [name] if (name=="load r8") { [mRipHead] return mRipHead(139,8); }
    [name] if (name=="load r10") { [mRipHead] return mRipHead(139,10); }
    [name] if (name=="load r11") { [mRipHead] return mRipHead(139,11); }
    [name] if (name=="load r12") { [mRipHead] return mRipHead(139,12); }
    [name] if (name=="store rax") { [mRipHead] return mRipHead(137,0); }
    [name] if (name=="store rcx") { [mRipHead] return mRipHead(137,1); }
    [name] if (name=="store rdi") { [mRipHead] return mRipHead(137,7); }
    [name] if (name=="store r8") { [mRipHead] return mRipHead(137,8); }
    [name] if (name=="store r10") { [mRipHead] return mRipHead(137,10); }
    [name] if (name=="store r12") { [mRipHead] return mRipHead(137,12); }
    [name] if (name=="inc") { [mRipHead] return mRipHead(255,0); }
    [name] if (name=="dec") { [mRipHead] return mRipHead(255,1); }
    [] return 0;
}

intent MachineProbeOp<i64>(name:string) -> 0..2199023255551 {
    uses [MachineBranch];
    ensures result==(name=="test rax je" ? 1666711586120 :
        name=="test rax jne" ? 1671006553416 :
        name=="test rax js" ? 1683891455304 :
        name=="test rax jns" ? 1688186422600 :
        name=="test rax jle" ? 1709661259080 :
        name=="test rcx jne" ? 1671007143240 :
        name=="test rcx je" ? 1666712175944 :
        name=="test rdx je" ? 1666712765768 :
        name=="test rdi je" ? 1666715714888 :
        name=="test r15 je" ? 1666715714893 :
        name=="test r15 jne" ? 1671010682189 :
        name=="sub r15 rcx jb" ? 1658122611017 :
        name=="test eax je" ? 6510592133 :
        name=="test eax jne" ? 6527369349 :
        name=="cmp rax rcx jl" ? 1701071829320 :
        name=="cmp rax rcx jg" ? 1713956731208 :
        name=="cmp rax rcx ja" ? 1679596992840 :
        name=="cmp rax rcx jae" ? 1662417123656 :
        name=="cmp rax rcx jle" ? 1709661763912 :
        name=="cmp rax rcx jne" ? 1671007058248 :
        name=="cmp rdi rsi je" ? 1666715171144 :
        name=="cmp rdx rax jbe" ? 1675301632328 :
        name=="cmp rdx rax jae" ? 1662416730440 :
        name=="cmp rdx rcx ja" ? 1679597123912 :
        name=="cmp rdx rcx jae" ? 1662417254728 :
        name=="cmp rdx rcx jb" ? 1658122287432 :
        name=="cmp r9 rax ja" ? 1679596534089 :
        0);
}
proc mProbeOp implements MachineProbeOp {
    [name] if (name=="test rax je") { [mBranch] return ((mBranch(4)*256+192)*256+133)*256+72; }
    [name] if (name=="test rax jne") { [mBranch] return ((mBranch(5)*256+192)*256+133)*256+72; }
    [name] if (name=="test rax js") { [mBranch] return ((mBranch(8)*256+192)*256+133)*256+72; }
    [name] if (name=="test rax jns") { [mBranch] return ((mBranch(9)*256+192)*256+133)*256+72; }
    [name] if (name=="test rax jle") { [mBranch] return ((mBranch(14)*256+192)*256+133)*256+72; }
    [name] if (name=="test rcx jne") { [mBranch] return ((mBranch(5)*256+201)*256+133)*256+72; }
    [name] if (name=="test rcx je") { [mBranch] return ((mBranch(4)*256+201)*256+133)*256+72; }
    [name] if (name=="test rdx je") { [mBranch] return ((mBranch(4)*256+210)*256+133)*256+72; }
    [name] if (name=="test rdi je") { [mBranch] return ((mBranch(4)*256+255)*256+133)*256+72; }
    [name] if (name=="test r15 je") { [mBranch] return ((mBranch(4)*256+255)*256+133)*256+77; }
    [name] if (name=="test r15 jne") { [mBranch] return ((mBranch(5)*256+255)*256+133)*256+77; }
    [name] if (name=="sub r15 rcx jb") { [mBranch] return ((mBranch(2)*256+207)*256+41)*256+73; }
    [name] if (name=="test eax je") { [mBranch] return (mBranch(4)*256+192)*256+133; }
    [name] if (name=="test eax jne") { [mBranch] return (mBranch(5)*256+192)*256+133; }
    [name] if (name=="cmp rax rcx jl") { [mBranch] return ((mBranch(12)*256+200)*256+57)*256+72; }
    [name] if (name=="cmp rax rcx jg") { [mBranch] return ((mBranch(15)*256+200)*256+57)*256+72; }
    [name] if (name=="cmp rax rcx ja") { [mBranch] return ((mBranch(7)*256+200)*256+57)*256+72; }
    [name] if (name=="cmp rax rcx jae") { [mBranch] return ((mBranch(3)*256+200)*256+57)*256+72; }
    [name] if (name=="cmp rax rcx jle") { [mBranch] return ((mBranch(14)*256+200)*256+57)*256+72; }
    [name] if (name=="cmp rax rcx jne") { [mBranch] return ((mBranch(5)*256+200)*256+57)*256+72; }
    [name] if (name=="cmp rdi rsi je") { [mBranch] return ((mBranch(4)*256+247)*256+57)*256+72; }
    [name] if (name=="cmp rdx rax jbe") { [mBranch] return ((mBranch(6)*256+194)*256+57)*256+72; }
    [name] if (name=="cmp rdx rax jae") { [mBranch] return ((mBranch(3)*256+194)*256+57)*256+72; }
    [name] if (name=="cmp rdx rcx ja") { [mBranch] return ((mBranch(7)*256+202)*256+57)*256+72; }
    [name] if (name=="cmp rdx rcx jae") { [mBranch] return ((mBranch(3)*256+202)*256+57)*256+72; }
    [name] if (name=="cmp rdx rcx jb") { [mBranch] return ((mBranch(2)*256+202)*256+57)*256+72; }
    [name] if (name=="cmp r9 rax ja") { [mBranch] return ((mBranch(7)*256+193)*256+57)*256+73; }
    [] return 0;
}

// A fresh reference takes four bytes after the packet. Return the
// available prefix width, capped at the longest form below. A full
// table or a hint on a named symbol leaves no room for a new record.
intent MachineRipRoom<i64>(position:0..8388608, total:0..524288, reference:0..68719476735) -> 0..5 {
    uses [];
    ensures result==(total>=524288 || reference>=262144 && reference%262144<80000 ? 0 :
        position>=8388604 ? 0 : position<=8388599 ? 5 : 8388604-position)
        && (result==0 || position+result+4<=8388608);
}
proc mRipRoom implements MachineRipRoom {
    [total,reference] if (total>=524288 || reference>=262144 && reference%262144<80000) { [] return 0; }
    [position] if (position+4>=8388608) { [] return 0; }
    [position] var available = 8388608-position-4;
    [available] return available>=5 ? 5 : available;
}

// Check for enough room for the entire instruction and its disp32 before
// the first byte goes out. A name must match exactly one family. The
// marker fixes the width including any comparison before the branch.
intent MachineRipPacket<i64>(control:0..125385, memory:0..33554431, probe:0..2199023255551,
                             room:0..5) -> 0..2199023255551 {
    uses [];
    ensures result==(control!=0 ? (memory!=0 || probe!=0 ? 0 :
            control>=256 && control<512 && room>=1 ? control :
            control>=65536 && room>=2 ? control : 0) :
        memory!=0 ? (probe==0 && memory>=16777216 && room>=3 ? memory : 0) :
        probe>=4294967296 && probe<8589934592 && room>=4 ? probe :
        probe>=1099511627776 && room>=5 ? probe : 0);
}
proc mRipPacket implements MachineRipPacket {
    [control] if (control!=0) {
        [memory,probe] if (memory!=0 || probe!=0) { [] return 0; }
        [control] if (control>=65536) {
            [control] assert control/65536==1;
            [room,control] return 2<=room ? control : 0;
        }
        [control] if (control<256 || control>=512) { [] return 0; }
        [control] assert control/256==1;
        [control,room] return 1<=room ? control : 0;
    }
    [memory] if (memory!=0) {
        [memory,probe] if (probe!=0 || memory<16777216) { [] return 0; }
        [memory] assert memory/16777216==1;
        [memory,room] return 3<=room ? memory : 0;
    }
    [probe] if (probe>=1099511627776) {
        [probe] assert probe/1099511627776==1;
        [room,probe] return 5<=room ? probe : 0;
    }
    [probe] if (probe<4294967296 || probe>=8589934592) { [] return 0; }
    [probe] assert probe/4294967296==1;
    [probe,room] return 4<=room ? probe : 0;
}

// The same writer handles instruction fragments, header fields,
// relocation displacements and data. A packet always includes its
// marker, even if all payload bytes are zero.
intent MachineOctetPacket(value:0..255) -> 256..511 {
    uses [];
    ensures result==256+value && result/256==1;
}
proc mOctetPacket implements MachineOctetPacket {
    [value] return 256+value;
}

// Normalize the low word without negating INT64_MIN. Four divisions
// by 256 must leave just the marker.
intent MachineWordPacket<i64>(value:-9223372036854775808..9223372036854775807) -> 4294967296..8589934591 {
    uses [];
    ensures result==4294967296+(value%4294967296+4294967296)%4294967296 &&
        result/4294967296==1;
}
proc mWordPacket implements MachineWordPacket {
    [value] var bits = (value%4294967296+4294967296)%4294967296;
    [bits] return 4294967296+bits;
}

// Combine the move opcode and the low four bytes. A sign-extended
// immediate occupies seven bytes in total. MOVABS writes six bytes here
// and four more in the tail. Reserve the entire instruction up front.
intent MachineMoveStart<i64>(reg:0..15, value:-9223372036854775808..9223372036854775807,
        position:0..8388608) -> 0..144115188075855871 {
    uses [MachineMoveHead,MachineWordPacket];
    ensures result==(value>= -2147483648 && value<=2147483647 ?
        (position>8388601 ? 0 : ((256+(192+reg%8))*256+199)*256+(72+reg/8)+
            (4294967295+(value%4294967296+4294967296)%4294967296)*16777216) :
        (position>8388598 ? 0 : (256+(184+reg%8))*256+(72+reg/8)+
            (4294967295+(value%4294967296+4294967296)%4294967296)*65536)) &&
        (result==0 || (value< -2147483648 || value>2147483647 ?
            result/281474976710656==1 : result/72057594037927936==1));
}
proc mMoveStart implements MachineMoveStart {
    [mMoveHead,reg,value] var head=mMoveHead(reg,value);
    [mWordPacket,value] var lowWord=mWordPacket(value);
    [head] if (head>=16777216) {
        [position] if (position+7>8388608) { [] return 0; }
        [head,lowWord] return head+(lowWord-1)*16777216;
    }
    [position] if (position+10>8388608) { [] return 0; }
    [head,lowWord] return head+(lowWord-1)*65536;
}

// MOV r/m64,imm32 sign extends the low word, so its tail is empty.
// For MOVABS convert the signed high word to four little-endian bytes.
intent MachineMoveTail<i64>(value:-9223372036854775808..9223372036854775807) -> 1..8589934591 {
    uses [MachineUpperWord];
    ensures result==(value>= -2147483648 && value<=2147483647 ? 1 :
        value<0 ? 8589934591-(-1-value)/4294967296 : 4294967296+value/4294967296) &&
        (result==1 || result/4294967296==1);
}
proc mMoveTail implements MachineMoveTail {
    [value] if (value>= -2147483648 && value<=2147483647) { [] return 1; }
    [mUpperWord,value] var highWord=mUpperWord(value);
    [highWord] return highWord<0 ? 8589934592+highWord : 4294967296+highWord;
}

// Whitespace preserves the pending high nibble. -1 is empty, -2 is
// invalid. A value above 255 is a complete one-byte packet.
intent MachineHexStep(half:-1..15, c:0..255) -> -2..511 {
    uses [MachineOctetPacket];
    ensures result==(c==32 || c>=9 && c<=13 ? half :
        c>=48 && c<=57 ? (half<0 ? c-48 : 256+16*half+c-48) :
        c>=97 && c<=102 ? (half<0 ? c-87 : 256+16*half+c-87) : -2) &&
        (result<=15 || result>=256);
}
proc mHexStep implements MachineHexStep {
    [c] if (c==32 || c>=9 && c<=13) { [half] return half; }
    [c] var nibble = c>=48 && c<=57 ? c-48 : c>=97 && c<=102 ? c-87 : -1;
    [nibble] if (nibble<0) { [] return -2; }
    [half] if (half<0) { [nibble] return nibble; }
    [mOctetPacket,half,nibble] return mOctetPacket(16*half+nibble);
}

// The first bank also serves as the packed output buffer on publication.
buffer mPos[1]: 0..8388608;
buffer mBias[1]: 0..7168;
buffer mSymbols[262144]: 0..8589934591;
buffer mImage[1048576]: 0..255;
buffer mImage2[1048576]: 0..72057594037927935;

// Emit the validated packet bytes one plane write at a time.
intent MachineEmitLoop<i64>(packet: 1..144115188075855871, rem: 0..7) -> 0..0 {
    uses [MachineWritePlane, MachineImageIndex, MachineError];
    effects [mPos, mImage, mImage2, failAt];
    requires packet == 1 || packet >= 256 && packet <= 144115188075855871;
    ensures result == 0;
}
proc mEmitLoop implements MachineEmitLoop {
    [packet] var p: 1..144115188075855871 = packet;
    [rem] var left: 0..7 = rem;
    [p, left] while (p != 1 && left > 0)
        invariant [p, left] (p == 1 || p >= 256 && p <= 144115188075855871) && left >= 0 && left <= 7;
        decreases [left] left;
    {
        [mPos] if (mPos[0] >= 8388608) {
            [mError] return mError("invalid instruction or image too large");
        }
        [mImageIndex, mPos] var index: 0..1048575 = mImageIndex(mPos[0]);
        [mWritePlane, mImage, mImage2, mPos, p, index] p =
            mWritePlane(mImage[index, 1], mImage2[index, 1], mPos, p);
        [left] left = left - 1;
        [p] if (p != 1 && p < 256) {
            [mError] return mError("invalid instruction or image too large");
        }
    }
    [] return 0;
}

// Check the complete packet once. Splitting a packet across a bank or
// plane boundary is legal. The same index selects both borrowed cells.
intent MachineEmit<i64>(packet: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [MachinePacketRoom, MachinePacketSize, MachineEmitLoop, MachineError];
    effects [mPos, mImage, mImage2, failAt];
    ensures result == 0;
}
proc mEmit implements MachineEmit {
    [mPacketSize, packet] var w: -1..7 = mPacketSize(packet);
    [mPacketRoom, mPos, w] if (mPacketRoom(mPos[0], w) == 0) {
        [mError] return mError("invalid instruction or image too large");
    }
    [packet] if (packet != 1 && (packet < 256 || packet > 144115188075855871)) {
        [mError] return mError("invalid instruction or image too large");
    }
    [mEmitLoop, packet, w] return mEmitLoop(packet, w);
}

intent MachineRaw<i64>(hex: 0..65535) -> 0..0 {
    uses [MachineHexStep, MachineEmit, MachineError];
    effects [byte, len, mPos, mImage, mImage2, failAt];
    ensures result == 0;
}
proc mRaw implements MachineRaw {
    [] var i: 0..2147483647 = 0;
    [] var half: -1..15 = -1;
    [len, hex] var n: 0..2147483647 = len(hex);
    [i, n] while (i < n)
        invariant [i, n, half] i >= 0 && i <= n && half >= -1 && half <= 15;
        decreases [n, i] n - i;
    {
        [mHexStep, half, byte, hex, i] var step: -2..511 = mHexStep(half, byte(hex, i));
        [step] if (step == -2) { [mError] return mError("invalid hex"); }
        [step] if (step >= 256) { [mEmit, step] mEmit(step); [] half = -1; }
        else { [step] half = step; }
        [i] i = i + 1;
    }
    [half] if (half >= 0) { [mError] return mError("incomplete hex"); }
    [] return 0;
}

intent MachineImm<i64>(reg: 0..15, value: -9223372036854775808..9223372036854775807) -> 0..0 {
    uses [MachineMoveStart, MachineMoveTail, MachineEmit];
    effects [mPos, mImage, mImage2, failAt];
    ensures result == 0;
}
proc mImm implements MachineImm {
    [mEmit, mMoveStart, reg, value, mPos] mEmit(mMoveStart(reg, value, mPos[0]));
    [mEmit, mMoveTail, value] return mEmit(mMoveTail(value));
}

// Anonymous label cursor and BSS byte cursor, committed together.
buffer mNext[2]: 0..2147483647;
buffer mRefs[524288]: 0..576460752303423487;
buffer mRefCount[1]: 0..524288;
buffer mLiteral[65536]: 0..262143;
buffer mValues[65536]: 0..65535;
buffer mValueCount[1]: 0..65536;
buffer mDataBytes[1]: 0..8388608;
buffer mPage[1]: 0..4294975488;

// The caller supplies the same name to all three independent tables.
// The checked boundary rejects a missing or ambiguous match.
intent MachineRipEmit<i64>(name: 0..65535, label: 0..68719476735) -> 0..0 {
    uses [MachineControl, MachineMemoryOp, MachineProbeOp, MachineRipRoom, MachineRipPacket, MachineEmit];
    effects [mPos, mImage, mImage2, mRefCount, failAt];
    ensures result == 0;
}
proc mRipEmit implements MachineRipEmit {
    [mControl, name] var c: 0..125385 = mControl(name);
    [mMemoryOp, name] var m: 0..33554431 = mMemoryOp(name);
    [mProbeOp, name] var p: 0..2199023255551 = mProbeOp(name);
    [mRipRoom, mPos, mRefCount, label] var rm: 0..5 = mRipRoom(mPos[0], mRefCount[0], label);
    [mEmit, mRipPacket, c, m, p, rm] return mEmit(mRipPacket(c, m, p, rm));
}

intent MachineRip<i64>(name: 0..65535, label: 0..68719476735) -> 0..0 {
    uses [MachineRipEmit, MachineRelative, MachineError];
    effects [mPos, mImage, mImage2, mRefCount, mRefs, failAt];
    ensures result == 0;
}
proc mRip implements MachineRip {
    [mRipEmit, name, label] mRipEmit(name, label);
    [mPos, mRefCount] if (mPos[0] > 8388604 || mRefCount[0] >= 524288) {
        [mError] return mError("relocation limit");
    }
    [mRefCount] var rc: 0..524287 = mRefCount[0];
    [mRefs, rc, label] if (mRefs[rc] != 0 || label >= 262144 && label % 262144 < 80000) {
        [mError] return mError("relocation limit");
    }
    [mRel, mPos, mRefCount, mRefs, rc, label] return mRel(mPos, mRefCount, mRefs[rc, 1], label);
}
