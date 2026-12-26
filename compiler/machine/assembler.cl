// A leading 1 above the last octet preserves zero bytes at either end.
// In memory the least significant byte comes first. At most seven bytes
// fit together with this marker in a positive signed 64-bit integer.
intent MachineWriteOctet<i64>(cell[1]:0..255, cursorCell[1]:0..2097152,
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

// REX.W, opcode, register-direct ModR/M.
intent MachineRegisters<i64>(opcode:0..255, dst:0..15, src:0..15) -> 16777216..33554431 {
    uses [PairBytes];
    ensures result==((256+(192+8*(src%8)+dst%8))*256+opcode)*256+(72+4*(src/8)+dst/8);
}
proc mRR implements MachineRegisters {
    [pairBytes,dst,src] var pair = pairBytes(dst,src);
    [pair,dst,src] assert pair/256==72+4*(src/8)+dst/8 && pair%256==192+8*(src%8)+dst%8;
    [pair,opcode] return ((256+pair%256)*256+opcode)*256+pair/256;
}

// REX.B is required only for R8 through R15.
intent MachinePush(reg:0..15) -> 336..87873 {
    uses [StackPrefix];
    ensures result==(reg<8 ? 256+80+reg : (256+80+reg%8)*256+65);
}
proc mPush implements MachinePush {
    [stackPrefix,reg] var prefix = stackPrefix(reg);
    [reg] var lastByte = 256+80+reg%8;
    [prefix,lastByte] return prefix==0 ? lastByte : lastByte*256+prefix;
}

intent MachinePop(reg:0..15) -> 344..89921 {
    uses [StackPrefix];
    ensures result==(reg<8 ? 256+88+reg : (256+88+reg%8)*256+65);
}
proc mPop implements MachinePop {
    [stackPrefix,reg] var prefix = stackPrefix(reg);
    [reg] var lastByte = 256+88+reg%8;
    [prefix,lastByte] return prefix==0 ? lastByte : lastByte*256+prefix;
}

// SETcc AL followed by MOVZX EAX,AL. This clears the rest of RAX.
intent MachineBoolean<i64>(cc:0..15) -> 281474976710656..562949953421311 {
    uses [ConditionBytes];
    ensures result==(((((256+192)*256+182)*256+15)*256+192)*256+144+cc)*256+15;
}
proc mBool implements MachineBoolean {
    [conditionBytes,cc] var opByte = conditionBytes(cc)%256;
    [opByte] return (((((256+192)*256+182)*256+15)*256+192)*256+opByte)*256+15;
}

// The displacement follows the two bytes of Jcc or the three bytes
// of a RIP-relative memory instruction. It is linked separately.
intent MachineBranch(cc:0..15) -> 98319..102159 {
    uses [ConditionBytes];
    ensures result==(256+128+cc)*256+15;
}
proc mBranch implements MachineBranch {
    [conditionBytes,cc] return (256+conditionBytes(cc)/256)*256+15;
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
// The upper word is signed. mDword writes its low 32 bits.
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

// The checked constructors limit output to seven bytes. Only the
// selection of the backing bank and the replay loop remain here.
unverified proc mEmit(packet) uses [mWriteOctet,mPos,mImage,mImage2,mError] {
    [packet] while (packet!=1) {
        [mPos] var p = mPos[0];
        [packet,p] if (packet<256 || packet>144115188075855871 || p<0 || p>=2097152) {
            [mError] return mError("invalid instruction or image too large");
        }
        [p] if (p<1048576) {
            [p,mWriteOctet,mImage,mPos,packet] packet = mWriteOctet(mImage[p,1],mPos,packet);
        } else {
            [p,mWriteOctet,mImage2,mPos,packet] packet = mWriteOctet(mImage2[p-1048576,1],mPos,packet);
        }
    }
    [] return 0;
}

unverified proc mImm(reg,value) uses [mMoveHead,mEmit,mUpperWord,mDword] {
    [mMoveHead,reg,value] var head = mMoveHead(reg,value);
    [mEmit,head] mEmit(head);
    [mDword,value] mDword(value);
    [head,mDword,value,mUpperWord] return head>=16777216 ? 0 : mDword(mUpperWord(value));
}

unverified proc mRip(opcode,reg,label) uses [mEmit,mRipHead,mRel,mPos,mRefCount,mRefs] {
    [mEmit,mRipHead,opcode,reg] mEmit(mRipHead(opcode,reg));
    [mRel,label,mPos,mRefCount,mRefs] return mRel(mPos,mRefCount,mRefs[mRefCount[0],1],label);
}

unverified proc mIf(cc,label) uses [mEmit,mBranch,mRel,mPos,mRefCount,mRefs] {
    [mEmit,mBranch,cc] mEmit(mBranch(cc));
    [mRel,label,mPos,mRefCount,mRefs] return mRel(mPos,mRefCount,mRefs[mRefCount[0],1],label);
}

unverified proc mJump(label) uses [mByte,mRel,mPos,mRefCount,mRefs] {
    [mByte] mByte(233);
    [mRel,label,mPos,mRefCount,mRefs] return mRel(mPos,mRefCount,mRefs[mRefCount[0],1],label);
}

unverified proc mCall(label) uses [mByte,mRel,mPos,mRefCount,mRefs] {
    [mByte] mByte(232);
    [mRel,label,mPos,mRefCount,mRefs] return mRel(mPos,mRefCount,mRefs[mRefCount[0],1],label);
}
