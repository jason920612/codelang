// Bit 46 marks a second word. Preserve the original PC below the tag
// and advance by four only for that word.
// The low two binding bits distinguish code, zero-fill storage and
// literal bytes. Branches must resolve to an aligned code label. A zero
// binding is unresolved and cannot reach either instruction encoder.
intent A64Address<i64>(position[2]:0..2097152, binding:1..8589934591, ref:137438953472..140737488355327,
                       text:16384..2097152, data:0..2097152) -> 0..2151677951 {
    uses [];
    requires text%16384==0 && data%8==0 && text+data<=2097152 &&
        ref/33554432%2097152>=4096 && (ref<70368744177664 || ref%128>=17) &&
        ref/33554432%2097152+4*(ref/70368744177664)<=2097148 &&
        ref/33554432%4==0 && ref/33554432%2097152+(ref%128<16 ? 4 : 8)<=text &&
        (binding%4==1 ? binding%16==1 && binding/4>=4096 && binding/4<=text :
        ref%128>=32 && (binding%4==2 ? binding/4%8==0 : binding%4==3 && binding/4<data));
    updates position[0] = ref/33554432%2097152+4*(ref/70368744177664);
    ensures result == binding/4+(binding%4==1 ? 0 : text+(binding%4==2 ? data : 0));
}
proc a64Address implements A64Address {
    [position,ref] position[0] = ref/33554432%2097152+4*(ref/70368744177664);
    [binding,text,data] return binding/4+(binding%4==1 ? 0 : text+(binding%4==2 ? data : 0));
}

// Even if every instruction needs a fixup, (2097152-4096)/4 = 523264
// records leave room for the two-cell view within 524288 slots. Record
// two repeats the first with bit 46 set. A single word leaves it clear.
// A conditional branch can reach 1 MiB backwards. An unbound destination
// may be anywhere ahead up to the image limit. Reserve B.!cond and B if
// the shorter encoding is not guaranteed to reach it. A long branch
// stores the native condition plus 17. Code 16 never reaches the table.
// Both record cells are nonnegative and their sum fits i64. Test them
// together. A two-word address needs room for both words. Only a bound
// conditional branch can need a second word at the last legal position.
intent A64Commit<i64>(position[2]:0..2097152, slotCell[2]:0..140737488355327,
                      label:0..262143, kind:0..126, binding:0..8589934591) -> 0..0 {
    uses [];
    requires position[0]>=4096 && position[0]<=2097148 && position[0]%4==0 && position[1]*4<=position[0]-4096 &&
        slotCell[0]+slotCell[1]==0 && (kind<16 || kind>=32 && kind%32!=31) &&
        (kind>=32 ? position[0]<=2097144 :
         binding==0 || binding%16==1 && binding/4<=position[0] &&
             (kind>=14 || position[0]<=2097144 || binding/4>=position[0]-1048576));
    updates slotCell[0] = (position[0]*262144+label)*128+kind+
        (kind<14 && (binding==0 ? position[0]<1048576 : binding/4<position[0]-1048576) ? 17 : 0);
    updates slotCell[1] = kind>=32 || (kind<14 && (binding==0 ? position[0]<1048576 : binding/4<position[0]-1048576)) ?
        70368744177664+(position[0]*262144+label)*128+kind+(kind<14 ? 17 : 0) : 0;
    updates position[1] = position[1]+(kind>=32 || (kind<14 && (binding==0 ? position[0]<1048576 : binding/4<position[0]-1048576)) ? 2 : 1);
    updates position[0] = position[0]+(kind>=32 ||
        (kind<14 && (binding==0 ? position[0]<1048576 : binding/4<position[0]-1048576)) ? 8 : 4);
    ensures result == 0;
}
proc a64Commit implements A64Commit {
    [position,kind,binding] var far:0..1 = kind<14 &&
        (binding==0 ? position[0]<1048576 : binding/4<position[0]-1048576) ? 1 : 0;
    [kind,far] var encoded = kind+17*far;
    [slotCell,position,label,encoded] slotCell[0] = (position[0]*262144+label)*128+encoded;
    // Short branches end at BL (15). All higher encoded kinds
    // consume a pair of words and two consecutive records.
    [slotCell,encoded] slotCell[1] = encoded>15 ? 70368744177664+slotCell[0] : 0;
    [position,encoded] position[1] = position[1]+(encoded>15 ? 2 : 1);
    [position,encoded] position[0] = position[0]+(encoded>15 ? 8 : 4);
    [] return 0;
}

// The page instruction's destination is also the following base. ADD
// uses a byte offset, LDR and STR use aligned eight-byte units. A long
// branch skips its B on the inverse condition, relative to the first PC.
intent A64Word<i64>(address:0..4294967295, p:4096..2097148,
                    kind:0..126, second:0..1) -> 0..4294967295 {
    uses [];
    requires p%4==0 && (kind<32 ? kind<=30 && kind!=16 && address<=2097152 && address%4==0 &&
        (kind>16 || second==0) && (kind>=14 || (address-p>=-1048576 && address-p<1048576)) :
        kind%32!=31 && (kind<64 || address%8==0));
    ensures result == (kind<32 ?
        (kind>16 && second==0 ? 1409286144+64+(kind-17)+((kind-17)%2==0 ? 1 : -1) :
        kind<14 ? 1409286144+((address-p)/4+524288)%524288*32+kind :
        (kind==15 ? 2483027968 : 335544320)+((address-p)/4+67108864)%67108864) :
        second==0 ?
        2415919104+(address/4096-p/4096+2097152)%4*536870912+
        (address/4096-p/4096+2097152)%2097152/4*32+(kind<96 ? kind%32 : kind==112 ? 17 : 16) :
        (kind<64 ? 2432696320+address%4096*1024 :
        (kind<96 ? 4181721088 : 4177526784)+address%4096*128)
        +(kind<96 ? kind%32 : kind==112 ? 17 : 16)*32+kind%32);
}
proc a64Word implements A64Word {
    [kind] if (kind<32) {
        [address,p] var displacement = (address-p)/4;
        [kind] var condition = kind-17;
        [condition] var inverse = condition%2==0 ? condition+1 : condition-1;
        [displacement,kind,inverse,second] return kind>16 && second==0 ? 1409286208+inverse :
            kind<14 ? 1409286144+(displacement+524288)%524288*32+kind :
            (kind==15 ? 2483027968 : 335544320)+(displacement+67108864)%67108864;
    }
    // A store to X16 uses X17 as its scratch register.
    [kind] var base = kind<96 ? kind%32 : kind==112 ? 17 : 16;
    [second] if (second==0) {
        [address,p] var disp = address/4096-p/4096;
        [disp,base] return 2415919104+(disp+2097152)%4*536870912+
            (disp+2097152)%2097152/4*32+base;
    }
    [address] var pageOff = address%4096;
    [kind,pageOff] var inst = kind<64 ? 2432696320+pageOff*1024 :
        (kind<96 ? 4181721088 : 4177526784)+pageOff*128;
    [inst,base,kind] return inst+base*32+kind%32;
}

// Initialize the two cursors together. Both must be zero on entry.
intent MacInit(nextLabel[1]:0..262144, position[2]:0..2097152, platform:0..2) -> 0..0 {
    uses [];
    requires nextLabel[0]==0 && position[0]==0 && position[1]==0 && platform==2;
    updates nextLabel[0] = 80000;
    updates position[0] = 4096;
    ensures result == 0;
}
proc mInit implements MacInit {
    [nextLabel] nextLabel[0] = 80000;
    [position] position[0] = 4096;
    [] return 0;
}

// After every four pairs, skip one mandatory space. The cursor
// finishes one beyond the text length, so an empty word is rejected.
intent ArmHexNext(text:string,i:0..4094) -> 2..4097 {
    uses [];
    requires #text>=8 && #text%9==8 && i+1<#text && i%9<8 && i%9%2==0 &&
        (i%9!=6 || i+2==#text || text[i+2]==32);
    ensures result == i+(i%9==6 ? 3 : 2);
}
fn armHexNext implements ArmHexNext {
    return [i] = i+(i%9==6 ? 3 : 2);
}

// Decode two lowercase hex digits and mark the result as one byte.
intent ArmOctet<i64>(a:0..255,b:0..255) -> 4294967296..4294967551 {
    uses [];
    requires ((a>=48 && a<=57) || (a>=97 && a<=102)) &&
             ((b>=48 && b<=57) || (b>=97 && b<=102));
    ensures result == 4294967296+16*(a<=57 ? a-48 : a-87)+(b<=57 ? b-48 : b-87);
}
fn armOctet implements ArmOctet {
    let upperDigit [a] = a<=57 ? a-48 : a-87;
    let lowerDigit [b] = b<=57 ? b-48 : b-87;
    return [upperDigit,lowerDigit] = 4294967296+upperDigit*16+lowerDigit;
}

// Negative kinds define labels. -1 marks code, other definitions reserve
// bytes in BSS. Nonnegative kinds below 127 reserve instructions.
// The linker uses mode 159 to apply a relocation after layout.
// Mode 127 emits a word or tagged byte. Modes 128..158 load X0..X30.
unverified proc mPatch(value,kind) uses [macDefine,mSymbols,mPos,mNext,mRefs,mZero,a64Commit,a64Address,mPage,mDataBytes,a64Word,a64Packet,a64Scale,mImage,mImage2,macPut] {
    [kind] if (kind<0) {
        [macDefine,mSymbols,value,mPos,mZero,mNext,kind] return macDefine(mSymbols[value,1],mPos,mZero,mNext,value,kind);
    }
    [kind] if (kind<127) {
        [a64Commit,mPos,mRefs,value,kind,mSymbols] return
            a64Commit(mPos,mRefs[mPos[1],2],value,kind,mSymbols[value]);
    }
    [kind] if (kind==159) {
        [a64Address,mPos,mSymbols,value,mPage,mDataBytes] var address =
            a64Address(mPos,mSymbols[value/128%262144],value,mPage[0],mDataBytes[0]);
        [a64Word,address,mPos,value] value = a64Word(address,mPos[0],value%128,value/70368744177664);
    }
    // The packet marker carries either a new MOV lane or a pending byte tail.
    [] var packet = 0;
    [packet] while (packet!=4) {
        [a64Packet,kind,value,packet,a64Scale] packet = a64Packet(kind,
            value,packet,value<0 ? -1-value : value,a64Scale(packet));
        [packet] if (packet>=256) {
            [packet,macPut,mImage,mImage2,mPos] packet = macPut(
                mImage[mPos[0]%1048576,1],mImage2[mPos[0]%1048576,1],mPos,packet);
        }
    }
    [] return 0;
}
