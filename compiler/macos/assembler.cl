// The code tag and alignment imply a whole number of instructions
// between the target and this branch. The image starts after its header.
intent A64Displacement<i64>(binding:1..8388609, p:4096..2097148) -> -524287..524287 {
    uses [];
    requires binding%16==1 && p%4==0;
    ensures result == (binding/4-p)/4;
}
fn a64Displacement implements A64Displacement {
    return [binding,p] = (binding/4-p)/4;
}

// B/BL and B.cond measure words from the branch itself. Kinds 17..30
// start a long conditional branch by skipping one word on the inverse
// condition. A full-range B follows, relative to its own address.
intent A64Branch<i64>(disp:-524288..524287, kind:0..30) -> 0..4294967295 {
    uses [];
    requires kind!=16 && (kind>=14 || (disp>=-262144 && disp<262144)) && (kind<16 || disp==2);
    ensures result == (kind>16 ? 1409286144+64+(kind-17)+((kind-17)%2==0 ? 1 : -1) :
        kind<14 ? 1409286144 + (disp+524288)%524288*32 + kind :
        (kind==14 ? 335544320 : 2483027968) + (disp+67108864)%67108864);
}
fn a64Branch implements A64Branch {
    let condition [kind] = kind-17;
    let inverse [condition] = condition%2==0 ? condition+1 : condition-1;
    return [disp,kind,inverse] = kind>16 ? 1409286208+inverse :
        kind<14 ? 1409286144 + (disp+524288)%524288*32 + kind :
        (kind==14 ? 335544320 : 2483027968) + (disp+67108864)%67108864;
}

// Keep 7 bits for the kind and 18 for the symbol. Long branches
// and page-relative references each occupy two instructions.
intent A64Relocation<i64>(p:0..2097148, label:0..262143, kind:0..126) -> 0..70368744177663 {
    uses [];
    requires p%4==0 && (kind<16 || (p<=2097144 &&
        ((kind>=17 && kind<=30) || (kind>=32 && kind%32!=31))));
    ensures result == (p*262144+label)*128+kind;
}
fn a64Relocation implements A64Relocation {
    return [p,label,kind] = (p*262144+label)*128+kind;
}

// Publish a relocation with the instruction width determined by its kind.
// A conditional branch can reach 1 MiB backwards. An unbound destination
// may be anywhere ahead up to the image limit. Reserve B.!cond and B if
// the shorter encoding is not guaranteed to reach it. A long branch
// stores the native condition plus 17. Code 16 never reaches the table.
intent A64Commit<i64>(position[2]:0..2097152, slotCell[1]:0..70368744177663,
                      label:0..262143, kind:0..126, binding:0..8589934591) -> 0..0 {
    uses [A64Relocation];
    requires position[0]>=4096 && position[0]<=2097148 && position[0]%4==0 && position[1]<524288 && slotCell[0]==0 &&
        (kind<16 || (kind>=32 && kind%32!=31)) &&
        (kind>=32 || binding==0 || (binding%16==1 && binding/4<=position[0])) &&
        (position[0]<=2097144 || (kind<16 && (kind>=14 || binding==0 || binding/4>=position[0]-1048576)));
    updates slotCell[0] = (position[0]*262144+label)*128+kind+
        (kind<14 && (binding==0 ? position[0]<1048576 : binding/4<position[0]-1048576) ? 17 : 0);
    updates position[1] = position[1]+1;
    updates position[0] = position[0]+(kind>=32 ||
        (kind<14 && (binding==0 ? position[0]<1048576 : binding/4<position[0]-1048576)) ? 8 : 4);
    ensures result == 0;
}
proc a64Commit implements A64Commit {
    [position,kind,binding] var far:0..1 = kind<14 &&
        (binding==0 ? position[0]<1048576 : binding/4<position[0]-1048576) ? 1 : 0;
    [kind,far] var encoded = kind+17*far;
    [slotCell,a64Relocation,position,label,encoded] slotCell[0] = a64Relocation(position[0],label,encoded);
    [position] position[1] = position[1]+1;
    [position,kind,far] position[0] = position[0]+(kind>=32 || far==1 ? 8 : 4);
    [] return 0;
}

// The ADRP destination is also the base of the following instruction.
// A store cannot clobber its source. For STR X16 choose X17 instead.
intent A64Base<i64>(kind:32..126) -> 0..30 {
    uses [];
    requires kind%32!=31;
    ensures result == (kind<96 ? kind%32 : kind==112 ? 17 : 16);
}
fn a64Base implements A64Base {
    return [kind] = kind<96 ? kind%32 : kind==112 ? 17 : 16;
}

// ADRP uses signed page deltas in units of 4096 bytes, independent of
// the Mach-O segment alignment. immlo is in bits 30:29, immhi in 23:5.
intent A64Page<i64>(address:0..4294967295, p:0..2097148, kind:32..126) -> 0..4294967295 {
    uses [A64Base];
    requires kind%32!=31;
    ensures result == 2415919104 + (address/4096-p/4096+2097152)%4*536870912
         + (address/4096-p/4096+2097152)%2097152/4*32 + (kind<96 ? kind%32 : kind==112 ? 17 : 16);
}
fn a64Page implements A64Page {
    let disp [address,p] = address/4096-p/4096;
    return [disp,kind,a64Base] = 2415919104 + (disp+2097152)%4*536870912
         + (disp+2097152)%2097152/4*32 + a64Base(kind);
}

// ADD uses an unscaled offset. LDR and STR encode units of eight bytes.
intent A64PageUse<i64>(kind:32..126, pageOff:0..4095) -> 0..4294967295 {
    uses [A64Base];
    requires kind%32!=31 && (kind<64 || pageOff%8==0);
    ensures result == (kind<64 ? 2432696320+pageOff*1024 :
        (kind<96 ? 4181721088 : 4177526784)+pageOff*128)
        + (kind<96 ? kind%32 : kind==112 ? 17 : 16)*32 + kind%32;
}
fn a64PageUse implements A64PageUse {
    let inst [kind,pageOff] = kind<64 ? 2432696320+pageOff*1024 :
        (kind<96 ? 4181721088 : 4177526784)+pageOff*128;
    return [inst,a64Base,kind] = inst+a64Base(kind)*32+kind%32;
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

// Negative requests define labels. -1 marks the current instruction.
// Other definitions reserve the requested bytes in BSS and return
// the label. Conditions, B, BL and page references use nonnegative kinds.
unverified proc mRel(label,kind) uses [macDefine,mSymbols,mPos,mNext,mRefs,mZero,a64Commit] {
    [kind] if (kind<0) {
        [macDefine,mSymbols,label,mPos,mZero,mNext,kind] return macDefine(mSymbols[label,1],mPos,mZero,mNext,label,kind);
    }
    [a64Commit,mPos,mRefs,label,kind,mSymbols] return
        a64Commit(mPos,mRefs[mPos[1],1],label,kind,mSymbols[label]);
}

// macHeader has saved the code extent. It next starts the header at zero,
// so patch directly at each checked relocation with no cursor restore.
// ADRP and its page use are consecutive. A64PageUse rejects unaligned
// loads and stores before selecting a scaled offset.
unverified proc mPatch() uses [mRefs,mSymbols,mPage,mDataBytes,mPos,mImm,failAt,a64Branch,a64Displacement,a64Page,a64PageUse] {
    [] var i = 0;
    [i,mPos] while (i<mPos[1]) {
        [mRefs,i] var ref = mRefs[i];
        [ref] var p = ref/33554432;
        [ref] var kind = ref%128;
        [mSymbols,ref] var sym = mSymbols[ref/128%262144];
        [sym] if (!sym) { [failAt] return failAt(0,"macos-arm64","unresolved label"); }
        [mPos,p] mPos[0] = p;
        [kind] if (kind<32) {
            [kind] if (kind>=16) {
                [mImm,a64Branch,kind] mImm(-1,a64Branch(2,kind));
            }
            [mImm,a64Branch,a64Displacement,sym,mPos,kind] mImm(-1,
                a64Branch(a64Displacement(sym,mPos[0]),kind<16 ? kind : 14));
        } else {
            [sym,mPage,mDataBytes] var address = sym/4 + (sym%4==1 ? 0 : mPage[0]+(sym%4==2 ? mDataBytes[0] : 0));
            [mImm,a64Page,address,p,kind] mImm(-1,a64Page(address,p,kind));
            [address] var pageOff = address%4096;
            [mImm,a64PageUse,kind,pageOff] mImm(-1,a64PageUse(kind,pageOff));
        }
        [i] i = i+1;
    }
    [] return 0;
}
