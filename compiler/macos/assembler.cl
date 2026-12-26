// Reuse the condition IDs of the existing lowering and runtime interface.
// AArch64 compares encode unsigned borrow as !C. Parity is unsupported.
intent A64Condition(cc:0..15) -> 0..15 {
    uses [];
    ensures result == (cc<2 ? cc+6 : cc<4 ? 5-cc : cc<6 ? cc-4 :
        cc<8 ? 15-cc : cc<10 ? cc-4 : cc<12 ? 15 : cc<14 ? 23-cc : 27-cc);
}
fn a64Condition implements A64Condition {
    return [cc] = cc<2 ? cc+6 : cc<4 ? 5-cc : cc<6 ? cc-4 :
        cc<8 ? 15-cc : cc<10 ? cc-4 : cc<12 ? 15 : cc<14 ? 23-cc : 27-cc;
}

// ADRP uses signed page deltas in units of 4096 bytes, independent of
// the Mach-O segment alignment. immlo is in bits 30:29, immhi in 23:5.
intent A64Page<i64>(disp:-1048576..1048575, reg:0..30) -> 0..4294967295 {
    uses [];
    ensures result == 2415919104 + (disp+2097152)%4*536870912
         + (disp+2097152)%2097152/4*32 + reg;
}
fn a64Page implements A64Page {
    return [disp,reg] = 2415919104 + (disp+2097152)%4*536870912
         + (disp+2097152)%2097152/4*32 + reg;
}

// Both B/BL and B.cond measure words from the instruction itself.
intent A64Branch<i64>(disp:-524288..524287, kind:0..15) -> 0..4294967295 {
    uses [];
    requires kind>=14 || (disp>=-262144 && disp<262144);
    ensures result == (kind<14 ? 1409286144 + (disp+524288)%524288*32 + kind :
        (kind==14 ? 335544320 : 2483027968) + (disp+67108864)%67108864);
}
fn a64Branch implements A64Branch {
    return [disp,kind] = kind<14 ? 1409286144 + (disp+524288)%524288*32 + kind :
        (kind==14 ? 335544320 : 2483027968) + (disp+67108864)%67108864;
}

// Shared operand conventions: move, compare, test, add and subtract.
// ADDS and SUBS leave signed overflow available for the following guard.
// The input contract rejects unknown opcodes before emission.
intent A64Register<i64>(opcode:0..255, dst:0..30, src:0..30) -> 0..4294967295 {
    uses [];
    requires opcode==137 || opcode==57 || opcode==133 || opcode==1 || opcode==41;
    ensures result == (opcode==137 ? 2852127712+65536*src+dst :
        opcode==57 ? 3942645791+65536*src+32*dst :
        opcode==133 ? 3925868575+65536*src+32*dst :
        opcode==1 ? 2868903936+65536*src+33*dst :
        3942645760+65536*src+33*dst);
}
proc a64Register implements A64Register {
    [src] var rm = 65536*src;
    [opcode] if (opcode==137) { [rm,dst] return 2852127712+rm+dst; }
    [opcode] if (opcode==57) { [rm,dst] return 3942645791+rm+32*dst; }
    [opcode] if (opcode==133) { [rm,dst] return 3925868575+rm+32*dst; }
    [opcode] if (opcode==1) { [rm,dst] return 2868903936+rm+33*dst; }
    [rm,dst] return 3942645760+rm+33*dst;
}

// Keep 7 bits for the kind and 18 for the symbol. A branch needs
// one aligned instruction. An ADRP pair must fit both words.
intent A64Relocation<i64>(p:0..2097148, label:0..262143, kind:0..126) -> 0..70368744177663 {
    uses [];
    requires p%4==0 && (kind<16 || (kind>=32 && kind%32!=31 && p<=2097144));
    ensures result == (p*262144+label)*128+kind;
}
fn a64Relocation implements A64Relocation {
    return [p,label,kind] = (p*262144+label)*128+kind;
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
intent MacInit(nextLabel[1]:0..262144, position[1]:0..2097152, platform:0..2) -> 0..0 {
    uses [];
    requires nextLabel[0]==0 && position[0]==0 && platform==2;
    updates nextLabel[0] = 80000;
    updates position[0] = 4096;
    ensures result == 0;
}
proc mInit implements MacInit {
    [nextLabel] nextLabel[0] = 80000;
    [position] position[0] = 4096;
    [] return 0;
}

// Publish a relocation only after checking its final offset. The
// supplied slot must be unused and the packed record must match the cursor.
intent A64Commit<i64>(position[1]:0..2097152, total[1]:0..524288, slotCell[1]:0..70368744177663,
                      packed:0..70368744177663) -> 0..0 {
    uses [];
    requires position[0]==packed/33554432 && position[0]%4==0 &&
        position[0]<=(packed%128<16 ? 2097148 : 2097144) && total[0]<524288 && slotCell[0]==0;
    updates slotCell[0] = packed;
    updates total[0] = total[0]+1;
    updates position[0] = position[0]+(packed%128<16 ? 4 : 8);
    ensures result == 0;
}
proc a64Commit implements A64Commit {
    [slotCell,packed] slotCell[0] = packed;
    [total] total[0] = total[0]+1;
    [position,packed] position[0] = position[0]+(packed%128<16 ? 4 : 8);
    [] return 0;
}

intent A64Test<i64>(reg:0..30) -> 0..4294967295 {
    uses [];
    ensures result == 3925868575+reg*65536+reg*32;
}
fn a64Test implements A64Test {
    return [reg] = 3925868575+65568*reg;
}

intent A64Pop<i64>(reg:0..3) -> 4165011424..4165011427 {
    uses [];
    ensures result == 4165011424+reg;
}
fn a64Pop implements A64Pop {
    return [reg] = 4165011424+reg;
}

// Darwin templates and fixed header fields use little-endian words.
// Each pair of lowercase hexadecimal digits represents one image byte.
intent ArmOctet(a:0..255,b:0..255) -> 0..255 {
    uses [];
    requires ((a>=48 && a<=57) || (a>=97 && a<=102)) &&
             ((b>=48 && b<=57) || (b>=97 && b<=102));
    ensures result == 16*(a<=57 ? a-48 : a-87)+(b<=57 ? b-48 : b-87);
}
fn armOctet implements ArmOctet {
    let upperDigit [a] = a<=57 ? a-48 : a-87;
    let lowerDigit [b] = b<=57 ? b-48 : b-87;
    return [upperDigit,lowerDigit] = upperDigit*16+lowerDigit;
}

unverified proc mError(msg) uses [failAt] {
    [failAt,msg] return failAt(0,"macos-arm64",msg);
}

// A fixed word contains four byte pairs. Only a single space can
// separate adjacent words. Reject truncated words before reading them.
unverified proc mRaw(hex) uses [len,byte,mError,mByte,armOctet] {
    [len,hex] var n = len(hex);
    [n] if (n%9!=8) { [mError] return mError("incomplete word"); }
    [] var i = 0;
    [i,n] while (i<n) {
        [i,byte,hex] if (i && byte(hex,i-1)!=32) { [mError] return mError("invalid word separator"); }
        [] var j = 0;
        [j] while (j<8) {
            [mByte,armOctet,byte,hex,i,j] mByte(armOctet(byte(hex,i+j),byte(hex,i+j+1)));
            [j] j = j+2;
        }
        [i] i = i+9;
    }
    [] return 0;
}

// MOVZ or MOVN initializes all four lanes. Replace only differing lanes
// with MOVK. Taking the one's complement avoids negating INT64_MIN.
unverified proc mImm(reg,value) uses [mDword] {
    [value] var v = value<0 ? -1-value : value;
    [value] var base = value<0 ? 2457862144 : 3531603968;
    [] var shift = 0;
    [v,base] while (v || base!=4068474880) {
        [v] var half = v%65536;
        [half,v] if (half || !v) {
            [base,value] if (base==4068474880 && value<0) { [half] half = 65535-half; }
            [mDword,base,reg,half,shift] mDword(base+reg+32*half+shift);
            [] base = 4068474880;
        }
        [v] v = v/65536;
        [shift] shift = shift+2097152;
    }
    [] return 0;
}

// One record holds the instruction offset, symbol and relocation kind.
// 0..13 are condition codes, 14 is B, 15 is BL. ADRP pairs encode
// address/load/store as 32/64/96 plus the register number.
// Kind 16 is a definition. Bind the label at the aligned cursor
// immediately, consuming neither image bytes nor relocation slots.
unverified proc mRel(label,kind) uses [macMark,mSymbols,mPos,a64Relocation,mRefs,mRefCount,a64Commit] {
    [kind] if (kind==16) {
        [macMark,label,mSymbols,mPos] return macMark(mSymbols[label,1],mPos[0]);
    }
    [a64Relocation,mPos,label,kind] var ref = a64Relocation(mPos[0],label,kind);
    [a64Commit,mPos,mRefCount,mRefs,ref] return a64Commit(mPos,mRefCount,mRefs[mRefCount[0],1],ref);
}

// A conditional branch reaches only +/-1 MiB. For a possible distant
// destination, branch over a full-range B on the inverse condition.
unverified proc mIf(cc,label) uses [a64Condition,mSymbols,mPos,mRel,mDword,mError] {
    [a64Condition,cc] var cond = a64Condition(cc);
    [cond] if (cond==15) { [mError] return mError("unsupported condition"); }
    [mSymbols,label] var sym = mSymbols[label];
    [sym,mPos] if (sym ? sym/4>=mPos[0]-1048576 : mPos[0]>=1048576) {
        [mRel,label,cond] return mRel(label,cond);
    }
    [mDword,cond] mDword(1409286209+cond-2*(cond%2));
    [mRel,label] return mRel(label,14);
}

// mLink has saved the code extent. It next starts the header at zero,
// so patch directly at each checked relocation with no cursor restore.
// ADRP and its page use are consecutive. A64PageUse rejects unaligned
// loads and stores before selecting a scaled offset.
unverified proc mPatch() uses [mRefs,mRefCount,mSymbols,mPage,mDataBytes,mPos,mDword,mError,a64Branch,a64Page,a64Base,a64PageUse] {
    [] var i = 0;
    [i,mRefCount] while (i<mRefCount[0]) {
        [mRefs,i] var ref = mRefs[i];
        [ref] var p = ref/33554432;
        [ref] var kind = ref%128;
        [mSymbols,ref] var sym = mSymbols[ref/128%262144];
        [sym] if (!sym) { [mError] return mError("unresolved label"); }
        [mPos,p] mPos[0] = p;
        [kind] if (kind<16) {
            [sym] if (sym%4!=1 || sym/4%4) { [mError] return mError("invalid branch destination"); }
            [mDword,a64Branch,sym,p,kind] mDword(a64Branch((sym/4-p)/4,kind));
        } else {
            [sym,mPage,mDataBytes] var address = sym/4 + (sym%4==1 ? 0 : mPage[0]+(sym%4==2 ? mDataBytes[0] : 0));
            [a64Base,kind] var rn = a64Base(kind);
            [mDword,a64Page,address,p,rn] mDword(a64Page(address/4096-p/4096,rn));
            [address] var pageOff = address%4096;
            [mDword,a64PageUse,kind,pageOff] mDword(a64PageUse(kind,pageOff));
        }
        [i] i = i+1;
    }
    [] return 0;
}
