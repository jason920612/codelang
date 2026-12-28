// RBP-relative displacements use a signed byte down to -128. Larger
// slots use a signed 32-bit displacement packed by mLocal.
intent MachineDisplacement(position: 0..63) -> -512..248 {
    uses [];
    ensures result == (position < 16 ? 256 - 8*(position+1) : -8*(position+1))
        && (position < 16 ? result >= 128 : result < -128);
}
proc mDisplacement implements MachineDisplacement {
    [position] if (position<16) {
        [position] return 248-8*position;
    }
    [position] return -8*(position+1);
}

// The event suffix must begin at a parameter boundary. A second
// input may either start another parameter or finish the same record.
// The end of the signature is necessarily a parameter boundary.
intent MachineEventGroup(first:0..1048575, last:0..1048575, reported:0..1) -> 0..1 {
    uses [];
    ensures result==((first==0 || first/16>0 && first%16==1) &&
        (reported==0 ? last==first : last==0 || last/16>0 && last%16==1 ||
            first>0 && last/16==first/16 && last%16==2) ? 1 : 0);
}
proc mEventGroup implements MachineEventGroup {
    [first] if (first!=0 && (first<16 || first%16!=1)) { [] return 0; }
    [reported] if (reported==0) { [first,last] return last==first ? 1 : 0; }
    [last] if (last==0 || last>=16 && last%16==1) { [] return 1; }
    [first,last] return first!=0 && first/16==last/16 && last%16==2 ? 1 : 0;
    // Zero denotes a scalar. All valid record indices start at 16.
    proof { split first at 1; }
}

// Reserve a trailing line and, when declared, a tagged input status.
// Ordinary entries use all their parameters as startup arguments.
intent MachineStartup(params:0..8, lastWidth:0..1024, events:0..1, reported:0..1,
                      first:0..1048575, last:0..1048575) -> -1..8 {
    uses [MachineEventGroup];
    ensures result == (events==0 ? params :
        params<=reported || lastWidth!=0 ? -1 :
        ((first==0 || first/16>0 && first%16==1) &&
         (reported==0 ? last==first : last==0 || last/16>0 && last%16==1 ||
            first>0 && last/16==first/16 && last%16==2) ? params-1-reported : -1))
        && (events==0 || result<0 || result+reported+1==params && result<=7);
}
proc mStartup implements MachineStartup {
    [events] if (events==0) { [params] return params; }
    [lastWidth,params,reported,mEventGroup,first,last] if (lastWidth!=0 || params<=reported || mEventGroup(first,last,reported)==0) { [] return -1; }
    [params,reported] return params-1-reported;
    // The high bits identify the record. Below 16 only zero is valid.
    proof { split first at 16; }
}

// Reserve every scalar and fixed array before consuming variable input.
// A named event view still consumes one fill. A command view charges
// its actual length later, except for a zero-filled named output.
// At most four header words and 1024 words per argument. Steps
// eight through ten emit the tail without touching either array.
intent MachineMandatory<i64>(prior:1..8196, events:0..1, step:0..10, startup:0..8, widths[8]:0..1024,
        names[8]:-9223372036854775808..9223372036854775807) -> 1..8196 {
    uses [];
    requires prior<=4+1024*step;
    ensures result==prior+(step>=startup ? 0 : names[step]!=0 ? events : widths[step]==0 ? 1 : widths[step]) &&
        result>=prior && result<=4+1024*(step+1);
}
proc mMandatory implements MachineMandatory {
    [step,startup] if (step>=startup) { [prior] return prior; }
    [step,prior] assert step<8 && prior<=7172;
    [names,step] if (names[step]!=0) { [prior,events] return prior+events; }
    [prior,widths,step] return prior+(widths[step]>0 ? widths[step] : 1);
    proof { split step at 8; }
}

// Both event and command mappings borrow an earlier checked length.
// -1 selects a fixed array or scalar. -2 rejects an invalid binding.
intent MachineEventStorage(heap[1]:0..1, named:0..1,
        width:0..1024, position:0..7, length:0..7) -> -2..7 {
    uses [];
    updates heap[0]=named==1 && width==1 && length<position ? 1 : heap[0];
    ensures result==(named==0 ? -1 : width==1 && length<position ? length : -2)
        && (result<0 || result<position);
}
proc mEventStorage implements MachineEventStorage {
    [named,width,length,position] var active=named==1 && width==1 && length<position ? 1 : 0;
    [heap,active] heap[0]=active==1 ? 1 : heap[0];
    [named,active,length] return named==0 ? -1 : active==1 ? length : -2;
}

// CMP RAX,imm32 sign-extends the last legal start. With JA, every
// negative index also exceeds this nonnegative unsigned limit.
intent MachineIndexGuard<i64>(cells:1..2097152, width:1..1024) -> 281474976710656..562949953421311 {
    uses [];
    requires width<=cells;
    ensures result==281474976710656+15688+(cells-width)*65536 && cells-width>=0 && cells-width<=2097151;
}
fn mIndexGuard implements MachineIndexGuard {
    return [cells,width] = ((4294967296+cells-width)*256+61)*256+72;
}

// MOV reg,[RBP+disp8/32]. The low three bits select the ModR/M
// register. REX.R adds eight for the high registers.
intent MachineSlotLoad<i64>(position:0..63, reg:0..15) -> 4294967296..144115188075855871 {
    uses [MachineDisplacement];
    ensures result==(position<16 ?
        (((256+248-8*position)*256+69+8*(reg%8))*256+139)*256+72+4*(reg/8) :
        (((8589934592-8*(position+1))*256+133+8*(reg%8))*256+139)*256+72+4*(reg/8));
}
proc mSlotLoad implements MachineSlotLoad {
    [mDisplacement,position] var offset=mDisplacement(position);
    [position] if (position<16) {
        [offset,reg] return (((256+offset)*256+69+8*(reg%8))*256+139)*256+72+4*(reg/8);
    }
    [offset,reg] return (((8589934592+offset)*256+133+8*(reg%8))*256+139)*256+72+4*(reg/8);
}

// Capture the capacity register load at the declaration, independently
// of the current view length. The low bit marks a guarded allocation.
// Keep zero for non-owners, including scalars that reuse a former slot.
intent MachineHeapBind<i64>(live[1]:0..8589934591, used[1]:0..1, layout:0..15) -> 0..0 {
    uses [MachineSlotLoad];
    updates live[0]=(((256+248-8*(layout/2))*256+77)*256+139)*256+72;
    updates used[0]=1;
    ensures result==0;
}
proc mHeapBind implements MachineHeapBind {
    [layout] var capacity=layout/2;
    [capacity] assert capacity<=7;
    [mSlotLoad,capacity] var packet=mSlotLoad(capacity,1);
    [packet] assert packet>=4294967296 && packet<=8589934591;
    [live,packet] live[0]=packet;
    [used] used[0]=1;
    [] return 0;
}

// A return visits the entire frame but retires only this block's
// descriptors. Enclosing scopes can still be used on a sibling path.
// The caller emits the old capacity load before freeing the pointer.
intent MachineHeapLeave<i64>(live[1]:0..8589934591, owner:0..63, first:0..64) -> 0..8589934591 {
    uses [];
    updates live[0]=owner<first ? live[0] : 0;
    ensures result==live[0];
}
proc mHeapLeave implements MachineHeapLeave {
    [live] var packet=live[0];
    [owner,first,live,packet] live[0]=owner>=first ? 0 : packet;
    [packet] return packet;
}

// LEA RDX,[RAX/RCX+disp32] computes the exclusive end of the loan.
intent MachineViewEnd<i64>(base:0..1, width:1..1024) -> 72057594037927936..144115188075855871 {
    uses [];
    ensures result==(((4294967296+8*width)*256+(144+base))*256+141)*256+72;
}
fn mViewEnd implements MachineViewEnd {
    return [base,width] = (((4294967296+width*8)*256+144+base)*256+141)*256+72;
}

// PUSH qword [RBP-8*(position+1)] leaves all source registers intact.
intent MachinePushParam(position:0..7) -> 16777216..33554431 {
    uses [];
    ensures result==16777216+255+117*256+(248-8*position)*65536;
}
fn mPushParam implements MachinePushParam {
    return [position] = ((256+248-8*position)*256+117)*256+255;
}

// The iteration count is already in RAX. Load the base in R13, copy
// the count into R14 and leave RAX intact for the empty-view guard.
intent MachineViewSetup<i64>(position:0..7) -> 127940589280660300..127940590220184396 {
    uses [];
    ensures result==127940586059434828+(248-8*position)*16777216;
}
fn mViewSetup implements MachineViewSetup {
    return [position] = ((((1*256+198)*256+137)*256+73)*4294967296+(109*256+139)*256+76)+
        (248-8*position)*16777216;
}

// The error code of each foreign-call status selects its own target.
// Status 6 is the shared runtime failure, including heap failures.
intent MachineAbiTarget(code:1..10) -> string {
    uses [];
    ensures result==(code==1 ? "abi_version" : code==2 ? "abi_size" : code==3 ? "abi_frame" :
        code==4 ? "abi_range" : code==5 ? "abi_pre" : code==6 ? "bad" : code==7 ? "abi_missing" :
        code==8 ? "abi_inactive" : code==9 ? "abi_reply" : "abi_external");
}
fn mAbiTarget implements MachineAbiTarget {
    return [code] = code==1 ? "abi_version" : code==2 ? "abi_size" : code==3 ? "abi_frame" :
        code==4 ? "abi_range" : code==5 ? "abi_pre" : code==6 ? "bad" : code==7 ? "abi_missing" :
        code==8 ? "abi_inactive" : code==9 ? "abi_reply" : "abi_external";
}

// Numeric order is the @InputStatus wire order. The emitter uses this
// same map for each input branch and for the status loaded at its target.
intent MachineInputLabel(code:0..5, reported:0..1) -> string {
    uses [];
    ensures result==(code==0 ? "proof_line" : code==1 ? "event_eof" :
        code==5 ? "proof_input_error" : reported==0 || code==3 ? "proof_input" :
        code==2 ? "event_partial" : "event_limit");
}
proc mInputLabel implements MachineInputLabel {
    [code] if (code==0) { [] return "proof_line"; }
    [code] if (code==1) { [] return "event_eof"; }
    [code] if (code==5) { [] return "proof_input_error"; }
    [reported,code] if (reported==0 || code==3) { [] return "proof_input"; }
    [code] return code==2 ? "event_partial" : "event_limit";
}

// The first five tests consume a byte. LF must win over pending CR,
// and a terminator must win over a full payload. After EOF, check for
// buffered data or a pending CR. Each packet holds the three-byte test
// and its two-byte Jcc, leaving only the target displacement to link.
intent MachineInputProbe<i64>(step:0..6) -> 1099511627776..2199023255551 {
    uses [MachineBranch];
    ensures result==(step==0 ? 1666699640448 : step==1 ? 1671010092357 :
        step==2 ? 1666699837056 : step==3 ? 1666698985088 :
        step==4 ? 1662419614028 : step==5 ? 1671009024332 : 1671010092357);
}
proc mInputProbe implements MachineInputProbe {
    // CMP byte [RSI], LF / CR / NUL followed by JE.
    [step] if (step==0 || step==2 || step==3) {
        [step] var ch = step==0 ? 10 : step==2 ? 13 : 0;
        [mBranch,ch] return ((mBranch(4)*256+ch)*256+62)*256+128;
    }
    // CMP RSI,R13 then JAE (capacity), CMP RSI,R12 then JNE (prefix).
    [step] if (step==4) { [mBranch] return ((mBranch(3)*256+238)*256+57)*256+76; }
    [step] if (step==5) { [mBranch] return ((mBranch(5)*256+230)*256+57)*256+76; }
    // TEST R14D,R14D followed by JNE (unpaired CR).
    [mBranch] return ((mBranch(5)*256+246)*256+133)*256+69;
}

intent MachineInputTarget(step:0..6, reported:0..1) -> string {
    uses [MachineInputLabel];
    ensures result==(step==0 ? "proof_line" : step==2 ? "proof_cr" :
        reported==0 || step<4 ? "proof_input" : step==4 ? "event_limit" : "event_partial");
}
proc mInputTarget implements MachineInputTarget {
    [step] if (step==2) { [] return "proof_cr"; }
    [step] var code = step==0 ? 0 : step<4 ? 3 : step==4 ? 4 : 2;
    [mInputLabel,code,reported] return mInputLabel(code,reported);
}

// One result plus at most eight 1024-cell arrays. Each signed decimal
// uses at most 20 bytes, plus one separator per cell. mBegin adds LF.
intent MachineOutputSize(text:0..1, cells:0..8192) -> 20..176128 {
    uses [];
    ensures result==(text==1 ? 4096 : 20)+21*cells && result+1<=176129;
}
proc mOutputSize implements MachineOutputSize {
    [text,cells] return (text==1 ? 4096 : 20)+21*cells;
}

// A signed shortest binary64 spelling needs at most 24 bytes. Reserve
// four more bytes than the integer budget for exactly those numbers.
// The single trailing LF is outside this payload allowance.
intent MachineOutputRoom(text:0..1, realResult:0..1, cells:0..8192, realCells:0..8192) -> 20..208896 {
    uses [MachineOutputSize];
    requires (text==0 || realResult==0) && realCells<=cells;
    ensures result==(text==1 ? 4096 : realResult==1 ? 24 : 20)+21*cells+4*realCells &&
        result+1<=208897;
}
proc mOutputRoom implements MachineOutputRoom {
    [mOutputSize,text,cells] var base = mOutputSize(text,cells);
    [text] if (text==1) {
        [realResult] assert realResult==0;
        [base,realCells] return base+4*realCells;
    }
    [realResult] if (realResult==1) { [base,realCells] return base+4+4*realCells; }
    [base,realCells] return base+4*realCells;
}

// A command with updates streams through one bounded window, regardless
// of how many million-cell arrays are live. Numeric cells reserve one
// separator plus 24 bytes. The first text result fits in its entirety.
intent MachineOutputWindow(text:0..1, realResult:0..1, events:0..1, writers:0..8) -> 20..65536 {
    uses [MachineOutputRoom];
    requires text==0 || realResult==0;
    ensures result==(events==0 && writers>0 ? 65536 : text==1 ? 4096 : realResult==1 ? 24 : 20)
        && (text==0 || result>=4096) && (events==1 || writers==0 || result>=25);
}
proc mOutputWindow implements MachineOutputWindow {
    [events,writers] if (events==0 && writers>0) { [] return 65536; }
    [mOutputRoom,text,realResult] return mOutputRoom(text,realResult,0,0);
}

// Load RAX (0), store RAX (1), or store the input status in RDX (2).
// ModR/M bits 3..5 select the register, independent of displacement.
intent MachineLocal<i64>(position:0..63, writing:0..2) -> 4294967296..144115188075855871 {
    uses [MachineDisplacement];
    ensures result==(position<16 ?
        (((256+(248-8*position))*256+(writing==2 ? 85 : 69))*256+(writing==0 ? 139 : 137))*256+72 :
        (((8589934592+(-8*(position+1)))*256+(writing==2 ? 149 : 133))*256+(writing==0 ? 139 : 137))*256+72)
        && (position<16 ? result<8589934592 : result>=72057594037927936);
}
proc mLocal implements MachineLocal {
    [mDisplacement,position] var offset = mDisplacement(position);
    [writing] var opcode = writing==0 ? 139 : 137;
    [writing] var regBits = writing==2 ? 16 : 0;
    [position] if (position<16) {
        [offset,opcode,regBits] return (((256+offset)*256+69+regBits)*256+opcode)*256+72;
    }
    [offset,opcode,regBits] return (((8589934592+offset)*256+133+regBits)*256+opcode)*256+72;
}

// The ABI shim copies version, slot count, and frame to RAX/RBX/RSI.
// Only a provider has a fourth argument (R9 on Windows, RCX on SysV).
// Save and load MXCSR at the original offsets before reserving the
// two text words below the locals. R15 still anchors ABI restoration.
intent MachineAbiArgs(windows:0..1, external:0..1) -> string {
    uses [];
    ensures result=="55 53 56 57 4154 4155 4156 4157 4989e7 4889e5 4881ec00020000 fc 0fae1c24 c7442404801f0000 0fae542404 6a00 6a00 "+
        (windows==1 ? "4889c8 4889d3 4c89c6" : "4889f8 4889f3 4889d6")+
        (external==0 ? "" : windows==1 ? "4d89cc" : "4989cc");
}
proc mAbiArgs implements MachineAbiArgs {
    [windows] if (windows==1) {
        [external] return "55 53 56 57 4154 4155 4156 4157 4989e7 4889e5 4881ec00020000 fc 0fae1c24 c7442404801f0000 0fae542404 6a00 6a00 "+
            (external==0 ? "4889c8 4889d3 4c89c6" : "4889c8 4889d3 4c89c64d89cc");
    }
    [external] return "55 53 56 57 4154 4155 4156 4157 4989e7 4889e5 4881ec00020000 fc 0fae1c24 c7442404801f0000 0fae542404 6a00 6a00 "+
            (external==0 ? "4889f8 4889f3 4889d6" : "4889f8 4889f3 4889d64989cc");
}

// Foreign table checks in dereference order: null, alignment, ABI
// version at +0, active at +8, callback at +80. Only the first and
// last compare against zero and branch on equality.
intent MachineProviderTest(stage:0..4) -> string {
    uses [];
    ensures result==(stage==0 ? "4d85e4" : stage==1 ? "49f7c407000000" :
        stage==2 ? "49833c2402" : stage==3 ? "49837c240801" : "49837c245000");
}
fn mProviderTest implements MachineProviderTest {
    return [stage] = stage==0 ? "4d85e4" : stage==1 ? "49f7c407000000" :
        stage==4 ? "49837c245000" : stage==3 ? "49837c240801" : "49833c2402";
}
intent MachineProviderFault(stage:0..4) -> string {
    uses [MachineAbiTarget];
    ensures result==(stage==2 ? "abi_version" : stage==3 ? "abi_inactive" : "abi_missing");
}
fn mProviderFault implements MachineProviderFault {
    return [mAbiTarget,stage] = mAbiTarget(stage==2 ? 1 : stage==3 ? 8 : 7);
}

// Reserve and zero the two disjoint arrays, copy the request, then
// pass both lengths in the ABI registers. Four MOV imm32 instructions
// carry the only variable fields. No length exceeds 8192+1024 cells.
intent MachineCallbackPart<i64>(stage:0..13, windows:0..1, slots:1..8193, reply:1..1024)
        -> 256..144115188075855871 {
    uses [MachineRegisters];
    ensures result==(stage==0 ? 29476680+(4294967294+slots+reply)*16777216 :
        stage==1 ? 8537636970 : stage==2 ? 536051796117832 : stage==3 ? 32409932 :
        stage==4 ? 29476680+(4294967294+slots)*16777216 : stage==5 ? 561340576254195 :
        stage==6 ? 8336474952 : stage==7 ? 4847338312 :
        stage==8 ? (windows==1 ? 545947483998536 : 548146490870088) :
        stage==9 ? (windows==1 ? 29542216 : 29804360)+(4294967294+slots)*16777216 :
        stage==10 ? (windows==1 ? 29476681 : 29476680)+(4294967295+reply)*16777216 :
        stage==11 ? 1443718561601 : stage==12 ? 1750971924988 : 8589934084);
}
proc mCallbackPart implements MachineCallbackPart {
    [stage] if (stage==0) { [mRR,slots,reply] return mRR(199,1,0)+(4294967294+slots+reply)*16777216; }
    [stage] if (stage==1) { [] return 8537636970; } // PUSH 0, LOOP -4
    [stage] if (stage==2) { [mRR] return mRR(137,3,4)+(mRR(137,7,4)-1)*16777216; }
    [stage] if (stage==3) { [mRR] return mRR(137,6,13); }
    [stage] if (stage==4) { [mRR,slots] return mRR(199,1,0)+(4294967294+slots)*16777216; }
    [stage] if (stage==5) { [mRR] return 27609331+(mRR(137,14,7)-1)*16777216; } // REP MOVSQ, save reply
    [stage] if (stage==6) { [] return 8336474952; } // AND RSP,-16
    [stage] if (stage==7) { [] return 4847338312; } // SUB RSP,32
    [stage] if (stage==8) {
        [mRR,windows] return mRR(137,windows==1 ? 1 : 7,3)+(mRR(137,windows==1 ? 8 : 2,14)-1)*16777216;
    }
    [stage] if (stage==9) { [mRR,windows,slots] return mRR(199,windows==1 ? 2 : 6,0)+(4294967294+slots)*16777216; }
    [stage] if (stage==10) { [mRR,windows,reply] return mRR(199,windows==1 ? 9 : 1,0)+(4294967295+reply)*16777216; }
    // CALL [R12+80], CLD, LDMXCSR [R15-508].
    [stage] return stage==11 ? 1443718561601 : stage==12 ? 1750971924988 : 8589934084;
}

// Copy the old view before free, then install the saved fresh mapping
// and its new length. REP MOVSQ drains RCX, so reload it for free.
intent MachineGrowTransfer<i64>(stage:0..9, owner:0..7, cap:0..7, input:0..7)
        -> 256..8589934591 {
    uses [MachineSlotLoad,MachineLocal,MachinePop];
    ensures result==(stage==0 ? 7642630224 : stage==1 ? 8463420232-134217728*owner :
        stage==2 || stage==4 ? 8460798792-134217728*cap : stage==3 ? 27609331 :
        stage==5 ? 8460274504-134217728*owner : stage==6 ? 344 :
        stage==7 ? 8460273992-134217728*owner : stage==8 ? 8460274504-134217728*input :
        8460273992-134217728*cap);
}
proc mGrowTransfer implements MachineGrowTransfer {
    [stage] if (stage==0) { [] return 7642630224; } // PUSH RAX, MOV RDI,RAX
    [stage] if (stage==1) { [mSlotLoad,owner] return mSlotLoad(owner,6); }
    [stage] if (stage==2 || stage==4) { [mSlotLoad,cap] return mSlotLoad(cap,1); }
    [stage] if (stage==3) { [] return 27609331; } // REP MOVSQ
    [stage] if (stage==6) { [mPop] return mPop(0); }
    [mLocal,stage,cap,input,owner] return mLocal(stage==9 ? cap : stage==8 ? input : owner,
        stage==7 || stage==9 ? 1 : 0);
}

// Each ABI guard has two short instruction packets (1 is empty).
// Version and size use CMP RAX,RCX. TEST RSI checks null and alignment.
// The final ADD checks carry at frame+8*slots-1, the last addressed byte.
intent MachineFrameProbe<i64>(stage:0..4, slots:1..8193, external:0..1)
        -> 16777216..144115188075855871 {
    uses [MachineRegisters];
    ensures result==(stage==0 ? 29476680+(4294967296+external)*16777216 :
        stage==1 ? 30968136 : stage==2 ? 32933192 : stage==3 ? 72057594168407880 :
        29411144+(4294967294+8*slots)*16777216);
}
proc mFrameProbe implements MachineFrameProbe {
    [stage] if (stage==0) { [mRR,external] return mRR(199,1,0)+(4294967296+external)*16777216; }
    [stage] if (stage==1) { [mRR] return mRR(137,0,3); }
    [stage] if (stage==2) { [mRR] return mRR(133,6,6); }
    [stage] if (stage==3) { [] return 72057594168407880; } // TEST RSI,7
    [mRR,slots] return mRR(199,0,0)+(4294967294+8*slots)*16777216;
}
intent MachineFrameTail<i64>(stage:0..4, slots:1..8193) -> 1..144115188075855871 {
    uses [MachineRegisters];
    ensures result==(stage==1 ? 29476680+(4294967295+slots)*16777216 : stage==4 ? 32506184 : 1);
}
proc mFrameTail implements MachineFrameTail {
    [stage] if (stage==1) { [mRR,slots] return mRR(199,1,0)+(4294967295+slots)*16777216; }
    [stage] if (stage==4) { [mRR] return mRR(1,0,6); }
    [] return 1;
}
intent MachineFrameBranch(stage:0..4) -> string {
    uses [];
    ensures result==(stage<2 ? "cmp rax rcx jne" : stage==4 ? "jb" : stage==3 ? "jne" : "je");
}
fn mFrameBranch implements MachineFrameBranch {
    return [stage] = stage<2 ? "cmp rax rcx jne" : stage==2 ? "je" : stage==3 ? "jne" : "jb";
}

// Save the result in slot eight before rewinding RDI to the caller's frame.
intent MachineFrameResult<i64>() -> 139481076073859400..139481076073859400 {
    uses [MachineLocal,MachineRegisters];
    ensures result==139481076073859400;
}
proc mFrameResult implements MachineFrameResult {
    [mLocal,mRR] return mLocal(8,1)+(mRR(137,7,13)-1)*4294967296;
}

// Keep the handler result in R12 and test the last input (file status).
intent MachineSaveStatus<i64>(slotId:0..7) -> 72057594037927936..144115188075855871 {
    uses [MachineLocal,MachineRegisters];
    ensures result==29657417+(8460274504-134217728*slotId-1)*16777216;
}
proc mSaveStatus implements MachineSaveStatus {
    [mRR,mLocal,slotId] return mRR(137,12,0)+(mLocal(slotId,0)-1)*16777216;
}

// Read a slot from RSI, or write to RDI and count down an update.
// Numeric floating values cross the ABI as bits, internally as ordered
// keys. Conversion to a key canonicalizes both zeros.
intent MachineFrameRead(precision:0..2) -> string {
    uses [];
    ensures result=="48ad"+(precision==0 ? "" : " 4889c2 48c1fa3f 480fbaf03f 4831d0 4829d0");
}
fn mFrameRead implements MachineFrameRead {
    return [precision] = precision==0 ? "48ad" : "48ad 4889c2 48c1fa3f 480fbaf03f 4831d0 4829d0";
}
intent MachineFrameWrite(real:0..1, width:0..1024) -> string {
    uses [];
    ensures result==(real==1 ? "4889c2 48c1fa3f 4831d0 4829d0 48c1e23f 4809d0 " : "")+
        "48ab"+(width==0 ? "" : " 49ffce");
}
fn mFrameWrite implements MachineFrameWrite {
    return [real,width] = real==0 ? (width==0 ? "48ab" : "48ab 49ffce") :
        width==0 ? "4889c2 48c1fa3f 4831d0 4829d0 48c1e23f 4809d0 48ab" :
        "4889c2 48c1fa3f 4831d0 4829d0 48c1e23f 4809d0 48ab 49ffce";
}

// Save a prospective capacity in RCX, then load the current size.
intent MachineCurrentSize<i64>(slotId:0..7) -> 72057594037927936..144115188075855871 {
    uses [MachineLocal,MachineRegisters];
    ensures result==29460808+(8460274504-134217728*slotId-1)*16777216;
}
proc mCurrentSize implements MachineCurrentSize {
    [mRR,mLocal,slotId] return mRR(137,1,0)+(mLocal(slotId,0)-1)*16777216;
}

// SPIR-V 1.0. The variable words are the bound, constants, expression
// instructions and final store operand. See tests/amd64_compute.sh for
// an independent disassembly and Vulkan validation when tools are present.
intent MachineSpvSection(section:1..2) -> string {
    uses [];
    ensures result==(section==1 ? "00000000 11000200 01000000 0e000300 00000000 01000000 0f000600 05000000 01000000 6d61696e 00000000 02000000 10000600 01000000 11000000 40000000 01000000 01000000 47000400 02000000 0b000000 1c000000 47000400 03000000 06000000 04000000 48000500 04000000 00000000 23000000 00000000 47000300 04000000 03000000 48000500 1d000000 00000000 23000000 00000000 47000300 1d000000 03000000 47000400 05000000 22000000 00000000 47000400 05000000 21000000 00000000 47000300 05000000 18000000 47000400 06000000 22000000 00000000 47000400 06000000 21000000 01000000 47000300 06000000 19000000 13000200 07000000 21000300 08000000 07000000 15000400 09000000 20000000 00000000 17000400 0a000000 09000000 03000000 20000400 0b000000 01000000 0a000000 3b000400 0b000000 02000000 01000000 1d000300 03000000 09000000 1e000300 04000000 03000000 20000400 0c000000 02000000 04000000 3b000400 0c000000 05000000 02000000 1e000300 1d000000 03000000 20000400 1e000000 02000000 1d000000 3b000400 1e000000 06000000 02000000 20000400 0d000000 02000000 09000000 14000200 0e000000 2b000400 09000000 0f000000 00000000" :
        "36000500 07000000 01000000 00000000 08000000 f8000200 10000000 3d000400 0a000000 11000000 02000000 51000500 09000000 12000000 11000000 00000000 44000500 09000000 13000000 05000000 00000000 44000500 09000000 1a000000 06000000 00000000 b0000500 0e000000 14000000 12000000 13000000 b0000500 0e000000 1b000000 12000000 1a000000 a7000500 0e000000 1c000000 14000000 1b000000 f7000300 15000000 00000000 fa000400 1c000000 16000000 15000000 f8000200 16000000 41000600 0d000000 17000000 05000000 0f000000 12000000 3d000400 09000000 18000000 17000000");
}
match mSpvSection implements MachineSpvSection {
    [section]
    // Shader, Logical GLSL450, GLCompute main, LocalSize 64 1 1.
    // GlobalInvocationId %2. Set 0 bindings 0/1 are read/write buffers
    // %5 and %6 have separate block types %4 and %29 so the OpenGL
    // linker distinguishes their bindings. Both use four-byte uints. %9 is uint, %15 is zero.
    1 { [] return "00000000 11000200 01000000 0e000300 00000000 01000000 0f000600 05000000 01000000 6d61696e " +
            "00000000 02000000 10000600 01000000 11000000 40000000 01000000 01000000 47000400 02000000 " +
            "0b000000 1c000000 47000400 03000000 06000000 04000000 48000500 04000000 00000000 23000000 " +
            "00000000 47000300 04000000 03000000 48000500 1d000000 00000000 23000000 00000000 47000300 " +
            "1d000000 03000000 47000400 05000000 22000000 00000000 47000400 05000000 21000000 00000000 " +
            "47000300 05000000 18000000 47000400 06000000 22000000 00000000 47000400 06000000 21000000 " +
            "01000000 47000300 06000000 19000000 13000200 07000000 21000300 08000000 07000000 15000400 " +
            "09000000 20000000 00000000 17000400 0a000000 09000000 03000000 20000400 0b000000 01000000 " +
            "0a000000 3b000400 0b000000 02000000 01000000 1d000300 03000000 09000000 1e000300 04000000 " +
            "03000000 20000400 0c000000 02000000 04000000 3b000400 0c000000 05000000 02000000 1e000300 " +
            "1d000000 03000000 20000400 1e000000 02000000 1d000000 3b000400 1e000000 06000000 02000000 " +
            "20000400 0d000000 02000000 09000000 14000200 0e000000 2b000400 09000000 0f000000 00000000"; }
    // Load lane %18, compare with both OpArrayLength results and
    // branch to %22 only if both indices are valid. %24 is the input.
    2 { [] return "36000500 07000000 01000000 00000000 08000000 f8000200 10000000 3d000400 0a000000 11000000 " +
            "02000000 51000500 09000000 12000000 11000000 00000000 44000500 09000000 13000000 05000000 " +
            "00000000 44000500 09000000 1a000000 06000000 00000000 b0000500 0e000000 14000000 12000000 " +
            "13000000 b0000500 0e000000 1b000000 12000000 1a000000 a7000500 0e000000 1c000000 14000000 " +
            "1b000000 f7000300 15000000 00000000 fa000400 1c000000 16000000 15000000 f8000200 16000000 " +
            "41000600 0d000000 17000000 05000000 0f000000 12000000 3d000400 09000000 18000000 17000000"; }
}

// Fixed-width spelling avoids decimal conversion and source-derived names.
// All shader identifiers and literals use the same eight hex digits.
intent MachineShaderHex<i64>(word:0..4294967295,digits:string) -> string {
    uses [];
    requires #digits==16 && digits=="0123456789abcdef";
    ensures result==digits[word/268435456:word/268435456+1]+
        digits[word/16777216%16:word/16777216%16+1]+
        digits[word/1048576%16:word/1048576%16+1]+
        digits[word/65536%16:word/65536%16+1]+
        digits[word/4096%16:word/4096%16+1]+
        digits[word/256%16:word/256%16+1]+
        digits[word/16%16:word/16%16+1]+
        digits[word%16:word%16+1];
}
fn mShaderHex implements MachineShaderHex {
    return [digits,word] = digits[word/268435456:word/268435456+1]+
        digits[word/16777216%16:word/16777216%16+1]+
        digits[word/1048576%16:word/1048576%16+1]+
        digits[word/65536%16:word/65536%16+1]+
        digits[word/4096%16:word/4096%16+1]+
        digits[word/256%16:word/256%16+1]+
        digits[word/16%16:word/16%16+1]+
        digits[word%16:word%16+1];
}

// Both text targets bind active words, source bytes, destination bytes and
// a reserved zero. The generated guard precedes the first buffer access.
intent MachineShaderOpen(platform:3..4,first:0..1) -> string {
    uses [];
    ensures result==(first==1 && platform==3 ? "#include <metal_stdlib>\nusing namespace metal;\n" : "")+(platform==3 ?
        "kernel void codelang_compute(\n    device const uint* src [[buffer(0)]],\n    device uint* dst [[buffer(1)]],\n    constant uint4& bounds [[buffer(2)]],\n    uint lane [[thread_position_in_grid]]) {\n" :
        "StructuredBuffer<uint> src : register(t0);\nRWStructuredBuffer<uint> dst : register(u0);\ncbuffer Limits : register(b0) { uint4 bounds; };\n[numthreads(64, 1, 1)]\nvoid codelang_compute(uint3 tid : SV_DispatchThreadID) {\n    uint lane = tid.x;\n")+
        "    if (lane >= bounds.x || lane >= bounds.y / 4u || lane >= bounds.z / 4u) return;\n    uint v00000000 = src[lane];\n";
}
fn mShaderOpen implements MachineShaderOpen {
    return [first,platform] = (first==1 && platform==3 ? "#include <metal_stdlib>\nusing namespace metal;\n" : "")+(platform==3 ?
        "kernel void codelang_compute(\n    device const uint* src [[buffer(0)]],\n    device uint* dst [[buffer(1)]],\n    constant uint4& bounds [[buffer(2)]],\n    uint lane [[thread_position_in_grid]]) {\n" :
        "StructuredBuffer<uint> src : register(t0);\nRWStructuredBuffer<uint> dst : register(u0);\ncbuffer Limits : register(b0) { uint4 bounds; };\n[numthreads(64, 1, 1)]\nvoid codelang_compute(uint3 tid : SV_DispatchThreadID) {\n    uint lane = tid.x;\n")+
        "    if (lane >= bounds.x || lane >= bounds.y / 4u || lane >= bounds.z / 4u) return;\n    uint v00000000 = src[lane];\n";
}

// Spell binary operators from their numeric codes. No source text
// is copied into a shader operator or identifier.
intent MachineShaderOp(code:43..178) -> string {
    uses [];
    ensures result==(code==128 ? " + v" : code==130 ? " - v" : code==132 ? " * v" :
        code==134 ? " / v" : code==137 ? " % v" : code==166 ? " || v" :
        code==167 ? " && v" : code==170 ? " == v" : code==171 ? " != v" :
        code==172 ? " > v" : code==174 ? " >= v" : code==176 ? " < v" :
        code==178 ? " <= v" : "");
}
fn mShaderOp implements MachineShaderOp {
    return [code] = code==128 ? " + v" : code==130 ? " - v" : code==132 ? " * v" :
        code==134 ? " / v" : code==137 ? " % v" : code==166 ? " || v" :
        code==167 ? " && v" : code==170 ? " == v" : code==171 ? " != v" :
        code==172 ? " > v" : code==174 ? " >= v" : code==176 ? " < v" :
        code==178 ? " <= v" : "";
}

intent MachineShaderLine(resultType:1..2,code:43..178,rowHex:string,a:string,b:string,c:string,
        symbol:string) -> string {
    uses [];
    requires #rowHex==8 && #a==8 && #b==8 && #c==8 && #symbol<=5;
    ensures result==(resultType==2 ? "    bool v" : "    uint v")+
        (rowHex+" = "+
        (code==43 ? "0x"+a+"u" : code==83 ?
            (a=="00023000" ? "v00000000" : a=="00023001" ? "lane" : a=="00023002" ? "bounds.x" : "v"+a) :
        code==168 ? "!v"+a :
        code==169 ? "v"+a+" ? v"+b+" : v"+c :
        "v"+a+symbol+b)+";\n");
}
fn mShaderLine implements MachineShaderLine {
    return [resultType,rowHex,code,a,b,c,symbol] = (resultType==2 ? "    bool v" : "    uint v")+
        (rowHex+" = "+
        (code==43 ? "0x"+a+"u" : code==83 ?
            (a=="00023000" ? "v00000000" : a=="00023001" ? "lane" : a=="00023002" ? "bounds.x" : "v"+a) :
        code==168 ? "!v"+a :
        code==169 ? "v"+a+" ? v"+b+" : v"+c :
        "v"+a+symbol+b)+";\n");
    proof { split code at 168; }
}

intent MachineShaderError(platform:2..4,reason:0..178) -> string {
    uses [];
    ensures result==(platform==2 ? "spirv-" : platform==3 ? "metal-" : "hlsl-")+
        (reason==0 ? "entry" : reason==1 ? "expression" : reason==2 ? "function" : reason==3 ? "argument" : reason<170 ? "division" : "comparison");
}
fn mShaderError implements MachineShaderError {
    return [platform,reason] = (platform==2 ? "spirv-" : platform==3 ? "metal-" : "hlsl-")+
        (reason==0 ? "entry" : reason==1 ? "expression" : reason==2 ? "function" : reason==3 ? "argument" : reason<170 ? "division" : "comparison");
}

// SPIR-V emits constants on pass 0 and the function on pass 1.
// Text targets use pass 1 only, with inline constants. 1 skips a valid
// row. Reject invalid arities and text pass 0 before any emission.
intent MachineSpvPhase<i64>(kind:string,operands:0..8,platform:2..4,pass:0..1,
        value:-9223372036854775808..9223372036854775807) -> 0..178 {
    uses [];
    ensures result==(platform!=2 && pass==0 ? 0 : kind=="num" ?
        (operands!=0 || value<0 || value>4294967295 ? 0 : platform==2 && pass==1 ? 1 : 43) :
        kind=="id" ? (operands!=0 ? 0 : pass==0 ? 1 : 83) :
        kind=="call" ? (pass==0 ? 1 : 57) :
        kind=="!" ? (operands!=1 ? 0 : pass==0 ? 1 : 168) :
        kind=="?:" ? (operands!=3 ? 0 : pass==0 ? 1 : 169) : operands!=2 ? 0 :
        kind=="+" ? (pass==0 ? 1 : 128) : kind=="-" ? (pass==0 ? 1 : 130) :
        kind=="*" ? (pass==0 ? 1 : 132) : kind=="/" ? (pass==0 ? 1 : 134) :
        kind=="%" ? (pass==0 ? 1 : 137) : kind=="||" ? (pass==0 ? 1 : 166) :
        kind=="&&" ? (pass==0 ? 1 : 167) : kind=="==" ? (pass==0 ? 1 : 170) :
        kind=="!=" ? (pass==0 ? 1 : 171) : kind==">" ? (pass==0 ? 1 : 172) :
        kind==">=" ? (pass==0 ? 1 : 174) : kind=="<" ? (pass==0 ? 1 : 176) :
        kind=="<=" ? (pass==0 ? 1 : 178) : 0);
}
fn mSpvPhase implements MachineSpvPhase {
    return [kind,operands,value,platform,pass] = platform!=2 && pass==0 ? 0 : kind=="num" ?
        (operands!=0 || value<0 || value>4294967295 ? 0 : platform==2 && pass==1 ? 1 : 43) :
        kind=="id" ? (operands!=0 ? 0 : pass==0 ? 1 : 83) :
        kind=="call" ? (pass==0 ? 1 : 57) :
        kind=="!" ? (operands!=1 ? 0 : pass==0 ? 1 : 168) :
        kind=="?:" ? (operands!=3 ? 0 : pass==0 ? 1 : 169) : operands!=2 ? 0 :
        kind=="+" ? (pass==0 ? 1 : 128) : kind=="-" ? (pass==0 ? 1 : 130) :
        kind=="*" ? (pass==0 ? 1 : 132) : kind=="/" ? (pass==0 ? 1 : 134) :
        kind=="%" ? (pass==0 ? 1 : 137) : kind=="||" ? (pass==0 ? 1 : 166) :
        kind=="&&" ? (pass==0 ? 1 : 167) : kind=="==" ? (pass==0 ? 1 : 170) :
        kind=="!=" ? (pass==0 ? 1 : 171) : kind==">" ? (pass==0 ? 1 : 172) :
        kind==">=" ? (pass==0 ? 1 : 174) : kind=="<" ? (pass==0 ? 1 : 176) :
        kind=="<=" ? (pass==0 ? 1 : 178) : 0;
    proof { split platform at 3; }
}

// Parameter slots precede the 32 local producer rows. Entry and helper
// parameters use the same row calculation for binding and references.
// The value cell is also used for string handles outside literal rows.
intent MachineSpvLeft<i64>(code:43..178,value:-9223372036854775808..9223372036854775807,
        source:-9223372036854775808..9223372036854775807,
        producers[32]:0..131071,first:0..131071,params:0..8,base:0..143359) -> 0..4294967295 {
    uses [];
    requires (code!=43 || (value>=0 && value<=4294967295)) &&
        (code!=83 || (source>=0 && source<params+32)) &&
        (base<=141311 || base==143359 && params<=3);
    ensures result==(code==43 ? value : code!=83 ? first :
        source<params ? base+1+source : producers[source-params]);
}
proc mSpvLeft implements MachineSpvLeft {
    [code] if (code==43) { [value] return value; }
    [code] if (code!=83) { [first] return first; }
    [source,params] if (source<params) { [base,source] return base+1+source; }
    [producers,source,params] return producers[source-params];
    // Ordinary rows and the three wrapper parameters use disjoint bases.
    proof { split base at 141312; }
}

// Each row holds [lower,upper]. An upper bound of 2^32 means only
// congruence modulo 2^32 is known. Comparisons and division require
// exact unsigned operands. The next value (2^32+1) marks booleans.
// Both arms are emitted, even when the CPU would skip one. Take the
// union of their bounds. The type checker requires equal arm types.
// Return 0 to reject, 1 for uint, 2 for bool.
//
// The low product omits high16(a)*high16(b)*2^32. Each remaining term
// fits in 48 bits. This is exact whenever the upper product fits a word.
// Above that limit only the low word matters. Two factors >= 2^16
// already exceed the word, so test before multiplying the upper bounds.
intent MachineSpvRange<i64>(spanPair[2]:0..4294967297,code:43..178,source:0..4294967295,
        a[2]:0..4294967297,b[2]:0..4294967297,c[2]:0..4294967297) -> 0..2 {
    uses [];
    updates spanPair[0]=code>=166 ? (code==169 ? (b[0]<c[0] ? b[0] : c[0]) : 0) :
        code==43 ? source : code==83 ? a[0] :
        code==128 ? (a[0]+b[0]<=4294967295 ? a[0]+b[0] : 0) :
        code==130 ? (a[0]>=b[1] ? a[0]-b[1] : 0) :
        code==132 ? (a[0]%65536*b[0]+a[0]/65536*(b[0]%65536)*65536)%4294967296 :
        code==134 && b[1]>0 ? a[0]/b[1] : 0;
    updates spanPair[1]=code>=166 ? (code==169 ? (b[1]>c[1] ? b[1] : c[1]) : 4294967297) :
        code==43 ? source : code==83 ? a[1] :
        code==128 ? (a[1]+b[1]<=4294967295 ? a[1]+b[1] : 4294967296) :
        code==130 ? (a[1]<=4294967295 && a[0]>=b[1] && a[1]>=b[0] ? a[1]-b[0] : 4294967296) :
        code==134 ? (b[0]>0 ? a[1]/b[0] : 4294967296) :
        code==137 ? (b[1]>0 ? (a[1]<b[1] ? a[1] : b[1]-1) : 4294967296) :
        code==132 && (a[1]<=65535 || b[1]<=65535) && a[1]*b[1]<=4294967295 ? a[1]*b[1] : 4294967296;
    ensures result==(code>=170 ? (a[1]>4294967295 || b[1]>4294967295 ? 0 : 2) :
        code>=166 ? (code==169 && b[1]!=4294967297 ? 1 : 2) :
        (code==134 || code==137) && (a[1]>4294967295 || b[1]>4294967295 || b[0]==0) ? 0 : 1);
}
proc mSpvRange implements MachineSpvRange {
    // Compare against the first value outside a word. Both sentinel
    // values fail this test for exact unsigned operands.
    [code] if (code>=166) {
        [code] if (code==169) {
            [spanPair,b,c] spanPair[0]=b[0]<c[0] ? b[0] : c[0];
            [spanPair,b,c] spanPair[1]=b[1]>c[1] ? b[1] : c[1];
            [b] return b[1]!=4294967297 ? 1 : 2;
        }
        [spanPair] spanPair[0]=0;
        [spanPair] spanPair[1]=4294967297;
        [code,a,b] return code>=170 && (a[1]>=4294967296 || b[1]>=4294967296) ? 0 : 2;
    }
    [code] if (code==43) {
        [spanPair,source] spanPair[0]=source;
        [spanPair,source] spanPair[1]=source;
        [] return 1;
    }
    [code] if (code==83) {
        [spanPair,a] spanPair[0]=a[0];
        [spanPair,a] spanPair[1]=a[1];
        [] return 1;
    }
    [code] if (code==128) {
        [spanPair,a,b] spanPair[0]=a[0]+b[0]<4294967296 ? a[0]+b[0] : 0;
        [spanPair,a,b] spanPair[1]=a[1]+b[1]<4294967296 ? a[1]+b[1] : 4294967296;
        [] return 1;
    }
    [code] if (code==130) {
        [spanPair,a,b] spanPair[0]=a[0]>=b[1] ? a[0]-b[1] : 0;
        [spanPair,a,b] spanPair[1]=a[1]<4294967296 && a[0]>=b[1] && a[1]>=b[0] ? a[1]-b[0] : 4294967296;
        [] return 1;
    }
    [code] if (code==132) {
        [spanPair,a,b] spanPair[0]=(a[0]%65536*b[0]+a[0]/65536*(b[0]%65536)*65536)%4294967296;
        [spanPair,a,b] spanPair[1]=(a[1]<65536 || b[1]<65536) && a[1]*b[1]<4294967296 ? a[1]*b[1] : 4294967296;
        [] return 1;
    }
    [code] if (code==134) {
        [spanPair,a,b] spanPair[0]=b[1]>0 ? a[0]/b[1] : 0;
        [spanPair,a,b] spanPair[1]=b[0]>0 ? a[1]/b[0] : 4294967296;
        [a,b] return a[1]>=4294967296 || b[1]>=4294967296 || b[0]==0 ? 0 : 1;
    }
    [code] if (code==137) {
        [spanPair] spanPair[0]=0;
        [spanPair,a,b] spanPair[1]=b[1]>0 ? (a[1]<b[1] ? a[1] : b[1]-1) : 4294967296;
        [a,b] return a[1]>=4294967296 || b[1]>=4294967296 || b[0]==0 ? 0 : 1;
    }
    [spanPair] spanPair[0]=0;
    [spanPair] spanPair[1]=4294967296;
    [] return 1;
    proof { split code at 132; }
}

// Constants, copies and logical NOT have four words, binary operations
// five and OpSelect six. Type tags 1 and 2 map to uint %9 and bool %14.
// Wrapper IDs %24, %18 and %19 hold the word, index and source length.
// The wrapper checks %18 < %19 before exposing the nonzero length.
// Virtual rows 0x23000..0x23002 never become SPIR-V IDs.
intent MachineSpvWords<i64>(words[6]:0..4294967295,code:43..178,
        rowId:1..131071,left:0..4294967295,right:0..131071,third:0..131071,resultType:1..2) -> 4..6 {
    uses [MachineSpvHeader];
    requires (code==43 || code==83 && (left>=1 && left<=141319 || left>=143360 && left<=143362) || left>0 && left<rowId &&
        (code>=128 && code<=134 && code%2==0 || code==137 || code>=166 && code<=172 ||
         code>172 && code%2==0)) &&
        (code<128 || code==168 ? right==0 : right>0 && right<rowId) &&
        (code==169 ? third>0 && third<rowId : third==0);
    updates words[0]=(code<128 || code==168 ? 4 : code==169 ? 6 : 5)*65536+code;
    updates words[1]=4+5*resultType;
    updates words[2]=rowId+32;
    updates words[3]=code==43 ? left : left==143360 ? 24 : left==143361 ? 18 : left==143362 ? 19 : left+32;
    updates words[4]=right==0 ? 0 : right+32;
    updates words[5]=third==0 ? 0 : third+32;
    ensures result==(code<128 || code==168 ? 4 : code==169 ? 6 : 5);
}
proc mSpvWords implements MachineSpvWords {
    [right,third] var length=right==0 ? 4 : third>0 ? 6 : 5;
    [words,mSpvHeader,code,length] words[0]=mSpvHeader(code,length);
    [words,resultType] words[1]=4+5*resultType;
    [words,rowId] words[2]=rowId+32;
    [words,left,code] words[3]=code==43 ? left : left==143360 ? 24 : left==143361 ? 18 : left==143362 ? 19 : left+32;
    [words,right] words[4]=right==0 ? 0 : right+32;
    [words,third] words[5]=third==0 ? 0 : third+32;
    [length] return length;
    proof { split code at 166; }
}

// Entries take a word, optionally its zero-based index, then the active
// length. Helpers may take narrower word intervals. Neither case allows
// preconditions or event state.
intent MachineSpvDomain<i64>(arguments:0..8,block:0..16383,guard:0..262143,event:0..1408,
        entry:0..1,invalid:0..1,outMin:-9223372036854775808..9223372036854775807,
        outMax:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result==((entry==0 || arguments>=1 && arguments<=3) && block==0 && guard==0 && event==0 &&
        invalid==0 && outMin>=0 && outMax<=4294967295 && outMin<=outMax ? 1 : 0);
}
fn mSpvDomain implements MachineSpvDomain {
    // Compare against the first excluded integers so that equality at
    // either allowed endpoint can share the interior proof.
    return [entry,arguments,block,guard,event,invalid,outMin,outMax] =
        (entry==0 || arguments>0 && arguments<4) && block==0 && guard==0 && event==0 &&
        invalid==0 && outMin> -1 && outMax<4294967296 && outMin<=outMax ? 1 : 0;
}

// Rows 1..lastRow belong to expressions. Each helper's block holds
// its function ID, up to eight formal parameters and one label.
// Reserve rows 0x23000..0x23002 above every helper for the wrapper.
intent MachineShaderBase(lastRow:1..131071,routine:1..1024,entry:0..1) -> 1..143359 {
    uses [];
    ensures result==(entry==1 ? 143359 : lastRow+10*routine) &&
        (entry==1 || result>lastRow+9 && result+9<=141320);
}
fn mShaderBase implements MachineShaderBase {
    return [entry,lastRow,routine] = entry==1 ? 143359 : lastRow+10*routine;
}

// Every active invocation has index < length, so a zero length cannot
// reach the kernel. Enforce the positive interval only at entry slot 2.
// Helper parameters and call results retain their own declared ranges.
intent MachineShaderParameter<i64>(spanPair[2]:-9223372036854775808..9223372036854775807,
        minWord:-9223372036854775808..9223372036854775807,
        maxWord:-9223372036854775808..9223372036854775807,entry:0..1,
        ordinal:0..7,invalid:0..1) -> 0..1 {
    uses [];
    updates spanPair[0]=minWord;
    updates spanPair[1]=maxWord;
    ensures result==(invalid==0 && (entry==1 ?
        ordinal<=2 && minWord==(ordinal==2 ? 1 : 0) && maxWord==4294967295 :
        minWord>=0 && minWord<=maxWord && maxWord<=4294967295) ? 1 : 0);
}
proc mShaderParameter implements MachineShaderParameter {
    [spanPair,minWord] spanPair[0]=minWord;
    [spanPair,maxWord] spanPair[1]=maxWord;
    [invalid] if (invalid==1) { [] return 0; }
    [entry] if (entry==0) { [minWord,maxWord] return minWord>=0 && minWord<=maxWord && maxWord<=4294967295 ? 1 : 0; }
    [ordinal,minWord,maxWord] return ordinal<=2 && minWord==(ordinal==2 ? 1 : 0) && maxWord==4294967295 ? 1 : 0;
}

intent MachineShaderArgument<i64>(actual[2]:0..4294967297,formal[2]:0..4294967295) -> 0..1 {
    uses [];
    ensures result==(formal[0]<=actual[0] && actual[0]<=actual[1] && actual[1]<=formal[1] ? 1 : 0);
}
fn mShaderArgument implements MachineShaderArgument {
    return [actual,formal] = actual[0]>=formal[0] && actual[1]<=formal[1] && actual[0]<=actual[1] ? 1 : 0;
}

// A module with calls reserves one aligned block after every result,
// parameter and label. The nine uint function types then have low
// bytes 00..08. The exclusive bound has low byte 09.
intent MachineShaderBound(lastRow:1..131071,routines:1..1024,helpers:0..1) -> 34..141577 {
    uses [];
    ensures result==(helpers==1 ? ((lastRow+10*routines+41)/256+1)*256+9 : lastRow+33);
}
fn mShaderBound implements MachineShaderBound {
    return [helpers,lastRow,routines] = helpers==1 ? ((lastRow+10*routines+41)/256+1)*256+9 : lastRow+33;
}

intent MachineSpvStart(hex:string,wrapper:string,helpers:0..1) -> string {
    uses [];
    requires #hex==8 && #wrapper<=2048;
    ensures result=="03022307 00000100 00000000"+hex[6:8]+hex[4:6]+hex[2:4]+hex[0:2]+wrapper+
        (helpers==0 ? "" :
        "21000300 00"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000"+
        "21000400 01"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000"+
        "21000500 02"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000"+
        "21000600 03"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000"+
        "21000700 04"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000"+
        "21000800 05"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000 09000000"+
        "21000900 06"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000 09000000 09000000"+
        "21000a00 07"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000 09000000 09000000 09000000"+
        "21000b00 08"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000 09000000 09000000 09000000 09000000");
}
fn mSpvStart implements MachineSpvStart {
    return [hex,wrapper,helpers] = "03022307 00000100 00000000"+hex[6:8]+hex[4:6]+hex[2:4]+hex[0:2]+wrapper+
        (helpers==0 ? "" :
        "21000300 00"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000"+
        "21000400 01"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000"+
        "21000500 02"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000"+
        "21000600 03"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000"+
        "21000700 04"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000"+
        "21000800 05"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000 09000000"+
        "21000900 06"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000 09000000 09000000"+
        "21000a00 07"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000 09000000 09000000 09000000"+
        "21000b00 08"+hex[4:6]+hex[2:4]+hex[0:2]+" 09000000 09000000 09000000 09000000 09000000 09000000 09000000 09000000 09000000");
}

// Parts 1..3 open a helper and bind formals. 5..7 write a call.
// The text emitter also closes a helper (4) or the entry (8).
intent MachineShaderPart(callRow:0..131071,k:-1..8,n:0..8) -> 1..7 {
    uses [];
    ensures result==(callRow!=0 ? (k<0 ? 5 : k<n ? 6 : 7) :
        k<0 ? 1 : k<n ? 2 : 3);
}
fn mShaderPart implements MachineShaderPart {
    return [callRow,k,n] = (callRow!=0 ? 4 : 0)+(k<0 ? 1 : k<n ? 2 : 3);
}

intent MachineShaderText(piece:1..8,func:string,v:string,comma:0..1,firstMetal:0..1) -> string {
    uses [];
    requires #func==8 && #v==8;
    ensures result==(piece==1 ? (firstMetal==1 ? "#include <metal_stdlib>\nusing namespace metal;\n" : "")+"uint f"+func+"(" :
        piece==2 ? (comma==1 ? ", " : "")+"uint v"+v :
        piece==3 ? ") {\n" : piece==4 ? "    return v"+v+";\n}\n" :
        piece==5 ? "    uint v"+v+" = f"+func+"(" :
        piece==6 ? (comma==1 ? ", " : "")+"v"+v :
        piece==7 ? ");\n" : "    dst[lane] = v"+v+";\n}\n");
}
fn mShaderText implements MachineShaderText {
    return [piece,firstMetal,func,comma,v] = piece==1 ? (firstMetal==1 ? "#include <metal_stdlib>\nusing namespace metal;\n" : "")+"uint f"+func+"(" :
        piece==2 ? (comma==1 ? ", " : "")+"uint v"+v :
        piece==3 ? ") {\n" : piece==4 ? "    return v"+v+";\n}\n" :
        piece==5 ? "    uint v"+v+" = f"+func+"(" :
        piece==6 ? (comma==1 ? ", " : "")+"v"+v :
        piece==7 ? ");\n" : "    dst[lane] = v"+v+";\n}\n";
}

// OpFunction, OpFunctionParameter, OpLabel and OpFunctionCall
// with its trailing argument IDs. mSpvTail handles returns.
intent MachineSpvRoutine<i64>(words[5]:0..4294967295,piece:1..7,id:1..141311,
        limit:34..141577,n:0..8,v:0..141320) -> 0..5 {
    uses [];
    updates words[0]=piece==1 ? 327734 : piece==2 ? 196663 : piece==3 ? 131320 :
        piece==5 ? (4+n)*65536+57 : piece==6 ? v+32 : 0;
    updates words[1]=piece==3 ? id+41 : 9;
    updates words[2]=piece==1 ? id+32 : v+32;
    updates words[3]=piece==5 ? id+32 : 0;
    updates words[4]=limit-9+n;
    ensures result==(piece==1 ? 5 : piece==2 ? 3 : piece==3 ? 2 :
        piece==5 ? 4 : piece==6 ? 1 : 0);
}
proc mSpvRoutine implements MachineSpvRoutine {
    [words,piece,n,v] words[0]=piece==1 ? 327734 : piece==2 ? 196663 : piece==3 ? 131320 :
        piece==5 ? (4+n)*65536+57 : piece==6 ? v+32 : 0;
    [words,piece,id] words[1]=piece==3 ? id+41 : 9;
    [words,piece,id,v] words[2]=piece==1 ? id+32 : v+32;
    [words,piece,id] words[3]=piece==5 ? id+32 : 0;
    [words,limit,n] words[4]=limit-9+n;
    [piece] return piece==1 ? 5 : piece==2 ? 3 : piece==3 ? 2 :
        piece==5 ? 4 : piece==6 ? 1 : 0;
}

// From the same virtual row as the text variable, form the little
// endian ID operand for OpReturnValue or the entry point's OpStore.
intent MachineSpvTail(entry:0..1,hex:string) -> string {
    uses [];
    requires #hex==8;
    ensures result==(entry==1 ? "41000600 0d000000 19000000 06000000 0f000000 12000000 3e000300 19000000" :
        "fe000200")+hex[6:8]+hex[4:6]+hex[2:4]+hex[0:2]+
        (entry==1 ? "f9000200 15000000 f8000200 15000000 fd000100 38000100" : "38000100");
}
fn mSpvTail implements MachineSpvTail {
    return [entry,hex] = (entry==1 ? "41000600 0d000000 19000000 06000000 0f000000 12000000 3e000300 19000000" :
        "fe000200")+hex[6:8]+hex[4:6]+hex[2:4]+hex[0:2]+
        (entry==1 ? "f9000200 15000000 f8000200 15000000 fd000100 38000100" : "38000100");
}

// Builtins and the self-only proof store use the same runtime names.
// Only an interactive self build binds actual proof-store operations.
intent MachineBuiltin(name:string) -> string {
    uses [];
    requires #name>0 && #name<=63;
    ensures result=="rt_"+name;
}
fn mBuiltin implements MachineBuiltin {
    return [name] = "rt_"+name;
}

// Signature zero denotes a raw procedure. Entry and exit must make
// the same decision even when a checked caller crosses a raw boundary.
intent MachineTracksDepth(signature:0..1408, diverges:0..1) -> 0..1 {
    uses [];
    ensures result==(signature==0 || diverges!=0 ? 1 : 0);
}
fn mTracksDepth implements MachineTracksDepth {
    return [signature,diverges] = signature>0 && diverges==0 ? 0 : 1;
}

// MOV RAX,[RBP+disp8]. Arguments are pushed left to right. The first
// parameter follows all later ones and the saved frame and return PC.
intent MachineIncoming<i64>(params:1..8,position:0..7) -> 4294967296..8589934591 {
    uses [];
    requires position<params;
    ensures result==4294967296+4557640+8*(1+params-position)*16777216 &&
        8*(1+params-position)>=16 && 8*(1+params-position)<=72;
}
fn mIncoming implements MachineIncoming {
    return [params,position] = (((256+8*(1+params-position))*256+69)*256+139)*256+72;
}

// POP RCX, TEST RCX,RCX, LEAVE. The stream selector survives the
// checked call on the stack. LEAVE preserves the condition flags.
intent MachineTextExit<i64>() -> 1099511627776..2199023255551 {
    uses [];
    ensures result==1966181009497;
}
fn mTextExit implements MachineTextExit {
    return [] = ((((256+201)*256+201)*256+133)*256+72)*256+89;
}

// LEAVE (C9), RET (C3). The high byte is mEmit's packet terminator.
// Only raw procedures own a depth slot. Their block exit releases it
// before emitting this same two-byte tail.
intent MachineReturn() -> 65536..131071 {
    uses [];
    ensures result%256==201 && result/256%256==195 && result/65536==1 && result==115657;
}
fn mReturn implements MachineReturn {
    return [] = (256+195)*256+201;
}

// File-open argument setup for Windows CreateFileW and Linux open(2)
// with inline EINTR retry via short JE displacement.
intent MachineSessionOpen(windows:0..1, creating:0..1) -> string {
    uses [MachineRel8];
    ensures result==(windows==1 ?
        (creating==1 ? "498b4c2408ba000000404531c04531c9c744242001000000c74424288000000048c744243000000000" :
         "498b0c24ba0000008041b8010000004531c9c744242003000000c74424288000000048c744243000000000") :
        (creating==1 ? "498b7c2408bec1000000ba80010000b8020000000f054883f8fc74f3" :
         "498b3c2431f631d2b8020000000f054883f8fc74f3"));
}
proc mSessionOpen implements MachineSessionOpen {
    [windows] if (windows==1) {
        [creating] return creating==1 ?
            "498b4c2408ba000000404531c04531c9c744242001000000c74424288000000048c744243000000000" :
            "498b0c24ba0000008041b8010000004531c9c744242003000000c74424288000000048c744243000000000";
    }
    [creating] var openPrefix: string=creating==1 ? "498b7c2408bec1000000ba80010000" : "498b3c2431f631d2";
    [openPrefix] var retry=#openPrefix/2;
    [] var openLoop: string="b8020000000f054883f8fc74";
    [retry,openLoop] var afterOpen=retry+#openLoop/2+1;
    [openPrefix,openLoop,mRel8,retry,afterOpen] return openPrefix+openLoop+mRel8(retry-afterOpen,"0123456789abcdef");
}

// Compact session helper sequences: pack/expand loops with short JNZ
// and Linux fcntl/lseek/close syscalls.
intent MachineSessionCode(kind:0..5) -> string {
    uses [MachineRel8];
    ensures result==(kind==0 ? "48adaa48ffc975f8" :
        kind==1 ? "0fb60648ffc648ab48ffc975f3" :
        kind==2 ? "bf01000000be03000000b8480000000f05" :
        kind==3 ? "4889c74889ce31d2b8080000000f05" :
        kind==4 ? "b8030000000f05" :
        "4889c7b8030000000f05");
}
proc mSessionCode implements MachineSessionCode {
    [kind] if (kind==0) {
        [] var packLoop: string="48adaa48ffc975";
        [packLoop,mRel8] return packLoop+mRel8(-(#packLoop/2+1),"0123456789abcdef");
    }
    [kind] if (kind==1) {
        [] var expandLoop: string="0fb60648ffc648ab48ffc975";
        [expandLoop,mRel8] return expandLoop+mRel8(-(#expandLoop/2+1),"0123456789abcdef");
    }
    [kind] if (kind==2) { [] return "bf01000000be03000000b8480000000f05"; }
    [kind] if (kind==3) { [] return "4889c74889ce31d2b8080000000f05"; }
    [kind] return kind==4 ? "b8030000000f05" : "4889c7b8030000000f05";
}

// Stdin read setup for Windows ReadFile and Linux read(2) in both
// buffered event and single-request modes.
intent MachineSessionReadArgs(windows:0..1, events:0..1) -> string {
    uses [];
    ensures result==(windows==1 ?
        (events==1 ? "4889d94889fa41b8001000004c8d4c242848c744242000000000" :
         "4889d94889f241b8010000004c8d4c242848c744242000000000") :
        (events==1 ? "4989f04889fe31c031ffba001000000f054c89c64883f8fc" :
         "31c031ffba010000000f054883f8fc"));
}
fn mSessionReadArgs implements MachineSessionReadArgs {
    return [windows,events] = windows==1 ?
        (events==1 ? "4889d94889fa41b8001000004c8d4c242848c744242000000000" :
         "4889d94889f241b8010000004c8d4c242848c744242000000000") :
        (events==1 ? "4989f04889fe31c031ffba001000000f054c89c64883f8fc" :
         "31c031ffba010000000f054883f8fc");
}

// Windows output-file conversion (MultiByteToWideChar, saving path in R8)
// and exclusive creation (CreateFileW, GENERIC_WRITE, CREATE_NEW).
intent MachinePublishOpen(step:0..1) -> string {
    uses [];
    ensures result==(step==0 ?
        "4989c0b9e9fd0000ba0800000049c7c1ffffffff48895c2420c744242800800000" :
        "4889d9ba000000404531c04531c9c744242001000000c74424288000000048c744243000000000");
}
fn mPublishOpen implements MachinePublishOpen {
    return [step] = step==0 ?
        "4989c0b9e9fd0000ba0800000049c7c1ffffffff48895c2420c744242800800000" :
        "4889d9ba000000404531c04531c9c744242001000000c74424288000000048c744243000000000";
}

// Arguments are pushed in source order. Negative displacements keep the
// 64 writable local cells separate from the caller's evaluation stack.
buffer mFlags[22]: -1..2147483647;
buffer mInteractive[1]: 0..1;

intent MachinePrologue<i64>(f: 1..1408, track: 0..1) -> 0..0 {
    uses [MachineFresh, MachineMark, MachineEmit, MachineRip, MachineRaw, MachineIncoming, MachineLocal, MachineError];
    effects [spec, arity, heapResult, lengthSlot, mHeapUse, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mPrologue implements MachinePrologue {
    [spec, f] var s: 0..1408 = spec[f];
    [track] if (track != 0) {
        [mRip] mRip("load rax", "depth");
        [mRaw] mRaw("483d80010000");
        [mRip] mRip("jae", "fault:call depth");
        [mRip] mRip("inc", "depth");
        [mRaw] mRaw("55 4889e5 4881ec00020000");
    } else {
        // 64 locals, then the last text pointer and length, initially zero.
        [mRaw] mRaw("55 4889e5 4881ec00020000 6a00 6a00");
    }
    [arity, f] var n: 0..8 = arity[f];
    [n] var j: 0..8 = n;
    [j] while (j > 0)
        invariant [j, n] j >= 0 && j <= n && n <= 8;
        decreases [j] j;
    {
        [j] j = j - 1;
        [mEmit, mIncoming, n, j] mEmit(mIncoming(n, j));
        [mEmit, mLocal, j] mEmit(mLocal(j, 1));
    }
    // A reservation supplies an existing, fresh zero-filled mapping.
    // A null output slot requests an allocation by this function.
    [heapResult, s] var owned: 0..11271 = heapResult[s];
    [owned] if (owned != 0) {
        [mNext] if (mNext[0] < 80000 || mNext[0] >= 262144) { [mError] return mError("relocation limit"); }
        [mFresh, mNext] var ready: 80000..262143 = mFresh(mNext);
        [mEmit, mLocal, owned] mEmit(mLocal(owned % 8, 0));
        [mRip, ready] mRip("test rax jne", ready);
        [mEmit, mLocal, lengthSlot, owned] mEmit(mLocal(lengthSlot[16384 + owned], 0));
        [mRaw] mRaw("48 89 c1");
        [mRip] mRip("call", "alloc");
        [mEmit, mLocal, owned] mEmit(mLocal(owned % 8, 1));
        [mMark, ready] mMark(ready);
        [mHeapUse] mHeapUse[0] = 1;
    }
    [] return 0;
}

// RAX holds the candidate. Use signed comparisons up to the i64 endpoints.
intent MachineGuard<i64>(p: 8..11271, fault: 0..65535) -> 0..0 {
    uses [ParameterRow, MachineSingleKey, MachineRaw, MachineImm, MachineRip];
    effects [realVar, lower, upper, mPos, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mGuard implements MachineGuard {
    [realVar, parameterRow, p] if (realVar[parameterRow(p)] == 2) {
        // Text input rounds once after parsing. A raw caller must pass
        // a key already on the binary32 grid, including in borrowed arrays.
        [mRaw] mRaw("48 89 c1");
        [mRaw, mSingleKey] mRaw(mSingleKey());
        [fault] if (fault != "bad") { [mRip, fault] mRip("cmp rax rcx jne", fault); }
    }
    [mImm, lower, p] mImm(1, lower[p]);
    [mRip, fault] mRip("cmp rax rcx jl", fault);
    [mImm, upper, p] mImm(1, upper[p]);
    [mRip, fault] return mRip("cmp rax rcx jg", fault);
}

intent MachineElements<i64>(j: 0..7, p: 8..11271, isReal: 0..2, reading: 0..1) -> 0..0 {
    uses [MachineViewSetup, MachineEmit, MachineFresh, MachineMark, MachineArgument, MachineGuard, MachineRaw, MachineAppend, MachineRip, MachineError];
    effects [mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mWindows, mReal, realVar, lower, upper, byte, len, failAt];
    ensures result == 0;
}
proc mElements implements MachineElements {
    [mEmit, mViewSetup, j] mEmit(mViewSetup(j));
    [mNext] if (mNext[0] < 80000 || mNext[0] >= 262143) { [mError] return mError("relocation limit"); }
    [mFresh, mNext] var done: 80000..262143 = mFresh(mNext);
    [mRip, done] mRip("test rax je", done);
    [mFresh, mNext] var again: 80000..262143 = mFresh(mNext);
    [mMark, again] mMark(again);
    [isReal] var realFlag: 0..1 = isReal != 0 ? 1 : 0;
    [reading] if (reading != 0) {
        [mArgument, realFlag] mArgument(0, realFlag, 0);
        [mGuard, p] mGuard(p, "bad");
        [mRaw] mRaw("49894500");
    } else {
        [mRaw] mRaw("498b4500");
        [mAppend, realFlag] mAppend(0, 0, realFlag);
    }
    [mRaw] mRaw("4983c508 49ffce");
    [mRip, again] mRip("jne", again);
    [mMark, done] return mMark(done);
}

intent MachinePublish<i64>() -> 0..0 {
    uses [MachinePublishOpen, MachineEmit, MachineFresh, MachineRaw, MachineRip, MachineNamed, MachineBss, MachineRegisters, MachineImm, MachineMark, MachineFrameCode, MachineApi, MachineTransfer, MachineLit, MachineError];
    effects [mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mLiteral, mValues, mValueCount, mDataBytes, mWindows, mFlags, mEventPolicy, mInteractive, fnIndex, bufIndex, byte, len, failAt];
    ensures result == 0;
}
proc mPublish implements MachinePublish {
    [mWindows] var win: 0..1 = mWindows[0];
    [mInteractive] var inter: 0..1 = mInteractive[0];
    [fnIndex] var planes: 0..1 = fnIndex["mWritePlane"] != 0 ? 1 : 0;
    [mNext] if (mNext[0] < 80000 || mNext[0] >= 262143) { [mError] return mError("relocation limit"); }
    [mFresh, mNext] var done: 80000..262143 = mFresh(mNext);
    [mFresh, mNext] var small: 80000..262143 = mFresh(mNext);
    [mRaw] mRaw("4883f802");
    [mRip, done] mRip("jbe", done);
    [mRaw, planes] mRaw(planes != 0 ? "483d00008000" : "483d00002000");
    [mRip] mRip("ja", "bad");
    [inter] if (inter != 0) {
        [mNamed, mBss] mBss(mNamed("published_bytes", 8));
        [mRip] mRip("store rax", "published_bytes");
    }
    [mEmit, mRR] mEmit(mRR(137, 2, 0));
    [mRip, bufIndex] mRip("lea rsi", 71000 + bufIndex["mImage"]);
    [mEmit, mRR] mEmit(mRR(137, 7, 6));
    [mEmit, mRR] mEmit(mRR(137, 1, 0));
    [mRaw] mRaw("483d00001000");
    [mRip, small] mRip("jbe", small);
    [mImm] mImm(1, 1048576);
    [mRaw] mRaw("48ad aa e2fb");
    [mRip, bufIndex] mRip("lea rsi", 71000 + bufIndex["mImage2"]);
    [mEmit, mRR] mEmit(mRR(137, 1, 2));
    [mRaw] mRaw("4881e900001000");
    [] var packed: 0..262143 = 0;
    [planes] if (planes != 0) {
        [mNext] if (mNext[0] < 80000 || mNext[0] >= 262143) { [mError] return mError("relocation limit"); }
        [mFresh, mNext] var nextPlane: 80000..262143 = mFresh(mNext);
        [mFresh, mNext] packed = mFresh(mNext);
        // R8 points at the first selected byte. R9 counts bytes left.
        // Each pass copies min(R9, 1 MiB) one-byte loads, stride eight.
        // Even the last partial plane never reads a word across banks.
        [mRaw] mRaw("4989c9 4989f0");
        [mMark, nextPlane] mMark(nextPlane);
        [mImm] mImm(1, 1048576);
        [mRaw] mRaw("4c39c9 490f47c9 4929c9 4c89c6 49ffc0");
        [mRaw] mRaw("ac aa 4883c607 e2f8 4d85c9");
        [mRip, nextPlane] mRip("jne", nextPlane);
        [mRip, packed] mRip("jmp", packed);
    }
    [mMark, small] mMark(small);
    [mRaw] mRaw("48ad aa e2fb");
    [planes] if (planes != 0) { [mMark, packed] mMark(packed); }
    // A zero output handle selects stdout. Otherwise create a new path
    // exclusively. The first filesystem write follows successful linking.
    [mNext] if (mNext[0] < 80000 || mNext[0] >= 262142) { [mError] return mError("relocation limit"); }
    [mFresh, mNext] var toStdout: 80000..262143 = mFresh(mNext);
    [mFresh, mNext] var failure: 80000..262143 = mFresh(mNext);
    [mFresh, mNext] var again: 80000..262143 = mFresh(mNext);
    [mRip, bufIndex] mRip("load rax", 71000 + bufIndex["mOutput"]);
    [mRip, toStdout] mRip("test rax je", toStdout);
    [mEmit, mRR] mEmit(mRR(137, 14, 2));
    [mRip] mRip("call", "ptr");
    [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 0));
    [win] if (win != 0) {
        // UTF-8 to UTF-16, GENERIC_WRITE, no sharing, CREATE_NEW.
        [mRip, mBss] mRip("lea rbx", mBss(65536));
        [mRaw, mPublishOpen] mRaw(mPublishOpen(0));
        [mApi] mApi("MultiByteToWideChar");
        [mRip, failure] mRip("test eax je", failure);
        [mRaw, mPublishOpen] mRaw(mPublishOpen(1));
        [mApi] mApi("CreateFileW");
        [mRaw] mRaw("4883f8ff");
        [mRip, failure] mRip("je", failure);
    } else {
        // open(path, O_WRONLY | O_CREAT | O_EXCL, 0755)
        [mRaw] mRaw("4889c7 bec1000000 baed010000 b802000000 0f05 4885c0");
        [mRip, failure] mRip("js", failure);
    }
    [mEmit, mRR] mEmit(mRR(137, 3, 0));
    [mRip, bufIndex] mRip("lea rsi", 71000 + bufIndex["mImage"]);
    [mEmit, mRR] mEmit(mRR(137, 7, 14));
    [mMark, again] mMark(again);
    [mTransfer] mTransfer(0);
    [mRip, failure] mRip("test rax je", failure);
    [mRaw] mRaw("4801c6 4829c7");
    [mRip, again] mRip("jne", again);
    [win] if (win != 0) {
        [mEmit, mRR] mEmit(mRR(137, 1, 3));
        [mApi] mApi("CloseHandle");
        [mRip, failure] mRip("test eax je", failure);
    } else {
        [mRaw] mRaw("4889df b803000000 0f05 4885c0");
        [mRip, failure] mRip("js", failure);
    }
    [inter, win] if (inter != 0 && win != 0) {
        [mRaw] mRaw("c9");
    }
    [mRaw] mRaw("31c0");
    [mRip, inter, done] mRip("jmp", inter != 0 ? done : "sys_exit");
    [mMark, failure] mMark(failure);
    [mRip, mLit] mRip("lea rax", mLit("cannot write output, use a new file name\n"));
    [mRip] mRip("jmp", "panic");
    [mMark, toStdout] mMark(toStdout);
    [mRip, bufIndex] mRip("lea rcx", 71000 + bufIndex["mImage"]);
    [mImm] mImm(0, 1);
    [mRip] mRip("call", "sys_write");
    [mRaw] mRaw("31c0");
    [mMark, done] return mMark(done);
}


intent MachineProofStore<i64>() -> 0..0 {
    uses [MachineEmit, MachineError, MachineNamed, MachineBss, MachineRip, MachineMark, MachineRaw, MachineImm, MachineRegisters];
    effects [bufIndex, size, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mProofStore implements MachineProofStore {
    [bufIndex] var history: 0..512 = bufIndex["mHistory"];
    [size, history] if (history != 0 && size[history] != 1048576) {
        [mError] return mError("invalid code cache");
    }
    [history] if (history != 0) {
        [mNamed, history, mBss] mBss(mNamed(71000 + history, 8388608));
    }
    // Older self projects address at most 1,024 entries per group.
    [history, size, bufIndex] var expanded: 0..1 = history != 0 && size[bufIndex["mCatalog"]] == 4097 ? 1 : 0;
    [history, expanded] var capacity: 4210688..4292608 = expanded != 0 ? 4292608 : history != 0 ? 4218880 : 4210688;
    [mBss] var previous: 0..262143 = mBss(8);
    [mBss] var building: 0..262143 = mBss(8);
    [mBss] var cursorAt: 0..262143 = mBss(8);
    [mBss] var newRow: 0..262143 = mBss(8);
    [mRip, mBss, capacity] mRip("lea rax", mBss(capacity));
    [mRip, previous] mRip("store rax", previous);
    [mRip, mBss, capacity] mRip("lea rdi", mBss(capacity));
    [mRip] mRip("jmp", "proof_begin");

    [mMark] mMark("rt_cacheOpen");
    [mRaw, history] mRaw(history != 0 ? "b802000000 c3" : "b801000000 c3");
    // RAX = kind. Bind both parts to the same 1-based function row.
    // The interface key includes the function name. The body is only
    // eligible together with its matching interface at this same row.
    [mMark] mMark("rt_cacheGet");
    // For a native fragment, RCX names the function being emitted.
    [history] if (history != 0) { [mRaw] mRaw("4989c8"); }
    [mRip] mRip("call", "stream_take");
    [mRip] mRip("test rcx je", "stream_no_capture");
    [mRaw, history] mRaw(history != 0 ? "48ffc8 4883f802" : "48ffc8 4883f801");
    [mRip] mRip("ja", "bad");
    [history] if (history != 0) { [mRip] mRip("je", "proof_slot"); }
    [bufIndex] var selector: 0..512 = bufIndex["mLinkSlot"];
    [selector, size] if (selector != 0 && size[selector] < 1025) { [mError] return mError("invalid link slot table"); }
    [mRip, selector, bufIndex] mRip("load r8", 71000 + (selector != 0 ? selector : bufIndex["currentFn"]));
    [history] if (history != 0) { [mMark] mMark("proof_slot"); }
    [mRaw, expanded] mRaw(expanded != 0 ? "49ffc8 4981f8ff0f0000" : "49ffc8 4981f8ff030000");
    [mRip] mRip("ja", "bad");
    [mRaw, expanded] mRaw(expanded != 0 ? "48c1e00c 4c01c0" : "48c1e00a 4c01c0");
    // RCX/RDX = capture address/length. R10 = next record.
    // If it will not fit, drop this row and force a fresh proof.
    [mRaw] mRaw("4531c0");
    [mRip, newRow] mRip("store r8", newRow);
    [mRip, cursorAt] mRip("load r10", cursorAt);
    [mRip, building] mRip("load r11", building);
    [mRaw] mRaw("4d8d441218");
    [mImm, capacity] mImm(9, capacity);
    [mRaw] mRaw("4d01d9 4d39c8");
    [mRip] mRip("ja", "stream_zero");
    [mRip, cursorAt] mRip("store r8", cursorAt);
    [mRip, newRow] mRip("store r10", newRow);
    [mRaw] mRaw("4d8914c3 498912 49c7420800000000");
    [mRaw] mRaw("4889ce 498d7a18 4889d1 fc f3a4");
    // Look up the corresponding row only in the last completed bank.
    [mRip, previous] mRip("load rbx", previous);
    [mRaw] mRaw("488b1cc3 4885db");
    [mRip] mRip("je", "stream_zero");
    [mRaw] mRaw("483913");
    [mRip] mRip("jne", "stream_zero");
    [mRaw] mRaw("498d7218 488d7b18 4889d1 f3a6");
    [mRip] mRip("jne", "stream_zero");
    [mRaw] mRaw("488d4308");
    [mRip] mRip("jmp", "cstr");

    // The paired put supplies "1" or a packed proof of at most ten digits.
    [mMark] mMark("rt_cachePut");
    [mRip, newRow] mRip("load rdi", newRow);
    [mRip] mRip("test rdi je", "stream_zero");
    [mEmit, mRR] mEmit(mRR(137, 0, 8));
    [mRip] mRip("call", "ptr");
    [mRaw] mRaw("4883f90f");
    [mRip] mRip("ja", "bad");
    [mRaw] mRaw("4883c708 4889c6 48ffc1 fc f3a4");
    [mRip] mRip("jmp", "stream_zero");

    // Recycle the older bank only after verification and output succeed.
    [mMark] mMark("proof_rotate");
    [mRip, previous] mRip("load rdi", previous);
    [mRip, building] mRip("load rax", building);
    [mRip, previous] mRip("store rax", previous);
    [mMark] mMark("proof_begin");
    [mRip, building] mRip("store rdi", building);
    [mRaw, history, expanded] mRaw(expanded != 0 ? "31c0 b900300000 fc f348ab" : history != 0 ? "31c0 b9000c0000 fc f348ab" : "31c0 b900080000 fc f348ab");
    [mRip, cursorAt] mRip("store rdi", cursorAt);
    [mRip, newRow] mRip("store rax", newRow);
    [] return 0;
}

// The application and compiler share the same bounded LF/CRLF reader.
// For an event, return the byte string in RAX without interning it.
// Only the compiler protocol rotates proof banks or clears state.

intent MachineSessionFile<i64>() -> 0..0 {
    uses [MachineSessionOpen, MachineSessionCode, MachineTransfer, MachineArgument, MachineEmit, MachineBss, MachineRip, MachineMark, MachineNamed, MachineRegisters, MachineRaw, MachineFrameCode, MachineImm, MachineApi, MachineError];
    effects [mEventPolicy, mWindows, mFlags, bufIndex, mReal, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mSessionFile implements MachineSessionFile {
    [mWindows] var win: 0..1 = mWindows[0];
    // The checked startup invariant ran before opening anything.
    // R12 points at the offset argument followed by the native path.
    [mBss] var offset: 0..262143 = mBss(8);
    [mBss] var handle: 0..262143 = mBss(8);
    [mEventPolicy] var capacity: -1..2147483647 = mEventPolicy[11];
    [capacity] if (capacity < 0 || capacity > 268435455) { [mError] return mError("invalid event capacity"); }
    [mBss, capacity] var raw: 0..262143 = mBss(capacity);
    [mBss, capacity] var cells: 0..262143 = mBss(capacity * 8);
    [mEventPolicy] var writer: 0..1 = mEventPolicy[12] != 0 ? 1 : 0;
    [] var sink: 0..262143 = 0;
    [writer] if (writer != 0) {
        [mNamed, mBss] mBss(mNamed("file_written", 8));
        [mBss] sink = mBss(8);
        [mImm] mImm(0, -1); [mRip, sink] mRip("store rax", sink);
    }
    [mArgument] mArgument(0, 0, 0);
    [mRip] mRip("test rax js", "bad");
    [mRip, offset] mRip("store rax", offset);
    [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 0));
    [writer] if (writer != 0) {
        // Check the reporting channel before creating any output.
        // A closed stdout must not turn a newly allocated fd 1
        // into both the data file and the progress stream.
        [win] if (win != 0) {
            [mImm] mImm(1, -11); [mApi] mApi("GetStdHandle");
            [mRip] mRip("test rax je", "bad");
            [mRaw] mRaw("4883f8ff"); [mRip] mRip("je", "bad");
        } else {
            [mRaw, mSessionCode] mRaw(mSessionCode(2));
            [mRip] mRip("test rax js", "bad");
            [mRaw] mRaw("a803"); [mRip] mRip("je", "bad");
        }
    }
    [win] if (win != 0) {
        // The path is already UTF-16. Open for reading, sharing
        // reads. Never create, truncate or write the input.
        [mRaw, mSessionOpen] mRaw(mSessionOpen(1, 0));
        [mApi] mApi("CreateFileW");
        [mRaw] mRaw("4883f8ff"); [mRip] mRip("je", "file_open_failed");
    } else {
        [mRaw, mSessionOpen] mRaw(mSessionOpen(0, 0));
        [mRip] mRip("test rax js", "file_open_failed");
    }
    [mRip, handle] mRip("store rax", handle);
    // Offset zero also works with a non-seekable input.
    [mRip, offset] mRip("load rcx", offset);
    [mRip] mRip("test rcx je", "file_ready");
    [win] if (win != 0) {
        [mRaw] mRaw("4889ca 4889c1 4531c0 4531c9");
        [mApi] mApi("SetFilePointerEx");
        [mRip] mRip("test eax je", "file_seek_failed");
    } else {
        [mRaw, mSessionCode] mRaw(mSessionCode(3));
        [mRip] mRip("test rax js", "file_seek_failed");
    }
    [mMark] mMark("file_ready");
    [writer] if (writer != 0) {
        // Create exclusively. Never truncate an existing destination.
        [win] if (win != 0) {
            [mRaw, mSessionOpen] mRaw(mSessionOpen(1, 1));
            [mApi] mApi("CreateFileW");
            [mRaw] mRaw("4883f8ff"); [mRip] mRip("je", "file_create_failed");
        } else {
            [mRaw, mSessionOpen] mRaw(mSessionOpen(0, 1));
            [mRip] mRip("test rax js", "file_create_failed");
        }
        [mRip, sink] mRip("store rax", sink);
        [mRip] mRip("jmp", "file_read");

        // R12 is the handler result. Pack only the requested prefix
        // of the initialized and potentially transformed byte array.
        [mMark] mMark("file_commit");
        [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 0));
        [mEmit, mRR] mEmit(mRR(137, 0, 12));
        [mImm, capacity] mImm(1, capacity);
        [mRip] mRip("cmp rax rcx ja", "file_cancel");
        [mRip] mRip("test rax je", "file_committed");
        [mEmit, mRR] mEmit(mRR(137, 1, 12));
        [mRip, cells] mRip("lea rsi", cells);
        [mRip, raw] mRip("lea rdi", raw);
        [mRaw, mSessionCode] mRaw(mSessionCode(0));
        [mRip, sink] mRip("load rbx", sink);
        [mRip, raw] mRip("lea rsi", raw);
        [mEmit, mRR] mEmit(mRR(137, 7, 12));
        [mMark] mMark("file_write");
        [mTransfer] mTransfer(2);
        [mRip] mRip("test rax jle", "file_write_failed");
        [mEmit, mRR] mEmit(mRR(137, 1, 7));
        [mRip] mRip("cmp rax rcx ja", "file_write_failed");
        [mRaw] mRaw("4801c6 4829c7"); [mRip] mRip("jne", "file_write");
        [mMark] mMark("file_committed");
        [mRip] mRip("store r12", "file_written");
        [win] if (win != 0) { [mRaw] mRaw("c9"); }
        [mRip] mRip("jmp", "file_report");

        [mMark] mMark("file_create_failed");
        [mImm] mImm(12, -5); [mRip] mRip("jmp", "file_close");
        [mMark] mMark("file_write_failed");
        [mRaw] mRaw("4929fc"); [mRip] mRip("store r12", "file_written");
        [mImm] mImm(12, -6); [mRip] mRip("jmp", "file_close");
        [mMark] mMark("file_cancel");
        [mImm] mImm(0, 0); [mRip] mRip("store rax", "file_written");
        [mImm] mImm(12, -8); [mRip] mRip("jmp", "file_close");
    }
    [mRip] mRip("jmp", "file_read");
    [mMark] mMark("event_next");
    [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 0));
    [mMark] mMark("file_read");
    [win] if (win != 0) {
        [mRip, handle] mRip("load rcx", handle);
        [mRip, raw] mRip("lea rdx", raw);
        [mImm, capacity] mImm(8, capacity);
        [mRaw] mRaw("4c8d4c2428 48c744242000000000");
        [mApi] mApi("ReadFile");
        [mRip] mRip("test eax jne", "file_count");
        // A closed pipe and an explicit handle EOF have the same
        // terminal event as a successful zero-byte disk read.
        [mApi] mApi("GetLastError");
        [mRaw] mRaw("83f86d"); [mRip] mRip("je", "file_end");
        [mRaw] mRaw("83f826"); [mRip] mRip("je", "file_end");
        [mRip] mRip("jmp", "file_read_failed");
        [mMark] mMark("file_count");
        [mRaw] mRaw("8b442428");
    } else {
        [mRip, handle] mRip("load rdi", handle);
        [mRip, raw] mRip("lea rsi", raw);
        [mImm, capacity] mImm(2, capacity);
        [mRaw] mRaw("31c0 0f05 4883f8fc");
        [mRip] mRip("je", "file_read");
    }
    [mImm, capacity] mImm(1, capacity);
    [mRip] mRip("cmp rax rcx ja", "file_read_failed");
    [mRip] mRip("test rax je", "file_end");
    // Zero-extend exactly the reported prefix. Leave the count
    // in RDX, the cursor in RDI and no stale cells after this read.
    [mRaw] mRaw("4889c2 4889c1");
    [mRip, raw] mRip("lea rsi", raw);
    [mRip, cells] mRip("lea rdi", cells);
    [mRaw, mSessionCode] mRaw(mSessionCode(1));
    [mImm, capacity] mImm(1, capacity);
    [mRaw] mRaw("4829d1");
    [mRip] mRip("jmp", "file_zero");
    // All terminal paths pass through the handler exactly once.
    // A failed open has no handle. Close errors take precedence.
    [mMark] mMark("file_end");
    [mImm] mImm(12, 0); [mRip] mRip("jmp", "file_close");
    [mMark] mMark("file_seek_failed");
    [mImm] mImm(12, -2); [mRip] mRip("jmp", "file_close");
    [mMark] mMark("file_read_failed");
    [mImm] mImm(12, -3);
    [mMark] mMark("file_close");
    [win] if (win != 0) {
        [mRip, handle] mRip("load rcx", handle);
        [mApi] mApi("CloseHandle");
        [mRip] mRip("test eax jne", "file_finish");
    } else {
        [mRip, handle] mRip("load rdi", handle);
        [mRaw, mSessionCode] mRaw(mSessionCode(4));
        [mRip] mRip("test rax je", "file_finish");
    }
    [mImm] mImm(12, -4);
    [mMark] mMark("file_finish");
    [writer] if (writer != 0) {
        // -1 is the only invalid handle. A Linux file may have fd 0.
        [mRip, sink] mRip("load rax", sink);
        [mRaw] mRaw("4883f8ff"); [mRip] mRip("je", "file_terminal");
        [win] if (win != 0) {
            [mRaw] mRaw("4889c1"); [mApi] mApi("CloseHandle");
            [mRip] mRip("test eax jne", "file_terminal");
        } else {
            [mRaw, mSessionCode] mRaw(mSessionCode(5));
            [mRip] mRip("test rax je", "file_terminal");
        }
        [mImm] mImm(12, -7);
    }
    [mRip] mRip("jmp", "file_terminal");
    [mMark] mMark("file_open_failed");
    [mImm] mImm(12, -1);
    [mMark] mMark("file_terminal");
    [mRaw] mRaw("4c89e2");
    [mRip, cells] mRip("lea rdi", cells);
    [mImm, capacity] mImm(1, capacity);
    [mMark] mMark("file_zero");
    [mRaw] mRaw("31c0 f3 48 ab");
    [win] if (win != 0) { [mRaw] mRaw("c9"); }
    [mRip, cells] return mRip("lea rax", cells);
}

intent MachineSession<i64>() -> 0..262143 {
    uses [MachineSessionFile, MachineSessionReadArgs, MachineEmit, MachineInputLabel, MachineInputProbe, MachineInputTarget, MachineRelative, MachineBss, MachineRip, MachineMark, MachineMessage, MachineRegisters, MachineRaw, MachineFrameCode, MachineImm, MachineApi, MachineFault, MachineNamed, MachineError];
    effects [mEventPolicy, mWindows, mFlags, bufIndex, mReal, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mLiteral, mValues, mValueCount, mDataBytes, byte, len, failAt];
    ensures result >= 0;
}
proc mSession implements MachineSession {
    [mEventPolicy] if (mEventPolicy[10] != 0) {
        [mSessionFile] return mSessionFile();
    }
    [mWindows] var win: 0..1 = mWindows[0];
    [mBss] var line: 0..262143 = mBss(4097);
    [mFlags] var events: 0..1 = mFlags[9] != 0 ? 1 : 0;
    [mEventPolicy] var reported: 0..1 = mEventPolicy[4] != 0 ? 1 : 0;
    // An event stream can contain several complete lines per read.
    // Keep the unread suffix across handler calls. A fresh BSS starts
    // with both pointers equal. The compiler protocol still reads just
    // one request at a time, with no change to its published images.
    [events, mBss] var block: 0..262143 = events != 0 ? mBss(4096) : 0;
    [events, mBss] var head: 0..262143 = events != 0 ? mBss(8) : 0;
    [events, mBss] var stop: 0..262143 = events != 0 ? mBss(8) : 0;
    [events] if (events != 0) {
        [mMark] mMark("event_next");
    } else {
        [mRip] mRip("jmp", "proof_round");
        [mMark] mMark("proof_wait");
        [mRip] mRip("call", "flush");
        [mMessage] mMessage("incremental verified=");
        [mRip, bufIndex] mRip("load rax", 71000 + bufIndex["pureCount"]);
        [mRip, bufIndex] mRip("load rcx", 71000 + bufIndex["proofHits"]);
        [mEmit, mRR] mEmit(mRR(41, 0, 1));
        [mRip] mRip("call", "rt_warnNum");
        [mMessage] mMessage(" proof_hits=");
        [mRip, bufIndex] mRip("load rax", 71000 + bufIndex["proofHits"]);
        [mRip] mRip("call", "rt_warnNum");
        [mMessage] mMessage(" bytes=");
        [mRip] mRip("load rax", "published_bytes");
        [mRip] mRip("call", "rt_warnNum");
        [mMessage] mMessage("\n");
    }
    [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 0));
    [mRip, line] mRip("lea r12", line);
    [mRaw] mRaw("4c89e6 4d8dac2400100000 4531f6");
    [win] if (win != 0) {
        [mImm] mImm(1, -10);
        [mApi] mApi("GetStdHandle");
        [mEmit, mRR] mEmit(mRR(137, 3, 0));
    }
    [mMark] mMark("proof_read");
    [events] if (events != 0) {
        [mRip, head] mRip("load rax", head);
        [mRip, stop] mRip("cmp rax", stop);
        [mRip] mRip("jne", "event_byte");
        [mRip, block] mRip("lea rdi", block);
    }
    [win] if (win != 0) {
        [mRaw, mSessionReadArgs, events] mRaw(mSessionReadArgs(1, events));
        [mApi] mApi("ReadFile");
        [mRip] mRip("test eax jne", "proof_bytes");
        // A closed anonymous pipe reports ERROR_BROKEN_PIPE. A regular
        // file may signal ERROR_HANDLE_EOF. Other errors must fail.
        [mApi] mApi("GetLastError");
        [mRaw] mRaw("83f86d");
        [mRip] mRip("je", "proof_eof");
        [mRaw] mRaw("83f826");
        [mRip] mRip("je", "proof_eof");
        [mRip, mInputLabel, reported] mRip("jmp", mInputLabel(5, reported));
        [mMark] mMark("proof_bytes");
        [mRaw] mRaw("8b442428");
    } else {
        // For block reads preserve the line cursor in R8 across read(2).
        [mRaw, mSessionReadArgs, events] mRaw(mSessionReadArgs(0, events));
        [mRip] mRip("je", "proof_read");
        [mRip, mInputLabel, reported] mRip("test rax js", mInputLabel(5, reported));
    }
    [mRip] mRip("test eax je", "proof_eof");
    [events] if (events != 0) {
        [mRip, block] mRip("lea rdx", block);
        [mEmit, mRR] mEmit(mRR(1, 0, 2));
        [mRip, stop] mRip("store rax", stop);
        [mEmit, mRR] mEmit(mRR(137, 0, 2));
        [mMark] mMark("event_byte");
        [mRaw] mRaw("8a10 8816 48ffc0");
        [mRip, head] mRip("store rax", head);
    }
    [] var probe: 0..7 = 0;
    [probe] while (probe < 7)
        invariant [probe] probe >= 0 && probe <= 7;
        decreases [probe] 7 - probe;
    {
        [probe] if (probe == 5) {
            // All byte tests fell through. Count the accepted byte.
            [mRaw] mRaw("48ffc6");
            [mRip] mRip("jmp", "proof_read");
            [mMark] mMark("proof_cr");
            [mImm] mImm(14, 1);
            [mRip] mRip("jmp", "proof_read");
            [mMark] mMark("proof_eof");
        }
        [mEmit, mInputProbe, probe] mEmit(mInputProbe(probe));
        [mPos, mRefCount] if (mPos[0] > 8388604 || mRefCount[0] >= 524288) { [mError] return mError("relocation limit"); }
        [mRefCount] var rc: 0..524287 = mRefCount[0];
        [mRefs, rc] if (mRefs[rc] != 0) { [mError] return mError("relocation limit"); }
        [mRel, mPos, mRefCount, mRefs, rc, mInputTarget, probe, reported] mRel(
            mPos, mRefCount, mRefs[rc, 1], mInputTarget(probe, reported));
        [probe] probe = probe + 1;
    }
    [events] if (events != 0) {
        [reported] if (reported != 0) {
            // Clean EOF falls through to 1. All terminal cases keep
            // RSI at the first byte outside the accepted prefix.
            [] var code: 1..6 = 1;
            [code] while (code <= 5)
                invariant [code] code >= 1 && code <= 6;
                decreases [code] 6 - code;
            {
                [mMark, mInputLabel, code] mMark(mInputLabel(code, 1));
                [mImm, code] mImm(2, code);
                [mRip] mRip("jmp", "event_dispatch");
                [code] code = code + 1;
            }
        } else {
            [mRip] mRip("jmp", "event_end");
            [mMark] mMark("proof_input_error");
            [mMark] mMark("proof_input");
            [mRip] mRip("jmp", "bad");
        }
    } else {
        [mRaw] mRaw("31c0");
        [mRip] mRip("jmp", "sys_exit");
        [mFault] mFault(3, 0);
    }

    // Keep argv, input and both cache banks. Clear the whole mutable
    // compiler, including lazily initialized literal handles, before
    // interning the next path. Never re-run the process entry point.
    [mMark, mInputLabel, reported] mMark(mInputLabel(0, reported));
    [reported] if (reported != 0) {
        [mImm] mImm(2, 0);
        [mMark] mMark("event_dispatch");
    }
    [mRaw] mRaw("c60600");
    [win] if (win != 0) {
        [mRaw] mRaw("c9");
    }
    [events] if (events != 0) {
        [mRip, line] return mRip("lea rax", line);
    }
    [mRip] mRip("lea rdi", "wipe_start");
    [mRip] mRip("lea rcx", "wipe_end");
    [mRaw] mRaw("4829f9 31c0 fc f3aa");
    [mRip, line] mRip("lea rax", line);
    [mRip] mRip("call", "cstr");
    [mRip, bufIndex] mRip("store rax", 71000 + bufIndex["mNextOutput"]);
    [mRip] mRip("jmp", "proof_rotate");
    [mMark] mMark("proof_round");
    [mNamed, mBss] return mBss(mNamed("wipe_start", 8));
}


intent MachineCheckedCall<i64>(f: 1..1408, fault: 0..65535, mode: 0..2) -> 0..0 {
    uses [MachineCallGuard, MachineForgetText, MachineRaw, MachineExpr, MachineRip, ModuleLinkId, MachineEmit, MachinePushParam, MachineCallFrame];
    effects [mEventId, pre, mLinkSlot, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mCheckedCall implements MachineCheckedCall {
    [arity, f] var af: 0..8 = arity[f];
    [mLinkSlot, f] var ls: 0..4096 = mLinkSlot[f];
    [mCallGuard, f, mEventId, pre, spec, mode] var guard: 0..262143 = mCallGuard(f, mEventId[0], pre[spec[f]], mode);
    [guard] if (guard != 0) {
        [mRaw, mForgetText] mRaw(mForgetText());
        [mExpr, f, guard] mExpr(f, guard);
        [mRip, fault] mRip("test rax je", fault);
    }
    [mLinkId, f, ls] var label: 65536..69632 = 65536 + mLinkId(f, ls);
    [mode] if (mode != 0) {
        [mode] if (mode == 1) { [] return 0; }
        [mRip, label] return mRip("leave jmp", label);
    }
    [] var j: 0..8 = 0;
    [j, af] while (j < af)
        invariant [j, af] j >= 0 && j <= af;
        decreases [j, af] af - j;
    {
        [mEmit, mPushParam, j] mEmit(mPushParam(j));
        [j] j = j + 1;
    }
    [mRip, label] mRip("call", label);
    [mEmit, mCallFrame, j] return mEmit(mCallFrame(j, 0));
}

intent MachineBoundaryPair<i64>(s: 1..1408, j: 0..7, p: 8..11271, w: 1..1024) -> 0..0 {
    uses [ParameterRow, MachineNewLabel, MachineEmit, MachineSlotLoad, MachineLocal, MachineViewEnd, MachineRip, MachineMark];
    effects [extent, updateCount, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mBoundaryPair implements MachineBoundaryPair {
    [] var i: 0..7 = 0;
    [i, j] while (i < j)
        invariant [i, j] i >= 0 && i <= j;
        decreases [i, j] j - i;
    {
        [s, i] var q: 8..11271 = s * 8 + i;
        [extent, parameterRow, q] var other: 0..2097152 = extent[parameterRow(q)];
        [other, updateCount, p, q] if (other >= 1 && other <= 1024 && (updateCount[p] != 0 || updateCount[q] != 0)) {
            [mNewLabel] var apart: 80000..262143 = mNewLabel();
            [mEmit, mSlotLoad, i] mEmit(mSlotLoad(i, 1));
            [mEmit, mLocal, j] mEmit(mLocal(j, 0));
            [mEmit, mViewEnd, other] mEmit(mViewEnd(1, other));
            [mRip, apart] mRip("cmp rdx rax jbe", apart);
            [mEmit, mViewEnd, w] mEmit(mViewEnd(0, w));
            [mRip] mRip("cmp rdx rcx ja", "fault:update-alias");
            [mMark, apart] mMark(apart);
        }
        [i] i = i + 1;
    }
    [] return 0;
}

intent MachineBoundaryArgs<i64>(s: 1..1408, af: 0..8, mode: 0..2) -> 0..2 {
    uses [ParameterRow, MachineEmit, MachineSlotLoad, MachineImm, MachineNewLabel, MachineMark, MachineRaw, MachineGuard, MachineRip, MachineLocal];
    effects [extent, paramUnit, realVar, lower, upper, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result >= 0 && result <= 2;
}
proc mBoundaryArgs implements MachineBoundaryArgs {
    [af] var j: 0..8 = af;
    [mode] var curMode: 0..2 = mode;
    [j] while (j > 0)
        invariant [j, curMode] j >= 0 && j <= 8 && curMode >= 0 && curMode <= 2;
        decreases [j] j;
    {
        [j] j = j - 1;
        [s, j] var key: 8..11271 = s * 8 + j;
        [extent, parameterRow, key] var width: 0..2097152 = extent[parameterRow(key)];
        [mEmit, mSlotLoad, j, width] mEmit(mSlotLoad(j, width != 0 ? 6 : 0));
        [width] if (width != 0) {
            [mImm, width] mImm(7, width);
            [mNewLabel] var again: 80000..262143 = mNewLabel();
            [mMark, again] mMark(again);
            [mRaw] mRaw("48ad");
            [mGuard, key] mGuard(key, "fault:argument-range");
            [mRaw] mRaw("48ffcf");
            [mRip, again] mRip("jne", again);
        } else {
            [paramUnit, key] if (paramUnit[key] == "$string") {
                [] curMode = 0;
                [mRip] mRip("call", "ptr");
                [mRaw] mRaw("4881f900100000");
                [mRip] mRip("ja", "fault:string-length");
                [mEmit, mLocal, j] mEmit(mLocal(j, 1));
            } else {
                [mGuard, key] mGuard(key, "fault:argument-range");
            }
        }
    }
    [curMode] return curMode;
}

// A raw caller checks the physical extent of every view. Reject overlaps
// involving a writer before reading elements or evaluating a precondition.
intent MachineBoundary<i64>(f: 1..1408) -> 0..0 {
    uses [MachineNewLabel, MachineMark, MachineImm, MachineRip, MachinePrologue, MachineEmit, MachinePush, ParameterRow, MachineBoundaryPair, MachineBoundaryArgs, MachineCheckedCall, MachineTextExit, MachineReturn];
    effects [spec, arity, outUnit, heapResult, extent, updateCount, paramUnit, realVar, lower, upper, lengthSlot, mHeapUse, mEventId, pre, mLinkSlot, op, val, target, slot, child, count, wide, effectList, size, lengthName, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mBoundary implements MachineBoundary {
    [spec, f] var s: 0..1408 = spec[f];
    [arity, f] var af: 0..8 = arity[f];
    [s] if (s == 0) { [] return 0; }
    [outUnit, s] var isText: 0..1 = outUnit[s] == "$string" ? 1 : 0;
    [isText, heapResult, s] var mode: 0..2 = isText != 0 || heapResult[s] != 0 ? 0 : 2;
    [mNewLabel] var common: 80000..262143 = mNewLabel();
    [isText] if (isText != 0) {
        [mMark, f] mMark(69000 + f);
        [mImm] mImm(10, 1);
        [mRip, common] mRip("jmp", common);
    }
    [mMark, f] mMark(67000 + f);
    [isText] if (isText != 0) {
        [mImm] mImm(10, 0);
        [mMark, common] mMark(common);
    }
    [mPrologue, f] mPrologue(f, 0);
    [isText] if (isText != 0) {
        [mEmit, mPush] mEmit(mPush(10));
    }
    [] var j: 0..8 = 0;
    [j, af] while (j < af)
        invariant [j, af] j >= 0 && j <= af;
        decreases [j, af] af - j;
    {
        [s, j] var p: 8..11271 = s * 8 + j;
        [extent, parameterRow, p] var w: 0..2097152 = extent[parameterRow(p)];
        [w] if (w >= 1 && w <= 1024) {
            [mBoundaryPair, s, j, p, w] mBoundaryPair(s, j, p, w);
        }
        [j] j = j + 1;
    }
    [mBoundaryArgs, s, af, mode] mode = mBoundaryArgs(s, af, mode);
    [mCheckedCall, f, mode] mCheckedCall(f, "fault:precondition", mode);
    [mode] if (mode != 0) { [] return 0; }
    [isText] if (isText != 0) {
        [mEmit, mTextExit] mEmit(mTextExit());
        [mRip] mRip("jne", "stream");
        [mRip] return mRip("jmp", "cstr");
    }
    [mEmit, mReturn] return mEmit(mReturn());
}

intent MachineProgram<i64>(f: 1..1408, self: 0..1) -> 0..0 {
    uses [MachineBase, MachineSessionMode, MachineError, MachineNamed, MachineBss, MachineRip, MachineProofStore, MachineSession, MachineImm, MachinePublish, MachineRuntime, MachineMark, MachineBoundary];
    effects [fnName, size, bufIndex, mInteractive, mWindows, nb, listedMode, extent, mSymbols, pureCount, reached, boundaryUse, mEventPolicy, mReal, fnIndex, spec, arity, outUnit, heapResult, updateCount, paramUnit, realVar, lower, upper, lengthSlot, mHeapUse, mEventId, pre, mLinkSlot, op, val, target, slot, child, count, wide, effectList, lengthName, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mProgram implements MachineProgram {
    [self] if (self != 0) {
        [mBase, fnName, f, size, bufIndex] if (mBase(fnName[f] == "machine" ? 1 : 0, size[bufIndex["mImage"]], size[bufIndex["mImage2"]], size[bufIndex["mHost"]], size[bufIndex["mOutput"]]) == 0) {
            [mError] return mError("invalid self interface");
        }
        [mSessionMode, size, bufIndex] var sm: -1..1 = mSessionMode(size[bufIndex["mNextOutput"]], size[bufIndex["currentFn"]], size[bufIndex["pureCount"]], size[bufIndex["proofHits"]], size[bufIndex["incremental"]]);
        [sm] if (sm < 0) {
            [mError] return mError("invalid self session interface");
        }
        [mInteractive, sm] mInteractive[0] = sm;
    }
    [mNamed, mBss] mBss(mNamed("argc", 8));
    [mNamed, mBss] mBss(mNamed("argv", 8));
    [mRip] mRip("call", "sys_init");
    [mInteractive] if (mInteractive[0] != 0) {
        [mWindows] if (mWindows[0] != 0) {
            [mNamed, mBss] mBss(mNamed("argvText", 98304));
        }
        [mProofStore] mProofStore();
        [mSession] mSession();
    }
    [mNamed, mBss] mBss(mNamed("depth", 8));
    [nb] var b: 0..512 = nb[0];
    [b] while (b > 0)
        invariant [b] b >= 0 && b <= 512;
        decreases [b] b;
    {
        [listedMode, extent, b, mSymbols] if ((listedMode[b] != 0 || extent[27656 + b] != 0) && mSymbols[71000 + b] == 0) {
            [mNamed, b, mBss, size] mBss(mNamed(71000 + b, size[b] * 8));
        }
        [b] b = b - 1;
    }
    [self] if (self != 0) {
        [mImm, mWindows] mImm(0, mWindows[0]);
        [mRip, bufIndex] mRip("store rax", 71000 + bufIndex["mHost"]);
    }
    [mRip, f] mRip("call", 65536 + f);
    [self] if (self != 0) {
        [mPublish] mPublish();
    }
    [mInteractive] if (mInteractive[0] != 0) {
        [mRip] mRip("test rax jne", "proof_exit");
        [mRip, bufIndex] mRip("load rcx", 71000 + bufIndex["incremental"]);
        [mRip] mRip("test rcx jne", "proof_wait");
        [mMark] mMark("proof_exit");
    }
    [mRuntime] mRuntime();
    [pureCount] var i: 0..1408 = pureCount[0];
    [i] while (i > 0)
        invariant [i] i >= 0 && i <= 1408;
        decreases [i] i;
    {
        [reached, i, boundaryUse] if (reached[i] != 0 && boundaryUse[i] != 0) {
            [mBoundary, i] mBoundary(i);
        }
        [i] i = i - 1;
    }
    [] return 0;
}

intent MachineAppShaderParam<i64>(shaderTop: 1..131071, shaderFn: 1..1024, s: 1..1408, entry: 0..1, pos: 0..7) -> 0..1 {
    uses [ParameterRow, MachineShaderBase];
    effects [extent, realVar, paramUnit, lower, upper, mShaderMem];
    ensures result >= 0 && result <= 1;
}
proc mAppShaderParam implements MachineAppShaderParam {
    [s, pos] var cell: 8..11271 = s * 8 + pos;
    [parameterRow, cell] var rowId: 16392..27655 = parameterRow(cell);
    [extent, rowId, realVar, paramUnit, cell] if (extent[rowId] != 0 || realVar[rowId] != 0 || paramUnit[cell] != 0) {
        [] return 0;
    }
    [lower, cell] var loW: -9223372036854775808..9223372036854775807 = lower[cell];
    [upper, cell] var hiW: -9223372036854775808..9223372036854775807 = upper[cell];
    [entry] if (entry != 0) {
        [pos, loW, hiW] if (pos > 2 || loW != (pos == 2 ? 1 : 0) || hiW != 4294967295) {
            [] return 0;
        }
    } else {
        [loW, hiW] if (loW < 0 || loW > hiW || hiW > 4294967295) {
            [] return 0;
        }
    }
    [loW, hiW] if (loW >= 0 && loW <= 4294967295 && hiW >= 0 && hiW <= 4294967295) {
        [mShaderBase, shaderTop, shaderFn, entry, pos] var dst: 0..286750 = 2 * (mShaderBase(shaderTop, shaderFn, entry) + 1 + pos);
        [mShaderMem, dst, loW] mShaderMem[dst] = loW;
        [mShaderMem, dst, hiW] mShaderMem[dst + 1] = hiW;
        [] return 1;
    }
    [] return 0;
}

intent MachineAppShaderCheck<i64>(shaderTop: 1..131071, shaderFn: 1..1024, s: 1..1408, n: 0..8, entry: 0..1) -> 0..1 {
    uses [MachineSpvDomain, MachineAppShaderParam];
    effects [realUse, realOutLow, outUnit, body, pre, mEventId, outLo, outHi, extent, realVar, paramUnit, lower, upper, mShaderMem];
    ensures result >= 0 && result <= 1;
}
proc mAppShaderCheck implements MachineAppShaderCheck {
    [realUse, shaderFn, realOutLow, s, outUnit] var inv: 0..1 = realUse[shaderFn] != 0 || realOutLow[s] != 0 || outUnit[s] != 0 ? 1 : 0;
    [mSpvDomain, n, body, shaderFn, pre, s, mEventId, entry, inv, outLo, outHi] var valid: 0..1 = mSpvDomain(
        n, body[shaderFn], pre[s], mEventId[0], entry, inv, outLo[s], outHi[s]);
    [] var pos: 0..8 = 0;
    [pos, n, valid] while (valid != 0 && pos < n)
        invariant [pos, valid] pos >= 0 && pos <= 8 && valid >= 0 && valid <= 1;
        decreases [pos] 8 - pos;
    {
        [mAppShaderParam, shaderTop, shaderFn, s, entry, pos] valid =
            mAppShaderParam(shaderTop, shaderFn, s, entry, pos);
        [pos] pos = pos + 1;
    }
    [valid] return valid;
}

intent MachineAppShader<i64>(f: 1..1408, s: 1..1408, n: 0..8, api: 2..4) -> 0..0 {
    uses [MachineError, MachineAppShaderCheck, MachineShaderIssue, MachineShaderError, MachineExpr, MachineRaw, MachineSpvSection, MachineCString, MachineShaderOpen];
    effects [arg, eTop, fnIndex, realUse, realOutLow, outUnit, body, pre, mEventId, outLo, outHi, extent, realVar, paramUnit, lower, upper, mShaderMem, fnLine, mPos, op, val, target, slot, child, count, arity, spec, wide, effectList, size, lengthName, lengthSlot, loc, nf, mWords, mFlags, mLinkSlot, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mAppShader implements MachineAppShader {
    [eTop] var et: 0..262143 = eTop[0];
    [et, f] if (et < 1 || et > 131071 || f > 1024) {
        [mError] return mError("shader expression limit");
    }
    [et] var shaderTop: 1..131071 = et;
    [f] var shaderFn: 1..1024 = f;
    [fnIndex, arg, f] var entry: 0..1 = fnIndex[arg(3)] == f ? 1 : 0;
    [mAppShaderCheck, shaderTop, shaderFn, s, n, entry] var valid: 0..1 = mAppShaderCheck(shaderTop, shaderFn, s, n, entry);
    [valid] if (valid == 0) {
        [mShaderIssue, fnLine, f, mShaderError, api, entry] return mShaderIssue(fnLine[f], mShaderError(api, entry != 0 ? 0 : 2), "expected unsigned fn");
    }
    [entry] if (entry == 0) {
        [mExpr, f] return mExpr(f, 0);
    }
    [api] if (api == 2) {
        [mRaw, mSpvSection] return mRaw(mSpvSection(2));
    }
    [mCString, mShaderOpen, api, mPos] return mCString(mShaderOpen(api, mPos[0] == 0 ? 1 : 0));
}

intent MachineAppLibArg<i64>(f: 1..1408, s: 1..1408, k: 0..7, provided: 0..8, api: 0..1, slots: 1..8193, prov: 0..65535) -> 0..1 {
    uses [ParameterRow, MachineError, MachineCheckedCall, MachineProviderTest, MachineProviderFault, MachineRaw, MachineRip, MachineImm, MachineCallbackPart, MachineEmit, MachineNewLabel, MachineLocal, MachineMark, MachineFrameRead, MachineGuard];
    effects [paramUnit, lengthName, extent, realVar, lower, upper, mEventId, pre, mLinkSlot, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, size, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result >= 0 && result <= 1;
}
proc mAppLibArg implements MachineAppLibArg {
    [s, k] var key: 8..11271 = s * 8 + k;
    [parameterRow, key] var rowId: 16392..27655 = parameterRow(key);
    [paramUnit, key, lengthName, rowId] if (paramUnit[key] == "$string" || lengthName[rowId] != 0) {
        [mError] mError("library requires fixed numeric arguments");
        [] return 1;
    }
    [extent, rowId] var width: 0..2097152 = extent[rowId];
    [width] if (width > 1024) {
        [mError] mError("library frame limit");
        [] return 1;
    }
    [k, provided] if (k == provided) {
        [mCheckedCall, f] mCheckedCall(f, "abi_pre", 1);
        [] var phase: 0..5 = 0;
        [phase] while (phase < 5)
            invariant [phase] phase >= 0 && phase <= 5;
            decreases [phase] 5 - phase;
        {
            [mRaw, mProviderTest, phase] mRaw(mProviderTest(phase));
            [mRip, phase, mProviderFault] mRip(phase == 0 || phase == 4 ? "je" : "jne", mProviderFault(phase));
            [phase] phase = phase + 1;
        }
        [mRip] mRip("lea rsi", "abi_name");
        [mRaw] mRaw("498d7c2410");
        [len, prov] var plen: 0..2147483647 = len(prov);
        [plen] if (plen >= 2147483647) {
            [mError] mError("library frame limit");
            [] return 1;
        }
        [mImm, plen] mImm(1, plen + 1);
        [mRaw] mRaw("f3a6");
        [mRip] mRip("jne", "abi_missing");
        [width] var capacity: 1..1024 = width != 0 ? width : 1;
        [] var cp: 0..14 = 0;
        [cp] while (cp < 14)
            invariant [cp] cp >= 0 && cp <= 14;
            decreases [cp] 14 - cp;
        {
            [mEmit, mCallbackPart, cp, api, slots, capacity] mEmit(mCallbackPart(cp, api, slots, capacity));
            [cp] cp = cp + 1;
        }
        [mRip] mRip("test rax js", "abi_external");
        [mImm, capacity] mImm(1, capacity);
        [mRip] mRip("cmp rax rcx jne", "abi_reply");
        [mRaw] mRaw("4c89f6");
    }
    [mNewLabel] var repeat: 80000..262143 = mNewLabel();
    [width] if (width != 0) {
        [mImm, width] mImm(1, width);
        [mRaw] mRaw("6a00 e2fc 4889e7 4889e0");
        [mEmit, mLocal, k] mEmit(mLocal(k, 1));
        [mImm, width] mImm(14, width);
        [mMark, repeat] mMark(repeat);
    }
    [mRaw, mFrameRead, realVar, rowId] mRaw(mFrameRead(realVar[rowId]));
    [mGuard, key] mGuard(key, "abi_range");
    [width] if (width != 0) {
        [mRaw] mRaw("48ab 49ffce");
        [mRip, repeat] mRip("jne", repeat);
    } else {
        [mEmit, mLocal, k] mEmit(mLocal(k, 1));
    }
    [] return 0;
}

intent MachineAppLibWrite<i64>(s: 1..1408, provided: 0..8) -> 0..0 {
    uses [ParameterRow, MachineEmit, MachineImm, MachineRaw, MachineNewLabel, MachineSlotLoad, MachineMark, MachineFrameWrite, MachineRip];
    effects [extent, updateCount, realVar, realOutLow, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mAppLibWrite implements MachineAppLibWrite {
    [] var k: 0..9 = 0;
    [k, provided] while (k <= provided)
        invariant [k] k >= 0 && k <= 9;
        decreases [k] 9 - k;
    {
        [k, provided] if (k < provided) {
            [s, k] var key: 8..11271 = s * 8 + k;
            [parameterRow, key] var rowId: 16392..27655 = parameterRow(key);
            [extent, rowId] var width: 0..2097152 = extent[rowId];
            [width] if (width <= 1024) {
                [updateCount, key] if (updateCount[key] == 0) {
                    [mImm, width] mImm(1, width != 0 ? 8 * width : 8);
                    [mRaw] mRaw("4801cf");
                } else {
                    [mNewLabel] var again: 80000..262143 = mNewLabel();
                    [mEmit, mSlotLoad, k] mEmit(mSlotLoad(k, 6));
                    [mImm, width] mImm(14, width);
                    [mMark, again] mMark(again);
                    [mRaw] mRaw("48ad");
                    [mRaw, mFrameWrite, realVar, rowId, width] mRaw(mFrameWrite(realVar[rowId] != 0 ? 1 : 0, width));
                    [width] if (width != 0) {
                        [mRip, again] mRip("jne", again);
                    }
                }
            }
        } else {
            [mRaw] mRaw("488b45b8");
            [mRaw, mFrameWrite, realOutLow, s] mRaw(mFrameWrite(realOutLow[s] != 0 ? 1 : 0, 0));
        }
        [k] k = k + 1;
    }
    [] return 0;
}

intent MachineAppLibrary<i64>(f: 1..1408, s: 1..1408, n: 0..8, api: 0..1, events: 0..1, prov: 0..65535, isText: 0..1) -> 0..0 {
    uses [MachineError, ParameterRow, MachineRaw, MachineAbiArgs, MachineEmit, MachineFrameProbe, MachineFrameTail, MachineRip, MachineFrameBranch, MachineAbiTarget, MachineAppLibArg, MachineCheckedCall, MachineFrameResult, MachineAppLibWrite, MachineMark, MachineImm, MachineCString];
    effects [extent, paramUnit, lengthName, realVar, updateCount, realOutLow, lower, upper, mEventId, pre, mLinkSlot, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, size, lengthSlot, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mFlags, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mAppLibrary implements MachineAppLibrary {
    [events, prov, isText, n] if (events != 0 && prov == 0 || isText != 0 || prov != 0 && n == 0) {
        [mError] return mError("library requires a numeric non-event entry");
    }
    [n, prov] var provided: 0..8 = prov != 0 ? n - 1 : n;
    [] var slots: 1..8193 = 1;
    [] var wi: 0..8 = 0;
    [wi, provided] while (wi < provided)
        invariant [wi, slots] wi >= 0 && wi <= 8 && slots >= 1 && slots <= 8193;
        decreases [wi] 8 - wi;
    {
        [extent, parameterRow, s, wi] var ww: 0..2097152 = extent[parameterRow(s * 8 + wi)];
        [ww] if (ww > 1024) {
            [mError] return mError("library frame limit");
        }
        [ww] var inc: 1..1024 = ww == 0 ? 1 : ww;
        [slots, inc] if (slots + inc > 8193) {
            [mError] return mError("library frame limit");
        }
        [slots, inc] slots = slots + inc;
        [wi] wi = wi + 1;
    }
    [mRaw, mAbiArgs, api, prov] mRaw(mAbiArgs(api, prov != 0 ? 1 : 0));
    [] var gate: 0..5 = 0;
    [gate] while (gate < 5)
        invariant [gate] gate >= 0 && gate <= 5;
        decreases [gate] 5 - gate;
    {
        [mEmit, mFrameProbe, gate, slots, prov] mEmit(mFrameProbe(gate, slots, prov != 0 ? 1 : 0));
        [mEmit, mFrameTail, gate, slots] mEmit(mFrameTail(gate, slots));
        [mRip, mFrameBranch, mAbiTarget, gate] mRip(mFrameBranch(gate), mAbiTarget(gate < 2 ? gate + 1 : 3));
        [gate] gate = gate + 1;
    }
    [mRaw] mRaw("4989f5");
    [] var k: 0..8 = 0;
    [k, n] while (k < n)
        invariant [k] k >= 0 && k <= 8;
        decreases [k] 8 - k;
    {
        [mAppLibArg, f, s, k, provided, api, slots, prov] if (mAppLibArg(f, s, k, provided, api, slots, prov) != 0) {
            [] return 0;
        }
        [k] k = k + 1;
    }
    [mCheckedCall, f] mCheckedCall(f, "abi_pre", 0);
    [mEmit, mFrameResult] mEmit(mFrameResult());
    [mAppLibWrite, s, provided] mAppLibWrite(s, provided);
    [prov] var maxStatus: 6..10 = prov != 0 ? 10 : 6;
    [] var status: 0..11 = 0;
    [status, maxStatus] while (status <= maxStatus)
        invariant [status] status >= 0 && status <= 11;
        decreases [status] 11 - status;
    {
        [status] if (status > 0 && status <= 10) {
            [mMark, mAbiTarget, status] mMark(mAbiTarget(status));
        }
        [mImm, status] mImm(0, status);
        [mRip] mRip("jmp", "abi_return");
        [status] status = status + 1;
    }
    [prov] if (prov != 0) {
        [mMark] mMark("abi_name");
        [mCString, prov] mCString(prov);
    }
    [mMark] mMark("abi_return");
    [mRaw] return mRaw("410fae9700feffff 4c89fc 415f 415e 415d 415c 5f 5e 5b 5d c3");
}

intent MachineAppConsolePrefix<i64>(s: 1..1408, startup: 0..8, events: 0..1, owned: 0..11271) -> 0..1 {
    uses [ParameterRow, MachineEventStorage, MachineError, MachineArgument, MachineGuard, MachineRaw, MachineEmit, MachineSlotLoad, MachineRip, MachineBss, MachineLocal, MachineImm, MachineElements];
    effects [extent, mHeapUse, lengthName, lengthSlot, paramUnit, realVar, lower, upper, mWindows, mReal, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result >= 0 && result <= 1;
}
proc mAppConsolePrefix implements MachineAppConsolePrefix {
    [] var j: 0..8 = 0;
    [j, startup] while (j < startup)
        invariant [j] j >= 0 && j <= 8;
        decreases [j] 8 - j;
    {
        [s, j] var p: 8..11271 = s * 8 + j;
        [parameterRow, p] var d: 16392..27655 = parameterRow(p);
        [extent, d] var w: 0..2097152 = extent[d];
        [w] if (w > 1024) {
            [mError] mError("invalid command width");
            [] return 1;
        }
        [lengthSlot, d] var lSlot: 0..63 = lengthSlot[d];
        [mEventStorage, mHeapUse, lengthName, d, w, j, lSlot] var storage: -2..7 =
            mEventStorage(mHeapUse, lengthName[d] != 0 ? 1 : 0, w, j, lSlot <= 7 ? lSlot : 7);
        [storage] if (storage == -2) {
            [mError] mError("invalid command length slot");
            [] return 1;
        }
        [storage, events, w] if (storage >= 0 ? events != 0 : w == 0) {
            [paramUnit, p] var asText: 0..1 = paramUnit[p] == "$string" ? 1 : 0;
            [mArgument, asText, realVar, d] mArgument(asText, realVar[d] != 0 ? 1 : 0, 0);
            [asText] if (asText == 0) {
                [mGuard, p] mGuard(p, "bad");
            }
            [storage] if (storage >= 0) {
                [mRaw] mRaw("50");
            }
        }
        [storage] if (storage >= 0) {
            [mEmit, mSlotLoad, storage] mEmit(mSlotLoad(storage, 1));
            [events, owned, p] if (events == 0 && owned != p) {
                [mRip] mRip("sub r15 rcx jb", "bad");
            }
            [mRip] mRip("call", "alloc");
        } else {
            [w] if (w != 0) {
                [mRip, mBss, w] mRip("lea rax", mBss(8 * w));
            }
        }
        [mEmit, mLocal, j] mEmit(mLocal(j, 1));
        [storage, events] if (storage >= 0 && events != 0) {
            [mEmit, mSlotLoad, storage] mEmit(mSlotLoad(storage, 1));
            [mRaw] mRaw("4889c7 58 f3 48 ab");
        } else {
            [w, owned, p] if (w != 0 && owned != p) {
                [storage] if (storage >= 0) {
                    [mEmit, mLocal, storage] mEmit(mLocal(storage, 0));
                } else {
                    [mImm, w] mImm(0, w);
                }
                [mElements, j, p, realVar, d] mElements(j, p, realVar[d], 1);
            }
        }
        [j] j = j + 1;
    }
    [] return 0;
}

intent MachineAppEventsGrow<i64>(s: 1..1408, owner: 1..7, startup: 0..8) -> 0..0 {
    uses [ParameterRow, MachineNewLabel, MachineImm, MachineRip, MachineEmit, MachineCurrentSize, MachineGrowTransfer, MachineMark];
    effects [lengthSlot, upper, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mAppEventsGrow implements MachineAppEventsGrow {
    [lengthSlot, parameterRow, s, owner] var cap: 0..63 = lengthSlot[parameterRow(s * 8 + owner)];
    [cap, startup] if (cap <= 7 && startup <= 7) {
        [mNewLabel] var dispatch: 80000..262143 = mNewLabel();
        [mImm, upper, s, cap] mImm(1, upper[s * 8 + cap]);
        [mRip, dispatch] mRip("cmp rax rcx ja", dispatch);
        [mEmit, mCurrentSize, cap] mEmit(mCurrentSize(cap));
        [mRip, dispatch] mRip("cmp rax rcx jae", dispatch);
        [mRip] mRip("call", "try_heap");
        [mRip, dispatch] mRip("test rax je", dispatch);
        [] var move: 0..10 = 0;
        [move] while (move < 10)
            invariant [move] move >= 0 && move <= 10;
            decreases [move] 10 - move;
        {
            [move] if (move == 6) {
                [mRip] mRip("call", "free");
            }
            [mEmit, mGrowTransfer, move, owner, cap, startup] mEmit(mGrowTransfer(move, owner, cap, startup));
            [move] move = move + 1;
        }
        [mMark, dispatch] return mMark(dispatch);
    }
    [] return 0;
}

intent MachineAppEventsInput<i64>(startup: 0..8, last: 8..11271, reported: 0..1, writer: 0..1) -> 0..0 {
    uses [MachineArgument, ParameterRow, MachineGuard, MachineEmit, MachineLocal, MachineRip];
    effects [mEventPolicy, paramUnit, realVar, lower, upper, mWindows, mReal, mNext, mSymbols, mPos, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mAppEventsInput implements MachineAppEventsInput {
    [last, reported] var input: 8..11271 = last - reported >= 8 ? last - reported : last;
    [mEventPolicy, paramUnit, input] if (mEventPolicy[10] == 0 && paramUnit[input] != "$string") {
        [mArgument, realVar, parameterRow, input] mArgument(0, realVar[parameterRow(input)] != 0 ? 1 : 0, 1);
        [mGuard, input] mGuard(input, "bad");
    }
    [startup, writer] if (startup + writer <= 63) {
        [mEmit, mLocal, startup, writer] mEmit(mLocal(startup + writer, 1));
    }
    [writer, startup] if (writer != 0 && startup <= 63) {
        [mRip] mRip("load rax", "file_written");
        [mEmit, mLocal, startup] return mEmit(mLocal(startup, 1));
    }
    [] return 0;
}

intent MachineAppEvents<i64>(f: 1..1408, s: 1..1408, n: 0..8, startup: 0..8, last: 8..11271, reported: 0..1, writer: 0..1) -> 0..0 {
    uses [MachineRaw, MachineCheckedCall, MachineSession, MachineAppEventsInput, MachineAppEventsGrow, MachineEmit, MachineLocal];
    effects [mEventId, mEventPolicy, paramUnit, realVar, lengthSlot, upper, lower, mWindows, mFlags, bufIndex, mReal, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mLiteral, mValues, mValueCount, mDataBytes, pre, mLinkSlot, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, extent, size, lengthName, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, warn, warnNum, files, mSourcePages, mRecords, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mAppEvents implements MachineAppEvents {
    [mEventId, f] if (mEventId[0] == f) {
        [mRaw] mRaw("4154");
        [mCheckedCall, f] mCheckedCall(f, "bad", 1);
        [mRaw] mRaw("415c");
    }
    [mSession] mSession();
    [mAppEventsInput, startup, last, reported, writer] mAppEventsInput(startup, last, reported, writer);
    [mEventPolicy] var owner: -1..2147483647 = mEventPolicy[9];
    [owner] if (owner > 0 && owner <= 7) {
        [mAppEventsGrow, s, owner, startup] mAppEventsGrow(s, owner, startup);
    }
    [reported, n] if (reported != 0 && n > 0) {
        [mEmit, mLocal, n] mEmit(mLocal(n - 1, 2));
    }
    [] return 0;
}

intent MachineAppWriteback<i64>(s: 1..1408, n: 0..8) -> 0..0 {
    uses [ParameterRow, MachineEmit, MachineLocal, MachineImm, MachineElements, MachineSlotLoad, MachineRip];
    effects [updateCount, lengthName, lengthSlot, extent, realVar, lower, upper, mWindows, mReal, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mAppWriteback implements MachineAppWriteback {
    [] var j: 0..8 = 0;
    [j, n] while (j < n)
        invariant [j] j >= 0 && j <= 8;
        decreases [j] 8 - j;
    {
        [s, j] var key: 8..11271 = s * 8 + j;
        [parameterRow, key] var rowId: 16392..27655 = parameterRow(key);
        [updateCount, key] if (updateCount[key] != 0) {
            [lengthName, rowId] if (lengthName[rowId] != 0) {
                [mEmit, mLocal, lengthSlot, rowId] mEmit(mLocal(lengthSlot[rowId], 0));
            } else {
                [mImm, extent, rowId] mImm(0, extent[rowId]);
            }
            [mElements, j, key, realVar, rowId] mElements(j, key, realVar[rowId], 0);
        }
        [lengthName, rowId] if (lengthName[rowId] != 0) {
            [mEmit, mSlotLoad, lengthSlot, rowId] mEmit(mSlotLoad(lengthSlot[rowId], 1));
            [mEmit, mLocal, j] mEmit(mLocal(j, 0));
            [mRip] mRip("call", "free");
        }
        [j] j = j + 1;
    }
    [] return 0;
}

intent MachineAppConsoleFinish<i64>(s: 1..1408, n: 0..8, events: 0..1, reported: 0..1, writer: 0..1, owned: 0..11271, isText: 0..1) -> 0..0 {
    uses [MachineEmit, MachineSaveStatus, MachineRip, MachineRaw, MachineLocal, MachineMark, ParameterRow, MachineAppend, MachineOutputWindow, MachineFinish, MachineAppWriteback];
    effects [lengthSlot, realOutLow, writeCount, updateCount, lengthName, extent, realVar, lower, upper, mWindows, mFlags, mEventPolicy, bufIndex, mReal, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mNext, byte, len, failAt];
    ensures result == 0;
}
proc mAppConsoleFinish implements MachineAppConsoleFinish {
    [writer, n] if (writer != 0 && n > 0) {
        [mEmit, mSaveStatus, n] mEmit(mSaveStatus(n - 1));
        [mRip] mRip("test rax js", "file_report");
        [mRip] mRip("jne", "file_commit");
        [mRaw] mRaw("4c89e0");
        [mRip] mRip("test rax jns", "file_report");
        [mEmit, mLocal, n] mEmit(mLocal(n - 1, 1));
        [mMark] mMark("file_report");
        [mRaw] mRaw("4c89e0");
    }
    [owned] if (owned >= 8) {
        [mEmit, mLocal, lengthSlot, parameterRow, owned] mEmit(mLocal(lengthSlot[parameterRow(owned)], 0));
    }
    [realOutLow, s] var isReal: 0..1 = realOutLow[s] != 0 ? 1 : 0;
    [isText, isReal] if (isText == 0 || isReal == 0) {
        [mAppend, mOutputWindow, isText, isReal, events, writeCount, s] mAppend(
            isText, mOutputWindow(isText, isReal, events, writeCount[s]), isReal);
    }
    [events] if (events != 0) {
        [mFinish, reported, n] return mFinish(reported != 0 && n > 0 ? n - 1 : 0);
    }
    [mAppWriteback, s, n] mAppWriteback(s, n);
    [mFinish] return mFinish(0);
}

intent MachineAppRequiredStep<i64>(base: 8..11264, j: 0..10, events: 0..1, startup: 0..8, required: 1..8196) -> 1..8196 {
    uses [ParameterRow];
    effects [lengthName, extent];
    ensures result >= 1 && result <= 8196;
}
proc mAppRequiredStep implements MachineAppRequiredStep {
    [j, startup] if (j >= startup || j >= 8) {
        [required] return required;
    }
    [parameterRow, base, j] var pr: 16392..27655 = parameterRow(base + j);
    [lengthName, pr] if (lengthName[pr] != 0) {
        [required, events] return required + events <= 8196 ? required + events : required;
    }
    [extent, pr] var ww: 0..2097152 = extent[pr];
    [ww] var step: 1..1024 = ww == 0 || ww > 1024 ? 1 : ww;
    [required, step] return required + step <= 8196 ? required + step : required;
}

intent MachineAppConsoleStart<i64>(base: 8..11264, winApi: 0..1, events: 0..1, writer: 0..1, startup: 0..8) -> 0..0 {
    uses [MachineAppRequiredStep, MachineEmit, MachineConsoleStart];
    effects [mEventPolicy, lengthName, extent, mPos, mImage, mImage2, failAt];
    ensures result == 0;
}
proc mAppConsoleStart implements MachineAppConsoleStart {
    [mEventPolicy, writer] var required: 1..8196 = 1 + 2 * (mEventPolicy[10] != 0 ? 1 : 0) + writer;
    [] var j: 0..11 = 0;
    [j] while (j <= 10)
        invariant [j, required] j >= 0 && j <= 11 && required >= 1 && required <= 8196;
        decreases [j] 11 - j;
    {
        [required, mAppRequiredStep, base, j, events, startup] required = mAppRequiredStep(base, j, events, startup, required);
        [mEmit, mConsoleStart, j, winApi, events, mPos, required] mEmit(mConsoleStart(j, winApi, events, mPos[0], required));
        [j] j = j + 1;
    }
    [] return 0;
}

intent MachineAppConsoleStartup<i64>(n: 0..8, last: 8..11271, events: 0..1, reported: 0..1, writer: 0..1) -> -2..8 {
    uses [ParameterRow, MachineStartup];
    effects [extent, mRecords];
    ensures result >= -2 && result <= 8;
}
proc mAppConsoleStartup implements MachineAppConsoleStartup {
    [extent, parameterRow, last] var lastW: 0..2097152 = extent[parameterRow(last)];
    [mRecords, last, reported] var rFirstRaw: -9223372036854775808..9223372036854775807 = mRecords[65536 + last - reported];
    [mRecords, last] var rLastRaw: -9223372036854775808..9223372036854775807 = mRecords[65536 + last];
    [rFirstRaw] var rFirst: 0..1048575 = rFirstRaw >= 0 && rFirstRaw <= 1048575 ? rFirstRaw : 0;
    [rLastRaw] var rLast: 0..1048575 = rLastRaw >= 0 && rLastRaw <= 1048575 ? rLastRaw : 0;
    [mStartup, n, lastW, events, reported, rFirst, rLast, writer] return
        mStartup(n, n > 0 && lastW <= 1024 ? lastW : 0, events, reported, rFirst, rLast) - writer;
}

intent MachineAppConsole<i64>(f: 1..1408, s: 1..1408, n: 0..8, winApi: 0..1, events: 0..1, isText: 0..1) -> 0..0 {
    uses [MachineError, MachineAppConsoleStartup, MachineAppConsoleStart, MachineRip, MachineRaw, MachineAppConsolePrefix, MachineAppEvents, MachineCheckedCall, MachineAppConsoleFinish];
    effects [mEventPolicy, extent, mRecords, lengthName, mPos, heapResult, lengthSlot, realOutLow, writeCount, mHeapUse, paramUnit, realVar, updateCount, lower, upper, mWindows, mFlags, bufIndex, mReal, mEventId, pre, mLinkSlot, op, val, target, slot, child, count, arity, spec, wide, outUnit, effectList, size, eTop, outLo, outHi, loc, nf, mShaderMem, mWords, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mAppConsole implements MachineAppConsole {
    [mEventPolicy] var reported: 0..1 = mEventPolicy[4] != 0 ? 1 : 0;
    [mEventPolicy] var writer: 0..1 = mEventPolicy[12] != 0 ? 1 : 0;
    [s] var base: 8..11264 = s * 8;
    [base, n] var last: 8..11271 = n > 0 ? base + n - 1 : base;
    [mAppConsoleStartup, n, last, events, reported, writer] var startupRaw: -2..8 =
        mAppConsoleStartup(n, last, events, reported, writer);
    [startupRaw] if (startupRaw < 0) {
        [mError] return mError("--events requires a final string or numeric parameter at a record boundary");
    }
    [startupRaw] var startup: 0..8 = startupRaw;
    [mAppConsoleStart, base, winApi, events, writer, startup] mAppConsoleStart(base, winApi, events, writer, startup);
    [mRip] mRip("jb", "bad");
    [mRaw] mRaw("55 4889e5 4881ec00020000 6a00 6a00");
    [heapResult, s] var owned: 0..11271 = heapResult[s];
    [mAppConsolePrefix, s, startup, events, owned] if (mAppConsolePrefix(s, startup, events, owned) != 0) {
        [] return 0;
    }
    [mRip] mRip("test r15 jne", "bad");
    [events] if (events != 0) {
        [mAppEvents, f, s, n, startup, last, reported, writer] mAppEvents(f, s, n, startup, last, reported, writer);
    }
    [mCheckedCall, f] mCheckedCall(f, "bad", 0);
    [mAppConsoleFinish, s, n, events, reported, writer, owned, isText] return mAppConsoleFinish(s, n, events, reported, writer, owned, isText);
}

intent MachineApplication<i64>(f: 1..1408) -> 0..0 {
    uses [MachineError, MachineAppShader, MachineAppLibrary, MachineAppConsole];
    effects [arg, body, spec, arity, outUnit, mFlags, mEventPolicy, extent, mRecords, lengthName, mPos, heapResult, lengthSlot, realOutLow, writeCount, mHeapUse, paramUnit, realVar, updateCount, lower, upper, mWindows, mReal, mEventId, pre, mLinkSlot, op, val, target, slot, child, count, wide, effectList, size, eTop, outLo, outHi, loc, nf, realUse, mShaderMem, fnLine, fnIndex, bufIndex, mWords, mBias, mImage, mImage2, mRefCount, mRefs, mNext, mSymbols, mLiteral, mValues, mValueCount, mDataBytes, warn, warnNum, files, mSourcePages, mModuleName, mFileModule, byte, len, failAt];
    diverges;
    ensures result == 0;
}
proc mApplication implements MachineApplication {
    [spec, f] var s: 0..1408 = spec[f];
    [arity, f] var n: 0..8 = arity[f];
    [s] if (s == 0) { [] return 0; }
    [outUnit, s] var ou: 0..65535 = outUnit[s];
    [ou, byte] if (ou != 0 && byte(ou, 0) == 64) {
        [mError] return mError("variant-unhandled: build a result handler as the entry point");
    }
    [mFlags] var events: 0..1 = mFlags[9] != 0 ? 1 : 0;
    [mFlags] var api: -1..2147483647 = mFlags[4];
    [api] if (api >= 2 && api <= 4) {
        [mAppShader, f, s, n, api] return mAppShader(f, s, n, api);
    }
    [api] var winApi: 0..1 = api == 1 ? 1 : 0;
    [mEventPolicy] var provRaw: -1..2147483647 = mEventPolicy[13];
    [provRaw] var prov: 0..65535 = provRaw > 0 && provRaw <= 65535 ? provRaw : 0;
    [prov, mFlags] if (prov != 0 && mFlags[21] == 0) {
        [mError] return mError("foreign event requires --library");
    }
    [ou] var isText: 0..1 = ou == "$string" ? 1 : 0;
    [mFlags] if (mFlags[21] != 0) {
        [mAppLibrary, f, s, n, winApi, events, prov, isText] return mAppLibrary(f, s, n, winApi, events, prov, isText);
    }
    [mAppConsole, f, s, n, winApi, events, isText] return mAppConsole(f, s, n, winApi, events, isText);
}

buffer mHost[1];
buffer mOutput[1];
buffer mNextOutput[1];


// Only --self installs the binary output convention. Values 0..2 are
// ordinary process statuses. A larger result is an exact image length.
// Pack in place. The first bank has 8 MiB of physical space. Only
// compilers with the plane writer populate the high bytes of bank two.
// Only a --self executable has this private two-generation store. Each
// bank has two or three pointer groups then 4 MiB of (length, value[16], key).
// Values are NUL-terminated ASCII. No interned handle crosses a round.
// Without mHistory, emit the previous two-group ABI byte for byte.
// summarize marks only dependencies of this entry. Emit each reachable
// function once in dependency order. For SPIR-V a negative rank first
// visits the same rows to put constants before all function bodies.
unverified proc mCompile(f,platform,self) uses [effectList,summarize,scheduled,edge,uses,spec,mRaw,mSpvSection,mShaderHex,mShaderBound,eTop,nf,mSpvStart,schedule,reached,mApplication,nodeCount,nodeExpr,order,count,child,mSpvPhase,op,val,issue,loc,mShaderError,mExpr,mSpvLeft,slot,arity,mShaderBase,mShaderMem,mSpvRange,mCString,mShaderLine,mShaderOp,mPos,mSpvWords,mWords,mRecord,mSpvTail,mShaderText,mProgram,mFunction,mNamed,mBss,mLink] {
    [summarize,f] summarize(f);
    [] var i=0;
    [platform] if (platform>=2) {
        [] var digits="0123456789abcdef";
        [scheduled] var sc=scheduled[0];
        [platform,sc] var rank=platform==2 ? -sc : 0;
        [rank] if (rank<0) {
            [edge,uses,spec,f] var helpers=edge[uses[spec[f]]]!=0;
            [mRaw,mSpvSection,mShaderHex,digits,mShaderBound,eTop,nf,helpers,mSpvStart] mRaw(mSpvStart(
                mShaderHex(mShaderBound(eTop[0],nf[0],helpers),digits),mSpvSection(1),helpers));
        }
        [rank,sc] while (rank<sc) {
            [schedule,rank,sc] var g=schedule[rank<0 ? sc+rank : rank];
            [rank] var emit=rank>=0;
            [g,f] var isEntry=g==f;
            [g,reached] if (reached[g]) {
                [emit,mApplication,g] if (emit && mApplication(g)) {}
                [] var root=0;
                [] var j=0;
                [j,nodeCount,g] while (j<nodeCount[g]) {
                    [nodeExpr,order,g,j] root=nodeExpr[order[g*32+j]];
                    [root] i=root;
                    [i,count] while (count[i]) { [child,i] i=child[i*8]; }
                    [i,root] while (i<=root) {
                        [mSpvPhase,op,i,count,platform,emit,val] var code=mSpvPhase(op[i],count[i],platform,emit,val[i]);
                        [code] if (!code) { [issue,loc,i,op,mShaderError,platform] return issue(loc[i],mShaderError(platform,1),op[i]); }
                        [code] if (code==57) { [mExpr,g,i] mExpr(g,i); }
                        else {
                            [code] if (code!=1) {
                                [mSpvLeft,code,val,i,slot,nodeExpr,g,child,arity,isEntry,eTop,mShaderBase] var a=mSpvLeft(code,val[i],slot[i],nodeExpr[g*32,32],child[i*8],arity[g],mShaderBase(eTop[0],g,isEntry));
                                [count,child,i] var b=count[i]>=2 ? child[i*8+1] : 0;
                                [code,child,i] var c=code==169 ? child[i*8+2] : 0;
                                [mShaderMem,mSpvRange,i,code,a,b,c] var resultType=mSpvRange(mShaderMem[i*2,2],code,a,
                                    mShaderMem[code==43 ? 0 : a*2,2],mShaderMem[b*2,2],mShaderMem[c*2,2]);
                                [resultType] if (!resultType) {
                                    [issue,loc,i,mShaderError,platform,code] return issue(loc[i],mShaderError(platform,code),"need unsigned operands and positive divisors");
                                }
                                [platform] if (platform>2) {
                                    [mCString,mShaderLine,code,i,a,b,c,resultType,digits,mShaderHex,mShaderOp] mCString(mShaderLine(resultType,code,
                                        mShaderHex(i,digits),mShaderHex(a,digits),mShaderHex(b,digits),mShaderHex(c,digits),mShaderOp(code)));
                                } else {
                                    [mSpvWords,mWords,code,i,a,b,c,resultType] var sizeWords=mSpvWords(mWords[0,6],code,i,a,b,c,resultType);
                                    [mRecord,sizeWords] mRecord(sizeWords);
                                }
                            }
                        }
                        [i] i=i+1;
                    }
                    [j] j=j+1;
                }
                [emit] if (emit) {
                    [platform] if (platform==2) {
                        [mRaw,mSpvTail,mShaderHex,isEntry,root,digits] mRaw(mSpvTail(isEntry,mShaderHex(root+32,digits)));
                    } else {
                        [mCString,mShaderText,isEntry,mShaderHex,root,digits] mCString(mShaderText(isEntry ? 8 : 4,"00000000",mShaderHex(root,digits),0,0));
                    }
                }
            }
            [rank] rank=rank+1;
        }
        [mPos] return mPos[0];
    }
    [spec,f,effectList,mApplication,mProgram,self] if (spec[f] && !effectList[spec[f]] ? mApplication(f) : mProgram(f,self)) {}
    [nf] i = nf[0];
    [i] while (i) {
        [reached,i,mFunction] if (reached[i] && mFunction(i)) {}
        [i] i = i-1;
    }
    [self,mBss,mNamed] if (self && mBss(mNamed("wipe_end",8))) {}
    [mLink] return mLink();
}
