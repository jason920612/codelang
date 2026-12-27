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
    [first] if (first!=0 && (first/16==0 || first%16!=1)) { [] return 0; }
    [reported] if (reported==0) { [first,last] return last==first ? 1 : 0; }
    [last] if (last==0 || last/16>0 && last%16==1) { [] return 1; }
    [first,last] return first!=0 && first/16==last/16 && last%16==2 ? 1 : 0;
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
    // Only a scalar suffix can supply the event input.
    proof { split lastWidth at 1; }
}

// Reserve every scalar and fixed array before consuming variable input.
// A named event view still consumes one fill. A command view charges
// its actual length later, except for a zero-filled named output.
intent MachineMandatory(events:0..1, named:0..1, width:0..1024) -> 0..1024 {
    uses [];
    ensures result==(named==1 ? events : width==0 ? 1 : width);
}
proc mMandatory implements MachineMandatory {
    [named] if (named==1) { [events] return events; }
    [width] return width>0 ? width : 1;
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

// Load any of the eight checked parameters directly into a low register.
// The sign-extended displacement is -8*(position+1) for every register.
intent MachineParamLoad<i64>(position:0..7, reg:0..7) -> 4294967296..8589934591 {
    uses [];
    ensures result==(((256+248-8*position)*256+(69+8*reg))*256+139)*256+72;
}
fn mParamLoad implements MachineParamLoad {
    let offset [position] = 248-8*position;
    return [offset,reg] = (((256+offset)*256+(69+8*reg))*256+139)*256+72;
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
// separator plus 24 bytes. A standalone string keeps 24 bytes in hand
// so the room check cannot split a legal 4096-byte payload.
intent MachineOutputWindow(text:0..1, realResult:0..1, events:0..1, writers:0..8) -> 20..65536 {
    uses [MachineOutputRoom];
    requires text==0 || realResult==0;
    ensures result==(events==0 && writers>0 ? 65536 : text==1 ? 4120 : realResult==1 ? 24 : 20)
        && (text==0 || result>=4096+24) && (events==1 || writers==0 || result>=25);
}
proc mOutputWindow implements MachineOutputWindow {
    [events,writers] if (events==0 && writers>0) { [] return 65536; }
    [mOutputRoom,text,realResult] return mOutputRoom(text,realResult,0,0)+24*text;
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

// SPIR-V 1.0. The variable words are the bound, constants, expression
// instructions and final store operand. See tests/amd64_compute.sh for
// an independent disassembly and Vulkan validation when tools are present.
intent MachineSpvSection(section:0..4) -> string {
    uses [];
    ensures result==(section==0 ? "03022307 00000100 00000000" :
        section==1 ? "00000000 11000200 01000000 0e000300 00000000 01000000 0f000600 05000000 01000000 6d61696e 00000000 02000000 10000600 01000000 11000000 40000000 01000000 01000000 47000400 02000000 0b000000 1c000000 47000400 03000000 06000000 04000000 48000500 04000000 00000000 23000000 00000000 47000300 04000000 03000000 48000500 1d000000 00000000 23000000 00000000 47000300 1d000000 03000000 47000400 05000000 22000000 00000000 47000400 05000000 21000000 00000000 47000300 05000000 18000000 47000400 06000000 22000000 00000000 47000400 06000000 21000000 01000000 47000300 06000000 19000000 13000200 07000000 21000300 08000000 07000000 15000400 09000000 20000000 00000000 17000400 0a000000 09000000 03000000 20000400 0b000000 01000000 0a000000 3b000400 0b000000 02000000 01000000 1d000300 03000000 09000000 1e000300 04000000 03000000 20000400 0c000000 02000000 04000000 3b000400 0c000000 05000000 02000000 1e000300 1d000000 03000000 20000400 1e000000 02000000 1d000000 3b000400 1e000000 06000000 02000000 20000400 0d000000 02000000 09000000 14000200 0e000000 2b000400 09000000 0f000000 00000000" :
        section==2 ? "36000500 07000000 01000000 00000000 08000000 f8000200 10000000 3d000400 0a000000 11000000 02000000 51000500 09000000 12000000 11000000 00000000 44000500 09000000 13000000 05000000 00000000 44000500 09000000 1a000000 06000000 00000000 b0000500 0e000000 14000000 12000000 13000000 b0000500 0e000000 1b000000 12000000 1a000000 a7000500 0e000000 1c000000 14000000 1b000000 f7000300 15000000 00000000 fa000400 1c000000 16000000 15000000 f8000200 16000000 41000600 0d000000 17000000 05000000 0f000000 12000000 3d000400 09000000 18000000 17000000" :
        section==3 ? "41000600 0d000000 19000000 06000000 0f000000 12000000 3e000300 19000000" : "f9000200 15000000 f8000200 15000000 fd000100 38000100");
}
match mSpvSection implements MachineSpvSection {
    [section]
    // Magic, version and generator. The next word is the ID bound.
    0 { [] return "03022307 00000100 00000000"; }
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
    // Store to the output at the same lane through pointer %25.
    3 { [] return "41000600 0d000000 19000000 06000000 0f000000 12000000 3e000300 19000000"; }
    // Branch to the merge label, return and end the function.
    4 { [] return "f9000200 15000000 f8000200 15000000 fd000100 38000100"; }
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
intent MachineShaderOpen(platform:3..4,position:0..8388608,resultType:1..2) -> string {
    uses [];
    ensures result==(position==0 ? (platform==3 ?
        "#include <metal_stdlib>\nusing namespace metal;\nkernel void codelang_compute(\n    device const uint* src [[buffer(0)]],\n    device uint* dst [[buffer(1)]],\n    constant uint4& bounds [[buffer(2)]],\n    uint lane [[thread_position_in_grid]]) {\n" :
        "StructuredBuffer<uint> src : register(t0);\nRWStructuredBuffer<uint> dst : register(u0);\ncbuffer Limits : register(b0) { uint4 bounds; };\n[numthreads(64, 1, 1)]\nvoid codelang_compute(uint3 tid : SV_DispatchThreadID) {\n    uint lane = tid.x;\n")+
        "    if (lane >= bounds.x || lane >= bounds.y / 4u || lane >= bounds.z / 4u) return;\n    uint v00000000 = src[lane];\n" : "")+
        (resultType==2 ? "    bool v" : "    uint v");
}
fn mShaderOpen implements MachineShaderOpen {
    return [position,platform,resultType] = (position==0 ? (platform==3 ?
        "#include <metal_stdlib>\nusing namespace metal;\nkernel void codelang_compute(\n    device const uint* src [[buffer(0)]],\n    device uint* dst [[buffer(1)]],\n    constant uint4& bounds [[buffer(2)]],\n    uint lane [[thread_position_in_grid]]) {\n" :
        "StructuredBuffer<uint> src : register(t0);\nRWStructuredBuffer<uint> dst : register(u0);\ncbuffer Limits : register(b0) { uint4 bounds; };\n[numthreads(64, 1, 1)]\nvoid codelang_compute(uint3 tid : SV_DispatchThreadID) {\n    uint lane = tid.x;\n")+
        "    if (lane >= bounds.x || lane >= bounds.y / 4u || lane >= bounds.z / 4u) return;\n    uint v00000000 = src[lane];\n" : "")+
        (resultType==2 ? "    bool v" : "    uint v");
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

intent MachineShaderLine(opening:string,code:43..178,rowHex:string,a:string,b:string,c:string,
        symbol:string,last:0..1) -> string {
    uses [];
    requires #opening<=512 && #rowHex==8 && #a==8 && #b==8 && #c==8 && #symbol<=5;
    ensures result==opening+
        (rowHex+" = "+
        (code==43 ? "0x"+a+"u" : code==83 ? "v"+a : code==168 ? "!v"+a :
        code==169 ? "v"+a+" ? v"+b+" : v"+c :
        "v"+a+symbol+b)+";\n")+
        (last==1 ? "    dst[lane] = v"+rowHex+";\n}\n" : "");
}
fn mShaderLine implements MachineShaderLine {
    return [opening,last,rowHex,code,a,b,c,symbol] = opening+
        (rowHex+" = "+
        (code==43 ? "0x"+a+"u" : code==83 ? "v"+a : code==168 ? "!v"+a :
        code==169 ? "v"+a+" ? v"+b+" : v"+c :
        "v"+a+symbol+b)+";\n")+
        (last==1 ? "    dst[lane] = v"+rowHex+";\n}\n" : "");
}

// The string writer emits a trailing zero. The returned file length
// excludes it and the next declaration replaces it.
intent MachineShaderEnd(position[1]:0..8388608) -> 0..0 {
    uses [];
    requires position[0]>0;
    updates position[0]=position[0]-1;
    ensures result==0;
}
proc mShaderEnd implements MachineShaderEnd {
    [position] position[0]=position[0]-1;
    [] return 0;
}

intent MachineShaderError(platform:2..4,reason:0..178) -> string {
    uses [];
    ensures result==(platform==2 ? "spirv-" : platform==3 ? "metal-" : "hlsl-")+
        (reason==0 ? "entry" : reason==1 ? "expression" : reason<170 ? "division" : "comparison");
}
fn mShaderError implements MachineShaderError {
    return [platform,reason] = (platform==2 ? "spirv-" : platform==3 ? "metal-" : "hlsl-")+
        (reason==0 ? "entry" : reason==1 ? "expression" : reason<170 ? "division" : "comparison");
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

// Slot zero names the single input. Other names use the function's
// 32 producer rows, independent of their topological emission order.
// The value cell is also used for string handles outside literal rows.
intent MachineSpvLeft<i64>(code:43..178,value:-9223372036854775808..9223372036854775807,
        source:-9223372036854775808..9223372036854775807,
        producers[32]:0..131071,first:0..131071) -> 0..4294967295 {
    uses [];
    requires (code!=43 || (value>=0 && value<=4294967295)) &&
        (code!=83 || (source>=0 && source<=32));
    ensures result==(code==43 ? value : code!=83 ? first :
        source==0 ? 0 : producers[source-1]);
}
proc mSpvLeft implements MachineSpvLeft {
    [code] if (code==43) { [value] return value; }
    [code] if (code!=83) { [first] return first; }
    [source] if (source==0) { [] return 0; }
    [producers,source] return producers[source-1];
}

// Each row holds [lower,upper]. An upper bound of 2^32 means only
// congruence modulo 2^32 is known. Comparisons and division require
// exact unsigned operands. The next value (2^32+1) marks booleans.
// Both arms are emitted, even when the CPU would skip one. Take the
// union of their bounds. The type checker requires equal arm types.
// Return 0 to reject, 1 for uint, 2 for bool. Copy source 0 is the input.
//
// The low product omits high16(a)*high16(b)*2^32. Each remaining term
// fits in 48 bits. This is exact whenever the upper product fits a word.
// Above that limit only the low word matters. Two factors >= 2^16
// already exceed the word, so test before multiplying the upper bounds.
intent MachineSpvRange<i64>(spanPair[2]:0..4294967297,code:43..178,source:0..4294967295,
        a[2]:0..4294967297,b[2]:0..4294967297,c[2]:0..4294967297) -> 0..2 {
    uses [];
    updates spanPair[0]=code>=166 ? (code==169 ? (b[0]<c[0] ? b[0] : c[0]) : 0) :
        code==43 ? source : code==83 ? (source==0 ? 0 : a[0]) :
        code==128 ? (a[0]+b[0]<=4294967295 ? a[0]+b[0] : 0) :
        code==130 ? (a[0]>=b[1] ? a[0]-b[1] : 0) :
        code==132 ? (a[0]%65536*b[0]+a[0]/65536*(b[0]%65536)*65536)%4294967296 :
        code==134 && b[1]>0 ? a[0]/b[1] : 0;
    updates spanPair[1]=code>=166 ? (code==169 ? (b[1]>c[1] ? b[1] : c[1]) : 4294967297) :
        code==43 ? source : code==83 ? (source==0 ? 4294967295 : a[1]) :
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
        [spanPair,source,a] spanPair[0]=source==0 ? 0 : a[0];
        [spanPair,source,a] spanPair[1]=source==0 ? 4294967295 : a[1];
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
// IDs below 32 belong to the wrapper. Each result uses its source row.
intent MachineSpvWords<i64>(words[6]:0..4294967295,code:43..178,
        rowId:1..131071,left:0..4294967295,right:0..131071,third:0..131071,resultType:1..2) -> 4..6 {
    uses [MachineSpvHeader];
    requires (code==43 || code==83 && left<=131071 || left>0 && left<rowId &&
        (code>=128 && code<=134 && code%2==0 || code==137 || code>=166 && code<=172 ||
         code>172 && code%2==0)) &&
        (code<128 || code==168 ? right==0 : right>0 && right<rowId) &&
        (code==169 ? third>0 && third<rowId : third==0);
    updates words[0]=(code<128 || code==168 ? 4 : code==169 ? 6 : 5)*65536+code;
    updates words[1]=4+5*resultType;
    updates words[2]=rowId+32;
    updates words[3]=code==43 ? left : left==0 ? 24 : left+32;
    updates words[4]=right==0 ? 0 : right+32;
    updates words[5]=third==0 ? 0 : third+32;
    ensures result==(code<128 || code==168 ? 4 : code==169 ? 6 : 5);
}
proc mSpvWords implements MachineSpvWords {
    [right,third] var length=right==0 ? 4 : third>0 ? 6 : 5;
    [words,mSpvHeader,code,length] words[0]=mSpvHeader(code,length);
    [words,resultType] words[1]=4+5*resultType;
    [words,rowId] words[2]=rowId+32;
    [words,left,code] words[3]=code==43 ? left : left==0 ? 24 : left+32;
    [words,right] words[4]=right==0 ? 0 : right+32;
    [words,third] words[5]=third==0 ? 0 : third+32;
    [length] return length;
    proof { split code at 166; }
}

// A four-byte packet carries either the result ID or the module's
// exclusive ID bound, one past the largest possible result ID.
intent MachineSpvIdPacket<i64>(rowId:1..131071,bound:0..1) -> 4294967329..4295098400 {
    uses [];
    ensures result==4294967296+rowId+32+bound && result/4294967296==1;
}
fn mSpvIdPacket implements MachineSpvIdPacket {
    return [rowId,bound] = 4294967296+rowId+32+bound;
}

intent MachineSpvDomain<i64>(arguments:0..8,block:0..16383,guard:0..131071,event:0..1408,
        inMin:-9223372036854775808..9223372036854775807,
        inMax:-9223372036854775808..9223372036854775807,
        outMin:-9223372036854775808..9223372036854775807,
        outMax:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result==(arguments==1 && block==0 && guard==0 && event==0 &&
        inMin==0 && inMax==4294967295 && outMin>=0 && outMax<=4294967295 && outMin<=outMax ? 1 : 0);
}
fn mSpvDomain implements MachineSpvDomain {
    return [arguments,block,guard,event,inMin,inMax,outMin,outMax] =
        arguments==1 && block==0 && guard==0 && event==0 &&
        inMin==0 && inMax==4294967295 && outMin>=0 && outMax<=4294967295 && outMin<=outMax ? 1 : 0;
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

// Arguments are pushed in source order. Negative displacements keep the
// 64 writable local cells separate from the caller's evaluation stack.
buffer mHost[1];
buffer mOutput[1];
buffer mFlags[22];
buffer mNextOutput[1];
buffer mInteractive[1];

unverified proc mPrologue(f) uses [heapResult,lengthSlot,mHeapUse,mFresh,mNext,mRR,mMark,mEmit,spec,mRip,mRaw,arity,mOctetPacket,mLocal] {
    [spec,f] if (!spec[f]) {
        [mRip] mRip("load rax","depth");
        [mRaw] mRaw("483d80010000");
        [mRip] mRip("jae","fault:call depth");
        [mRaw] mRaw("48ffc0");
        [mRip] mRip("store rax","depth");
    }
    [mRaw] mRaw("55 4889e5 4881ec00020000");
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [mRaw] mRaw("488b45");
        [mEmit,mOctetPacket,arity,f,j] mEmit(mOctetPacket(8*(1+arity[f]-j)));
        [mEmit,mLocal,j] mEmit(mLocal(j,1));
        [j] j = j+1;
    }
    // A reservation supplies an existing, fresh zero-filled mapping.
    // A null output slot requests an allocation by this function.
    [heapResult,spec,f] var owned=heapResult[spec[f]];
    [owned] if (owned) {
        [mFresh,mNext] var ready=mFresh(mNext);
        [mEmit,mLocal,owned] mEmit(mLocal(owned%8,0));
        [mRip,ready] mRip("test rax jne",ready);
        [mEmit,mLocal,lengthSlot,owned] mEmit(mLocal(lengthSlot[16384+owned],0));
        [mEmit,mRR] mEmit(mRR(137,1,0));
        [mRip] mRip("call","alloc");
        [mEmit,mLocal,owned] mEmit(mLocal(owned%8,1));
        [mMark,ready] mMark(ready);
        [mHeapUse] mHeapUse[0]=1;
    }
    [] return 0;
}
unverified proc mReturn(f) uses [spec,mRaw,mRip] {
    [spec,f] if (!spec[f]) {
        [mRip] mRip("dec","depth");
    }
    [mRaw] return mRaw("c9c3");
}

// RAX holds the candidate. Use signed comparisons up to the i64 endpoints.
unverified proc mGuard(p,fault) uses [realVar,parameterRow,mSingleKey,mRaw,mImm,lower,mRip,upper] {
    [realVar,parameterRow,p] if (realVar[parameterRow(p)]==2) {
        // Text input rounds once after parsing. A raw caller must pass
        // a key already on the binary32 grid, including in borrowed arrays.
        [mRaw] mRaw("48 89 c1");
        [mRaw,mSingleKey] mRaw(mSingleKey());
        [fault] if (fault!="bad") { [mRip,fault] mRip("cmp rax rcx jne",fault); }
    }
    [mImm,lower,p] mImm(1,lower[p]);
    [mRip,fault] mRip("cmp rax rcx jl",fault);
    [mImm,upper,p] mImm(1,upper[p]);
    [mRip,fault] return mRip("cmp rax rcx jg",fault);
}

unverified proc mElements(j,p,isReal,reading) uses [mViewSetup,mEmit,mFresh,mMark,mArgument,mGuard,mRaw,mAppend,mRip,mNext] {
    [mEmit,mViewSetup,j] mEmit(mViewSetup(j));
    [mFresh,mNext] var done=mFresh(mNext);
    [mRip,done] mRip("test rax je",done);
    [mFresh,mNext] var again=mFresh(mNext);
    [mMark,again] mMark(again);
    [reading] if (reading) {
        [mArgument,isReal] mArgument(0,isReal,0);
        [mGuard,p] mGuard(p,"bad");
        [mRaw] mRaw("49894500");
    } else {
        [mRaw] mRaw("498b4500");
        [mAppend,isReal] mAppend(0,1,isReal);
    }
    [mRaw] mRaw("4983c508 49ffce");
    [mRip,again] mRip("jne",again);
    [mMark,done] return mMark(done);
}

unverified proc mCheckedCall(f,fault,startup) uses [mLinkId,mLinkSlot,mEmit,mEventGuard,mEventId,spec,pre,mExpr,mRip,arity,mLocal,mPush,mRaw,mOctetPacket] {
    [spec,f] var s = spec[f];
    [mEventGuard,f,mEventId,pre,s,startup] var guard = mEventGuard(f,mEventId[0],pre[s],startup ? 0 : 1);
    [guard] if (guard) {
        [mExpr,f,guard] mExpr(f,guard);
        [mRip,fault] mRip("test rax je",fault);
    }
    [startup] if (startup) { [] return 0; }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [mEmit,mLocal,j] mEmit(mLocal(j,0));
        [mEmit,mPush] mEmit(mPush(0));
        [j] j = j+1;
    }
    [mRip,f,mLinkId,mLinkSlot] mRip("call",65536+mLinkId(f,mLinkSlot[f]));
    [j] if (j) {
        [mRaw] mRaw("4883c4");
        [mEmit,mOctetPacket,j] mEmit(mOctetPacket(8*j));
    }
    [] return 0;
}

unverified proc mApplication(f) uses [mParamLoad,mAbiTarget,mMandatory,heapResult,writeCount,mCString,len,mWindows,byte,upper,mImm,mMark,mFresh,mNext,mEventStorage,mHeapUse,lengthSlot,mPush,mPop,mRR,lengthName,realVar,realOutLow,mEmit,mEventId,mEventPolicy,mOutputWindow,spec,mConsoleStart,entryOffset,arity,extent,parameterRow,mRaw,mRip,mBss,mLocal,mElements,updateCount,paramUnit,mArgument,mGuard,mCheckedCall,outUnit,mBegin,mAppend,mFinish,mFlags,mStartup,mError,mSession,mRecords] {
    [spec,f] var s = spec[f];
    [outUnit,s,byte] if (outUnit[s] && byte(outUnit[s],0)==64) {
        [mError] return mError("variant-unhandled: build a result handler as the entry point");
    }
    [mFlags] var events = mFlags[9];
    [arity,f] var n = arity[f];
    [mEventPolicy] var provider=mEventPolicy[13];
    [provider,mFlags] if (provider && !mFlags[21]) {
        [mError] return mError("foreign event requires --library");
    }
    [mFlags] if (mFlags[21]) {
        // int32_t name(uint64_t version, uint64_t slots, cl_slot *frame).
        // Retain the caller's nonvolatile registers and MXCSR. R15 is
        // reserved as a recovery point across all checked numeric code.
        [events,outUnit,s,provider] if (events && !provider || outUnit[s]=="$string") {
            [mError] return mError("library requires a numeric non-event entry");
        }
        [n,provider] var provided=n-(provider!=0);
        [entryOffset,provided,extent,parameterRow,s] var slots=entryOffset(1,provided,extent[parameterRow(s*8),8]);
        [mRaw] mRaw("55 53 56 57 4154 4155 4156 4157 4989e7 4889e5 4881ec00020000 fc 0fae1c24 c7442404801f0000 0fae542404");
        [mWindows,mRaw] mRaw(mWindows[0] ? "4889c8 4889d3 4c89c6" : "4889f8 4889f3 4889d6");
        [provider] if (provider) { [mEmit,mRR,mWindows] mEmit(mRR(137,12,mWindows[0] ? 9 : 1)); }
        [mImm,provider] mImm(1,provider ? 2 : 1); [mRip] mRip("cmp rax rcx jne","abi_version");
        [mEmit,mRR] mEmit(mRR(137,0,3));
        [mImm,slots] mImm(1,slots); [mRip] mRip("cmp rax rcx jne","abi_size");
        [mRaw] mRaw("4885f6"); [mRip] mRip("je","abi_frame");
        [mRaw] mRaw("48f7c607000000"); [mRip] mRip("jne","abi_frame");
        [mImm,slots] mImm(0,8*slots-1); [mRaw] mRaw("4801f0"); [mRip] mRip("jb","abi_frame");
        [mEmit,mRR] mEmit(mRR(137,13,6));
        [] var k=0;
        [k,n] while (k<n) {
            [s,k] var key=s*8+k;
            [parameterRow,key] var rowId=parameterRow(key);
            [paramUnit,key,lengthName,rowId] if (paramUnit[key]=="$string" || lengthName[rowId]) {
                [mError] return mError("library requires fixed numeric arguments");
            }
            [extent,rowId] var width=extent[rowId];
            [provider,k,provided] if (provider && k==provided) {
                // Check the invariant before crossing the host boundary.
                // The reply is not an admissible invariant dependency.
                [mCheckedCall,f] mCheckedCall(f,"abi_pre",1);
                [mRaw] mRaw("4d85e4"); [mRip] mRip("je","abi_missing");
                [mRaw] mRaw("49f7c407000000"); [mRip] mRip("jne","abi_missing");
                [mRaw] mRaw("4983 3c24 02"); [mRip] mRip("jne","abi_version");
                [mRaw] mRaw("49837c240801"); [mRip] mRip("jne","abi_inactive");
                [mRaw] mRaw("49837c245000"); [mRip] mRip("je","abi_missing");
                [mRip] mRip("lea rsi","abi_name"); [mRaw] mRaw("498d7c2410");
                [mImm,len,provider] mImm(1,len(provider)+1);
                [mRaw] mRaw("f3a6"); [mRip] mRip("jne","abi_missing");

                // Expose disjoint, call-local request and reply arrays.
                // The callback receives neither the caller's storage nor
                // the private, validated inputs used by the handler.
                [width] var capacity=width ? width : 1;
                [mImm,slots,capacity] mImm(1,slots-1+capacity);
                [mRaw] mRaw("6a00 e2fc 4889e3 4889e7 4c89ee");
                [mImm,slots] mImm(1,slots-1);
                [mRaw] mRaw("f3 48a5 4989fe 4883e4f0 4883ec20");
                [mWindows] if (mWindows[0]) {
                    [mRaw] mRaw("4889d9 4d89f0");
                    [mImm,slots] mImm(2,slots-1); [mImm,capacity] mImm(9,capacity);
                } else {
                    [mRaw] mRaw("4889df 4c89f2");
                    [mImm,slots] mImm(6,slots-1); [mImm,capacity] mImm(1,capacity);
                }
                [mRaw] mRaw("41ff542450 fc 410fae9704feffff");
                [mRip] mRip("test rax js","abi_external");
                [mImm,capacity] mImm(1,capacity);
                [mRip] mRip("cmp rax rcx jne","abi_reply");
                [mEmit,mRR] mEmit(mRR(137,6,14));
            }
            [mFresh,mNext] var repeat=mFresh(mNext);
            [width] if (width) {
                // Push one cell at a time to respect Windows stack guard
                // pages. Borrow only this call's private copy in the body.
                [mImm,width] mImm(1,width);
                [mRaw] mRaw("6a00 e2fc 4889e7 4889e0");
                [mEmit,mLocal,k] mEmit(mLocal(k,1));
                [mImm,width] mImm(14,width);
                [mMark,repeat] mMark(repeat);
            }
            [mRaw] mRaw("48ad");
            [realVar,rowId] if (realVar[rowId]) {
                // IEEE binary64 -> ordered key, with both zeros canonical.
                [mRaw] mRaw("4889c2 48c1fa3f 480fbaf03f 4831d0 4829d0");
            }
            [mGuard,key] mGuard(key,"abi_range");
            [width] if (width) {
                [mRaw] mRaw("48ab 49ffce"); [mRip,repeat] mRip("jne",repeat);
            } else { [mEmit,mLocal,k] mEmit(mLocal(k,1)); }
            [k] k=k+1;
        }
        [mCheckedCall,f] mCheckedCall(f,"abi_pre",0);
        [mEmit,mLocal] mEmit(mLocal(8,1));
        [mEmit,mRR] mEmit(mRR(137,7,13));
        [] k=0;
        [k,provided] while (k<=provided) {
            [s,k] var key=s*8+k;
            [k,provided,extent,parameterRow,key] var width=k==provided ? 0 : extent[parameterRow(key)];
            [k,provided,updateCount,key] if (k<provided && !updateCount[key]) {
                [mImm,width] mImm(1,width ? 8*width : 8);
                [mEmit,mRR] mEmit(mRR(1,7,1));
            } else {
                [mFresh,mNext] var again=mFresh(mNext);
                [k,provided] if (k==provided) {
                    [mEmit,mLocal] mEmit(mLocal(8,0));
                } else {
                    [mEmit,mParamLoad,k] mEmit(mParamLoad(k,6));
                    [mImm,width] mImm(14,width);
                    [mMark,again] mMark(again);
                    [mRaw] mRaw("48ad");
                }
                [k,provided,realOutLow,s,realVar,parameterRow,key] if (k==provided ? realOutLow[s] : realVar[parameterRow(key)]) {
                    [mRaw] mRaw("4889c2 48c1fa3f 4831d0 4829d0 48c1e23f 4809d0");
                }
                [mRaw] mRaw("48ab");
                [width] if (width) { [mRaw] mRaw("49ffce"); [mRip,again] mRip("jne",again); }
            }
            [k] k=k+1;
        }
        [mImm] mImm(0,0); [mRip] mRip("jmp","abi_return");
        [] var status=1;
        [status,provider] while (status<=(provider ? 10 : 6)) {
            [mMark,mAbiTarget,status] mMark(mAbiTarget(status));
            [mImm,status] mImm(0,status);
            [mRip] mRip("jmp","abi_return");
            [status] status=status+1;
        }
        [provider] if (provider) {
            [mMark] mMark("abi_name"); [mCString,provider] mCString(provider);
        }
        [mMark] mMark("abi_return");
        [mRaw] return mRaw("410fae9700feffff 4c89fc 415f 415e 415d 415c 5f 5e 5b 5d c3");
    }
    [mEventPolicy] var reported = mEventPolicy[4]!=0;
    [s,n] var last = s*8+n-1;
    [mStartup,n,extent,parameterRow,last,events,reported,mRecords] var startup =
        mStartup(n,n ? extent[parameterRow(last)] : 0,events,reported,
            mRecords[65536+last-reported],mRecords[65536+last]);
    [mEventPolicy] var writer=mEventPolicy[12]!=0;
    [startup,writer] startup=startup-writer;
    [startup] if (startup<0) {
        [mError] return mError("--events requires a final string or numeric parameter at a record boundary");
    }
    // R15 holds argc minus all mandatory words, including argv[0].
    // Charge a complete loan before reading its first element. Thus
    // a short array cannot consume a following scalar or fixed array.
    [mEventPolicy] var required=1+2*mEventPolicy[10]+(mEventPolicy[12]!=0);
    [] var j=0;
    [j,startup] while (j<startup) {
        [parameterRow,s,j] var rowId=parameterRow(s*8+j);
        [required,mMandatory,events,lengthName,rowId,extent] required=required+
            mMandatory(events,lengthName[rowId]!=0,extent[rowId]);
        [j] j=j+1;
    }
    [mConsoleStart,required] mConsoleStart(required);
    [mRip] mRip("jb","bad");
    [mRaw] mRaw("55 4889e5 4881ec00020000");
    [heapResult,s] var owned=heapResult[s];
    [] j=0;
    [j,startup] while (j<startup) {
        [s,j] var p=s*8+j;
        [parameterRow,p] var d=parameterRow(p);
        [extent,d] var w=extent[d];
        [realVar,d] var precision=realVar[d];
        [mEventStorage,mHeapUse,lengthName,d,w,j,lengthSlot] var storage=
            mEventStorage(mHeapUse,lengthName[d]!=0,w,j,lengthSlot[d]);
        [storage] if (storage== -2) { [mError] return mError("invalid command length slot"); }
        [storage] if (storage>=0) {
            [events] if (events) {
                [mArgument,precision] mArgument(0,precision,0);
                [mGuard,p] mGuard(p,"bad");
                [mEmit,mPush] mEmit(mPush(0));
            }
            [mEmit,mLocal,storage] mEmit(mLocal(storage,0));
            [events,owned,p] if (!events && owned!=p) {
                [mRaw] mRaw("4929c7");
                [mRip] mRip("jb","bad");
            }
            [mEmit,mRR] mEmit(mRR(137,1,0));
            [mRip] mRip("call","alloc");
            [mEmit,mLocal,j] mEmit(mLocal(j,1));
            [events] if (events) {
                [mEmit,mParamLoad,storage] mEmit(mParamLoad(storage,1));
                [mRaw] mRaw("4889c7 58 f3 48 ab");
            } else {
                [owned,p] if (owned!=p) {
                    [mEmit,mLocal,storage] mEmit(mLocal(storage,0));
                    [mElements,j,p,precision] mElements(j,p,precision,1);
                }
            }
        } else {
            [w] if (w) {
                [mRip,mBss,w] mRip("lea rax",mBss(8*w));
                [mEmit,mLocal,j] mEmit(mLocal(j,1));
                [mImm,w] mImm(0,w);
                [mElements,j,p,precision] mElements(j,p,precision,1);
            } else {
                [paramUnit,p] var asText=paramUnit[p]=="$string";
                [mArgument,asText,precision] mArgument(asText,precision,0);
                [asText] if (!asText) { [mGuard,p] mGuard(p,"bad"); }
                [mEmit,mLocal,j] mEmit(mLocal(j,1));
            }
        }
        [j] j=j+1;
    }
    [mRaw] mRaw("4d85ff");
    [mRip] mRip("jne","bad");
    // Keep the frame and its array storage across calls. The line is
    // valid only until the handler's result has been written.
    [events] if (events) {
        [mEventId,f] if (mEventId[0]==f) {
            [mEmit,mPush] mEmit(mPush(12));
            [mCheckedCall,f] mCheckedCall(f,"bad",1);
            [mEmit,mPop] mEmit(mPop(12));
        }
        [mSession] mSession();
        [s,startup,writer] var input = s*8+startup+writer;
        [paramUnit,input,mEventPolicy] if (!mEventPolicy[10] && paramUnit[input]!="$string") {
            [mArgument,realVar,parameterRow,input] mArgument(0,realVar[parameterRow(input)],1);
            [mGuard,input] mGuard(input,"bad");
        }
        [mEmit,mLocal,startup,writer] mEmit(mLocal(startup+writer,1));
        [writer] if (writer) {
            [mRip] mRip("load rax","file_written");
            [mEmit,mLocal,startup] mEmit(mLocal(startup,1));
        }
        // Each dispatch borrows a new view of the persistent owner.
        // Ignore smaller requests, overflow and allocation failure.
        [mEventPolicy] var owner=mEventPolicy[9];
        [owner] if (owner) {
            [lengthSlot,parameterRow,s,owner] var cap=lengthSlot[parameterRow(s*8+owner)];
            [mFresh,mNext] var dispatch=mFresh(mNext);
            [mImm,upper,s,cap] mImm(1,upper[s*8+cap]);
            [mRip,dispatch] mRip("cmp rax rcx ja",dispatch);
            [mEmit,mRR] mEmit(mRR(137,1,0));
            [mEmit,mLocal,cap] mEmit(mLocal(cap,0));
            [mRip,dispatch] mRip("cmp rax rcx jae",dispatch);
            [mRip] mRip("call","try_heap");
            [mRip,dispatch] mRip("test rax je",dispatch);
            // Copy the complete old view before releasing it. The
            // operating system supplies a zeroed suffix.
            [mRaw] mRaw("50 4889c7");
            [mEmit,mParamLoad,owner] mEmit(mParamLoad(owner,6));
            [mEmit,mParamLoad,cap] mEmit(mParamLoad(cap,1));
            [mRaw] mRaw("f3 48 a5");
            [mEmit,mParamLoad,cap] mEmit(mParamLoad(cap,1));
            [mEmit,mLocal,owner] mEmit(mLocal(owner,0));
            [mRip] mRip("call","free");
            [mEmit,mPop] mEmit(mPop(0));
            [mEmit,mLocal,owner] mEmit(mLocal(owner,1));
            [mEmit,mLocal,startup] mEmit(mLocal(startup,0));
            [mEmit,mLocal,cap] mEmit(mLocal(cap,1));
            [mMark,dispatch] mMark(dispatch);
        }
        [reported] if (reported) {
            [mEmit,mLocal,startup,writer] mEmit(mLocal(startup+writer+1,2));
        }
    }
    [mCheckedCall,f] mCheckedCall(f,"bad",0);
    [writer] if (writer) {
        // Commit only live blocks. The terminal callback runs after
        // both closes, and can still reject an incomplete input.
        [mEmit,mRR] mEmit(mRR(137,12,0));
        [mEmit,mLocal,n] mEmit(mLocal(n-1,0));
        [mRip] mRip("test rax js","file_report");
        [mRip] mRip("jne","file_commit");
        [mEmit,mRR] mEmit(mRR(137,0,12));
        [mRip] mRip("test rax jns","file_report");
        [mEmit,mLocal,n] mEmit(mLocal(n-1,1));
        [mMark] mMark("file_report");
        [mEmit,mRR] mEmit(mRR(137,0,12));
    }
    // A named result uses the supplied zero-filled mapping and
    // returns its address. The public result is the checked length.
    [owned] if (owned) {
        [mEmit,mLocal,lengthSlot,parameterRow,owned] mEmit(mLocal(lengthSlot[parameterRow(owned)],0));
    }
    [outUnit,s] var isText=outUnit[s]=="$string";
    [realOutLow,s] var isReal=realOutLow[s]!=0;
    [mBegin,mOutputWindow,isText,isReal,events,writeCount,s] mBegin(
        mOutputWindow(isText,isReal,events,writeCount[s]));
    [mAppend,isText,isReal] mAppend(isText,0,isReal);
    [events] if (events) { [mFinish,reported,startup,writer] return mFinish(reported ? startup+1+writer : 0); }
    [] j=0;
    [j,n] while (j<n) {
        [s,j] var key=s*8+j;
        [parameterRow,key] var rowId=parameterRow(key);
        [lengthName,rowId] var dynamic=lengthName[rowId];
        [updateCount,key] if (updateCount[key]) {
            [dynamic] if (dynamic) {
                [mEmit,mLocal,lengthSlot,rowId] mEmit(mLocal(lengthSlot[rowId],0));
            } else { [mImm,extent,rowId] mImm(0,extent[rowId]); }
            [mElements,j,key,realVar,rowId] mElements(j,key,realVar[rowId],0);
        }
        [dynamic] if (dynamic) {
            [mEmit,mParamLoad,lengthSlot,rowId] mEmit(mParamLoad(lengthSlot[rowId],1));
            [mEmit,mLocal,j] mEmit(mLocal(j,0));
            [mRip] mRip("call","free");
        }
        [j] j=j+1;
    }
    [mFinish] return mFinish(0);
}

// A raw caller checks the physical extent of every view. Reject overlaps
// involving a writer before reading elements or evaluating a precondition.
unverified proc mBoundary(f) uses [mEmit,spec,outUnit,mFresh,mMark,mImm,mRip,mPrologue,mPush,arity,extent,parameterRow,updateCount,mLocal,mRR,mRaw,mGuard,paramUnit,mCheckedCall,mPop,mReturn,mNext] {
    [spec,f] var s = spec[f];
    [outUnit,s] var isText = outUnit[s]=="$string";
    [mFresh,mNext] var common = mFresh(mNext);
    [isText] if (isText) {
        [mMark,f] mMark(69000+f);
        [mImm] mImm(10,1);
        [mRip,common] mRip("jmp",common);
    }
    [mMark,f] mMark(67000+f);
    [isText] if (isText) {
        [mImm] mImm(10,0);
        [mMark,common] mMark(common);
    }
    [mPrologue,f] mPrologue(f);
    [isText] if (isText) {
        [mEmit,mPush] mEmit(mPush(10));
    }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [extent,parameterRow,p] var w = extent[parameterRow(p)];
        [] var i = 0;
        [w,i,j] while (w && i<j) {
            [s,i] var q = s*8+i;
            [extent,parameterRow,q] var other = extent[parameterRow(q)];
            [other,updateCount,p,q] if (other && (updateCount[p] || updateCount[q])) {
                [mFresh,mNext] var apart = mFresh(mNext);
                [mEmit,mLocal,i] mEmit(mLocal(i,0));
                [mEmit,mRR] mEmit(mRR(137,1,0));
                [mEmit,mLocal,j] mEmit(mLocal(j,0));
                [mImm,other] mImm(2,8*other);
                [mEmit,mRR] mEmit(mRR(1,2,1));
                [mRip,apart] mRip("cmp rdx rax jbe",apart);
                [mImm,w] mImm(2,8*w);
                [mEmit,mRR] mEmit(mRR(1,2,0));
                [mRip] mRip("cmp rdx rcx ja","fault:update-alias");
                [mMark,apart] mMark(apart);
            }
            [i] i = i+1;
        }
        [j] j = j+1;
    }
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var key = s*8+j;
        [extent,parameterRow,key] var width = extent[parameterRow(key)];
        [mEmit,mLocal,j] mEmit(mLocal(j,0));
        [width] if (width) {
            [mEmit,mRR] mEmit(mRR(137,6,0));
            [mImm,width] mImm(7,width);
            [mFresh,mNext] var again = mFresh(mNext);
            [mMark,again] mMark(again);
            [mRaw] mRaw("48ad");
            [mGuard,key] mGuard(key,"fault:argument-range");
            [mRaw] mRaw("48ffcf");
            [mRip,again] mRip("jne",again);
        } else {
            [paramUnit,key] if (paramUnit[key]=="$string") {
                [mRip] mRip("call","ptr");
                [mRaw] mRaw("4881f900100000");
                [mRip] mRip("ja","fault:string-length");
                [mEmit,mLocal,j] mEmit(mLocal(j,1));
            } else {
                [mGuard,key] mGuard(key,"fault:argument-range");
            }
        }
        [j] j = j+1;
    }
    [mCheckedCall,f] mCheckedCall(f,"fault:precondition",0);
    [isText] if (isText) {
        [mEmit,mPop] mEmit(mPop(1));
        [mEmit,mRR] mEmit(mRR(133,1,1));
        [mRaw] mRaw("c9");
        [mRip] mRip("jne","stream");
        [mRip] return mRip("jmp","cstr");
    }
    [mReturn,f] return mReturn(f);
}

// Only --self installs the binary output convention. Values 0..2 are
// ordinary process statuses. A larger result is an exact image length.
// Pack in place. The first bank has 8 MiB of physical space. Only
// compilers with the plane writer populate the high bytes of bank two.
unverified proc mPublish() uses [fnIndex,mEmit,mFresh,mRaw,mRip,mInteractive,mNamed,mBss,mRR,bufIndex,mImm,mMark,mFrameCode,mWindows,mApi,mTransfer,mLit,mNext] {
    [mFresh,mNext] var done = mFresh(mNext);
    [mFresh,mNext] var small = mFresh(mNext);
    [mRaw] mRaw("4883f802");
    [mRip,done] mRip("jbe",done);
    [fnIndex] var planes = fnIndex["mWritePlane"]!=0;
    [mRaw,planes] mRaw(planes ? "483d00008000" : "483d00002000");
    [mRip] mRip("ja","bad");
    [mInteractive] if (mInteractive[0]) {
        [mNamed,mBss] mBss(mNamed("published_bytes",8));
        [mRip] mRip("store rax","published_bytes");
    }
    [mEmit,mRR] mEmit(mRR(137,2,0));
    [mRip,bufIndex] mRip("lea rsi",71000+bufIndex["mImage"]);
    [mEmit,mRR] mEmit(mRR(137,7,6));
    [mEmit,mRR] mEmit(mRR(137,1,0));
    [mRaw] mRaw("483d00001000");
    [mRip,small] mRip("jbe",small);
    [mImm] mImm(1,1048576);
    [mRaw] mRaw("48ad aa e2fb");
    [mRip,bufIndex] mRip("lea rsi",71000+bufIndex["mImage2"]);
    [mEmit,mRR] mEmit(mRR(137,1,2));
    [mRaw] mRaw("4881e900001000");
    [] var packed = 0;
    [planes] if (planes) {
        [mFresh,mNext] var nextPlane = mFresh(mNext);
        [mFresh,mNext] packed = mFresh(mNext);
        // R8 points at the first selected byte. R9 counts bytes left.
        // Each pass copies min(R9, 1 MiB) one-byte loads, stride eight.
        // Even the last partial plane never reads a word across banks.
        [mRaw] mRaw("4989c9 4989f0");
        [mMark,nextPlane] mMark(nextPlane);
        [mImm] mImm(1,1048576);
        [mRaw] mRaw("4c39c9 490f47c9 4929c9 4c89c6 49ffc0");
        [mRaw] mRaw("ac aa 4883c607 e2f8 4d85c9");
        [mRip,nextPlane] mRip("jne",nextPlane);
        [mRip,packed] mRip("jmp",packed);
    }
    [mMark,small] mMark(small);
    [mRaw] mRaw("48ad aa e2fb");
    [planes] if (planes) { [mMark,packed] mMark(packed); }
    // A zero output handle selects stdout. Otherwise create a new path
    // exclusively. The first filesystem write follows successful linking.
    [mFresh,mNext] var toStdout = mFresh(mNext);
    [mFresh,mNext] var failure = mFresh(mNext);
    [mFresh,mNext] var again = mFresh(mNext);
    [mRip,bufIndex] mRip("load rax",71000+bufIndex["mOutput"]);
    [mRip,toStdout] mRip("test rax je",toStdout);
    [mEmit,mRR] mEmit(mRR(137,14,2));
    [mRip] mRip("call","ptr");
    [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
    [mWindows] if (mWindows[0]) {
        // UTF-8 to UTF-16, GENERIC_WRITE, no sharing, CREATE_NEW.
        [mEmit,mRR] mEmit(mRR(137,8,0));
        [mRip,mBss] mRip("lea rbx",mBss(65536));
        [mImm] mImm(1,65001);
        [mImm] mImm(2,8);
        [mRaw] mRaw("49c7c1ffffffff 48895c2420 c744242800800000");
        [mApi] mApi("MultiByteToWideChar");
        [mRip,failure] mRip("test eax je",failure);
        [mRaw] mRaw("4889d9 ba00000040 4531c0 4531c9");
        [mRaw] mRaw("c744242001000000 c744242880000000 48c744243000000000");
        [mApi] mApi("CreateFileW");
        [mRaw] mRaw("4883f8ff");
        [mRip,failure] mRip("je",failure);
    } else {
        // open(path, O_WRONLY | O_CREAT | O_EXCL, 0755)
        [mRaw] mRaw("4889c7 bec1000000 baed010000 b802000000 0f05 4885c0");
        [mRip,failure] mRip("js",failure);
    }
    [mEmit,mRR] mEmit(mRR(137,3,0));
    [mRip,bufIndex] mRip("lea rsi",71000+bufIndex["mImage"]);
    [mEmit,mRR] mEmit(mRR(137,7,14));
    [mMark,again] mMark(again);
    [mTransfer] mTransfer(0);
    [mRip,failure] mRip("test rax je",failure);
    [mRaw] mRaw("4801c6 4829c7");
    [mRip,again] mRip("jne",again);
    [mWindows] if (mWindows[0]) {
        [mEmit,mRR] mEmit(mRR(137,1,3));
        [mApi] mApi("CloseHandle");
        [mRip,failure] mRip("test eax je",failure);
    } else {
        [mRaw] mRaw("4889df b803000000 0f05 4885c0");
        [mRip,failure] mRip("js",failure);
    }
    [mInteractive,mWindows] if (mInteractive[0] && mWindows[0]) {
        [mRaw] mRaw("c9");
    }
    [mRaw] mRaw("31c0");
    [mRip,mInteractive,done] mRip("jmp",mInteractive[0] ? done : "sys_exit");
    [mMark,failure] mMark(failure);
    [mRip,mLit] mRip("lea rax",mLit("cannot write output, use a new file name\n"));
    [mRip] mRip("jmp","panic");
    [mMark,toStdout] mMark(toStdout);
    [mRip,bufIndex] mRip("lea rcx",71000+bufIndex["mImage"]);
    [mImm] mImm(0,1);
    [mRip] mRip("call","sys_write");
    [mRaw] mRaw("31c0");
    [mMark,done] return mMark(done);
}

unverified proc mProgram(f,self) uses [mSymbols,mBase,fnName,size,bufIndex,mError,mInteractive,mSessionMode,mNamed,mBss,mWindows,mRip,mProofStore,mSession,nb,listedMode,mImm,mPublish,mMark,mRuntime,pureCount,reached,boundaryUse,mBoundary] {
    [self] if (self) {
        [mBase,fnName,f,size,bufIndex] if (!mBase(fnName[f]=="machine",size[bufIndex["mImage"]],size[bufIndex["mImage2"]],size[bufIndex["mHost"]],size[bufIndex["mOutput"]])) {
            [mError] return mError("invalid self interface");
        }
        [mInteractive,mSessionMode,size,bufIndex] mInteractive[0] = mSessionMode(size[bufIndex["mNextOutput"]],size[bufIndex["currentFn"]],size[bufIndex["pureCount"]],size[bufIndex["proofHits"]],size[bufIndex["incremental"]]);
        [mInteractive] if (mInteractive[0]<0) {
            [mError] return mError("invalid self session interface");
        }
    }
    [mNamed,mBss] mBss(mNamed("argc",8));
    [mNamed,mBss] mBss(mNamed("argv",8));
    [mInteractive,mWindows] if (mInteractive[0] && mWindows[0]) {
        [mNamed,mBss] mBss(mNamed("argvText",98304));
    }
    [mRip] mRip("call","sys_init");
    [mInteractive] if (mInteractive[0]) {
        [mProofStore] mProofStore();
        [mSession] mSession();
    }
    [mNamed,mBss] mBss(mNamed("depth",8));
    [] var b = 1;
    [b,nb] while (b<=nb[0]) {
        [listedMode,b,mSymbols] if (listedMode[b] && !mSymbols[71000+b]) {
            [mNamed,b,mBss,size] mBss(mNamed(71000+b,size[b]*8));
        }
        [b] b = b+1;
    }
    [self] if (self) {
        [mImm,mWindows] mImm(0,mWindows[0]);
        [mRip,bufIndex] mRip("store rax",71000+bufIndex["mHost"]);
    }
    [mRip,f] mRip("call",65536+f);
    [self] if (self) {
        [mPublish] mPublish();
    }
    [mInteractive] if (mInteractive[0]) {
        [mRip] mRip("test rax jne","proof_exit");
        [mRip,bufIndex] mRip("load rcx",71000+bufIndex["incremental"]);
        [mRip] mRip("test rcx jne","proof_wait");
        [mMark] mMark("proof_exit");
    }
    [mRuntime] mRuntime();
    [] var i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [reached,i,boundaryUse] if (reached[i] && boundaryUse[i]) {
            [mBoundary,i] mBoundary(i);
        }
        [i] i = i+1;
    }
    [] return 0;
}

// Only a --self executable has this private two-generation store. Each
// bank has two or three pointer groups then 4 MiB of (length, value[16], key).
// Values are NUL-terminated ASCII. No interned handle crosses a round.
// Without mHistory, emit the previous two-group ABI byte for byte.
unverified proc mProofStore() uses [mEmit,mError,size,mNamed,mBss,mRip,mMark,mRaw,bufIndex,mImm,mRR] {
    [bufIndex] var history = bufIndex["mHistory"];
    [size,history] if (history && size[history]!=1048576) {
        [mError] return mError("invalid code cache");
    }
    [history] if (history) {
        [mNamed,history,mBss] mBss(mNamed(71000+history,8388608));
    }
    // Older self projects address at most 1,024 entries per group.
    [history,size,bufIndex] var expanded = history && size[bufIndex["mCatalog"]]==4097;
    [history,expanded] var capacity = expanded ? 4292608 : history ? 4218880 : 4210688;
    [mBss] var previous = mBss(8);
    [mBss] var building = mBss(8);
    [mBss] var cursorAt = mBss(8);
    [mBss] var newRow = mBss(8);
    [mRip,mBss,capacity] mRip("lea rax",mBss(capacity));
    [mRip,previous] mRip("store rax",previous);
    [mRip,mBss,capacity] mRip("lea rdi",mBss(capacity));
    [mRip] mRip("jmp","proof_begin");

    [mMark] mMark("rt_cacheOpen");
    [mRaw,history] mRaw(history ? "b802000000 c3" : "b801000000 c3");
    // RAX = kind. Bind both parts to the same 1-based function row.
    // The interface key includes the function name. The body is only
    // eligible together with its matching interface at this same row.
    [mMark] mMark("rt_cacheGet");
    // For a native fragment, RCX names the function being emitted.
    [history] if (history) { [mRaw] mRaw("4989c8"); }
    [mRip] mRip("call","stream_take");
    [mRip] mRip("test rcx je","stream_no_capture");
    [mRaw,history] mRaw(history ? "48ffc8 4883f802" : "48ffc8 4883f801");
    [mRip] mRip("ja","bad");
    [history] if (history) { [mRip] mRip("je","proof_slot"); }
    [bufIndex] var selector = bufIndex["mLinkSlot"];
    [selector,size] if (selector && size[selector]!=1025) { [mError] return mError("invalid link slot table"); }
    [mRip,selector,bufIndex] mRip("load r8",71000+(selector ? selector : bufIndex["currentFn"]));
    [history] if (history) { [mMark] mMark("proof_slot"); }
    [mRaw,expanded] mRaw(expanded ? "49ffc8 4981f8ff0f0000" : "49ffc8 4981f8ff030000");
    [mRip] mRip("ja","bad");
    [mRaw,expanded] mRaw(expanded ? "48c1e00c 4c01c0" : "48c1e00a 4c01c0");
    // RCX/RDX = capture address/length. R10 = next record.
    // If it will not fit, drop this row and force a fresh proof.
    [mRaw] mRaw("4531c0");
    [mRip,newRow] mRip("store r8",newRow);
    [mRip,cursorAt] mRip("load r10",cursorAt);
    [mRip,building] mRip("load r11",building);
    [mRaw] mRaw("4d8d441218");
    [mImm,capacity] mImm(9,capacity);
    [mRaw] mRaw("4d01d9 4d39c8");
    [mRip] mRip("ja","stream_zero");
    [mRip,cursorAt] mRip("store r8",cursorAt);
    [mRip,newRow] mRip("store r10",newRow);
    [mRaw] mRaw("4d8914c3 498912 49c7420800000000");
    [mRaw] mRaw("4889ce 498d7a18 4889d1 fc f3a4");
    // Look up the corresponding row only in the last completed bank.
    [mRip,previous] mRip("load rbx",previous);
    [mRaw] mRaw("488b1cc3 4885db");
    [mRip] mRip("je","stream_zero");
    [mRaw] mRaw("483913");
    [mRip] mRip("jne","stream_zero");
    [mRaw] mRaw("498d7218 488d7b18 4889d1 f3a6");
    [mRip] mRip("jne","stream_zero");
    [mRaw] mRaw("488d4308");
    [mRip] mRip("jmp","cstr");

    // The paired put supplies "1" or a packed proof of at most ten digits.
    [mMark] mMark("rt_cachePut");
    [mRip,newRow] mRip("load rdi",newRow);
    [mRip] mRip("test rdi je","stream_zero");
    [mEmit,mRR] mEmit(mRR(137,0,8));
    [mRip] mRip("call","ptr");
    [mRaw] mRaw("4883f90f");
    [mRip] mRip("ja","bad");
    [mRaw] mRaw("4883c708 4889c6 48ffc1 fc f3a4");
    [mRip] mRip("jmp","stream_zero");

    // Recycle the older bank only after verification and output succeed.
    [mMark] mMark("proof_rotate");
    [mRip,previous] mRip("load rdi",previous);
    [mRip,building] mRip("load rax",building);
    [mRip,previous] mRip("store rax",previous);
    [mMark] mMark("proof_begin");
    [mRip,building] mRip("store rdi",building);
    [mRaw,history,expanded] mRaw(expanded ? "31c0 b900300000 fc f348ab" : history ? "31c0 b9000c0000 fc f348ab" : "31c0 b900080000 fc f348ab");
    [mRip,cursorAt] mRip("store rdi",cursorAt);
    [mRip,newRow] mRip("store rax",newRow);
    [] return 0;
}

// The application and compiler share the same bounded LF/CRLF reader.
// For an event, return the byte string in RAX without interning it.
// Only the compiler protocol rotates proof banks or clears state.
unverified proc mSession() uses [mTransfer,mArgument,mEmit,mFlags,mEventPolicy,mInputLabel,mInputProbe,mInputTarget,mRel,mPos,mRefCount,mRefs,mBss,mRip,mMark,mMessage,bufIndex,mRR,mRaw,mFrameCode,mWindows,mImm,mApi,mFault,mNamed] {
    [mEventPolicy] if (mEventPolicy[10]) {
        // The checked startup invariant ran before opening anything.
        // R12 points at the offset argument followed by the native path.
        [mBss] var offset=mBss(8);
        [mBss] var handle=mBss(8);
        [mEventPolicy] var capacity=mEventPolicy[11];
        [mBss,capacity] var raw=mBss(capacity);
        [mBss,capacity] var cells=mBss(capacity*8);
        [mEventPolicy] var writer=mEventPolicy[12];
        [] var sink=0;
        [writer] if (writer) {
            [mNamed,mBss] mBss(mNamed("file_written",8));
            [mBss] sink=mBss(8);
            [mImm] mImm(0,-1); [mRip,sink] mRip("store rax",sink);
        }
        [mArgument] mArgument(0,0,0);
        [mRip] mRip("test rax js","bad");
        [mRip,offset] mRip("store rax",offset);
        [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
        [writer] if (writer) {
            // Check the reporting channel before creating any output.
            // A closed stdout must not turn a newly allocated fd 1
            // into both the data file and the progress stream.
            [mWindows] if (mWindows[0]) {
                [mImm] mImm(1,-11); [mApi] mApi("GetStdHandle");
                [mRip] mRip("test rax je","bad");
                [mRaw] mRaw("4883f8ff"); [mRip] mRip("je","bad");
            } else {
                [mImm] mImm(7,1); [mImm] mImm(6,3);
                [mImm] mImm(0,72); [mRaw] mRaw("0f05");
                [mRip] mRip("test rax js","bad");
                [mRaw] mRaw("a803"); [mRip] mRip("je","bad");
            }
        }
        [mWindows] if (mWindows[0]) {
            // The path is already UTF-16. Open for reading, sharing
            // reads. Never create, truncate or write the input.
            [mRaw] mRaw("498b0c24");
            [mImm] mImm(2,2147483648); [mImm] mImm(8,1); [mImm] mImm(9,0);
            [mRaw] mRaw("c744242003000000 c744242880000000 48c744243000000000");
            [mApi] mApi("CreateFileW");
            [mRaw] mRaw("4883f8ff"); [mRip] mRip("je","file_open_failed");
        } else {
            [mRaw] mRaw("498b3c24 31f6 31d2");
            [mMark] mMark("file_open");
            [mImm] mImm(0,2);
            [mRaw] mRaw("0f05 4883f8fc"); [mRip] mRip("je","file_open");
            [mRip] mRip("test rax js","file_open_failed");
        }
        [mRip,handle] mRip("store rax",handle);
        // Offset zero also works with a non-seekable input.
        [mRip,offset] mRip("load rcx",offset);
        [mRip] mRip("test rcx je","file_ready");
        [mWindows] if (mWindows[0]) {
            [mRaw] mRaw("4889ca 4889c1 4531c0 4531c9");
            [mApi] mApi("SetFilePointerEx");
            [mRip] mRip("test eax je","file_seek_failed");
        } else {
            [mRaw] mRaw("4889c7 4889ce 31d2");
            [mImm] mImm(0,8);
            [mRaw] mRaw("0f05");
            [mRip] mRip("test rax js","file_seek_failed");
        }
        [mMark] mMark("file_ready");
        [writer] if (writer) {
            // Create exclusively. Never truncate an existing destination.
            [mWindows] if (mWindows[0]) {
                [mRaw] mRaw("498b4c2408");
                [mImm] mImm(2,1073741824); [mImm] mImm(8,0); [mImm] mImm(9,0);
                [mRaw] mRaw("c744242001000000 c744242880000000 48c744243000000000");
                [mApi] mApi("CreateFileW");
                [mRaw] mRaw("4883f8ff"); [mRip] mRip("je","file_create_failed");
            } else {
                [mRaw] mRaw("498b7c2408");
                [mImm] mImm(6,193); [mImm] mImm(2,384);
                [mMark] mMark("file_create");
                [mImm] mImm(0,2);
                [mRaw] mRaw("0f05 4883f8fc"); [mRip] mRip("je","file_create");
                [mRip] mRip("test rax js","file_create_failed");
            }
            [mRip,sink] mRip("store rax",sink);
            [mRip] mRip("jmp","file_read");

            // R12 is the handler result. Pack only the requested prefix
            // of the initialized and potentially transformed byte array.
            [mMark] mMark("file_commit");
            [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
            [mEmit,mRR] mEmit(mRR(137,0,12));
            [mImm,capacity] mImm(1,capacity);
            [mRip] mRip("cmp rax rcx ja","file_cancel");
            [mRip] mRip("test rax je","file_committed");
            [mEmit,mRR] mEmit(mRR(137,1,12));
            [mRip,cells] mRip("lea rsi",cells);
            [mRip,raw] mRip("lea rdi",raw);
            [mMark] mMark("file_pack");
            [mRaw] mRaw("48ad aa 48ffc9");
            [mRip] mRip("jne","file_pack");
            [mRip,sink] mRip("load rbx",sink);
            [mRip,raw] mRip("lea rsi",raw);
            [mEmit,mRR] mEmit(mRR(137,7,12));
            [mMark] mMark("file_write");
            [mTransfer] mTransfer(2);
            [mRip] mRip("test rax jle","file_write_failed");
            [mEmit,mRR] mEmit(mRR(137,1,7));
            [mRip] mRip("cmp rax rcx ja","file_write_failed");
            [mRaw] mRaw("4801c6 4829c7"); [mRip] mRip("jne","file_write");
            [mMark] mMark("file_committed");
            [mRip] mRip("store r12","file_written");
            [mWindows] if (mWindows[0]) { [mRaw] mRaw("c9"); }
            [mRip] mRip("jmp","file_report");

            [mMark] mMark("file_create_failed");
            [mImm] mImm(12,-5); [mRip] mRip("jmp","file_close");
            [mMark] mMark("file_write_failed");
            [mRaw] mRaw("4929fc"); [mRip] mRip("store r12","file_written");
            [mImm] mImm(12,-6); [mRip] mRip("jmp","file_close");
            [mMark] mMark("file_cancel");
            [mImm] mImm(0,0); [mRip] mRip("store rax","file_written");
            [mImm] mImm(12,-8); [mRip] mRip("jmp","file_close");
        }
        [mRip] mRip("jmp","file_read");
        [mMark] mMark("event_next");
        [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
        [mMark] mMark("file_read");
        [mWindows] if (mWindows[0]) {
            [mRip,handle] mRip("load rcx",handle);
            [mRip,raw] mRip("lea rdx",raw);
            [mImm,capacity] mImm(8,capacity);
            [mRaw] mRaw("4c8d4c2428 48c744242000000000");
            [mApi] mApi("ReadFile");
            [mRip] mRip("test eax jne","file_count");
            // A closed pipe and an explicit handle EOF have the same
            // terminal event as a successful zero-byte disk read.
            [mApi] mApi("GetLastError");
            [mRaw] mRaw("83f86d"); [mRip] mRip("je","file_end");
            [mRaw] mRaw("83f826"); [mRip] mRip("je","file_end");
            [mRip] mRip("jmp","file_read_failed");
            [mMark] mMark("file_count");
            [mRaw] mRaw("8b442428");
        } else {
            [mRip,handle] mRip("load rdi",handle);
            [mRip,raw] mRip("lea rsi",raw);
            [mImm,capacity] mImm(2,capacity);
            [mRaw] mRaw("31c0 0f05 4883f8fc");
            [mRip] mRip("je","file_read");
        }
        [mImm,capacity] mImm(1,capacity);
        [mRip] mRip("cmp rax rcx ja","file_read_failed");
        [mRip] mRip("test rax je","file_end");
        // Zero-extend exactly the reported prefix. Leave the count
        // in RDX, the cursor in RDI and no stale cells after this read.
        [mRaw] mRaw("4889c2 4889c1");
        [mRip,raw] mRip("lea rsi",raw);
        [mRip,cells] mRip("lea rdi",cells);
        [mMark] mMark("file_expand");
        [mRaw] mRaw("0fb606 48ffc6 48ab 48ffc9");
        [mRip] mRip("jne","file_expand");
        [mImm,capacity] mImm(1,capacity);
        [mRaw] mRaw("4829d1");
        [mRip] mRip("jmp","file_zero");
        // All terminal paths pass through the handler exactly once.
        // A failed open has no handle. Close errors take precedence.
        [mMark] mMark("file_end");
        [mImm] mImm(12,0); [mRip] mRip("jmp","file_close");
        [mMark] mMark("file_seek_failed");
        [mImm] mImm(12,-2); [mRip] mRip("jmp","file_close");
        [mMark] mMark("file_read_failed");
        [mImm] mImm(12,-3);
        [mMark] mMark("file_close");
        [mWindows] if (mWindows[0]) {
            [mRip,handle] mRip("load rcx",handle);
            [mApi] mApi("CloseHandle");
            [mRip] mRip("test eax jne","file_finish");
        } else {
            [mRip,handle] mRip("load rdi",handle);
            [mImm] mImm(0,3);
            [mRaw] mRaw("0f05");
            [mRip] mRip("test rax je","file_finish");
        }
        [mImm] mImm(12,-4);
        [mMark] mMark("file_finish");
        [writer] if (writer) {
            // -1 is the only invalid handle. A Linux file may have fd 0.
            [mRip,sink] mRip("load rax",sink);
            [mRaw] mRaw("4883f8ff"); [mRip] mRip("je","file_terminal");
            [mWindows] if (mWindows[0]) {
                [mRaw] mRaw("4889c1"); [mApi] mApi("CloseHandle");
                [mRip] mRip("test eax jne","file_terminal");
            } else {
                [mRaw] mRaw("4889c7"); [mImm] mImm(0,3);
                [mRaw] mRaw("0f05"); [mRip] mRip("test rax je","file_terminal");
            }
            [mImm] mImm(12,-7);
        }
        [mRip] mRip("jmp","file_terminal");
        [mMark] mMark("file_open_failed");
        [mImm] mImm(12,-1);
        [mMark] mMark("file_terminal");
        [mRaw] mRaw("4c89e2");
        [mRip,cells] mRip("lea rdi",cells);
        [mImm,capacity] mImm(1,capacity);
        [mMark] mMark("file_zero");
        [mRaw] mRaw("31c0 f3 48 ab");
        [mWindows] if (mWindows[0]) { [mRaw] mRaw("c9"); }
        [mRip,cells] return mRip("lea rax",cells);
    }
    [mBss] var line = mBss(4097);
    [mFlags] var events = mFlags[9];
    [mEventPolicy] var reported = mEventPolicy[4]!=0;
    // An event stream can contain several complete lines per read.
    // Keep the unread suffix across handler calls. A fresh BSS starts
    // with both pointers equal. The compiler protocol still reads just
    // one request at a time, with no change to its published images.
    [events,mBss] var block = events ? mBss(4096) : 0;
    [events,mBss] var head = events ? mBss(8) : 0;
    [events,mBss] var stop = events ? mBss(8) : 0;
    [events] if (events) {
        [mMark] mMark("event_next");
    } else {
        [mRip] mRip("jmp","proof_round");
        [mMark] mMark("proof_wait");
        [mRip] mRip("call","flush");
        [mMessage] mMessage("incremental verified=");
        [mRip,bufIndex] mRip("load rax",71000+bufIndex["pureCount"]);
        [mRip,bufIndex] mRip("load rcx",71000+bufIndex["proofHits"]);
        [mEmit,mRR] mEmit(mRR(41,0,1));
        [mRip] mRip("call","rt_warnNum");
        [mMessage] mMessage(" proof_hits=");
        [mRip,bufIndex] mRip("load rax",71000+bufIndex["proofHits"]);
        [mRip] mRip("call","rt_warnNum");
        [mMessage] mMessage(" bytes=");
        [mRip] mRip("load rax","published_bytes");
        [mRip] mRip("call","rt_warnNum");
        [mMessage] mMessage("\n");
    }
    [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
    [mRip,line] mRip("lea r12",line);
    [mRaw] mRaw("4c89e6 4d8dac2400100000 4531f6");
    [mWindows] if (mWindows[0]) {
        [mImm] mImm(1,-10);
        [mApi] mApi("GetStdHandle");
        [mEmit,mRR] mEmit(mRR(137,3,0));
    }
    [mMark] mMark("proof_read");
    [events] if (events) {
        [mRip,head] mRip("load rax",head);
        [mRip,stop] mRip("cmp rax",stop);
        [mRip] mRip("jne","event_byte");
        [mRip,block] mRip("lea rdi",block);
    }
    [mWindows] if (mWindows[0]) {
        [mRaw,events] mRaw(events ? "4889d9 4889fa 41b800100000" : "4889d9 4889f2 41b801000000");
        [mRaw] mRaw("4c8d4c2428 48c744242000000000");
        [mApi] mApi("ReadFile");
        [mRip] mRip("test eax jne","proof_bytes");
        // A closed anonymous pipe reports ERROR_BROKEN_PIPE. A regular
        // file may signal ERROR_HANDLE_EOF. Other errors must fail.
        [mApi] mApi("GetLastError");
        [mRaw] mRaw("83f86d");
        [mRip] mRip("je","proof_eof");
        [mRaw] mRaw("83f826");
        [mRip] mRip("je","proof_eof");
        [mRip,mInputLabel,reported] mRip("jmp",mInputLabel(5,reported));
        [mMark] mMark("proof_bytes");
        [mRaw] mRaw("8b442428");
    } else {
        // For block reads preserve the line cursor in R8 across read(2).
        [mRaw,events] mRaw(events ? "4989f0 4889fe 31c0 31ff ba00100000 0f05 4c89c6 4883f8fc" :
            "31c0 31ff ba01000000 0f05 4883f8fc");
        [mRip] mRip("je","proof_read");
        [mRip,mInputLabel,reported] mRip("test rax js",mInputLabel(5,reported));
    }
    [mRip] mRip("test eax je","proof_eof");
    [events] if (events) {
        [mRip,block] mRip("lea rdx",block);
        [mEmit,mRR] mEmit(mRR(1,0,2));
        [mRip,stop] mRip("store rax",stop);
        [mEmit,mRR] mEmit(mRR(137,0,2));
        [mMark] mMark("event_byte");
        [mRaw] mRaw("8a10 8816 48ffc0");
        [mRip,head] mRip("store rax",head);
    }
    [] var probe = 0;
    [probe] while (probe<7) {
        [probe] if (probe==5) {
            // All byte tests fell through. Count the accepted byte.
            [mRaw] mRaw("48ffc6");
            [mRip] mRip("jmp","proof_read");
            [mMark] mMark("proof_cr");
            [mImm] mImm(14,1);
            [mRip] mRip("jmp","proof_read");
            [mMark] mMark("proof_eof");
        }
        [mEmit,mInputProbe,probe] mEmit(mInputProbe(probe));
        [mRel,mPos,mRefCount,mRefs,mInputTarget,probe,reported] mRel(
            mPos,mRefCount,mRefs[mRefCount[0],1],mInputTarget(probe,reported));
        [probe] probe = probe+1;
    }
    [events] if (events) {
        [reported] if (reported) {
            // Clean EOF falls through to 1. All terminal cases keep
            // RSI at the first byte outside the accepted prefix.
            [] var code = 1;
            [code] while (code<=5) {
                [mMark,mInputLabel,code] mMark(mInputLabel(code,1));
                [mImm,code] mImm(2,code);
                [mRip] mRip("jmp","event_dispatch");
                [code] code = code+1;
            }
        } else {
            [mRip] mRip("jmp","event_end");
            [mMark] mMark("proof_input_error");
            [mMark] mMark("proof_input");
            [mRip] mRip("jmp","bad");
        }
    } else {
        [mRaw] mRaw("31c0");
        [mRip] mRip("jmp","sys_exit");
        [mFault] mFault(3,0);
    }

    // Keep argv, input and both cache banks. Clear the whole mutable
    // compiler, including lazily initialized literal handles, before
    // interning the next path. Never re-run the process entry point.
    [mMark,mInputLabel,reported] mMark(mInputLabel(0,reported));
    [reported] if (reported) {
        [mImm] mImm(2,0);
        [mMark] mMark("event_dispatch");
    }
    [mRaw] mRaw("c60600");
    [mWindows] if (mWindows[0]) {
        [mRaw] mRaw("c9");
    }
    [events] if (events) {
        [mRip,line] return mRip("lea rax",line);
    }
    [mRip] mRip("lea rdi","wipe_start");
    [mRip] mRip("lea rcx","wipe_end");
    [mRaw] mRaw("4829f9 31c0 fc f3aa");
    [mRip,line] mRip("lea rax",line);
    [mRip] mRip("call","cstr");
    [mRip,bufIndex] mRip("store rax",71000+bufIndex["mNextOutput"]);
    [mRip] mRip("jmp","proof_rotate");
    [mMark] mMark("proof_round");
    [mNamed,mBss] return mBss(mNamed("wipe_start",8));
}

// The validated platform code also determines whether the entry must be strict.
unverified proc mCompile(f,platform,self) uses [mShaderError,mShaderHex,mShaderOpen,mShaderOp,mShaderLine,mCString,mShaderEnd,arity,body,pre,mEventId,extent,parameterRow,realUse,realOutLow,realVar,paramUnit,outUnit,lower,upper,outLo,outHi,mSpvDomain,issue,fnLine,mRaw,mSpvSection,mEmit,mSpvIdPacket,eTop,nodeCount,nodeExpr,order,count,child,mSpvPhase,op,val,loc,mSpvLeft,slot,flowMemory,mSpvRange,mRecord,mSpvWords,mWords,mPos,summarize,mInit,spec,mApplication,mProgram,nf,reached,mFunction,mNamed,mBss,mLink] {
    [] var i = 0;
    [platform] if (platform>=2) {
        [spec,f] var s=spec[f];
        [s] var key=s*8;
        [arity,f,body,pre,s,mEventId,extent,parameterRow,key,realUse,realOutLow,realVar,paramUnit,outUnit,
            lower,upper,outLo,outHi,mSpvDomain] if (!mSpvDomain(arity[f],body[f],pre[s],mEventId[0],
            lower[key],upper[key],outLo[s],outHi[s]) || extent[parameterRow(key)] || realUse[f] ||
            realOutLow[s] || realVar[parameterRow(key)] || paramUnit[key] || outUnit[s]) {
            [issue,fnLine,f,mShaderError,platform] return issue(fnLine[f],mShaderError(platform,0),"expected fn with one 0..4294967295 input and unsigned 32-bit output");
        }
        [platform] if (platform==2) {
            [mRaw,mSpvSection] mRaw(mSpvSection(0));
            [mEmit,mSpvIdPacket,eTop] mEmit(mSpvIdPacket(eTop[0],1));
        }
        // The front end assigns contiguous postorder rows per expression.
        // SPIR-V declares constants up front. Metal and HLSL emit them inline.
        // The interpreter is idle during emission. Reuse two cells per
        // expression in its existing arena. Row zero is the unused operand.
        [platform] var pass=platform>2;
        [] var digits="0123456789abcdef";
        [] var root=0;
        [pass] while (pass<2) {
            [platform] if (platform==2) { [mRaw,mSpvSection,pass] mRaw(mSpvSection(pass+1)); }
            [] var j=0;
            [j,nodeCount,f] while (j<nodeCount[f]) {
                [nodeExpr,order,f,j] root=nodeExpr[order[f*32+j]];
                [root] i=root;
                [count,i] while (count[i]) { [child,i] i=child[i*8]; }
                [i,root] while (i<=root) {
                    [mSpvPhase,op,i,count,platform,pass,val] var code=mSpvPhase(
                        op[i],count[i],platform,pass,val[i]);
                    [code] if (!code) {
                        [issue,loc,i,op,mShaderError,platform] return issue(loc[i],mShaderError(platform,1),op[i]);
                    }
                    [code] if (code!=1) {
                        [mSpvLeft,code,val,i,slot,nodeExpr,f,child] var a=mSpvLeft(
                            code,val[i],slot[i],nodeExpr[f*32,32],child[i*8]);
                        [count,child,i] var b=count[i]>=2 ? child[i*8+1] : 0;
                        [code,child,i] var c=code==169 ? child[i*8+2] : 0;
                        [flowMemory,mSpvRange,i,code,a,b,c] var resultType=mSpvRange(flowMemory[i*2,2],code,a,
                            flowMemory[code==43 ? 0 : a*2,2],flowMemory[b*2,2],flowMemory[c*2,2]);
                        [resultType] if (!resultType) {
                            [issue,loc,i,mShaderError,platform,code] return issue(loc[i],mShaderError(platform,code),"need unsigned operands and positive divisors");
                        }
                        [platform] if (platform>2) {
                            [mShaderLine,mShaderOpen,platform,code,mShaderHex,i,digits,a,b,c,resultType,mShaderOp,mPos,j,nodeCount,f,root] var line=mShaderLine(
                                mShaderOpen(platform,mPos[0],resultType),code,mShaderHex(i,digits),mShaderHex(a,digits),
                                mShaderHex(b,digits),mShaderHex(c,digits),mShaderOp(code),j+1==nodeCount[f] && i==root);
                            [mCString,line] mCString(line);
                            [mShaderEnd,mPos] mShaderEnd(mPos);
                        } else {
                            [mSpvWords,mWords,code,i,a,b,c,resultType] var nWords=mSpvWords(mWords[0,6],code,i,a,b,c,resultType);
                            [mRecord,nWords] mRecord(nWords);
                        }
                    }
                    [i] i=i+1;
                }
                [j] j=j+1;
            }
            [pass] pass=pass+1;
        }
        [platform] if (platform>2) { [mPos] return mPos[0]; }
        [mRaw,mSpvSection] mRaw(mSpvSection(3));
        [mEmit,mSpvIdPacket,root] mEmit(mSpvIdPacket(root,0));
        [mRaw,mSpvSection] mRaw(mSpvSection(4));
        [mPos] return mPos[0];
    }
    [summarize,f] summarize(f);
    [mInit,platform] mInit(platform);
    [spec,f] if (spec[f]) {
        [mApplication,f] mApplication(f);
    } else {
        [mProgram,f,self] mProgram(f,self);
    }
    [] i = 1;
    [i,nf] while (i<=nf[0]) {
        [reached,i] if (reached[i]) {
            [mFunction,i] mFunction(i);
        }
        [i] i = i+1;
    }
    [self] if (self) {
        [mNamed,mBss] mBss(mNamed("wipe_end",8));
    }
    [mLink] return mLink();
}
