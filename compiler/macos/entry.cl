// Host IDs 0 and 1 come from the Linux and Windows seeds. A compiler
// built on either host needs an explicit target. Only ID 2 is native.
intent MachineTarget(host:0..2,key:string) -> -1..2 {
    uses [];
    ensures result == (key=="macos-arm64" || (key=="" && host==2) ? 2 : -1);
}
fn mTarget implements MachineTarget {
    return [host,key] = key=="macos-arm64" || (key=="" && host==2) ? 2 : -1;
}

// LDR/STR use scaled frame offsets. The 64 writable cells sit directly
// below the saved FP/LR pair and the caller's 16-byte argument slots.
intent ArmLoad<i64>(j:0..63) -> 4181722016..4181786528 {
    uses [];
    ensures result == 4181722016 + 1024*j;
}
fn armLoad implements ArmLoad {
    return [j] = 4181722016 + 1024*j;
}

intent ArmStore<i64>(j:0..63) -> 4177527712..4177592224 {
    uses [];
    ensures result == 4177527712 + 1024*j;
}
fn armStore implements ArmStore {
    return [j] = 4177527712 + 1024*j;
}

// Load arguments i and j into X1 and X0 for the overlap test. The
// second byte of LDR X0,[FP,#8*slot] is 3+4*slot.
intent ArmPair(i:0..7,j:0..7,offsets:string) -> string {
    uses [];
    requires i<j && offsets=="03070b0f13171b1f";
    ensures result == "hex a0"+offsets[2*i:2*i+2]+"40f9 e10300aa a0"+offsets[2*j:2*j+2]+"40f9;";
}
fn armPair implements ArmPair {
    let left [i] = 2*i;
    let right [j] = 2*j;
    return [offsets,left,right] = "hex a0"+offsets[left:left+2]+"40f9 e10300aa a0"+offsets[right:right+2]+"40f9;";
}

// For two views, test end(X1)<=X0 first, then end(X0)>X1.
// Equality at either endpoint permits adjacent disjoint views.
intent ArmOverlap(first:0..1) -> string {
    uses [];
    ensures result == (first==1 ? "hex 420001ab 5f0000eb;" : "hex 420000ab 5f0001eb;b.hi fault:update-alias;");
}
fn armOverlap implements ArmOverlap {
    return [first] = first==1 ? "hex 420001ab 5f0000eb;" : "hex 420000ab 5f0001eb;b.hi fault:update-alias;";
}

// ADD SP,SP,#(16*n) encodes the immediate in bits 21:10. One
// 16-byte argument slot is released per input, preserving alignment.
// Each 13-byte record restores the stack for that arity. Only checked
// string expressions copy the result to their own storage.
intent ArmCallExit(n:0..8,copy:0..1,table:string) -> string {
    uses [];
    requires table=="hex ff430091;hex ff830091;hex ffc30091;hex ff030191;hex ff430191;hex ff830191;hex ffc30191;hex ff030291;";
    ensures result == (n==0 ? "" : table[n*13-13:n*13])+(copy==1 ? "bss3 4097;bl copy;" : "");
}
fn armCallExit implements ArmCallExit {
    let end [n] = 13*n;
    return [n,table,end,copy] = (n==0 ? "" : table[end-13:end])+(copy==0 ? "" : "bss3 4097;bl copy;");
}

// Save FP/LR and reserve 64 slots. Copy incoming arguments, in source
// order, to consecutive STR X0,[FP,#8*j] slots before running the body.
// Only raw procedures (signature zero) consume the depth budget.
// A text boundary (-1) saves the output mode after copying the arguments.
// Its streaming entry skips the MOVZ that selects the ordinary mode.
intent ArmFrame(signature:-1..1024,n:0..8) -> string {
    uses [];
    ensures result == (signature<0 ? "hex 0a0080d2;" : signature==0 ?
        "load0 depth;hex 1f0006f1;b.hs fault:call depth;hex 00040091;store0 depth;" : "") +
        "hex fd7bbfa9 ff0308d1 fd030091;" + (n==0 ? "" :
        n==1 ? "hex a00b41f9 a00300f9;" :
        n==2 ? "hex a01341f9 a00300f9;hex a00b41f9 a00700f9;" :
        n==3 ? "hex a01b41f9 a00300f9;hex a01341f9 a00700f9;hex a00b41f9 a00b00f9;" :
        n==4 ? "hex a02341f9 a00300f9;hex a01b41f9 a00700f9;hex a01341f9 a00b00f9;hex a00b41f9 a00f00f9;" :
        n==5 ? "hex a02b41f9 a00300f9;hex a02341f9 a00700f9;hex a01b41f9 a00b00f9;hex a01341f9 a00f00f9;hex a00b41f9 a01300f9;" :
        n==6 ? "hex a03341f9 a00300f9;hex a02b41f9 a00700f9;hex a02341f9 a00b00f9;hex a01b41f9 a00f00f9;hex a01341f9 a01300f9;hex a00b41f9 a01700f9;" :
        n==7 ? "hex a03b41f9 a00300f9;hex a03341f9 a00700f9;hex a02b41f9 a00b00f9;hex a02341f9 a00f00f9;hex a01b41f9 a01300f9;hex a01341f9 a01700f9;hex a00b41f9 a01b00f9;" :
        "hex a04341f9 a00300f9;hex a03b41f9 a00700f9;hex a03341f9 a00b00f9;hex a02b41f9 a00f00f9;hex a02341f9 a01300f9;hex a01b41f9 a01700f9;hex a01341f9 a01b00f9;hex a00b41f9 a01f00f9;") +
        (signature<0 ? "hex ea0f1ff8;" : "");
}
fn armFrame implements ArmFrame {
    let guard [signature] = signature<0 ? "hex 0a0080d2;" : signature==0 ?
        "load0 depth;hex 1f0006f1;b.hs fault:call depth;hex 00040091;store0 depth;" : "";
    // The last argument is at FP+528. LDR moves down by 16 bytes per
    // pair while STR advances from FP in eight-byte steps.
    let copies [n] =
        n==8 ? "hex a04341f9 a00300f9;hex a03b41f9 a00700f9;hex a03341f9 a00b00f9;hex a02b41f9 a00f00f9;hex a02341f9 a01300f9;hex a01b41f9 a01700f9;hex a01341f9 a01b00f9;hex a00b41f9 a01f00f9;" :
        n==7 ? "hex a03b41f9 a00300f9;hex a03341f9 a00700f9;hex a02b41f9 a00b00f9;hex a02341f9 a00f00f9;hex a01b41f9 a01300f9;hex a01341f9 a01700f9;hex a00b41f9 a01b00f9;" :
        n==6 ? "hex a03341f9 a00300f9;hex a02b41f9 a00700f9;hex a02341f9 a00b00f9;hex a01b41f9 a00f00f9;hex a01341f9 a01300f9;hex a00b41f9 a01700f9;" :
        n==5 ? "hex a02b41f9 a00300f9;hex a02341f9 a00700f9;hex a01b41f9 a00b00f9;hex a01341f9 a00f00f9;hex a00b41f9 a01300f9;" :
        n==4 ? "hex a02341f9 a00300f9;hex a01b41f9 a00700f9;hex a01341f9 a00b00f9;hex a00b41f9 a00f00f9;" :
        n==3 ? "hex a01b41f9 a00300f9;hex a01341f9 a00700f9;hex a00b41f9 a00b00f9;" :
        n==2 ? "hex a01341f9 a00300f9;hex a00b41f9 a00700f9;" :
        n==1 ? "hex a00b41f9 a00300f9;" :
        "";
    return [signature,guard,copies] = guard+"hex fd7bbfa9 ff0308d1 fd030091;"+copies+(signature<0 ? "hex ea0f1ff8;" : "");
}

// Restore SP, FP and LR and return with X0 unchanged.
intent ArmEpilogue() -> string {
    uses [];
    ensures result == "hex bf030891 fd7bc1a8 c0035fd6;";
}
fn armEpilogue implements ArmEpilogue {
    return [] = "hex bf030891 fd7bc1a8 c0035fd6;";
}

// A raw return must restore the depth counter before the epilogue.
// A text boundary instead pops and tests the output mode. ADD and LDP
// preserve the flags for its tail branch to streaming or interning.
intent ArmReturn(mode:0..2) -> string {
    uses [ArmEpilogue];
    ensures result == (mode==0 ? "hex bf030891 fd7bc1a8 c0035fd6;" :
        mode==1 ? "load1 depth;hex 210400d1;store1 depth;hex bf030891 fd7bc1a8 c0035fd6;" :
        "hex e10741f8 3f0001ea bf030891 fd7bc1a8;b.ne stream;b cstr;");
}
fn armReturn implements ArmReturn {
    return [mode,armEpilogue] = mode==2 ? "hex e10741f8 3f0001ea bf030891 fd7bc1a8;b.ne stream;b cstr;" :
        (mode==1 ? "load1 depth;hex 210400d1;store1 depth;" : "")+armEpilogue();
}

// Each changed array contributes a leading space and up to 20
// decimal bytes per element. The parser leaves unused write counts
// at zero. mApplication reserves a separate byte for the newline.
// Each update count lies in 0..16. Rounding it up to a multiple
// of 16 and dividing by 16 counts a changed array exactly once.
intent ArmCapacity(resultUnit:string,widths[8]:0..1024,writes[8]:0..16) -> 20..176128 {
    uses [];
    ensures result == (resultUnit=="$string" ? 4096 : 20) + 21*(
        (writes[0]+15)/16*widths[0] +
        (writes[1]+15)/16*widths[1] +
        (writes[2]+15)/16*widths[2] +
        (writes[3]+15)/16*widths[3] +
        (writes[4]+15)/16*widths[4] +
        (writes[5]+15)/16*widths[5] +
        (writes[6]+15)/16*widths[6] +
        (writes[7]+15)/16*widths[7]);
}
fn armCapacity implements ArmCapacity {
    return [resultUnit,widths,writes] = (resultUnit=="$string" ? 4096 : 20) + 21*(
        (writes[0]+15)/16*widths[0] +
        (writes[1]+15)/16*widths[1] +
        (writes[2]+15)/16*widths[2] +
        (writes[3]+15)/16*widths[3] +
        (writes[4]+15)/16*widths[4] +
        (writes[5]+15)/16*widths[5] +
        (writes[6]+15)/16*widths[6] +
        (writes[7]+15)/16*widths[7]);
}

// DeclareWidth caps all views of an owner at 1024 cells. With
// seven remaining scalars and argv[0], argc cannot exceed 1032.
// Advance argv into X19 and load the expected count with MOVZ X1.
intent ArmHeader(n:1..1032,digits:string) -> string {
    uses [];
    requires digits=="0123456789abcdef";
    ensures result == "hex e003002a 33200091 " + digits[n%8*2:n%8*2+1] + "1" +
        digits[n/128:n/128+1] + digits[n/8%16:n/8%16+1] +
        "80d2;hex 1f0001eb;b.ne bad;hex fd7bbfa9 ff0308d1 fd030091;";
}
fn armHeader implements ArmHeader {
    let lowDigit [n] = 2*(n%8);
    let middleDigit [n] = n/8%16;
    let highDigit [n] = n/128;
    return [lowDigit,middleDigit,highDigit,digits] = "hex e003002a 33200091 " + digits[lowDigit:lowDigit+1] + "1" +
        digits[highDigit:highDigit+1] + digits[middleDigit:middleDigit+1] +
        "80d2;hex 1f0001eb;b.ne bad;hex fd7bbfa9 ff0308d1 fd030091;";
}

// X22 is the write cursor. Add the capacity to its base to set the
// exclusive limit in X23 before appending the scalar result.
intent ArmAppend(resultUnit:string) -> string {
    uses [];
    ensures result == (resultUnit=="$string" ? "hex f702168b;bl io_string;" :
        "hex f702168b;bl io_decimal;");
}
fn armAppend implements ArmAppend {
    return [resultUnit] = "hex f702168b;bl " + (resultUnit=="$string" ? "io_string;" : "io_decimal;");
}

// X10 walks eight-byte cells, X11 writes bytes and X12 counts down.
// A full bank first sets X12 to 1 MiB. The tail already has its count.
// The final B.NE jumps back three instructions to LDR, skipping MOVZ.
intent ArmPack(fullBank:0..1) -> string {
    uses [];
    ensures result == (fullBank==1 ? "0c02a0d2 438540f8 63150038 8c0500f1 a1ffff54" :
        "438540f8 63150038 8c0500f1 a1ffff54");
}
fn armPack implements ArmPack {
    let setup [fullBank] = fullBank==1 ? "0c02a0d2 " : "";
    return [setup] = setup+"438540f8 63150038 8c0500f1 a1ffff54";
}

// Before allocating the output buffer, use a nonnegative count for
// numeric input (zero denotes a scalar). Negate an updated array's
// width for output. The two remaining codes mean text input and skip.
intent ArmTransferMode(capacity:0..176128,writes:0..16,unitName:string,w:0..1024) -> -1026..1024 {
    uses [];
    requires writes==0 || w>0;
    ensures result == (capacity==0 ? (unitName=="$string" ? -1025 : w) :
        writes==0 ? -1026 : -w);
}
fn armTransferMode implements ArmTransferMode {
    return [capacity,writes,unitName,w] = capacity==0 ? (unitName=="$string" ? -1025 : w) :
        writes==0 ? -1026 : -w;
}

// Each frame slot has one input pass and at most one output pass. Use
// the argument index as a unique local label in each direction. The
// second half of table gives the second byte of LDR/STR X0,[FP,#8*j].
// Only input saves the allocated pointer before loading it into X20.
// MOVZ X21,#w encodes the count in bits 20:5.
intent ArmTransfer(j:0..7,mode:-1026..1024,table:string) -> string {
    uses [];
    requires table=="0123456789abcdef03070b0f13171b1f";
    ensures result == (mode== -1026 ? "" : mode== -1025 ? "hex 608640f8;bss3 4097;bl copy;" :
        mode==0 ? "hex 608640f8;bl io_integer;" :
        "hex a0"+table[16+2*j:18+2*j]+(mode>0 ? "00f9 a0"+table[16+2*j:18+2*j] : "")+
        "40f9 f40300aa "+
            table[(mode>0 ? mode : -mode)%8*2+1:(mode>0 ? mode : -mode)%8*2+1+1]+"5"+
            table[(mode>0 ? mode : -mode)/128:(mode>0 ? mode : -mode)/128+1]+
            table[(mode>0 ? mode : -mode)/8%16:(mode>0 ? mode : -mode)/8%16+1]+"80d2;"+
        (mode>0 ? "label read_"+table[j:j+1]+";hex 608640f8;bl io_integer;" :
            "label write_"+table[j:j+1]+";hex df0217eb;b.hs bad;hex 01048052 c1160038 800240f9;bl io_decimal;"+
            "hex 94220091 b50600f1;b.ne write_"+table[j:j+1]+";"));
}
fn armTransfer implements ArmTransfer {
    let w [mode] = mode>0 ? mode : -mode;
    let id [table,j] = table[j:j+1];
    let offset [table,j] = table[16+2*j:18+2*j];
    let lowDigit [w] = w%8*2+1;
    let highDigit [w] = w/128;
    let middleDigit [w] = w/8%16;
    let loopSetup [mode,offset,lowDigit,highDigit,middleDigit,table] =
        "hex a0"+offset+(mode>0 ? "00f9 a0"+offset : "")+"40f9 f40300aa "+
        table[lowDigit:lowDigit+1]+"5"+table[highDigit:highDigit+1]+table[middleDigit:middleDigit+1]+"80d2;";
    return [mode,loopSetup,id] = mode== -1026 ? "" :
        mode== -1025 ? "hex 608640f8;bss3 4097;bl copy;" :
        mode==0 ? "hex 608640f8;bl io_integer;" :
        loopSetup+(mode>0 ? "label read_"+id+";hex 608640f8;bl io_integer;" :
            "label write_"+id+";hex df0217eb;b.hs bad;hex 01048052 c1160038 800240f9;bl io_decimal;"+
            "hex 94220091 b50600f1;b.ne write_"+id+";");
}

// Store a scalar in its local slot or a validated number in the array
// cell. Only the array path advances X20 and decrements X21.
intent ArmStoreInput(j:0..7,mode:-1026..1024,table:string) -> string {
    uses [];
    requires table=="0123456789abcdef03070b0f13171b1f";
    ensures result == (mode!= -1025 && mode<0 ? "" :
        (mode>=0 ? "hex 1f0001eb;b.gt bad;" : "") +
        (mode<=0 ? "hex a0"+table[16+2*j:18+2*j]+"00f9;" :
            "hex 800200f9 94220091 b50600f1;b.ne read_"+table[j:j+1]+";"));
}
fn armStoreInput implements ArmStoreInput {
    let index [j] = 16+2*j;
    let check [mode] = mode>=0 ? "hex 1f0001eb;b.gt bad;" : "";
    return [j,mode,table,index,check] = mode!= -1025 && mode<0 ? "" : check+
        (mode<=0 ? "hex a0"+table[index:index+2]+"00f9;" :
            "hex 800200f9 94220091 b50600f1;b.ne read_"+table[j:j+1]+";");
}

// Only --self can publish an image. X0 holds a status in 0..2 or the
// signed image size. X20 preserves that size across open and write.
// In session mode, a successful write resumes the compiler's input loop.
intent ArmPublish(interactive:0..1) -> string {
    uses [ArmPack];
    ensures result ==
        "hex 1f0800f1;b.ls publish_done;hex 1f0048f1;b.hi bad;" +
        (interactive==1 ? "bss published_bytes;store0 published_bytes;" : "") +
        "hex f40300aa;addr10@ mImage;hex eb030aaa ec0300aa 1f0044f1;b.ls publish_tail;hex 0c02a0d2 438540f8 63150038 8c0500f1 a1ffff54;addr10@ mImage2;hex 8c0244d1;label publish_tail;hex 438540f8 63150038 8c0500f1 a1ffff54;load0@ mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;hex 214081d2 a23d80d2 b00080d2 011000d4;b.hs publish_failed;hex f50300aa;addr1@ mImage;hex e20314aa;bl sys_write;hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" +
        (interactive==1 ? "b publish_done;" : "b sys_exit;") +
        "label publish_failed;lit0 cannot write output, use a new file name\n;b panic;label publish_stdout;addr1@ mImage;hex e20314aa 200080d2;bl sys_write;hex 000080d2;label publish_done;" +
        (interactive==1 ? "hex 1f0000ea;b.ne proof_exit;load1@ incremental;hex 3f0001ea;b.ne proof_wait;label proof_exit;" : "");
}
fn armPublish implements ArmPublish {
    let setup [interactive] = interactive==1 ? "bss published_bytes;store0 published_bytes;" : "";
    let resume [interactive] = interactive==1 ? "b publish_done;" : "b sys_exit;";
    let retry [interactive] = interactive==1 ?
        "hex 1f0000ea;b.ne proof_exit;load1@ incremental;hex 3f0001ea;b.ne proof_wait;label proof_exit;" : "";
    return [setup,armPack,resume,retry] =
        "hex 1f0800f1;b.ls publish_done;hex 1f0048f1;b.hi bad;" + setup +
        // Keep X10 as the read cursor and X11 as the packed output cursor.
        "hex f40300aa;addr10@ mImage;hex eb030aaa ec0300aa 1f0044f1;b.ls publish_tail;hex " + armPack(1) + ";addr10@ mImage2;hex 8c0244d1;label publish_tail;hex " + armPack(0) + ";" +
        // Darwin open(path, O_WRONLY | O_CREAT | O_EXCL, 0755).
        "load0@ mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;hex 214081d2 a23d80d2 b00080d2 011000d4;b.hs publish_failed;hex f50300aa;addr1@ mImage;hex e20314aa;bl sys_write;" +
        // Close the descriptor before accepting another request.
        "hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" + resume +
        "label publish_failed;lit0 cannot write output, use a new file name\n;b panic;label publish_stdout;addr1@ mImage;hex e20314aa 200080d2;bl sys_write;hex 000080d2;label publish_done;" + retry;
}

// The longest registered runtime name is cacheCommit (eleven bytes).
// With several arguments, pop the last one first. A single argument
// is already in X0. Each LDR consumes one 16-byte stack slot.
intent MacBuiltin(name:string,n:0..4) -> string {
    uses [];
    requires #name<=11;
    ensures result == (n<=1 ? "" : n==2 ? "hex e10741f8 e00741f8;" :
        n==3 ? "hex e20741f8 e10741f8 e00741f8;" : "hex e30741f8 e20741f8 e10741f8 e00741f8;") + "bl rt_"+name+";";
}
fn macBuiltin implements MacBuiltin {
    let extra [n] = n==4 ? "e30741f8 e20741f8 " : n==3 ? "e20741f8 " : "";
    let restoreArgs [n,extra] = n<2 ? "" : "hex "+extra+"e10741f8 e00741f8;";
    return [restoreArgs,name] = restoreArgs+"bl rt_"+name+";";
}

// If a precondition is present, test X0 before pushing arguments.
// A failure terminates a command (131072) or reports a precondition
// fault to a raw caller (131073). Each 22-byte record then loads
// a frame cell into X0 and pushes one 16-byte stack slot.
intent ArmArguments(n:0..8,test:0..131071,mode:131072..131073,table:string) -> string {
    uses [];
    requires table=="hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;hex a01340f9 e00f1ff8;hex a01740f9 e00f1ff8;hex a01b40f9 e00f1ff8;hex a01f40f9 e00f1ff8;";
    ensures result == (test==0 ? "" : mode==131072 ? "hex 1f0000ea;b.eq bad;" : "hex 1f0000ea;b.eq fault:precondition;")+
        table[0:n*22];
}
fn armArguments implements ArmArguments {
    let fault [mode] = mode==131072 ? "bad" : "fault:precondition";
    let guard [test,fault] = test==0 ? "" : "hex 1f0000ea;b.eq "+fault+";";
    return [guard,n,table] = guard+table[0:22*n];
}

// Branch on signed comparisons. Preserve the caller's diagnostic.
intent ArmLimit(fault:string,minimum:0..1) -> string {
    uses [];
    requires fault=="bad" || fault=="fault:argument-range";
    ensures result == (minimum==1 ? (fault=="bad" ? "hex 1f0001eb;b.lt bad;" :
        "hex 1f0001eb;b.lt fault:argument-range;") :
        (fault=="bad" ? "hex 1f0001eb;b.gt bad;" : "hex 1f0001eb;b.gt fault:argument-range;"));
}
fn armLimit implements ArmLimit {
    return [minimum,fault] = "hex 1f0001eb;" + (minimum==1 ? "b.lt " : "b.gt ")+fault+";";
}

buffer mHost[1];
buffer mOutput[1];
buffer mFlags[9];
buffer mNextOutput[1];

unverified proc mApplication(f,n,start,resultUnit) uses [mStream,mPatch,armHeader,entryOffset,extent,parameterRow,mNext,armTransfer,armStoreInput,updateCount,paramUnit,armTransferMode,lower,upper,armLimit,mExpr,armCapacity,armAppend,armCommandRuntime] {
    [mStream,armHeader,entryOffset,n,extent,parameterRow,start]
        mStream(armHeader(entryOffset(1,n,extent[parameterRow(start),8]),"0123456789abcdef"));
    [] var j = 0;
    // Zero marks the input pass. After the call, armCapacity returns at
    // least 20 and the second pass visits the same arguments for output.
    [] var capacity = 0;
    [capacity,j,n] while (!capacity || j<n) {
        [j,n] if (j==n) {
            [mExpr,f] mExpr(f,131072);
            [armCapacity,resultUnit,extent,parameterRow,start,updateCount] capacity =
                armCapacity(resultUnit,extent[parameterRow(start),8],updateCount[start,8]);
            [mPatch,capacity] mPatch(mPatch("io_buffer",-1-capacity),54); // adrp/add x22
            [mPatch,capacity] mPatch(capacity,151);
            [mStream,armAppend,resultUnit] mStream(armAppend(resultUnit));
            [] j = 0;
        } else {
            [start,j] var p = start+j;
            [armTransferMode,capacity,updateCount,p,paramUnit,extent,parameterRow] var mode =
                armTransferMode(capacity,updateCount[p],paramUnit[p],extent[parameterRow(p)]);
            [mode] if (mode>0) {
                [mPatch,mNext,mode] mPatch(mPatch(mNext[0],-8*mode),32);
            }
            [mStream,armTransfer,j,mode]
                mStream(armTransfer(j,mode,"0123456789abcdef03070b0f13171b1f"));
            [mode] if (mode>=0) {
                [mPatch,lower,p] mPatch(lower[p],129);
                [mStream,armLimit] mStream(armLimit("bad",1));
                [mPatch,upper,p] mPatch(upper[p],129);
            }
            [mStream,armStoreInput,j,mode]
                mStream(armStoreInput(j,mode,"0123456789abcdef03070b0f13171b1f"));
            [j] j = j+1;
        }
    }
    [mStream,armCommandRuntime] return mStream(armCommandRuntime());
}

// A raw caller checks the physical extent of every view. Reject overlaps
// involving a writer before reading elements or evaluating a precondition.
unverified proc mBoundary(f,s) uses [armPair,armOverlap,mStream,armReturn,mPatch,armLimit,outUnit,mFresh,mNext,armFrame,arity,extent,parameterRow,updateCount,armLoad,armStore,lower,upper,paramUnit,mExpr] {
    [s] var start = 8*s;
    [arity,f] var n = arity[f];
    [outUnit,s] var isText = outUnit[s]=="$string";
    [isText] if (isText) {
        [mPatch,f] mPatch(69000+f,-1);
        // MOV X10,#1 then B +8 skips the ordinary mode's single MOVZ.
        [mStream] mStream("hex 2a0080d2 02000014;");
    }
    [mPatch,f] mPatch(67000+f,-1);
    [mStream,armFrame,isText,n] mStream(armFrame(isText ? -1 : 1,n));
    [] var j = 0;
    [j,n] while (j<n) {
        [start,j] var p = start+j;
        [extent,parameterRow,p] var w = extent[parameterRow(p)];
        [] var i = 0;
        [w,i,j] while (w && i<j) {
            [start,i] var q = start+i;
            [extent,parameterRow,q] var other = extent[parameterRow(q)];
            [other,updateCount,p,q] if (other && (updateCount[p] || updateCount[q])) {
                [mFresh,mNext] var apart = mFresh(mNext);
                [mStream,armPair,i,j] mStream(armPair(i,j,"03070b0f13171b1f"));
                [mPatch,other] mPatch(8*other,130);
                [mStream,armOverlap] mStream(armOverlap(1)); // adds x2,x2,x1; cmp x2,x0
                [mPatch,apart] mPatch(apart,9);
                [mPatch,w] mPatch(8*w,130);
                [mStream,armOverlap] mStream(armOverlap(0)); // adds x2,x2,x0; cmp x2,x1
                [mPatch,apart] mPatch(apart,-1);
            }
            [i] i = i+1;
        }
        [j] j = j+1;
    }
    [] j = 0;
    [j,n] while (j<n) {
        [start,j] var key = start+j;
        [extent,parameterRow,key] var width = extent[parameterRow(key)];
        [mPatch,armLoad,j] mPatch(armLoad(j),127);
        [paramUnit,key] if (paramUnit[key]=="$string") {
            [mStream] mStream("bl ptr;hex 3f0440f1;b.hi fault:string-length;");
            [mPatch,armStore,j] mPatch(armStore(j),127);
        } else {
            [] var again = 0;
            [width] if (width) {
                [mStream] mStream("hex e60300aa;"); // mov x6,x0
                [mPatch,width] mPatch(width,135);
                [mFresh,mNext] again = mFresh(mNext);
                [mPatch,again] mPatch(again,-1);
                [mStream] mStream("hex c08440f8;"); // ldr x0,[x6],#8
            }
            [mPatch,lower,key] mPatch(lower[key],129);
            [mStream,armLimit] mStream(armLimit("fault:argument-range",1));
            [mPatch,upper,key] mPatch(upper[key],129);
            [mStream,armLimit] mStream(armLimit("fault:argument-range",0));
            [width] if (width) {
                [mStream] mStream("hex e70400f1;"); // subs x7,x7,#1
                [mPatch,again] mPatch(again,1);
            }
        }
        [j] j = j+1;
    }
    [mExpr,f] mExpr(f,131073);
    [mStream,armReturn,isText] return mStream(armReturn(2*isText));
}

unverified proc mProgram(f,self) uses [mBase,fnName,size,bufIndex,failAt,mSessionMode,mStream,armSession,nb,listedMode,mPatch,armPublish,armSystemRuntime,armInputRuntime,armOutputRuntime,pureCount,reached,boundaryUse,mBoundary,spec] {
    [] var interactive = 0;
    [self] if (self) {
        [mBase,fnName,f,size,bufIndex] if (!mBase(fnName[f]=="machine",size[bufIndex["mImage"]],size[bufIndex["mImage2"]],size[bufIndex["mHost"]],size[bufIndex["mOutput"]])) {
            [failAt] return failAt(0,"macos-arm64","invalid self interface");
        }
        [mSessionMode,size,bufIndex] interactive = mSessionMode(size[bufIndex["mNextOutput"]],size[bufIndex["currentFn"]],size[bufIndex["pureCount"]],size[bufIndex["proofHits"]],size[bufIndex["incremental"]]);
        [interactive] if (interactive<0) {
            [failAt] return failAt(0,"macos-arm64","invalid self session interface");
        }
    }
    // Buffer reservations below emit no text. The host store can
    // therefore use a forward reference to the same zero-fill region.
    [mStream,armSession,interactive,self] mStream(armSession(interactive,self));
    [] var b = 1;
    [b,nb] while (b<=nb[0]) {
        [listedMode,b] if (listedMode[b]) {
            [b,mPatch,size] mPatch(71000+b,size[b]*-8);
        }
        [b] b = b+1;
    }
    [mPatch,f] mPatch(65536+f,15);
    [self] if (self) { [mStream,armPublish,interactive] mStream(armPublish(interactive)); }
    [mStream,armSystemRuntime,interactive] mStream(armSystemRuntime(interactive));
    [mStream,armInputRuntime] mStream(armInputRuntime());
    [mStream,armOutputRuntime] mStream(armOutputRuntime());
    [] var i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [reached,i,boundaryUse] if (reached[i] && boundaryUse[i]) {
            [mBoundary,i,spec] mBoundary(i,spec[i]);
        }
        [i] i = i+1;
    }
    [] return 0;
}
