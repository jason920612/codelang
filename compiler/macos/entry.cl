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
intent ArmDrop<i64>(n:1..8) -> 2432713727..2432828415 {
    uses [];
    ensures result == 2432697343 + 1024*(16*n);
}
fn armDrop implements ArmDrop {
    return [n] = 2432697343 + 16384*n;
}

// Save FP/LR and reserve 64 slots. Copy incoming arguments, in source
// order, to consecutive STR X0,[FP,#8*j] slots before running the body.
// Only raw procedures (signature zero) consume the depth budget.
intent ArmFrame(signature:0..1024,n:0..8) -> string {
    uses [];
    ensures result == (signature==0 ?
        "load0 depth;hex 1f0006f1;b.hs fault:call depth;hex 00040091;store0 depth;" : "") +
        "hex fd7bbfa9 ff0308d1 fd030091;" + (n==0 ? "" :
        n==1 ? "hex a00b41f9 a00300f9;" :
        n==2 ? "hex a01341f9 a00300f9;hex a00b41f9 a00700f9;" :
        n==3 ? "hex a01b41f9 a00300f9;hex a01341f9 a00700f9;hex a00b41f9 a00b00f9;" :
        n==4 ? "hex a02341f9 a00300f9;hex a01b41f9 a00700f9;hex a01341f9 a00b00f9;hex a00b41f9 a00f00f9;" :
        n==5 ? "hex a02b41f9 a00300f9;hex a02341f9 a00700f9;hex a01b41f9 a00b00f9;hex a01341f9 a00f00f9;hex a00b41f9 a01300f9;" :
        n==6 ? "hex a03341f9 a00300f9;hex a02b41f9 a00700f9;hex a02341f9 a00b00f9;hex a01b41f9 a00f00f9;hex a01341f9 a01300f9;hex a00b41f9 a01700f9;" :
        n==7 ? "hex a03b41f9 a00300f9;hex a03341f9 a00700f9;hex a02b41f9 a00b00f9;hex a02341f9 a00f00f9;hex a01b41f9 a01300f9;hex a01341f9 a01700f9;hex a00b41f9 a01b00f9;" :
        "hex a04341f9 a00300f9;hex a03b41f9 a00700f9;hex a03341f9 a00b00f9;hex a02b41f9 a00f00f9;hex a02341f9 a01300f9;hex a01b41f9 a01700f9;hex a01341f9 a01b00f9;hex a00b41f9 a01f00f9;");
}
fn armFrame implements ArmFrame {
    let guard [signature] = signature==0 ?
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
    return [guard,copies] = guard+"hex fd7bbfa9 ff0308d1 fd030091;"+copies;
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

// argc includes argv[0] and at most 8 * 1024 cells. Set X19 to
// argv+8 and materialize the expected argc in X1 via a single MOVZ.
// Its four varying hex digits encode the immediate at bits 20:5.
intent ArmHeader(n:1..8193,digits:string) -> string {
    uses [];
    requires digits=="0123456789abcdef";
    ensures result == "hex e003002a 33200091 " + digits[n%8*2:n%8*2+1] + "1" +
        digits[n/128%16:n/128%16+1] + digits[n/8%16:n/8%16+1] +
        "8" + digits[n/2048:n/2048+1] + "d2;hex 1f0001eb;b.ne bad;hex fd7bbfa9 ff0308d1 fd030091;";
}
fn armHeader implements ArmHeader {
    let lowDigit [n] = 2*(n%8);
    let middleDigit [n] = n/8%16;
    let highDigit [n] = n/128%16;
    let topDigit [n] = n/2048;
    return [lowDigit,middleDigit,highDigit,topDigit,digits] = "hex e003002a 33200091 " + digits[lowDigit:lowDigit+1] + "1" +
        digits[highDigit:highDigit+1] + digits[middleDigit:middleDigit+1] +
        "8" + digits[topDigit:topDigit+1] + "d2;hex 1f0001eb;b.ne bad;hex fd7bbfa9 ff0308d1 fd030091;";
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

// Each frame slot has one input pass and at most one output pass. Use
// the argument index as a unique local label in each direction. The
// second half of table gives the second byte of LDR/STR X0,[FP,#8*j].
// Only input saves the allocated pointer before loading it into X20.
// MOVZ X21,#w encodes the count in bits 20:5.
intent ArmTransfer(j:0..7,w:0..1024,unitName:string,reading:0..1,table:string) -> string {
    uses [];
    requires table=="0123456789abcdef03070b0f13171b1f" && (reading==1 || w>0);
    ensures result == (w==0 ? (unitName=="$string" ? "hex 608640f8;bss3 4097;bl copy;" :
        "hex 608640f8;bl io_integer;") :
        "hex a0"+table[16+2*j:16+2*j+2]+(reading==1 ? "00f9 a0"+table[16+2*j:16+2*j+2] : "")+
        "40f9 f40300aa "+table[w%8*2+1:w%8*2+1+1]+"5"+table[w/128:w/128+1]+table[w/8%16:w/8%16+1]+"80d2;"+
        (reading==1 ? "label read_"+table[j:j+1]+";hex 608640f8;bl io_integer;" :
            "label write_"+table[j:j+1]+";hex df0217eb;b.hs bad;hex 01048052 c1160038 800240f9;bl io_decimal;"+
            "hex 94220091 b50600f1;b.ne write_"+table[j:j+1]+";"));
}
fn armTransfer implements ArmTransfer {
    let id [table,j] = table[j:j+1];
    let offset [table,j] = table[16+2*j:16+2*j+2];
    let lowDigit [w] = w%8*2+1;
    let highDigit [w] = w/128;
    let middleDigit [w] = w/8%16;
    let loopSetup [reading,offset,lowDigit,highDigit,middleDigit,table] =
        "hex a0"+offset+(reading==1 ? "00f9 a0"+offset : "")+"40f9 f40300aa "+
        table[lowDigit:lowDigit+1]+"5"+table[highDigit:highDigit+1]+table[middleDigit:middleDigit+1]+"80d2;";
    return [w,unitName,loopSetup,reading,id] = w==0 ?
        (unitName=="$string" ? "hex 608640f8;bss3 4097;bl copy;" : "hex 608640f8;bl io_integer;") :
        loopSetup+(reading==1 ? "label read_"+id+";hex 608640f8;bl io_integer;" :
            "label write_"+id+";hex df0217eb;b.hs bad;hex 01048052 c1160038 800240f9;bl io_decimal;"+
            "hex 94220091 b50600f1;b.ne write_"+id+";");
}

// Store a scalar in its local slot or a validated number in the array
// cell. Only the array path advances X20 and decrements X21.
intent ArmStoreInput(j:0..7,w:0..1024,table:string) -> string {
    uses [];
    requires table=="0123456789abcdef03070b0f13171b1f";
    ensures result == (w==0 ? "hex a0"+table[16+2*j:16+2*j+2]+"00f9;" :
        "hex 800200f9 94220091 b50600f1;b.ne read_"+table[j:j+1]+";");
}
fn armStoreInput implements ArmStoreInput {
    let index [j] = 16+2*j;
    return [j,w,table,index] = w==0 ? "hex a0"+table[index:index+2]+"00f9;" :
        "hex 800200f9 94220091 b50600f1;b.ne read_"+table[j:j+1]+";";
}

// Only --self can publish an image. X0 holds a status in 0..2 or the
// signed image size. X20 preserves that size across open and write.
// In session mode, a successful write resumes the compiler's input loop.
intent ArmPublish(interactive:0..1) -> string {
    uses [ArmPack];
    ensures result ==
        "hex 1f0800f1;b.ls publish_done;hex 1f0048f1;b.hi bad;" +
        (interactive==1 ? "bss published_bytes;store0 published_bytes;" : "") +
        "hex f40300aa;addr10@ mImage;hex eb030aaa ec0300aa 1f0044f1;b.ls publish_tail;" +
        "hex 0c02a0d2 438540f8 63150038 8c0500f1 a1ffff54;addr10@ mImage2;hex 8c0244d1;label publish_tail;hex 438540f8 63150038 8c0500f1 a1ffff54;" +
        "load0@ mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;hex 214081d2 a23d80d2 b00080d2 011000d4;" +
        "b.hs publish_failed;hex f50300aa;addr1@ mImage;hex e20314aa;bl sys_write;hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" +
        (interactive==1 ? "b publish_done;" : "b sys_exit;") +
        "label publish_failed;lit0 cannot write output, use a new file name\n;b panic;" +
        "label publish_stdout;addr1@ mImage;hex e20314aa 200080d2;bl sys_write;hex 000080d2;label publish_done;" +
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
        "hex f40300aa;addr10@ mImage;hex eb030aaa ec0300aa 1f0044f1;b.ls publish_tail;" +
        "hex " + armPack(1) + ";addr10@ mImage2;hex 8c0244d1;label publish_tail;hex " + armPack(0) + ";" +
        // Darwin open(path, O_WRONLY | O_CREAT | O_EXCL, 0755).
        "load0@ mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;hex 214081d2 a23d80d2 b00080d2 011000d4;b.hs publish_failed;hex f50300aa;addr1@ mImage;hex e20314aa;bl sys_write;" +
        // Close the descriptor before accepting another request.
        "hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" + resume +
        "label publish_failed;lit0 cannot write output, use a new file name\n;b panic;label publish_stdout;addr1@ mImage;hex e20314aa 200080d2;bl sys_write;hex 000080d2;" +
        "label publish_done;" + retry;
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

// Each argument loads a fixed local cell into X0 and pushes one
// 16-byte stack slot. Select exactly the prefix for the call arity.
intent ArmArguments(n:0..8) -> string {
    uses [];
    ensures result == (n==0 ? "" :
        n==1 ? "hex a00340f9 e00f1ff8;" :
        n==2 ? "hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;" :
        n==3 ? "hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;" :
        n==4 ? "hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;" :
        n==5 ? "hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;hex a01340f9 e00f1ff8;" :
        n==6 ? "hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;hex a01340f9 e00f1ff8;hex a01740f9 e00f1ff8;" :
        n==7 ? "hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;hex a01340f9 e00f1ff8;hex a01740f9 e00f1ff8;hex a01b40f9 e00f1ff8;" :
        "hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;hex a01340f9 e00f1ff8;hex a01740f9 e00f1ff8;hex a01b40f9 e00f1ff8;hex a01f40f9 e00f1ff8;");
}
fn armArguments implements ArmArguments {
    return [n] =
        (n>=1 ? "hex a00340f9 e00f1ff8;" : "") +
        (n>=2 ? "hex a00740f9 e00f1ff8;" : "") +
        (n>=3 ? "hex a00b40f9 e00f1ff8;" : "") +
        (n>=4 ? "hex a00f40f9 e00f1ff8;" : "") +
        (n>=5 ? "hex a01340f9 e00f1ff8;" : "") +
        (n>=6 ? "hex a01740f9 e00f1ff8;" : "") +
        (n>=7 ? "hex a01b40f9 e00f1ff8;" : "") +
        (n>=8 ? "hex a01f40f9 e00f1ff8;" : "");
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

// TST X0,X0 tests the precondition. A failed check terminates the
// command or reports the raw caller's precondition fault.
intent ArmPrecondition(fault:string) -> string {
    uses [];
    requires fault=="bad" || fault=="fault:precondition";
    ensures result == (fault=="bad" ? "hex 1f0000ea;b.eq bad;" : "hex 1f0000ea;b.eq fault:precondition;");
}
fn armPrecondition implements ArmPrecondition {
    return [fault] = "hex 1f0000ea;b.eq "+fault+";";
}

buffer mHost[1];
buffer mOutput[1];
buffer mFlags[9];
buffer mNextOutput[1];

// Register 0 holds the candidate. Use signed comparisons up to the i64 endpoints.
unverified proc mGuard(p,fault) uses [mImm,lower,mStream,armLimit,upper] {
    [mImm,lower,p] mImm(1,lower[p]);
    [mStream,armLimit,fault] mStream(armLimit(fault,1));
    [mImm,upper,p] mImm(1,upper[p]);
    [mStream,armLimit,fault] return mStream(armLimit(fault,0));
}

unverified proc mCheckedCall(f,fault) uses [spec,pre,mExpr,mStream,armPrecondition,arity,armArguments,mRel,mImm,armDrop] {
    [pre,spec,f] var test = pre[spec[f]];
    [test] if (test) {
        [mExpr,f,test] mExpr(f,test);
        [mStream,armPrecondition,fault] mStream(armPrecondition(fault));
    }
    [arity,f] var n = arity[f];
    [mStream,armArguments,n] mStream(armArguments(n));
    [mRel,f] mRel(65536+f,15);
    // No pushed arguments means no cleanup instruction.
    [n,mImm,armDrop] return n && mImm(-1,armDrop(n));
}

unverified proc mApplication(f,n,start,resultUnit) uses [mStream,mImm,armHeader,entryOffset,extent,parameterRow,mRel,mNext,armTransfer,armStoreInput,updateCount,paramUnit,mGuard,mCheckedCall,armCapacity,armAppend,armCommandRuntime] {
    [mStream,armHeader,entryOffset,n,extent,parameterRow,start]
        mStream(armHeader(entryOffset(1,n,extent[parameterRow(start),8]),"0123456789abcdef"));
    [] var j = 0;
    [j,n] while (j<n) {
        [start,j] var p = start+j;
        [extent,parameterRow,p] var w = extent[parameterRow(p)];
        [w] if (w) {
            [mRel,mNext,w] mRel(mRel(mNext[0],-8*w),32);
        }
        [mStream,armTransfer,j,w,paramUnit,p]
            mStream(armTransfer(j,w,paramUnit[p],1,"0123456789abcdef03070b0f13171b1f"));
        [paramUnit,p] if (paramUnit[p]!="$string") {
            [mGuard,p] mGuard(p,"bad");
        }
        [mStream,armStoreInput,j,w] mStream(armStoreInput(j,w,"0123456789abcdef03070b0f13171b1f"));
        [j] j = j+1;
    }
    [mCheckedCall,f] mCheckedCall(f,"bad");
    [armCapacity,resultUnit,extent,parameterRow,start,updateCount] var capacity =
        armCapacity(resultUnit,extent[parameterRow(start),8],updateCount[start,8]);
    [mRel,capacity] mRel(mRel("io_buffer",-1-capacity),54); // adrp/add x22
    [mImm,capacity] mImm(23,capacity);
    [mStream,armAppend,resultUnit] mStream(armAppend(resultUnit));
    [] j = 0;
    [j,n] while (j<n) {
        [start,j] var key = start+j;
        [updateCount,key] if (updateCount[key]) {
            [mStream,armTransfer,j,extent,parameterRow,key]
                mStream(armTransfer(j,extent[parameterRow(key)],"",0,"0123456789abcdef03070b0f13171b1f"));
        }
        [j] j = j+1;
    }
    [mStream,armCommandRuntime] return mStream(armCommandRuntime());
}

// A raw caller checks the physical extent of every view. Reject overlaps
// involving a writer before reading elements or evaluating a precondition.
unverified proc mBoundary(f) uses [armOverlap,mStream,armReturn,mImm,spec,outUnit,mFresh,mNext,mRel,armFrame,arity,extent,parameterRow,updateCount,armLoad,armStore,mGuard,paramUnit,mCheckedCall] {
    [spec,f] var s = spec[f];
    [outUnit,s] var isText = outUnit[s]=="$string";
    [isText] if (isText) {
        [mRel,f] mRel(69000+f,-1);
        // MOV X10,#1 then B +8 skips the ordinary mode's single MOVZ.
        [mStream] mStream("hex 2a0080d2 02000014;");
    }
    [mRel,f] mRel(67000+f,-1);
    [isText] if (isText) {
        [mStream] mStream("hex 0a0080d2;"); // mov x10,#0
    }
    [mStream,armFrame,s,arity,f] mStream(armFrame(s,arity[f]));
    [isText] if (isText) {
        [mStream] mStream("hex ea0f1ff8;"); // str x10,[sp,#-16]!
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
                [mImm,armLoad,i] mImm(-1,armLoad(i));
                [mStream] mStream("hex e10300aa;"); // mov x1,x0
                [mImm,armLoad,j] mImm(-1,armLoad(j));
                [mImm,other] mImm(2,8*other);
                [mStream,armOverlap] mStream(armOverlap(1)); // adds x2,x2,x1; cmp x2,x0
                [mRel,apart] mRel(apart,9);
                [mImm,w] mImm(2,8*w);
                [mStream,armOverlap] mStream(armOverlap(0)); // adds x2,x2,x0; cmp x2,x1
                [mRel,apart] mRel(apart,-1);
            }
            [i] i = i+1;
        }
        [j] j = j+1;
    }
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var key = s*8+j;
        [extent,parameterRow,key] var width = extent[parameterRow(key)];
        [mImm,armLoad,j] mImm(-1,armLoad(j));
        [width] if (width) {
            [mStream] mStream("hex e60300aa;"); // mov x6,x0
            [mImm,width] mImm(7,width);
            [mFresh,mNext] var again = mFresh(mNext);
            [mRel,again] mRel(again,-1);
            [mStream] mStream("hex c08440f8;"); // ldr x0,[x6],#8
            [mGuard,key] mGuard(key,"fault:argument-range");
            [mStream] mStream("hex e70400f1;"); // subs x7,x7,#1
            [mRel,again] mRel(again,1);
        } else {
            [paramUnit,key] if (paramUnit[key]=="$string") {
                [mStream] mStream("bl ptr;hex 3f0440f1;b.hi fault:string-length;");
                [mImm,armStore,j] mImm(-1,armStore(j));
            } else {
                [mGuard,key] mGuard(key,"fault:argument-range");
            }
        }
        [j] j = j+1;
    }
    [mCheckedCall,f] mCheckedCall(f,"fault:precondition");
    [mStream,armReturn,isText] return mStream(armReturn(isText ? 2 : 0));
}

unverified proc mProgram(f,self) uses [mBase,fnName,size,bufIndex,failAt,mSessionMode,mStream,armSession,nb,listedMode,mRel,armPublish,armSystemRuntime,armInputRuntime,armOutputRuntime,pureCount,reached,boundaryUse,mBoundary] {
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
    [mStream,armSession,interactive] mStream(armSession(interactive));
    [] var b = 1;
    [b,nb] while (b<=nb[0]) {
        [listedMode,b] if (listedMode[b]) {
            [b,mRel,size] mRel(71000+b,size[b]*-8);
        }
        [b] b = b+1;
    }
    [self] if (self) { [mStream] mStream("hex 400080d2;store0@ mHost;"); }
    [mRel,f] mRel(65536+f,15);
    [self] if (self) { [mStream,armPublish,interactive] mStream(armPublish(interactive)); }
    [mStream,armSystemRuntime,interactive] mStream(armSystemRuntime(interactive));
    [mStream,armInputRuntime] mStream(armInputRuntime());
    [mStream,armOutputRuntime] mStream(armOutputRuntime());
    [] var i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [reached,i,boundaryUse] if (reached[i] && boundaryUse[i]) {
            [mBoundary,i] mBoundary(i);
        }
        [i] i = i+1;
    }
    [] return 0;
}

unverified proc mCompile(f,platform,self) uses [arity,outUnit,summarize,mInit,mNext,mPos,spec,mApplication,mProgram,nf,reached,mFunction,mRel,macHeader] {
    [summarize,f] summarize(f);
    [mInit,mNext,mPos,platform] mInit(mNext,mPos,platform);
    [spec,f] var s = spec[f];
    [s] if (s) {
        [mApplication,f,arity,s,outUnit] mApplication(f,arity[f],s*8,outUnit[s]);
    } else {
        [mProgram,f,self] mProgram(f,self);
    }
    [] var i = 1;
    [i,nf] while (i<=nf[0]) {
        [reached,i] if (reached[i]) {
            [mFunction,i,arity,spec] mFunction(i,arity[i],spec[i]);
        }
        [i] i = i+1;
    }
    [self] if (self) {
        [mRel] mRel("wipe_end",-8);
    }
    [macHeader] return macHeader();
}
