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
    ensures result == (first==1 ? "hex 420001ab 5f0000eb;" : "hex 420000ab 5f0001eb;");
}
fn armOverlap implements ArmOverlap {
    return [first] = first==1 ? "hex 420001ab 5f0000eb;" : "hex 420000ab 5f0001eb;";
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

// LDR X0,[FP,#512+16*position]. The last argument is directly above
// the saved FP/LR pair, one 16-byte slot above the local cells.
intent ArmIncoming(position:1..8) -> string {
    uses [];
    ensures result == (position==1 ? "a00b41f9" : position==2 ? "a01341f9" :
        position==3 ? "a01b41f9" : position==4 ? "a02341f9" :
        position==5 ? "a02b41f9" : position==6 ? "a03341f9" :
        position==7 ? "a03b41f9" : "a04341f9");
}
fn armIncoming implements ArmIncoming {
    return [position] = position==1 ? "a00b41f9" : position==2 ? "a01341f9" :
        position==3 ? "a01b41f9" : position==4 ? "a02341f9" :
        position==5 ? "a02b41f9" : position==6 ? "a03341f9" :
        position==7 ? "a03b41f9" : "a04341f9";
}

// Save FP/LR and reserve 64 slots. Copy incoming arguments, in source
// order, to consecutive STR X0,[FP,#8*j] slots before running the body.
// Only raw procedures (signature zero) consume the depth budget.
intent ArmFrame(signature:0..1024,n:0..8) -> string {
    uses [ArmIncoming];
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
    return [guard,n,armIncoming] = guard+"hex fd7bbfa9 ff0308d1 fd030091;" +
        (n<1 ? "" : "hex "+armIncoming(n)+" a00300f9;") +
        (n<2 ? "" : "hex "+armIncoming(n-1)+" a00700f9;") +
        (n<3 ? "" : "hex "+armIncoming(n-2)+" a00b00f9;") +
        (n<4 ? "" : "hex "+armIncoming(n-3)+" a00f00f9;") +
        (n<5 ? "" : "hex "+armIncoming(n-4)+" a01300f9;") +
        (n<6 ? "" : "hex "+armIncoming(n-5)+" a01700f9;") +
        (n<7 ? "" : "hex "+armIncoming(n-6)+" a01b00f9;") +
        (n<8 ? "" : "hex "+armIncoming(n-7)+" a01f00f9;");
}

// A raw return must restore the depth counter before the epilogue.
// A text boundary instead pops and tests the output mode. ADD and LDP
// preserve the flags for its tail branch to streaming or interning.
intent ArmReturn(mode:0..2) -> string {
    uses [];
    ensures result == (mode==0 ? "hex bf030891 fd7bc1a8 c0035fd6;" :
        mode==1 ? "load1 depth;hex 210400d1;store1 depth;hex bf030891 fd7bc1a8 c0035fd6;" :
        "hex e10741f8 3f0001ea bf030891 fd7bc1a8;b.ne stream;b cstr;");
}
fn armReturn implements ArmReturn {
    return [mode] = mode==0 ? "hex bf030891 fd7bc1a8 c0035fd6;" :
        mode==1 ? "load1 depth;hex 210400d1;store1 depth;hex bf030891 fd7bc1a8 c0035fd6;" :
        "hex e10741f8 3f0001ea bf030891 fd7bc1a8;b.ne stream;b cstr;";
}

// Each changed array contributes a leading space and up to 20
// decimal bytes per element. The parser leaves unused write counts
// at zero. mApplication reserves a separate byte for the newline.
intent ArmCapacity(resultUnit:string,widths[8]:0..1024,writes[8]:0..16) -> 20..176128 {
    uses [];
    ensures result == (resultUnit=="$string" ? 4096 : 20) + 21*(
        (writes[0]==0 ? 0 : widths[0]) +
        (writes[1]==0 ? 0 : widths[1]) +
        (writes[2]==0 ? 0 : widths[2]) +
        (writes[3]==0 ? 0 : widths[3]) +
        (writes[4]==0 ? 0 : widths[4]) +
        (writes[5]==0 ? 0 : widths[5]) +
        (writes[6]==0 ? 0 : widths[6]) +
        (writes[7]==0 ? 0 : widths[7]));
}
fn armCapacity implements ArmCapacity {
    return [resultUnit,widths,writes] = (resultUnit=="$string" ? 4096 : 20) + 21*(
        (writes[0]==0 ? 0 : widths[0]) +
        (writes[1]==0 ? 0 : widths[1]) +
        (writes[2]==0 ? 0 : widths[2]) +
        (writes[3]==0 ? 0 : widths[3]) +
        (writes[4]==0 ? 0 : widths[4]) +
        (writes[5]==0 ? 0 : widths[5]) +
        (writes[6]==0 ? 0 : widths[6]) +
        (writes[7]==0 ? 0 : widths[7]));
}

// Preserve argc and set X19 to argv+8. After loading the expected
// count into X1, compare it with X0 before reserving local storage.
intent ArmHeader(check:0..1) -> string {
    uses [];
    ensures result == (check==0 ? "hex e003002a 33200091;" :
        "hex 1f0001eb;b.ne bad;hex fd7bbfa9 ff0308d1 fd030091;");
}
fn armHeader implements ArmHeader {
    return [check] = check==0 ? "hex e003002a 33200091;" :
        "hex 1f0001eb;b.ne bad;hex fd7bbfa9 ff0308d1 fd030091;";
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

// Checked commands advance X19 one argv pointer per input. String
// values need an independent NUL-terminated copy. Numbers are parsed
// before the caller checks the destination's numeric range.
intent ArmInput(unitName:string) -> string {
    uses [];
    ensures result == (unitName=="$string" ? "hex 608640f8;bss3 4097;bl copy;" :
        "hex 608640f8;bl io_integer;");
}
fn armInput implements ArmInput {
    return [unitName] = unitName=="$string" ? "hex 608640f8;bss3 4097;bl copy;" :
        "hex 608640f8;bl io_integer;";
}

// Numeric arrays use the integer reader. On output, check the cursor
// against its limit before the space and load the cell for formatting.
intent ArmElementIO(reading:0..1) -> string {
    uses [];
    ensures result == (reading==1 ? "hex 608640f8;bl io_integer;" :
        "hex df0217eb;b.hs bad;hex 01048052 c1160038 800240f9;bl io_decimal;");
}
fn armElementIO implements ArmElementIO {
    return [reading] = reading==1 ? "hex 608640f8;bl io_integer;" :
        "hex df0217eb;b.hs bad;hex 01048052 c1160038 800240f9;bl io_decimal;";
}

// Only --self can publish an image. X0 holds a status in 0..2 or the
// signed image size. X20 preserves that size across open and write.
// In session mode, a successful write resumes the compiler's input loop.
intent ArmPublish(interactive:0..1) -> string {
    uses [ArmPack];
    ensures result ==
        "hex 1f0800f1;b.ls publish_done;hex 1f0048f1;b.hi bad;" +
        (interactive==1 ? "bss published_bytes;store0 published_bytes;" : "") +
        "hex f40300aa;addr10 @mImage;hex eb030aaa ec0300aa 1f0044f1;b.ls publish_tail;" +
        "hex 0c02a0d2 438540f8 63150038 8c0500f1 a1ffff54;addr10 @mImage2;hex 8c0244d1;label publish_tail;hex 438540f8 63150038 8c0500f1 a1ffff54;" +
        "load0 @mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;hex 214081d2 a23d80d2 b00080d2 011000d4;" +
        "b.hs publish_failed;hex f50300aa;addr1 @mImage;hex e20314aa;bl sys_write;hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" +
        (interactive==1 ? "b publish_done;" : "b sys_exit;") +
        "label publish_failed;lit0 cannot write output, use a new file name\n;b panic;" +
        "label publish_stdout;addr1 @mImage;hex e20314aa 200080d2;bl sys_write;hex 000080d2;label publish_done;" +
        (interactive==1 ? "hex 1f0000ea;b.ne proof_exit;load1 @incremental;hex 3f0001ea;b.ne proof_wait;label proof_exit;" : "");
}
fn armPublish implements ArmPublish {
    let setup [interactive] = interactive==1 ? "bss published_bytes;store0 published_bytes;" : "";
    let resume [interactive] = interactive==1 ? "b publish_done;" : "b sys_exit;";
    let retry [interactive] = interactive==1 ?
        "hex 1f0000ea;b.ne proof_exit;load1 @incremental;hex 3f0001ea;b.ne proof_wait;label proof_exit;" : "";
    return [setup,armPack,resume,retry] =
        "hex 1f0800f1;b.ls publish_done;hex 1f0048f1;b.hi bad;" + setup +
        // Keep X10 as the read cursor and X11 as the packed output cursor.
        "hex f40300aa;addr10 @mImage;hex eb030aaa ec0300aa 1f0044f1;b.ls publish_tail;" +
        "hex " + armPack(1) + ";addr10 @mImage2;hex 8c0244d1;label publish_tail;hex " + armPack(0) + ";" +
        // Darwin open(path, O_WRONLY | O_CREAT | O_EXCL, 0755).
        "load0 @mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;hex 214081d2 a23d80d2 b00080d2 011000d4;b.hs publish_failed;hex f50300aa;addr1 @mImage;hex e20314aa;bl sys_write;" +
        // Close the descriptor before accepting another request.
        "hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" + resume +
        "label publish_failed;lit0 cannot write output, use a new file name\n;b panic;label publish_stdout;addr1 @mImage;hex e20314aa 200080d2;bl sys_write;hex 000080d2;" +
        "label publish_done;" + retry;
}

// The longest registered runtime name is cacheCommit (eleven bytes).
intent MacBuiltin(name:string) -> string {
    uses [];
    requires #name<=11;
    ensures result == "rt_"+name;
}
fn macBuiltin implements MacBuiltin {
    return [name] = "rt_"+name;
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

buffer mHost[1];
buffer mOutput[1];
buffer mFlags[9];
buffer mNextOutput[1];

// X20 walks a single array. X21 counts down the remaining cells.
unverified proc mElements(j,p,reading) uses [mByte,armLoad,mStream,mImm,extent,parameterRow,mFresh,mNext,mRel,armElementIO,mGuard] {
    [mByte,armLoad,j] mByte(armLoad(j));
    [mStream] mStream("hex f40300aa;"); // mov x20,x0
    [mImm,extent,parameterRow,p] mImm(21,extent[parameterRow(p)]);
    [mFresh,mNext] var again = mFresh(mNext);
    [mRel,again] mRel(again,-1);
    [mStream,armElementIO,reading] mStream(armElementIO(reading));
    [reading] if (reading) {
        [mGuard,p] mGuard(p,"bad");
    }
    // Store the validated input first, then advance both loop cursors.
    [mStream,reading] mStream(reading ? "hex 800200f9 94220091 b50600f1;" : "hex 94220091 b50600f1;");
    [mRel,again] return mRel(again,1);
}

// Register 0 holds the candidate. Use signed comparisons up to the i64 endpoints.
unverified proc mGuard(p,fault) uses [mImm,lower,mStream,armLimit,upper] {
    [mImm,lower,p] mImm(1,lower[p]);
    [mStream,armLimit,fault] mStream(armLimit(fault,1));
    [mImm,upper,p] mImm(1,upper[p]);
    [mStream,armLimit,fault] return mStream(armLimit(fault,0));
}

unverified proc mCheckedCall(f,fault) uses [spec,pre,mExpr,mStream,arity,armArguments,mRel,mByte,armDrop] {
    [pre,spec,f] var test = pre[spec[f]];
    [test] if (test) {
        [mExpr,f,test] mExpr(f,test);
        [mStream] mStream("hex 1f0000ea;"); // tst x0,x0
        [mRel,fault] mRel(fault,0);
    }
    [arity,f] var n = arity[f];
    [mStream,armArguments,n] mStream(armArguments(n));
    [mRel,f] mRel(65536+f,15);
    // No pushed arguments means no cleanup instruction.
    [n,mByte,armDrop] return n && mByte(armDrop(n));
}

unverified proc mApplication(f,n,start,resultUnit) uses [mStream,mImm,armHeader,entryOffset,extent,parameterRow,mRel,mNext,mByte,armStore,mElements,updateCount,paramUnit,armInput,mGuard,mCheckedCall,armCapacity,armAppend,armCommandRuntime] {
    [mStream,armHeader] mStream(armHeader(0));
    [mImm,entryOffset,n,extent,parameterRow,start] mImm(1,entryOffset(1,n,extent[parameterRow(start),8]));
    [mStream,armHeader] mStream(armHeader(1));
    [] var j = 0;
    [j,n] while (j<n) {
        [start,j] var p = start+j;
        [extent,parameterRow,p] var w = extent[parameterRow(p)];
        [w] if (w) {
            [mRel,mNext,w] mRel(mRel(mNext[0],-8*w),32);
        } else {
            [mStream,armInput,paramUnit,p] mStream(armInput(paramUnit[p]));
            [paramUnit,p] if (paramUnit[p]!="$string") {
                [mGuard,p] mGuard(p,"bad");
            }
        }
        [mByte,armStore,j] mByte(armStore(j));
        [w] if (w) {
            [mElements,j,p] mElements(j,p,1);
        }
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
        [updateCount,start,j] if (updateCount[start+j]) {
            [mElements,j,start] mElements(j,start+j,0);
        }
        [j] j = j+1;
    }
    [mStream,armCommandRuntime] return mStream(armCommandRuntime());
}

// A raw caller checks the physical extent of every view. Reject overlaps
// involving a writer before reading elements or evaluating a precondition.
unverified proc mBoundary(f) uses [armOverlap,mStream,armReturn,mByte,a64Branch,spec,outUnit,mFresh,mNext,mRel,mImm,armFrame,arity,extent,parameterRow,updateCount,armLoad,armStore,mGuard,paramUnit,mCheckedCall] {
    [spec,f] var s = spec[f];
    [outUnit,s] var isText = outUnit[s]=="$string";
    [isText] if (isText) {
        [mRel,f] mRel(69000+f,-1);
        [mStream] mStream("hex 2a0080d2;"); // mov x10,#1
        // Skip the single MOVZ clearing the ordinary entry's mode.
        [mByte,a64Branch] mByte(a64Branch(2,14));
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
                [mByte,armLoad,i] mByte(armLoad(i));
                [mStream] mStream("hex e10300aa;"); // mov x1,x0
                [mByte,armLoad,j] mByte(armLoad(j));
                [mImm,other] mImm(2,8*other);
                [mStream,armOverlap] mStream(armOverlap(1)); // adds x2,x2,x1; cmp x2,x0
                [mRel,apart] mRel(apart,9);
                [mImm,w] mImm(2,8*w);
                [mStream,armOverlap] mStream(armOverlap(0)); // adds x2,x2,x0; cmp x2,x1
                [mRel] mRel("fault:update-alias",8);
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
        [mByte,armLoad,j] mByte(armLoad(j));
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
                [mByte,armStore,j] mByte(armStore(j));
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
    [self] if (self) { [mStream] mStream("hex 400080d2;store0 @mHost;"); }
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

unverified proc mCompile(f,platform,self) uses [arity,outUnit,summarize,mInit,mNext,mPos,spec,mApplication,mProgram,nf,reached,mFunction,mRel,mLink] {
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
    [mLink] return mLink();
}
