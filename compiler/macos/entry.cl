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

// Arguments are pushed in source order, one 16-byte slot each.
// X29 points at 512 bytes of locals followed by the saved FP/LR pair.
intent ArmIncoming<i64>(position:1..8) -> 4181789600..4181803936 {
    uses [];
    ensures result == 4181787552+2048*position;
}
fn armIncoming implements ArmIncoming {
    return [position] = 4181787552+1024*(2*position);
}

// For two views, test end(X1)<=X0 first, then end(X0)>X1.
// Equality at either endpoint permits adjacent disjoint views.
intent ArmOverlap(first:0..1) -> string {
    uses [];
    ensures result == (first==1 ? "420001ab 5f0000eb" : "420000ab 5f0001eb");
}
fn armOverlap implements ArmOverlap {
    return [first] = first==1 ? "420001ab 5f0000eb" : "420000ab 5f0001eb";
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

// Save the caller's FP/LR pair and reserve 64 eight-byte local cells.
// Only raw procedures consume the depth budget. Command entry checks
// the argument count before allocating any local cells.
intent ArmFrame(mode:0..2) -> string {
    uses [];
    ensures result == (mode==0 ? "hex fd7bbfa9 ff0308d1 fd030091;" :
        mode==1 ? "load0 depth;hex 1f0006f1;b.hs fault:call depth;hex 00040091;store0 depth;hex fd7bbfa9 ff0308d1 fd030091;" :
        "hex 1f0001eb;b.ne bad;hex fd7bbfa9 ff0308d1 fd030091;");
}
fn armFrame implements ArmFrame {
    let guard [mode] = mode==0 ? "" : mode==1 ?
        "load0 depth;hex 1f0006f1;b.hs fault:call depth;hex 00040091;store0 depth;" :
        "hex 1f0001eb;b.ne bad;";
    return [guard] = guard+"hex fd7bbfa9 ff0308d1 fd030091;";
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
// at zero. The terminating newline has its own byte in mBegin.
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

// Only the scalar result may be a string. Array elements always use
// the decimal routine and require no dynamic selection.
intent ArmAppend(resultUnit:string) -> string {
    uses [];
    ensures result == (resultUnit=="$string" ? "io_string" : "io_decimal");
}
fn armAppend implements ArmAppend {
    return [resultUnit] = resultUnit=="$string" ? "io_string" : "io_decimal";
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
        "hex 0c02a0d2 438540f8 63150038 8c0500f1 a1ffff54;addr10 @mImage2;hex 8c0244d1;" +
        "label publish_tail;hex 438540f8 63150038 8c0500f1 a1ffff54;" +
        "load0 @mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;hex 214081d2 a23d80d2 b00080d2 011000d4;" +
        "b.hs publish_failed;hex f50300aa;addr1 @mImage;hex e20314aa;bl sys_write;" +
        "hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" +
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
        "load0 @mOutput;hex 1f0000ea;b.eq publish_stdout;bl ptr;" +
        "hex 214081d2 a23d80d2 b00080d2 011000d4;b.hs publish_failed;" +
        "hex f50300aa;addr1 @mImage;hex e20314aa;bl sys_write;" +
        // Close the descriptor before accepting another request.
        "hex e00315aa d00080d2 011000d4;b.hs publish_failed;hex 000080d2;" + resume +
        "label publish_failed;lit0 cannot write output, use a new file name\n;b panic;" +
        "label publish_stdout;addr1 @mImage;hex e20314aa 200080d2;bl sys_write;hex 000080d2;" +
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

buffer mBuiltin[65536];
buffer mHost[1];
buffer mOutput[1];
buffer mFlags[9];
buffer mNextOutput[1];

// Return the argument count so the caller can reuse the frame layout.
unverified proc mPrologue(f,n) uses [spec,mStream,armFrame,mDword,armIncoming,armStore] {
    [mStream,armFrame,spec,f] mStream(armFrame(!spec[f]));
    [] var j = 0;
    [j,n] while (j<n) {
        [mDword,armIncoming,n,j] mDword(armIncoming(n-j));
        [mDword,armStore,j] mDword(armStore(j));
        [j] j = j+1;
    }
    [n] return n;
}

// X20 walks a single array. X21 counts down the remaining cells.
unverified proc mElements(j,p,reading) uses [mDword,armLoad,mStream,mImm,extent,parameterRow,mFresh,mNext,mRel,armElementIO,mGuard,mIf] {
    [mDword,armLoad,j] mDword(armLoad(j));
    [mStream] mStream("hex f40300aa;"); // mov x20,x0
    [mImm,extent,parameterRow,p] mImm(21,extent[parameterRow(p)]);
    [mFresh,mNext] var again = mFresh(mNext);
    [mRel,again] mRel(again,16);
    [mStream,armElementIO,reading] mStream(armElementIO(reading));
    [reading] if (reading) {
        [mGuard,p] mGuard(p,"bad");
    }
    // Store the validated input first, then advance both loop cursors.
    [mStream,reading] mStream(reading ? "hex 800200f9 94220091 b50600f1;" : "hex 94220091 b50600f1;");
    [mIf,again] return mIf(5,again);
}

// Register 0 holds the candidate. Use signed comparisons up to the i64 endpoints.
unverified proc mGuard(p,fault) uses [mImm,lower,mRaw,mIf,upper] {
    [mImm,lower,p] mImm(1,lower[p]);
    [mRaw] mRaw("1f0001eb"); // cmp x0,x1
    [mIf,fault] mIf(12,fault);
    [mImm,upper,p] mImm(1,upper[p]);
    [mRaw] mRaw("1f0001eb"); // cmp x0,x1
    [mIf,fault] return mIf(15,fault);
}

unverified proc mCheckedCall(f,fault) uses [spec,pre,mExpr,mRaw,mIf,arity,armLoad,mRel,mDword,armDrop] {
    [pre,spec,f] var test = pre[spec[f]];
    [test] if (test) {
        [mExpr,f,test] mExpr(f,test);
        [mRaw] mRaw("1f0000ea"); // tst x0,x0
        [mIf,fault] mIf(4,fault);
    }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [mDword,armLoad,j] mDword(armLoad(j));
        [mRaw] mRaw("e00f1ff8"); // str x0,[sp,#-16]!
        [j] j = j+1;
    }
    [mRel,f] mRel(65536+f,15);
    // No pushed arguments means no cleanup instruction.
    [j,mDword,armDrop] return j && mDword(armDrop(j));
}

unverified proc mApplication(f) uses [spec,mStream,mImm,entryOffset,arity,extent,parameterRow,armFrame,mRel,mBss,mDword,armStore,mElements,updateCount,paramUnit,armInput,mGuard,mCheckedCall,outUnit,mBegin,armCapacity,armAppend,mRuntime] {
    [spec,f] var s = spec[f];
    [mStream] mStream("hex e003002a 33200091;"); // mov w0,w0; add x19,x1,#8
    [mImm,entryOffset,arity,f,extent,parameterRow,s] mImm(1,entryOffset(1,arity[f],extent[parameterRow(s*8),8]));
    [mStream,armFrame] mStream(armFrame(2));
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [extent,parameterRow,p] var w = extent[parameterRow(p)];
        [w] if (w) {
            [mRel,mBss,w] mRel(mBss(0,8*w),32);
        } else {
            [mStream,armInput,paramUnit,p] mStream(armInput(paramUnit[p]));
            [paramUnit,p] if (paramUnit[p]!="$string") {
                [mGuard,p] mGuard(p,"bad");
            }
        }
        [mDword,armStore,j] mDword(armStore(j));
        [w] if (w) {
            [mElements,j,p] mElements(j,p,1);
        }
        [j] j = j+1;
    }
    [mCheckedCall,f] mCheckedCall(f,"bad");
    [mBegin,armCapacity,outUnit,extent,parameterRow,s,updateCount] mBegin(armCapacity(outUnit[s],extent[parameterRow(s*8),8],updateCount[s*8,8]));
    [mRel,armAppend,outUnit,s] mRel(armAppend(outUnit[s]),15);
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var key = s*8+j;
        [updateCount,key] if (updateCount[key]) {
            [mElements,j,key] mElements(j,key,0);
        }
        [j] j = j+1;
    }
    [mRuntime] return mRuntime(1);
}

// A raw caller checks the physical extent of every view. Reject overlaps
// involving a writer before reading elements or evaluating a precondition.
unverified proc mBoundary(f) uses [armOverlap,mStream,armReturn,mDword,a64Branch,spec,outUnit,mFresh,mNext,mRel,mImm,mPrologue,arity,extent,parameterRow,updateCount,armLoad,armStore,mIf,mRaw,mGuard,paramUnit,mCheckedCall] {
    [spec,f] var s = spec[f];
    [outUnit,s] var isText = outUnit[s]=="$string";
    [isText] if (isText) {
        [mRel,f] mRel(69000+f,16);
        [mRaw] mRaw("2a0080d2"); // mov x10,#1
        // Skip the single MOVZ clearing the ordinary entry's mode.
        [mDword,a64Branch] mDword(a64Branch(2,14));
    }
    [mRel,f] mRel(67000+f,16);
    [isText] if (isText) {
        [mRaw] mRaw("0a0080d2"); // mov x10,#0
    }
    [mPrologue,f,arity] mPrologue(f,arity[f]);
    [isText] if (isText) {
        [mRaw] mRaw("ea0f1ff8"); // str x10,[sp,#-16]!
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
                [mDword,armLoad,i] mDword(armLoad(i));
                [mRaw] mRaw("e10300aa"); // mov x1,x0
                [mDword,armLoad,j] mDword(armLoad(j));
                [mImm,other] mImm(2,8*other);
                [mRaw,armOverlap] mRaw(armOverlap(1)); // adds x2,x2,x1; cmp x2,x0
                [mIf,apart] mIf(6,apart);
                [mImm,w] mImm(2,8*w);
                [mRaw,armOverlap] mRaw(armOverlap(0)); // adds x2,x2,x0; cmp x2,x1
                [mIf] mIf(7,"fault:update-alias");
                [mRel,apart] mRel(apart,16);
            }
            [i] i = i+1;
        }
        [j] j = j+1;
    }
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var key = s*8+j;
        [extent,parameterRow,key] var width = extent[parameterRow(key)];
        [mDword,armLoad,j] mDword(armLoad(j));
        [width] if (width) {
            [mRaw] mRaw("e60300aa"); // mov x6,x0
            [mImm,width] mImm(7,width);
            [mFresh,mNext] var again = mFresh(mNext);
            [mRel,again] mRel(again,16);
            [mRaw] mRaw("c08440f8"); // ldr x0,[x6],#8
            [mGuard,key] mGuard(key,"fault:argument-range");
            [mRaw] mRaw("e70400f1"); // subs x7,x7,#1
            [mIf,again] mIf(5,again);
        } else {
            [paramUnit,key] if (paramUnit[key]=="$string") {
                [mStream] mStream("bl ptr;hex 3f0440f1;b.hi fault:string-length;");
                [mDword,armStore,j] mDword(armStore(j));
            } else {
                [mGuard,key] mGuard(key,"fault:argument-range");
            }
        }
        [j] j = j+1;
    }
    [mCheckedCall,f] mCheckedCall(f,"fault:precondition");
    [isText] if (isText) {
        [mStream,armReturn] return mStream(armReturn(2));
    }
    [mStream,armReturn] return mStream(armReturn(0));
}

unverified proc mProgram(f,self) uses [mBase,fnName,size,bufIndex,mError,mSessionMode,mStream,mBuiltin,armProofGet,armProofLookup,armRequest,armRestart,mBss,nb,listedMode,mRel,armPublish,mRuntime,pureCount,reached,boundaryUse,mBoundary] {
    [] var interactive = 0;
    [self] if (self) {
        [mBase,fnName,f,size,bufIndex] if (!mBase(fnName[f]=="machine",size[bufIndex["mImage"]],size[bufIndex["mImage2"]],size[bufIndex["mHost"]],size[bufIndex["mOutput"]])) {
            [mError] return mError("invalid self interface");
        }
        [mSessionMode,size,bufIndex] interactive = mSessionMode(size[bufIndex["mNextOutput"]],size[bufIndex["currentFn"]],size[bufIndex["pureCount"]],size[bufIndex["proofHits"]],size[bufIndex["incremental"]]);
        [interactive] if (interactive<0) {
            [mError] return mError("invalid self session interface");
        }
    }
    [mStream] mStream("bss argc;bss argv;bl sys_init;");
    [interactive] if (interactive) {
        [mBuiltin] mBuiltin["cacheOpen"] = "proof_open";
        [mBuiltin] mBuiltin["cacheGet"] = "proof_get";
        [mBuiltin] mBuiltin["cachePut"] = "proof_put";
        [mStream,armProofGet] mStream(armProofGet());
        [mStream,armProofLookup] mStream(armProofLookup());
        [mStream,armRequest] mStream(armRequest());
        [mStream,armRestart] mStream(armRestart());
    }
    [mBss] mBss("depth",8);
    [] var b = 1;
    [b,nb] while (b<=nb[0]) {
        [listedMode,b] if (listedMode[b]) {
            [b,mBss,size] mBss(71000+b,size[b]*8);
        }
        [b] b = b+1;
    }
    [self] if (self) { [mStream] mStream("hex 400080d2;store0 @mHost;"); }
    [mRel,f] mRel(65536+f,15);
    [self] if (self) { [mStream,armPublish,interactive] mStream(armPublish(interactive)); }
    [mRuntime] mRuntime(0);
    [] var i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [reached,i,boundaryUse] if (reached[i] && boundaryUse[i]) {
            [mBoundary,i] mBoundary(i);
        }
        [i] i = i+1;
    }
    [] return 0;
}

unverified proc mCompile(f,platform,self) uses [builtinNames,mBuiltin,macBuiltin,summarize,mInit,mNext,mPos,spec,mApplication,mProgram,nf,reached,mFunction,mBss,mLink] {
    [] var i = 0;
    [i] while (i<21) {
        [mBuiltin,builtinNames,i,macBuiltin] mBuiltin[builtinNames[i]] = macBuiltin(builtinNames[i]);
        [i] i = i+1;
    }
    [summarize,f] summarize(f);
    [mInit,mNext,mPos,platform] mInit(mNext,mPos,platform);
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
        [mBss] mBss("wipe_end",8);
    }
    [mLink] return mLink();
}
