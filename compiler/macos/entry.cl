// Host IDs 0 and 1 come from the Linux and Windows seeds. A compiler
// built on either host needs an explicit target. Only ID 2 is native.
intent MachineTarget(host:0..2,key:string) -> -1..2 {
    uses [];
    ensures result == (key=="macos-arm64" || (key=="" && host==2) ? 2 : -1);
}
fn mTarget implements MachineTarget {
    return [host,key] = key=="macos-arm64" || (key=="" && host==2) ? 2 : -1;
}

// LDR uses scaled frame offsets. The 64 writable cells sit directly
// below the saved FP/LR pair and the caller's 16-byte argument slots.
intent ArmLoad<i64>(j:0..63) -> 4181722016..4181786528 {
    uses [];
    ensures result == 4181722016 + 1024*j;
}
fn armLoad implements ArmLoad {
    return [j] = 4181722016 + 1024*j;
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
// The streaming entry skips the MOVZ that selects the ordinary mode.
// Both boundary modes (-1 and -2) clear X8 to accumulate argument tags.
// Commands (-3) preserve argc in W20 and argv+1 in X19. Their
// descriptors drive input directly, so there are no arguments to copy.
intent ArmFrame(signature:-3..1408,n:0..8) -> string {
    uses [];
    ensures result == (signature== -3 ? "hex f403002a 33200091 fd7bbfa9 ff0308d1 fd030091 080080d2;" :
        (signature== -1 ? "hex 0a0080d2;" : signature==0 ?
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
        (signature== -1 ? "hex ea0f1ff8 080080d2;" : signature== -2 ? "hex 080080d2;" : ""));
}
fn armFrame implements ArmFrame {
    let guard [signature] = signature== -1 ? "hex 0a0080d2;" : signature==0 ?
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
    return [signature,guard,copies] = signature== -3 ?
        "hex f403002a 33200091 fd7bbfa9 ff0308d1 fd030091 080080d2;" :
        guard+"hex fd7bbfa9 ff0308d1 fd030091;"+copies+(signature== -1 ? "hex ea0f1ff8 080080d2;" : signature== -2 ? "hex 080080d2;" : "");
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
        mode==2 ? "load1 depth;hex 210400d1;store1 depth;hex bf030891 fd7bc1a8 c0035fd6;" :
        "hex e10741f8 3f0001ea bf030891 fd7bc1a8;b.ne stream;b cstr;");
}
fn armReturn implements ArmReturn {
    return [mode,armEpilogue] = mode==1 ? "hex e10741f8 3f0001ea bf030891 fd7bc1a8;b.ne stream;b cstr;" :
        (mode==2 ? "load1 depth;hex 210400d1;store1 depth;" : "")+armEpilogue();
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
intent ArmArguments(n:0..8,test:0..262143,mode:262144..262145,table:string) -> string {
    uses [];
    requires table=="hex a00340f9 e00f1ff8;hex a00740f9 e00f1ff8;hex a00b40f9 e00f1ff8;hex a00f40f9 e00f1ff8;hex a01340f9 e00f1ff8;hex a01740f9 e00f1ff8;hex a01b40f9 e00f1ff8;hex a01f40f9 e00f1ff8;";
    ensures result == (test==0 ? "" : mode==262144 ? "hex 1f0000ea;b.eq bad;" : "hex 1f0000ea;b.eq fault:precondition;")+
        table[0:n*22];
}
fn armArguments implements ArmArguments {
    let fault [mode] = mode==262144 ? "bad" : "fault:precondition";
    let guard [test,fault] = test==0 ? "" : "hex 1f0000ea;b.eq "+fault+";";
    return [guard,n,table] = guard+table[0:22*n];
}

// The two low bits distinguish a text handle from a writable view.
// The remaining bits are the element count, zero for a scalar.
intent ArmTag(width:0..1024,writes:0..16,unitName:string) -> 0..4098 {
    uses [];
    requires (writes==0 || width>0) && (unitName!="$string" || width==0);
    ensures result == (unitName=="$string" ? 1 : 4*width+(writes>0 ? 2 : 0)) &&
        result/4==width && result%4==(unitName=="$string" ? 1 : writes==0 ? 0 : 2);
}
fn armTag implements ArmTag {
    let mode [unitName,writes] = unitName=="$string" ? 1 : writes==0 ? 0 : 2;
    return [width,mode] = 4*width+mode;
}

// Tag bits 13..14 carry the numeric kind. Bits 2..12 encode a fixed
// width or a preceding scalar argument.
// The command reader resolves it once, before consuming any view cells.
intent ArmDescriptor(width:0..1024, name:0..65535, position:0..7, writes:0..16, unitName:string, outputId:0..11271, key:8..11271, kind:0..2) -> 0..20546 {
    uses [ArmTag];
    requires (writes==0 || width>0) && (unitName!="$string" || width==0 && kind==0) && (name==0 || width==1) && (outputId!=key || name!=0 && writes>0);
    ensures result == kind*8192+(unitName=="$string" ? 1 : 4*(name==0 ? width : 1025+position+(outputId==key ? 8 : 0))+(writes>0 ? 2 : 0));
}
proc armDescriptor implements ArmDescriptor {
    [name] if (name==0) { [kind,armTag,width,writes,unitName] return kind*8192+armTag(width,writes,unitName); }
    [kind,position,writes,outputId,key] return kind*8192+4*(1025+position+(outputId==key ? 8 : 0))+(writes==0 ? 0 : 2);
}

// STP X1,X2,[SP,#-16]! saves the signed bounds. STR X0,[SP,#-16]!
// places the tag first and preserves stack alignment. ORR X8,X8,X0
// accumulates the writer flag for the whole call.
intent ArmRecord() -> string {
    uses [];
    ensures result == "hex e10bbfa9 e00f1ff8 080100aa;";
}
fn armRecord implements ArmRecord {
    return [] = "hex e10bbfa9 e00f1ff8 080100aa;";
}

// Enter the self ABI check only for --self with the required name.
intent ArmFirstField(self:0..1,entryName:string) -> -1..2 {
    uses [];
    ensures result == (self==0 ? 0 : entryName=="machine" ? 2 : -1);
}
fn armFirstField implements ArmFirstField {
    return [self,entryName] = self==0 ? 0 : entryName=="machine" ? 2 : -1;
}

// Fields 2 through 5 are required by every self compiler. A missing
// mNextOutput selects the original ABI. Otherwise all five session
// fields must be single cells. Stop at the first malformed field.
intent ArmFieldName(step:2..10) -> string {
    uses [];
    ensures result == (step==2 ? "mImage" : step==3 ? "mImage2" : step==4 ? "mHost" :
        step==5 ? "mOutput" : step==6 ? "mNextOutput" : step==7 ? "currentFn" :
        step==8 ? "pureCount" : step==9 ? "proofHits" : "incremental");
}
fn armFieldName implements ArmFieldName {
    return [step] = step==2 ? "mImage" : step==3 ? "mImage2" : step==4 ? "mHost" :
        step==5 ? "mOutput" : step==6 ? "mNextOutput" : step==7 ? "currentFn" :
        step==8 ? "pureCount" : step==9 ? "proofHits" : "incremental";
}

// Fields above one advance in order. Terminal states indicate
// either a base/session error (-1/-2) or the selected session mode.
intent ArmNextField(step:2..10,cells:0..2097152) -> -2..10 {
    uses [];
    ensures result == (step==6 && cells==0 ? 0 : cells!=(step<=3 ? 1048576 : 1) ?
        (step<=5 ? -1 : -2) : step==10 ? 1 : step+1);
}
fn armNextField implements ArmNextField {
    let expected [step] = step<=3 ? 1048576 : 1;
    return [step,cells,expected] = step==6 && cells==0 ? 0 : cells!=expected ?
        (step<=5 ? -1 : -2) : step==10 ? 1 : step+1;
}

intent ArmBoundaryKind(raw:0..1, unitName:string) -> -3..-1 {
    uses [];
    ensures result==(raw==0 ? -3 : unitName=="$string" ? -1 : -2);
}
fn armBoundaryKind implements ArmBoundaryKind {
    return [raw,unitName] = raw==0 ? -3 : unitName=="$string" ? -1 : -2;
}

intent ArmSelfError(mode:-2..-1) -> string {
    uses [];
    ensures result==(mode== -1 ? "invalid self interface" : "invalid self session interface");
}
fn armSelfError implements ArmSelfError {
    return [mode] = mode== -1 ? "invalid self interface" : "invalid self session interface";
}

intent ArmNeg8<i64>(n:0..2097152) -> -16777216..0 {
    uses [];
    ensures result==n*-8;
}
fn armNeg8 implements ArmNeg8 {
    return [n] = n*-8;
}

intent ArmIsStream(frame:-3..-1) -> 0..1 {
    uses [];
    ensures result==(frame== -1 ? 1 : 0);
}
fn armIsStream implements ArmIsStream {
    return [frame] = frame== -1 ? 1 : 0;
}

intent ArmParamKey(s:0..1408,j:0..7) -> 0..11271 {
    uses [];
    ensures result==8*s+j;
}
fn armParamKey implements ArmParamKey {
    return [s,j] = 8*s+j;
}

intent ArmNextBound(f:1..1408,raw:0..1) -> 0..1408 {
    uses [];
    ensures result==(raw==1 ? f-1 : 0);
}
fn armNextBound implements ArmNextBound {
    return [f,raw] = raw==1 ? f-1 : 0;
}

intent ArmBoundaryCheck(raw:0..1,r:0..1,u:0..3) -> 0..1 {
    uses [];
    ensures result==(raw==0 || (r==1 && u>0) ? 1 : 0);
}
fn armBoundaryCheck implements ArmBoundaryCheck {
    return [raw,r,u] = raw==0 || (r==1 && u>0) ? 1 : 0;
}

buffer mHost[1];
buffer mOutput[1];
buffer mFlags[22];
buffer mNextOutput[1];

// Raw entries and checked commands share the same descriptor format.
// Only raw entries emit the session and the reachable boundary labels.
unverified proc mBoundary(entry,self,raw,mode,f) uses [armSelfError,armNeg8,armIsStream,armParamKey,armBoundaryCheck,armNextBound,size,bufIndex,failAt,armNextField,armFieldName,mStream,armSession,nb,listedMode,mPatch,armSystemRuntime,armRuntime,reached,boundaryUse,spec,arity,mExpr,paramUnit,updateCount,extent,armFrame,lower,upper,outUnit,armDescriptor,lengthName,lengthSlot,heapResult,realVar,armBoundaryKind,parameterRow] {
    [mode] while (mode>1) {
        [mode,armNextField,size,bufIndex,armFieldName]
            mode = armNextField(mode,size[bufIndex[armFieldName(mode)]]);
    }
    [mode] if (mode<0) {
        [failAt,armSelfError,mode] return failAt(0,"macos-arm64",armSelfError(mode));
    }
    [f,raw,entry] f = raw ? f : entry;
    [raw] if (raw) {
        // Buffer reservations below emit no text. The host store can
        // therefore use a forward reference to the same zero-fill region.
        [mStream,armSession,mode,self] mStream(armSession(mode,self));
        [nb] var b = nb[0];
        [b] while (b) {
            [listedMode,extent,b,mPatch,armNeg8,size]
                if ((listedMode[b] || extent[27656+b]) && mPatch(71000+b,armNeg8(size[b]))) {}
            [b] b = b-1;
        }
        [mPatch,entry] mPatch(65536+entry,15);
        [mStream,armSystemRuntime,mode,self] mStream(armSystemRuntime(mode,self));
        [mStream,armRuntime] if (mStream(armRuntime(2)) || mStream(armRuntime(3))) {}
    }
    // A command has one entry. A raw program visits the checked
    // prefix in reverse order, skipping unused boundaries.
    [f] while (f) {
        [armBoundaryCheck,raw,reached,f,boundaryUse] if (armBoundaryCheck(raw,reached[f],boundaryUse[f])) {
            [spec,f] var s = spec[f];
            [armBoundaryKind,raw,outUnit,s] var frame = armBoundaryKind(raw,outUnit[s]);
            [arity,f] var j = arity[f];
            [armIsStream,frame,mPatch,f,mStream,armFrame,j]
                if ((armIsStream(frame) && (mPatch(69000+f,-1) || mStream("hex 2a0080d2 02000014;"))) ||
                    mPatch(67000+f,-1) || mStream(armFrame(frame,j))) {}
            // Push in reverse order. Each descriptor is 32 bytes:
            // tag, padding, lower bound and upper bound. The optional
            // 16-byte string mode stays just below the frame.
            [j] while (j) {
                [j] j = j-1;
                [armParamKey,s,j] var k = armParamKey(s,j);
                [parameterRow,k] var d=parameterRow(k);
                [mPatch,lower,upper,k,armDescriptor,extent,d,lengthName,lengthSlot,updateCount,paramUnit,heapResult,s,realVar]
                    if (mPatch(lower[k],129) || mPatch(upper[k],130) ||
                        mPatch(armDescriptor(extent[d],lengthName[d],lengthSlot[d],updateCount[k],paramUnit[k],heapResult[s],k,realVar[d]),128)) {}
                [mStream] mStream("hex e10bbfa9 e00f1ff8 080100aa;");
            }
            // Commands keep the descriptors for output. Raw callers
            // discard them after validation, before the precondition.
            [mExpr,f,raw] mExpr(f,262144+raw);
        }
        [armNextBound,f,raw] f = armNextBound(f,raw);
    }
    [mStream,armRuntime,raw] return mStream(armRuntime(raw));
}
