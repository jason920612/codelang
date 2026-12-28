// Count the option itself plus its value, if any. Zero rejects an
// unknown option or one that is unavailable for this command.
intent ArmOptionWidth(option:0..8, mode:-2..6) -> 0..2 {
    uses [];
    ensures result == (option==0 || (mode!=6 && option!=1 && option!=5 && option!=6 &&
        !(option==8 && mode==2)) ? 0 : option>=4 && option<=7 ? 2 : 1);
}
proc armOptionWidth implements ArmOptionWidth {
    [option] if (option==0) { [] return 0; }
    [mode] if (mode!=6) {
        [option] if (option==1) { [] return 1; }
        [option] if (option==5 || option==6) { [] return 2; }
        [option,mode] return option==8 && mode==2 ? 1 : 0;
    }
    [option] return option>=4 && option<=7 ? 2 : 1;
}

// The first four codes feed reportProcs. Contract and exemption
// reports use their own serializers.
intent ArmReportMode(cmd:string) -> -2..6 {
    uses [];
    ensures result == (cmd=="source" ? 0 : cmd=="graph" ? 1 : cmd=="check" ? 2 :
        cmd=="effects" || cmd=="preview-effects" ? 3 :
        cmd=="contracts" || cmd=="preview-contracts" ? 4 : cmd=="exemptions" ? 5 : cmd=="build" ? 6 : cmd=="diagnose" ? -1 : -2);
}
fn armReportMode implements ArmReportMode {
    return [cmd] = cmd=="check" ? 2 : cmd=="graph" ? 1 : cmd=="source" ? 0 :
        cmd=="contracts" || cmd=="preview-contracts" ? 4 :
        cmd=="effects" || cmd=="preview-effects" ? 3 : cmd=="exemptions" ? 5 : cmd=="build" ? 6 : cmd=="diagnose" ? -1 : -2;
}

// Values are interned handles. A duplicate, an unavailable option or a
// missing value leaves the cell unchanged and returns the error sentinel.
intent ArmTakeOption(cell[1]:0..65535,width:0..2,value:0..65535,
                     position:0..2147483645,endIndex:1..2147483646) -> 0..2147483647 {
    uses [];
    requires position<endIndex && (position+1<endIndex || value==0);
    updates cell[0] = cell[0]!=0 ? cell[0] : width==2 ? value : width;
    ensures result == (cell[0]!=0 || width==0 || width==2 && value==0 ? endIndex+1 : position+width);
}
proc armTakeOption implements ArmTakeOption {
    [cell,width,value,position,endIndex] var nextArg =
        cell[0]!=0 || width==0 || width==2 && value==0 ? endIndex+1 : position+width;
    [cell,width,value] cell[0] = cell[0]!=0 ? cell[0] : width==2 ? value : width;
    [nextArg] return nextArg;
}

// A new path overrides -o only for incremental builds. Dash publishes
// on stdout. An incremental check never accepts a replacement path.
intent ArmRequest(flags[9]:0..65535,outputCell[1]:0..65535,nextPath:0..65535,
                  dash:1..65535,mode:-2..6,platform:-1..2,over:0..1) -> -1..1 {
    uses [];
    requires flags[8]<=1;
    updates outputCell[0] = mode==6 && flags[8]==1 && nextPath!=0 ?
        (nextPath==dash ? 0 : nextPath) : flags[7]==dash ? 0 : flags[7];
    ensures result == ((flags[2]==0 ? flags[3]!=0 : flags[1]!=0) || platform!=2 ||
        mode== -2 || over==1 ||
        (mode==6 ? flags[7]==0 : flags[8]==1 && nextPath!=0) ? -1 : flags[8]);
}
proc armRequest implements ArmRequest {
    [outputCell,mode,flags,nextPath,dash] outputCell[0] = mode==6 && flags[8]==1 && nextPath!=0 ?
        (nextPath==dash ? 0 : nextPath) : flags[7]==dash ? 0 : flags[7];
    [flags,platform,mode,over,nextPath] return (flags[2]==0 ? flags[3]!=0 : flags[1]!=0) || platform!=2 ||
        mode== -2 || over==1 ||
        (mode==6 ? flags[7]==0 : flags[8]==1 && nextPath!=0) ? -1 : flags[8];
}

// A raw build must enter a zero-argument raw procedure, a checked
// build must enter the contracted prefix.
intent ArmEntry(raw:0..1, mixed:0..1, id:1..1408, endId:0..1408, args:0..8, eff:0..65535) -> 0..2 {
    uses [];
    ensures result==(raw!=mixed || (mixed==1 ? id<=endId || args!=0 : id>endId) ? 0 : mixed==1 || eff>0 ? 2 : 1);
}
fn armEntry implements ArmEntry {
    return [raw,mixed,id,endId,args,eff] = raw==mixed && (raw==0 ? id<=endId : id>endId && args==0) ?
        (raw==1 || eff>0 ? 2 : 1) : 0;
}

intent ArmUsage() -> string {
    uses [];
    ensures result ==
        "clself build FILE ENTRY -o NEW_FILE [--target macos-arm64] [--strict|--allow-procedures [--self]]\nclself check|diagnose|source|graph|contracts|effects|exemptions FILE [--strict]\n--incremental for check or build: one further request per input line\n";
}
fn armUsage implements ArmUsage {
    return [] =
        "clself build FILE ENTRY -o NEW_FILE [--target macos-arm64] [--strict|--allow-procedures [--self]]\nclself check|diagnose|source|graph|contracts|effects|exemptions FILE [--strict]\n--incremental for check or build: one further request per input line\n";
}

intent ArmIsPreview(cmd:string) -> 0..1 {
    uses [];
    ensures result==(cmd=="preview-effects" || cmd=="preview-contracts" ? 1 : 0);
}
fn armIsPreview implements ArmIsPreview {
    return [cmd] = cmd=="preview-effects" || cmd=="preview-contracts" ? 1 : 0;
}

intent ArmEnforceMode(strict:0..65535,mode:-2..6) -> 0..2 {
    uses [];
    ensures result==(strict!=0 ? 1 : mode==6 ? 2 : 0);
}
fn armEnforceMode implements ArmEnforceMode {
    return [strict,mode] = strict!=0 ? 1 : mode==6 ? 2 : 0;
}

unverified proc machine() uses [armFrame,armIsPreview,armEnforceMode,effectList,divergesFn,armEntry,installNames,builtinNames,nargs,armOptionWidth,armUsage,arg,mOption,len,mFlags,cacheOpen,failAt,incremental,mNextOutput,mOutput,diagnostics,loadProgram,enforce,warn,projectPolicy,capture,put,finish,mExemptions,matchFile,issue,showEffects,contracts,armReportMode,reportProcs,fnIndex,pureCount,arity,armTakeOption,armRequest,summarize,mInit,mNext,mPos,armFirstField,mBoundary,nf,reached,mBlock,macHeader,mHost,mTarget,mPatch,mStream,spec,body,mExpr] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc,arg] var cmd = argc<3 ? "" : arg(1);
    [armReportMode,len,cmd] var mode = armReportMode(len(cmd)>4096 ? "" : cmd);
    [mode] var i = 3+(mode==6);
    [i,argc] while (i<argc) {
        [arg,i] var flag = arg(i);
        [mOption,len,flag] var choice = mOption(len(flag)>4096 ? "" : flag);
        [armTakeOption,mFlags,choice,armOptionWidth,mode,i,argc,arg]
            i = armTakeOption(mFlags[choice,1],armOptionWidth(choice,mode),
                i+1<argc ? arg(i+1) : 0,i,argc);
    }
    [armRequest,mFlags,mOutput,mNextOutput,mode,mTarget,mHost,len,i,argc] var request =
        armRequest(mFlags[0,9],mOutput,mNextOutput[0],"-",mode,
            mTarget(mHost[0],len(mFlags[4])>4096 ? "invalid" : mFlags[4]),i>argc);
    [request] if (request<0) {
        [warn,armUsage] warn(armUsage());
        [] return 2;
    }
    [request,cacheOpen] if (request && !cacheOpen(0)) {
        [failAt] return failAt(0,"macos-arm64","rebuild --self to enable incremental sessions");
    }
    [incremental,request] incremental[0] = request;
    [armIsPreview,cmd] var preview = armIsPreview(cmd);
    [diagnostics,mode] diagnostics[0] = mode<0;
    [loadProgram,arg] var seq = loadProgram(arg(2));
    [enforce,armEnforceMode,mFlags,mode,preview,warn]
        if (enforce(armEnforceMode(mFlags[1],mode),mFlags[5],mFlags[6],preview) ||
            preview && warn("candidate only: project baselines not compared\n")) {}
    [mFlags] var self = mFlags[3];
    [self] if (self) {
        [projectPolicy] if (!projectPolicy[1] || !projectPolicy[2]) {
            [failAt] return failAt(0,"macos-arm64","self build requires contract and effect baselines");
        }
        [capture,put,arg] if (capture() || put(arg(2)) || put(".limits.json")) {}
        [finish] var baseline = finish();
        [capture,mExemptions] if (capture() || mExemptions()) {}
        [matchFile,baseline] if (!matchFile(baseline)) {
            [issue,baseline] return issue(1,"exemption-mismatch",baseline);
        }
    }
    [mode] if (mode!=6) {
        [mode,showEffects,mExemptions,contracts,reportProcs] var status =
            mode<0 ? showEffects(mode) : mode==5 ? mExemptions() : mode==4 ? contracts() : reportProcs(mode);
        [mode,put,status] return mode>=3 ? put("\n") : status;
    }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) {
        [issue,arg] return issue(1,"unknown-entry",arg(3));
    }
    [armEntry,mFlags,seq,f,pureCount,arity,effectList,spec]
        seq = armEntry(mFlags[2],seq,f,pureCount[0],arity[f],effectList[spec[f]]);
    [seq] if (!seq) {
        [failAt] return failAt(0,"macos-arm64","expected a checked program or --allow-procedures with a zero-argument procedure");
    }
    [mInit,mNext,mPos] mInit(mNext,mPos,2);
    [summarize,f,mBoundary,self,seq,armFirstField,arg,pureCount]
        if (summarize(f) ||
            mBoundary(f,self,seq-1,armFirstField(self,arg(3)),pureCount[0])) {}
    [] i = 1;
    [i,nf] while (i<=nf[0]) {
        [reached,i] if (reached[i]) {
            [spec,divergesFn,i] var s = divergesFn[spec[i]] ? 0 : spec[i];
            [mPatch,i,mStream,armFrame,s,arity] if (mPatch(65536+i,-1) || mStream(armFrame(s,arity[i]))) {}
            [body,i] if (body[i]) { [mBlock,i,body,arity,s] mBlock(i,body[i],arity[i],s); }
            else { [mExpr,i] mExpr(i,0); }
        }
        [i] i = i+1;
    }
    [macHeader,self] return macHeader(self);
}
