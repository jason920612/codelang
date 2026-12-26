// Count the option itself plus its value, if any. Zero rejects an
// unknown option or one that is unavailable for this command.
intent ArmOptionWidth(option:0..8, building:0..1, checking:0..1) -> 0..2 {
    uses [];
    ensures result == (option==0 || (building==0 && option!=1 && option!=5 && option!=6 &&
        !(option==8 && checking==1)) ? 0 : option>=4 && option<=7 ? 2 : 1);
}
proc armOptionWidth implements ArmOptionWidth {
    [option] if (option==0) { [] return 0; }
    [building] if (building==0) {
        [option] if (option==1) { [] return 1; }
        [option] if (option==5 || option==6) { [] return 2; }
        [option,checking] return option==8 && checking==1 ? 1 : 0;
    }
    [option] return option>=4 && option<=7 ? 2 : 1;
}

// The first four codes feed reportProcs. Contract and exemption
// reports use their own serializers.
intent ArmReportMode(cmd:string) -> -1..5 {
    uses [];
    ensures result == (cmd=="source" ? 0 : cmd=="graph" ? 1 : cmd=="check" ? 2 :
        cmd=="effects" || cmd=="preview-effects" ? 3 :
        cmd=="contracts" || cmd=="preview-contracts" ? 4 : cmd=="exemptions" ? 5 : -1);
}
fn armReportMode implements ArmReportMode {
    return [cmd] = cmd=="check" ? 2 : cmd=="graph" ? 1 : cmd=="source" ? 0 :
        cmd=="contracts" || cmd=="preview-contracts" ? 4 :
        cmd=="effects" || cmd=="preview-effects" ? 3 : cmd=="exemptions" ? 5 : -1;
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
                  dash:1..65535,building:0..1,platform:-1..2) -> -1..1 {
    uses [];
    requires flags[8]<=1;
    updates outputCell[0] = building==1 && flags[8]==1 && nextPath!=0 ?
        (nextPath==dash ? 0 : nextPath) : flags[7]==dash ? 0 : flags[7];
    ensures result == ((flags[2]==0 ? flags[3]!=0 : flags[1]!=0) || platform!=2 ||
        (building==1 ? flags[7]==0 : flags[8]==1 && nextPath!=0) ? -1 : flags[8]);
}
proc armRequest implements ArmRequest {
    [outputCell,building,flags,nextPath,dash] outputCell[0] = building==1 && flags[8]==1 && nextPath!=0 ?
        (nextPath==dash ? 0 : nextPath) : flags[7]==dash ? 0 : flags[7];
    [flags,platform,building,nextPath] return (flags[2]==0 ? flags[3]!=0 : flags[1]!=0) || platform!=2 ||
        (building==1 ? flags[7]==0 : flags[8]==1 && nextPath!=0) ? -1 : flags[8];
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

unverified proc machine() uses [installNames,builtinNames,nargs,armOptionWidth,armUsage,arg,mOption,len,mFlags,cacheOpen,failAt,incremental,mNextOutput,mOutput,diagnostics,loadProgram,enforce,warn,projectPolicy,capture,put,finish,mExemptions,matchFile,issue,showEffects,contracts,armReportMode,reportProcs,fnIndex,pureCount,arity,exempt,fnLine,fnName,armTakeOption,armRequest,summarize,mInit,mNext,mPos,spec,mApplication,outUnit,mBoundary,nf,reached,mBlock,macHeader,mHost,mTarget] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc,arg] var cmd = argc<3 ? "" : arg(1);
    [cmd] var building = cmd=="build";
    [building] var i = 3+building;
    [i,argc] while (i<argc) {
        [arg,i] var flag = arg(i);
        [mOption,len,flag] var choice = mOption(len(flag)>4096 ? "" : flag);
        [armTakeOption,mFlags,choice,armOptionWidth,building,cmd,i,argc,arg]
            i = armTakeOption(mFlags[choice,1],armOptionWidth(choice,building,cmd=="check"),
                choice>=4 && choice<=7 && i+1<argc ? arg(i+1) : 0,i,argc);
    }
    [armRequest,mFlags,mOutput,mNextOutput,building,mTarget,mHost,len] var request =
        armRequest(mFlags,mOutput,mNextOutput[0],"-",building,
            mTarget(mHost[0],len(mFlags[4])>4096 ? "invalid" : mFlags[4]));
    [request,i,argc] if (request<0 || i>argc) {
        [warn,armUsage] warn(armUsage());
        [] return 2;
    }
    [request,cacheOpen] if (request && !cacheOpen(0)) {
        [failAt] return failAt(0,"macos-arm64","rebuild --self to enable incremental sessions");
    }
    [incremental,request] incremental[0] = request;
    [cmd] var preview = cmd=="preview-effects" || cmd=="preview-contracts";
    [diagnostics,cmd] diagnostics[0] = cmd=="diagnose";
    [loadProgram,arg] var seq = loadProgram(arg(2));
    [enforce,mFlags,preview] enforce(mFlags[1],mFlags[5],mFlags[6],preview);
    [preview] if (preview) {
        [warn] warn("candidate only: project baselines not compared\n");
    }
    [mFlags] if (mFlags[3]) {
        [projectPolicy] if (!projectPolicy[1] || !projectPolicy[2]) {
            [failAt] return failAt(0,"macos-arm64","self build requires contract and effect baselines");
        }
        [capture] capture();
        [put,arg] put(arg(2));
        [put] put(".limits.json");
        [finish] var baseline = finish();
        [capture] capture();
        [mExemptions] mExemptions();
        [matchFile,baseline] if (!matchFile(baseline)) {
            [issue,baseline] return issue(1,"exemption-mismatch",baseline);
        }
    }
    [building] if (!building) {
        [diagnostics] if (diagnostics[0]) {
            [showEffects] return showEffects(-1);
        }
        [armReportMode,len,cmd] var mode = armReportMode(len(cmd)>4096 ? "" : cmd);
        [mode] if (mode<0) {
            [warn,armUsage] warn(armUsage());
            [] return 2;
        }
        [mode,mExemptions,contracts,reportProcs] var status =
            mode==5 ? mExemptions() : mode==4 ? contracts() : reportProcs(mode);
        [mode,put,status] return mode>=3 ? put("\n") : status;
    }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) {
        [issue,arg] return issue(1,"unknown-entry",arg(3));
    }
    [mFlags,seq,f,pureCount,arity] if (mFlags[2]!=seq || seq!=(f>pureCount[0]) || seq && arity[f]) {
        [failAt] return failAt(0,"macos-arm64","expected a checked program or --allow-procedures with a zero-argument procedure");
    }
    [] i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [exempt,i] if (exempt[i]) {
            [issue,fnLine,i,fnName] return issue(fnLine[i],"unverified-forbidden",fnName[i]);
        }
        [i] i = i+1;
    }
    [summarize,f] summarize(f);
    [mInit,mNext,mPos] mInit(mNext,mPos,2);
    [seq] if (!seq) {
        [mApplication,f,arity,spec,outUnit] mApplication(f,arity[f],spec[f]*8,outUnit[spec[f]]);
    } else {
        [mBoundary,f,mFlags] mBoundary(f,mFlags[3]);
    }
    [] i = 1;
    [i,nf] while (i<=nf[0]) {
        [reached,i] if (reached[i]) {
            [mBlock,i,arity] mBlock(i,-1,arity[i]);
        }
        [i] i = i+1;
    }
    [macHeader,mFlags] return macHeader(mFlags[3]);
}
