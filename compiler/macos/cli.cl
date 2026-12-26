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

intent ArmUsage() -> string {
    uses [];
    ensures result ==
        "clself build FILE ENTRY -o NEW_FILE [--target macos-arm64] [--strict|--allow-procedures [--self]]\n" +
        "clself check|diagnose|source|graph|contracts|effects|exemptions FILE [--strict]\n" +
        "--incremental for check or build: one further request per input line\n";
}
fn armUsage implements ArmUsage {
    return [] =
        "clself build FILE ENTRY -o NEW_FILE [--target macos-arm64] [--strict|--allow-procedures [--self]]\n" +
        "clself check|diagnose|source|graph|contracts|effects|exemptions FILE [--strict]\n" +
        "--incremental for check or build: one further request per input line\n";
}

unverified proc machine() uses [installNames,builtinNames,nargs,armOptionWidth,armUsage,arg,mOption,len,mFlags,cacheOpen,failAt,incremental,mNextOutput,mOutput,diagnostics,loadProgram,enforce,warn,projectPolicy,capture,put,finish,mExemptions,matchFile,issue,showEffects,contracts,commandMode,reportProcs,fnIndex,pureCount,arity,exempt,fnLine,fnName,mCompile,mHost,mTarget] {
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
        [armOptionWidth,choice,building,cmd] var width = armOptionWidth(choice,building,cmd=="check");
        [width,mFlags,choice,i,argc,arg] if (!width || mFlags[choice] || width==2 && (i+1>=argc || !arg(i+1))) {
            [warn,armUsage] warn(armUsage());
            [] return 2;
        }
        [mFlags,choice,width,arg,i] mFlags[choice] = width==2 ? arg(i+1) : 1;
        [i,width] i = i+width;
    }
    [mFlags] var strict = mFlags[1];
    [mFlags] var raw = mFlags[2];
    [mFlags] var self = mFlags[3];
    [mTarget,mHost,mFlags,len] var platform = mTarget(mHost[0],len(mFlags[4])>4096 ? "invalid" : mFlags[4]);

    [mFlags,building] if (mFlags[8] && (!building || mFlags[7])) {
        [cacheOpen] if (!cacheOpen(0)) {
            [failAt] return failAt(0,"macos-arm64","rebuild --self to enable incremental sessions");
        }
        [incremental] incremental[0] = 1;
        [mNextOutput,building] if (building && mNextOutput[0]) {
            [mFlags,mNextOutput] mFlags[7] = mNextOutput[0];
        }
    }
    [mOutput,mFlags] mOutput[0] = mFlags[7]=="-" ? 0 : mFlags[7];
    [strict,raw,self,i,argc,platform,building,mFlags,mNextOutput] if ((raw ? strict : self) || i>argc ||
        platform<0 || (building ? !mFlags[7] : mFlags[8] && mNextOutput[0])) {
        [warn,armUsage] warn(armUsage());
        [] return 2;
    }
    [cmd] var preview = cmd=="preview-effects" || cmd=="preview-contracts";
    [diagnostics,cmd] diagnostics[0] = cmd=="diagnose";
    [loadProgram,arg] var seq = loadProgram(arg(2));
    [enforce,strict,mFlags,preview] enforce(strict,mFlags[5],mFlags[6],preview);
    [preview] if (preview) {
        [warn] warn("candidate only: project baselines not compared\n");
    }
    [self] if (self) {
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
        [cmd] if (cmd=="exemptions") {
            [mExemptions] mExemptions();
            [put] return put("\n");
        }
        [diagnostics] if (diagnostics[0]) {
            [showEffects] return showEffects(-1);
        }
        [commandMode,len,cmd] var mode = commandMode(len(cmd)>4096 ? "" : cmd,3,0);
        [mode] if (mode==4) {
            [contracts] contracts();
            [put] return put("\n");
        }
        [mode] if (mode<0 || mode>3) {
            [warn,armUsage] warn(armUsage());
            [] return 2;
        }
        [reportProcs,mode] reportProcs(mode);
        [mode,put] return mode==3 ? put("\n") : 0;
    }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) {
        [issue,arg] return issue(1,"unknown-entry",arg(3));
    }
    [raw,seq,f,pureCount,arity] if (raw!=seq || raw!=(f>pureCount[0]) || raw && arity[f]) {
        [failAt] return failAt(0,"macos-arm64","expected a checked program or --allow-procedures with a zero-argument procedure");
    }
    [] i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [exempt,i] if (exempt[i]) {
            [issue,fnLine,i,fnName] return issue(fnLine[i],"unverified-forbidden",fnName[i]);
        }
        [i] i = i+1;
    }
    [mCompile,f,platform,self] return mCompile(f,platform,self);
}
