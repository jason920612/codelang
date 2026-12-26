unverified proc mUsage() uses [warn] {
    [warn] warn("clself build FILE ENTRY -o NEW_FILE [--target windows-amd64|linux-amd64] [--strict [--events]|--allow-procedures [--self]]\n");
    [warn] warn("--events implies --strict and supplies the last scalar argument from each stdin line\n");
    [warn] warn("clself check|diagnose|source|graph|contracts|effects|exemptions FILE [--strict]\n");
    [warn] warn("--incremental for check or build: one further request per input line\n");
    [] return 2;
}

unverified proc machine() uses [installNames,builtinNames,nargs,mUsage,arg,mOption,len,mFlags,cacheOpen,mError,incremental,mNextOutput,mOutput,diagnostics,loadProgram,enforce,warn,projectPolicy,capture,put,finish,mExemptions,matchFile,issue,showEffects,contracts,commandMode,reportProcs,fnIndex,pureCount,arity,exempt,fnLine,fnName,mCompile,mHost] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc] if (argc<3) {
        [mUsage] return mUsage();
    }
    [arg] var cmd = arg(1);
    [cmd] var building = cmd=="build";
    [building] var i = 3+building;
    [i,argc] while (i<argc) {
        [arg,i] var flag = arg(i);
        [mOption,len,flag] var choice = flag=="--events" ? 9 : mOption(len(flag)>4096 ? "" : flag);
        [choice,mFlags,building,cmd] if (!choice || mFlags[choice] || !building && choice!=1 && choice!=5 && choice!=6 && !(choice==8 && cmd=="check")) {
            [mUsage] return mUsage();
        }
        [i] i = i+1;
        [choice] if (choice>=4 && choice<=7) {
            [i,argc,arg] if (i>=argc || !arg(i)) {
                [mUsage] return mUsage();
            }
            [mFlags,choice,arg,i] mFlags[choice] = arg(i);
            [i] i = i+1;
        } else {
            [mFlags,choice] mFlags[choice] = 1;
        }
    }
    [mFlags] var strict = mFlags[1] || mFlags[9];
    [mFlags] var raw = mFlags[2];
    [mFlags] var self = mFlags[3];
    [mFlags] var platform = mFlags[4];
    [building,mFlags] if (building && !mFlags[7]) {
        [mUsage] return mUsage();
    }
    [mFlags] if (mFlags[8]) {
        [cacheOpen] if (!cacheOpen(0)) {
            [mError] return mError("rebuild --self to enable incremental sessions");
        }
        [incremental] incremental[0] = 1;
        [mNextOutput] if (mNextOutput[0]) {
            [building] if (!building) {
                [mUsage] return mUsage();
            }
            [mFlags,mNextOutput] mFlags[7] = mNextOutput[0];
        }
    }
    [mOutput,mFlags] mOutput[0] = mFlags[7]=="-" ? 0 : mFlags[7];
    [strict,raw,self,i,argc,platform] if (strict && raw || self && !raw || i>argc || platform && platform!="windows-amd64" && platform!="linux-amd64") {
        [mUsage] return mUsage();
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
            [mError] return mError("self build requires contract and effect baselines");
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
        [cmd] if (cmd=="contracts" || cmd=="preview-contracts") {
            [contracts] contracts();
            [put] return put("\n");
        }
        [commandMode,len,cmd] var mode = commandMode(len(cmd)>4096 ? "" : cmd,3,0);
        [mode] if (mode<0 || mode>3) {
            [mUsage] return mUsage();
        }
        [reportProcs,mode] reportProcs(mode);
        [mode,put] return mode==3 ? put("\n") : 0;
    }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) {
        [issue,arg] return issue(1,"unknown-entry",arg(3));
    }
    [raw,seq,f,pureCount,arity] if (raw!=seq || raw!=(f>pureCount[0]) || raw && arity[f]) {
        [mError] return mError("expected a checked program or --allow-procedures with a zero-argument procedure");
    }
    [] i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [exempt,i] if (exempt[i]) {
            [issue,fnLine,i,fnName] return issue(fnLine[i],"unverified-forbidden",fnName[i]);
        }
        [i] i = i+1;
    }
    [mCompile,f,platform,mHost,self] return mCompile(f,platform ? platform=="windows-amd64" : mHost[0],self);
}
