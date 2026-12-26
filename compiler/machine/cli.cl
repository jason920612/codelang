// Options are unique. Values 4..7 and 10..11 take an argument.
intent MachineOption(key: string) -> 0..12 {
    uses [];
    ensures result == (key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : key=="--incremental" ? 8 :
        key=="--events" ? 9 : key=="--module" ? 10 : key=="--require-modules" ? 11 : key=="--separate" ? 12 : 0);
}
fn mOption implements MachineOption {
    return [key] = key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : key=="--incremental" ? 8 :
        key=="--events" ? 9 : key=="--module" ? 10 : key=="--require-modules" ? 11 : key=="--separate" ? 12 : 0;
}

// A rejected or duplicate option must not consume a following argument.
// Only commands whose output survives body reclamation can use --separate.
intent MachineOptionUse(flagId:0..12, present:0..1, command:string) -> 0..2 {
    uses [];
    ensures result==(present==1 || flagId==0 ? 0 :
        command!="build" && (flagId==2 || flagId==3 || flagId==4 || flagId==7 || flagId==9) ? 0 :
        flagId==8 && command!="check" && command!="build" ? 0 :
        flagId==12 && command!="build" && command!="check" && command!="diagnose" &&
            command!="contracts" && command!="effects" && command!="modules" &&
            command!="preview-contracts" && command!="preview-effects" && command!="preview-modules" ? 0 :
        (flagId>=4 && flagId<=7) || flagId==10 || flagId==11 ? 2 : 1);
}
proc mOptionUse implements MachineOptionUse {
    [present,flagId] if (present==1 || flagId==0) { [] return 0; }
    [command] if (command!="build") {
        [flagId] if (flagId==2 || flagId==3 || flagId==4 || flagId==7 || flagId==9) { [] return 0; }
        [flagId,command] if (flagId==8 && command!="check") { [] return 0; }
        [flagId,command] if (flagId==12 && command!="check" && command!="diagnose" &&
                command!="contracts" && command!="effects" && command!="modules" &&
                command!="preview-contracts" && command!="preview-effects" && command!="preview-modules") {
            [] return 0;
        }
    }
    [flagId] return flagId>=4 && flagId<=7 || flagId==10 || flagId==11 ? 2 : 1;
}

intent MachineUsage() -> string {
    uses [];
    ensures result == "clself build FILE ENTRY -o NEW_FILE [--target windows-amd64|linux-amd64] [--strict [--events]|--allow-procedures [--self]]\n--events implies --strict and supplies the last scalar argument from each stdin line\nclself check|diagnose|source|graph|contracts|effects|modules|exemptions FILE [--strict]\n--incremental for check or build: one further request per input line\n--module NAME selects one module and its declared dependencies in a modular project\n--require-modules FILE checks the public module graph\n--separate processes a modular project one module at a time for build, check, diagnose and baseline reports\n";
}
fn mUsage implements MachineUsage {
    return [] = "clself build FILE ENTRY -o NEW_FILE [--target windows-amd64|linux-amd64] [--strict [--events]|--allow-procedures [--self]]\n--events implies --strict and supplies the last scalar argument from each stdin line\nclself check|diagnose|source|graph|contracts|effects|modules|exemptions FILE [--strict]\n--incremental for check or build: one further request per input line\n--module NAME selects one module and its declared dependencies in a modular project\n--require-modules FILE checks the public module graph\n--separate processes a modular project one module at a time for build, check, diagnose and baseline reports\n";
}

unverified proc machine() uses [installNames,builtinNames,nargs,mUsage,arg,mOption,mOptionUse,len,mFlags,cacheOpen,mError,incremental,mNextOutput,mOutput,diagnostics,loadProgram,enforce,warn,projectPolicy,capture,put,finish,mExemptions,matchFile,issue,showEffects,contracts,commandMode,reportProcs,fnIndex,pureCount,arity,exempt,fnLine,fnName,mCompile,mHost,mFileModule,sourceFile,spec,intentLine,mModuleDefinition,mModuleLeft,mModulePublic,uses,edge,impl,seen,mModuleAccess,mModuleUse,mModuleRow,fileCount,mModuleLine,mModuleName,mModuleImports,mModuleSlots,quote,mModuleFile,mModuleEntry,mModuleIndex,mModuleCell,mModuleLock,mSeparate,mMark,mApplication,mLink] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc] if (argc<3) {
        [warn,mUsage] warn(mUsage()); [] return 2;
    }
    [arg] var cmd = arg(1);
    [cmd] var building = cmd=="build";
    [building] var i = 3+building;
    [i,argc] while (i<argc) {
        [arg,i] var flag = arg(i);
        [mOption,len,flag] var choice = mOption(len(flag)>4096 ? "" : flag);
        [mOptionUse,choice,mFlags,len,cmd] var optionUse = mOptionUse(choice,mFlags[choice]!=0,len(cmd)>4096 ? "" : cmd);
        [optionUse] if (!optionUse) {
            [warn,mUsage] warn(mUsage()); [] return 2;
        }
        [i] i = i+1;
        [optionUse] if (optionUse==2) {
            [i,argc,arg] if (i>=argc || !arg(i)) {
                [warn,mUsage] warn(mUsage()); [] return 2;
            }
            [mFlags,choice,arg,i] mFlags[choice] = arg(i);
            [i] i = i+1;
        } else {
            [mFlags,choice] mFlags[choice] = 1;
        }
    }
    [mFlags] var separate = mFlags[12];
    [mFlags,separate] var strict = separate || mFlags[1] || mFlags[9] || mFlags[10];
    [mFlags] var raw = mFlags[2];
    [mFlags] var self = mFlags[3];
    [mFlags] var platform = mFlags[4];
    [building,mFlags] if (building && !mFlags[7]) {
        [warn,mUsage] warn(mUsage()); [] return 2;
    }
    [mFlags] if (mFlags[8]) {
        [cacheOpen] if (!cacheOpen(0)) {
            [mError] return mError("rebuild --self to enable incremental sessions");
        }
        [incremental] incremental[0] = 1;
        [mNextOutput] if (mNextOutput[0]) {
            [building] if (!building) {
                [warn,mUsage] warn(mUsage()); [] return 2;
            }
            [mFlags,mNextOutput] mFlags[7] = mNextOutput[0];
        }
    }
    [mOutput,mFlags] mOutput[0] = mFlags[7]=="-" ? 0 : mFlags[7];
    [strict,raw,self,i,argc,platform] if (strict && raw || self && !raw || i>argc || platform && platform!="windows-amd64" && platform!="linux-amd64") {
        [warn,mUsage] warn(mUsage()); [] return 2;
    }
    [cmd] var preview = cmd=="preview-effects" || cmd=="preview-contracts" || cmd=="preview-modules";
    [diagnostics,cmd] diagnostics[0] = cmd=="diagnose";
    [platform,mHost] var windows = platform ? platform=="windows-amd64" : mHost[0];
    [] var seq = 0;
    [] var startLabel = 0;
    [separate] if (separate) {
        [mSeparate,arg,building,windows] startLabel = mSeparate(arg(2),building ? arg(3) : 0,windows);
    } else {
        [loadProgram,arg] seq = loadProgram(arg(2));
    }
    [enforce,strict,mFlags,preview] enforce(strict,mFlags[5],mFlags[6],preview);
    // Recheck ownership and visibility on every request. A proof or
    // code hit cannot stand in for the current manifest's permissions.
    [mFileModule] var modular = mFileModule[1]!=0;
    [cmd] var mapRequest = cmd=="modules" || cmd=="preview-modules";
    [modular,mFlags,mapRequest] if (!modular && (mFlags[10] || mFlags[11] || mapRequest)) {
        [issue,arg] return issue(1,"expected-modules",arg(2));
    }
    [modular] if (modular) {
        [] var unitId = 1;
        [unitId,pureCount] while (unitId<=pureCount[0]) {
            [sourceFile,fnLine,unitId] var home = sourceFile(fnLine[unitId]);
            [mFileModule,home] var owner = mFileModule[home];
            [spec,unitId] var signature = spec[unitId];
            [sourceFile,intentLine,signature] var declaredIn = sourceFile(intentLine[signature]);
            [mModuleDefinition,mModuleLeft,owner,mFileModule,declaredIn,mModulePublic,fnName,unitId] var valid =
                mModuleDefinition(mModuleLeft[owner,1],owner,mFileModule[declaredIn],mModulePublic[fnName[unitId]]);
            [valid] if (valid<0) {
                [issue,fnLine,unitId,valid,fnName] return issue(fnLine[unitId],
                    valid== -2 ? "split-module-definition" : "wrong-export-owner",fnName[unitId]);
            }
            [uses,signature] var pos = uses[signature];
            [edge,pos] while (edge[pos]) {
                [impl,seen,pos] var callee = impl[seen[pos]];
                [sourceFile,fnLine,callee] var otherFile = sourceFile(fnLine[callee]);
                [mModuleAccess,mModuleUse,mModuleCell,home,otherFile,owner,mFileModule,mModulePublic,fnName,callee] var access =
                    mModuleAccess(mModuleUse[mModuleCell(home,otherFile),1],owner,mFileModule[otherFile],mModulePublic[fnName[callee]]);
                [access] if (access<0) {
                    [issue,fnLine,unitId,access,fnName,callee] return issue(fnLine[unitId],
                        access== -2 ? "private-function" : "missing-import",fnName[callee]);
                }
                [pos] pos = pos+1;
            }
            [unitId] unitId = unitId+1;
        }
        [] var fileId = 1;
        [fileId,fileCount] while (fileId<=fileCount[0]) {
            [mFileModule,fileId] var member = mFileModule[fileId];
            [mModuleLeft,member] if (mModuleLeft[member]) {
                [issue,mModuleLine,member,mModuleName] return issue(mModuleLine[member],"missing-export",mModuleName[member]);
            }
            [mModuleRow,member] var d = mModuleRow(member,0);
            [mModuleImports,d] while (mModuleImports[d]) {
                [mModuleImports,d] var provider = mModuleImports[d];
                [mModuleUse,mModuleCell,fileId,mModuleSlots,provider] if (mModuleUse[mModuleCell(fileId,mModuleSlots[provider])]!=2) {
                    [issue,mModuleLine,member,mModuleName,provider] return issue(mModuleLine[member],"unused-import",mModuleName[provider]);
                }
                [d] d = d+1;
            }
            [fileId] fileId = fileId+1;
        }
    }
    [preview] if (preview) {
        [warn] warn("candidate only: project baselines not compared\n");
    }
    [mapRequest,mModuleLock,preview,mFlags] if (mapRequest || mFlags[11] || !preview && mModuleLock[0]) {
        [capture] capture();
        [put] put("{\"modules\":[");
        [] var fileNo = 1;
        [fileNo,fileCount] while (fileNo<=fileCount[0]) {
            [fileNo] if (fileNo!=1) { [put] put(","); }
            [mFileModule,fileNo] var unit = mFileModule[fileNo];
            [put] put("{\"name\":"); [quote,mModuleName,unit] quote(mModuleName[unit]);
            [put] put(",\"file\":"); [quote,mModuleFile,unit] quote(mModuleFile[unit]);
            [put] put(",\"uses\":[");
            [mModuleRow,unit] var first = mModuleRow(unit,0);
            [first] var scan = first;
            [mModuleImports,scan] while (mModuleImports[scan]) {
                [scan,first] if (scan!=first) { [put] put(","); }
                [quote,mModuleName,mModuleImports,scan] quote(mModuleName[mModuleImports[scan]]);
                [scan] scan = scan+1;
            }
            [put] put("],\"exports\":[");
            [] var comma = 0;
            [] var j = 1;
            [j,pureCount] while (j<=pureCount[0]) {
                [mModulePublic,fnName,j,unit] if (mModulePublic[fnName[j]]==unit) {
                    [comma] if (comma) { [put] put(","); }
                    [quote,fnName,j] quote(fnName[j]);
                    [] comma = 1;
                }
                [j] j = j+1;
            }
            [put] put("]}");
            [fileNo] fileNo = fileNo+1;
        }
        [put] put("]}");
        [finish] var listing = finish();
        [preview] var step = preview ? 1 : 0;
        [step] while (step<2) {
            [step,mModuleLock,mFlags] var wanted = step ? mFlags[11] : mModuleLock[0];
            [wanted] if (wanted) {
                [capture] capture();
                [put,listing] put(listing);
                [matchFile,wanted] if (!matchFile(wanted)) {
                    [issue,wanted] return issue(1,"module-mismatch",wanted);
                }
            }
            [step] step = step+1;
        }
        [mapRequest] if (mapRequest) {
            [put,listing] put(listing);
            [put] return put("\n");
        }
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
            [warn,mUsage] warn(mUsage()); [] return 2;
        }
        [reportProcs,mode] reportProcs(mode);
        [mode,put] return mode==3 ? put("\n") : 0;
    }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) {
        [issue,arg] return issue(1,"unknown-entry",arg(3));
    }
    [modular,mModuleEntry,mFileModule,sourceFile,fnLine,f,mModulePublic,fnName,mModuleIndex,mFlags] if (modular &&
        !mModuleEntry(mFileModule[sourceFile(fnLine[f])],mModulePublic[fnName[f]],mModuleIndex[mFlags[10]])) {
        [issue,fnLine,f,fnName] return issue(fnLine[f],"module-entry",fnName[f]);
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
    [separate] if (separate) {
        [mMark,startLabel] mMark(startLabel);
        [mApplication,f] mApplication(f);
        [mLink] return mLink();
    }
    [mCompile,f,windows,self] return mCompile(f,windows,self);
}
