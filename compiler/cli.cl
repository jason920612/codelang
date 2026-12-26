// A reviewed contract snapshot lives outside the disposable cache. Compare
// the public pure function interfaces even when every proof is reusable.
buffer byName[1025];
buffer mergedNames[512];
// Declarations don't change between baseline checks and the final command.
// Sort only the first time, copying the left run into reusable scratch.
// The unread right suffix is already in place when the left run ends.
unverified proc contracts() uses [pureCount,byName,mergedNames,min,precedes,fnName,put,showSource] {
    [] var i = 1;
    [byName] if (!byName[1]) {
        [i,pureCount] while (i<=pureCount[0]) {
            [byName,i] byName[i] = i;
            [i] i = i+1;
        }
        [] var width = 1;
        [width,pureCount] while (width<pureCount[0]) {
            [] i = 1;
            [i,width,pureCount] while (i+width<=pureCount[0]) {
                [i,width] var mid = i+width;
                [min,mid,width,pureCount] var stop = min(mid+width,pureCount[0]+1);
                [i] var right = i;
                [right,mid] while (right<mid) {
                    [mergedNames,right,i,byName] mergedNames[right-i] = byName[right];
                    [right] right = right+1;
                }
                [] var left = 0;
                [left,width] while (left<width) {
                    [right,stop,precedes,fnName,mergedNames,left,byName] if (right==stop ||
                        precedes(fnName[mergedNames[left]],fnName[byName[right]])) {
                        [byName,i,mergedNames,left] byName[i] = mergedNames[left];
                        [left] left = left+1;
                    } else {
                        [byName,i,right] byName[i] = byName[right];
                        [right] right = right+1;
                    }
                    [i] i = i+1;
                }
                [stop] i = stop;
            }
            [width] width = width*2;
        }
    }
    [put] put("{\"version\":1,\"contracts\":[");
    [] i = 0;
    [i,pureCount] while (i<pureCount[0]) {
        [i] if (i) { [put] put(","); }
        [i] i = i+1;
        [showSource,byName,i] showSource(byName[i],2);
    }
    [put] return put("]}");
}
unverified proc enforce(strict,lock,accessLock,preview) uses [strictViolation,projectPolicy,multiResult,spec,intentLine,intentName,nf,pureCount,exempt,issue,fnLine,fnName,baselinePath,capture,reportProcs,contracts,matchFile] {
    [] var f = 1;
    [strict,projectPolicy,f,nf] while ((strict || projectPolicy[0]) && f<=nf[0]) {
        [spec,f] var s = spec[f];
        // Shift to -1 for success, 0 for an exemption and 1 for a nonunique result.
        [strictViolation,f,pureCount,exempt,multiResult,s] var fault = strictViolation(f,pureCount[0],exempt[f],multiResult[s])-1;
        [fault] if (fault>=0) {
            [issue,fault,fnLine,f,intentLine,s,fnName,intentName] issue(fault ? intentLine[s] : fnLine[f],
                fault ? "unique-intent-required" : "unverified-forbidden",fault ? intentName[s] : fnName[f]);
        }
        [f] f = f+1;
    }
    // Each pair checks contracts first, then effects.
    [] var pos = 0;
    [pos] while (pos<4) {
        [baselinePath,pos,preview,projectPolicy,lock,accessLock] var path = baselinePath(pos,preview,projectPolicy[1,2],lock,accessLock);
        [path] if (path) {
            [capture] capture();
            [pos] if (pos%2) { [reportProcs] reportProcs(3); } else { [contracts] contracts(); }
            [matchFile,path] if (!matchFile(path)) {
                [issue,pos,path] issue(1,pos%2 ? "effect-mismatch" : "contract-mismatch",path);
            }
        }
        [pos] pos = pos+1;
    }
    [] return 0;
}
buffer builtinNames[21];
// A separate command keeps stdout machine-readable and leaves the existing
// human diagnostic on stderr. Only attach a concrete, established witness.
buffer diagnostics[1];
buffer currentFn[1];
unverified proc diagnosticError(at,code,detail) uses [paramUnit,put,showLocation,quote,currentFn,fnName,spec,intentName,arity,parameter,showNumber,low] {
    [put] put("{\"ok\":false,\"location\":"); [showLocation,at] showLocation(at);
    [put] put(",\"code\":"); [quote,code] quote(code);
    [put] put(",\"detail\":"); [quote,detail] quote(detail);
    [currentFn] var f = currentFn[0];
    [f] if (f) {
        [put] put(",\"function\":"); [quote,fnName,f] quote(fnName[f]);
        [spec,f] var s = spec[f];
        [s] if (s) {
            [put] put(",\"intent\":"); [quote,intentName,s] quote(intentName[s]);
            [code] if (code=="postcondition") {
                [put] put(",\"counterexample\":{");
                [] var j = 0;
                [j,arity,f] while (j<arity[f]) {
                    [j] if (j) { [put] put(","); }
                    [quote,parameter,s,j] quote(parameter[s*8+j]); [put] put(":");
                    [paramUnit,s,j] if (paramUnit[s*8+j]=="$string") { [quote] quote(""); }
                    else { [put,showNumber,low,j] stream put(showNumber(low[j],1,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899")); }
                    [j] j = j+1;
                }
                [put] put("}");
            }
        }
    }
    [put] return put("}\n");
}

// Requested flags in OptionMode order. Strict uses the nonzero spelling
// of --strict. The three paired options keep the original path handles.
buffer cliFlags[4];
unverified proc main() uses [installNames,builtinNames,diagnostics,showEffects,emitModule,nargs,warn,arg,incremental,cacheOpen,loadProgram,enforce,nf,pureCount,warnNum,cliFlags,cacheCommit,proofHits,emitted,codeHits,contracts,put,context,contextMode,optionMode,localGraph,commandMode,len,reportProcs,fnIndex,issue,emitProcs,runPure] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc] if (argc<3) {
        [warn] warn("clc check|diagnose|contracts|effects|graph|source FILE\nclc preview-contracts|preview-effects FILE\nclc context FILE SYMBOL|--locals\nclc context FILE FUNCTION VARIABLE|--locals\nclc context FILE [FUNCTION [VARIABLE]] --links\nclc run FILE FUNCTION [ARGS]\nclc emit-c|emit-module|emit-header|emit-parallel FILE ENTRY\nOptional suffix: [--strict] [--require-contracts FILE] [--require-effects FILE] [--incremental PATH.clcache]\n");
        [] return 2;
    }
    [arg] var command = arg(1);
    [command] var preview = command=="preview-contracts" || command=="preview-effects";
    [] var option = 1;
    [option,argc] while (option>0 && argc>3) {
        [arg,argc] var last = arg(argc-1);
        // A path or run argument can exceed the string bound. Such a word
        // cannot be a flag. Keep its original value for positional use.
        [arg,argc] var flag = arg(argc-2);
        [optionMode,argc,len,flag,command,last,cliFlags,preview] option =
            optionMode(argc,len(flag)>4096 ? "" : flag,command=="run" && last=="--",last=="--strict",
                last,preview,cliFlags);
        [option] if (option==-2) { [] return 2; }
        [option] if (option>0) { [cliFlags,option,last] cliFlags[option-1] = last; }
        [argc,option] argc = argc-(option>1)-(option!=0);
    }
    [cliFlags] if (cliFlags[1]) {
        [incremental,cacheOpen,cliFlags] incremental[0] = cacheOpen(cliFlags[1]);
        [incremental] if (!incremental[0]) { [warn] warn("cache unavailable, full compilation\n"); }
    }
    [command,arg,argc] var links = command=="context" && argc>3 && arg(argc-1)=="--links";
    [argc,links] argc = argc-links;
    // Keep the original length check for a three-word report request.
    [commandMode,argc,len,command,links] var mode = commandMode(argc!=3 && len(command)>4096 ? "" : command,argc,links);
    [mode] if (mode<0) { [] return 2; }
    [diagnostics,mode] diagnostics[0] = mode==5;
    [loadProgram,arg] var seq = loadProgram(arg(2));
    [enforce,cliFlags,preview] enforce(cliFlags[0]!=0,cliFlags[2],cliFlags[3],preview);
    [preview] if (preview) { [warn] warn("candidate only: project baselines not compared\n"); }
    [] var status = 0;
    [diagnostics] if (diagnostics[0]) { [showEffects] status = showEffects(-1); }
    else {
        [seq,mode] if (seq && mode!=2) {
            [warn] warn("unverified procedures: "); [warnNum,nf,pureCount] warnNum(nf[0]-pureCount[0]); [warn] warn("\n");
        }
        [mode] if (mode<5) {
            [mode] if (mode==4) { [contracts] contracts(); }
            else { [reportProcs,mode] reportProcs(mode); }
            [mode] if (mode>=3) { [put] status = put("\n"); }
        } else {
            [arg] var ownerId = arg(3);
            // The original argv[3] also exists for a batch --links query.
            // Mode 3 here means an executable entry, outside the context cases.
            [mode,contextMode,argc,links,arg,ownerId] var query = mode==6 ?
                contextMode(argc,links,ownerId,argc==5 ? arg(4) : 0,"--locals","--links") : 3;
            [query] if (query<0) { [] return 2; }
            [query] if (!query) { [context,ownerId] status = context(ownerId); }
            else {
                [query] if (query==2) {
                    [put,links] put(links ? "{\"version\":2,\"functions\":[" : "{\"version\":1,\"functions\":[");
                    [] var i = 1;
                    [i,nf] while (i<=nf[0]) {
                        [i] if (i>1) { [put] put(","); }
                        [localGraph,i,links] localGraph(i,"--locals",links);
                        [i] i = i+1;
                    }
                    [put] status = put("]}\n");
                } else {
                    [fnIndex,ownerId] var f = fnIndex[ownerId];
                    [f] if (!f) { [issue,mode,ownerId] issue(1,mode==6 ? "unknown-symbol" : "unknown-entry",ownerId); }
                    [mode] if (mode==6) {
                        [localGraph,f,argc,arg,links] localGraph(f,argc==5 ? arg(4) : "--locals",links);
                        [put] status = put("\n");
                    } else {
                        [mode,emitModule,f,pureCount,emitProcs,issue,runPure,argc] status = mode>=8 ?
                            (mode==8 && f>pureCount[0] ? emitProcs(f) : emitModule(f,mode-9)) :
                            f>pureCount[0] ? issue(1,"emit-c","compile procedures with the runtime") : runPure(f,argc);
                    }
                }
            }
        }
    }
    // Only a successful command may publish the pending proof and code records.
    [status,incremental] if (!status && incremental[0]) {
        [cacheCommit] var saved = cacheCommit();
        [warn] warn("incremental verified="); [warnNum,pureCount,proofHits] warnNum(pureCount[0]-proofHits[0]);
        [warn] warn(" proof_hits="); [warnNum,proofHits] warnNum(proofHits[0]);
        [warn] warn(" emitted="); [warnNum,emitted,codeHits] warnNum(emitted[0]-codeHits[0]);
        [warn] warn(" code_hits="); [warnNum,codeHits] warnNum(codeHits[0]);
        [warn,saved] warn(saved==2 ? " cache=unchanged\n" : saved ? " cache=updated\n" : " cache=not-saved\n");
    }
    [status] return status;
}
