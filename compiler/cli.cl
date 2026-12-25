// A reviewed contract snapshot lives outside the disposable cache. Compare
// the public pure function interfaces even when every proof is reusable.
buffer byName[1025];
buffer mergedNames[1025];
// Sort the index, never the declarations. Ten merge passes suffice
// even for 1024 reverse-ordered names with a long common prefix.
unverified proc contracts() uses [pureCount,byName,mergedNames,min,precedes,fnName,put,showSource] {
    [] var i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [byName,i] byName[i] = i;
        [i] i = i+1;
    }
    [] var width = 1;
    [width,pureCount] while (width<pureCount[0]) {
        [] i = 1;
        [i,width,pureCount] while (i+width<=pureCount[0]) {
            [i] var left = i;
            [i,width] var mid = i+width;
            [mid] var right = mid;
            [min,mid,width,pureCount] var stop = min(mid+width,pureCount[0]+1);
            [i] var j = i;
            [j,stop] while (j<stop) {
                [right,stop,left,mid,precedes,fnName,byName] if (right==stop || (left<mid && precedes(fnName[byName[left]],fnName[byName[right]]))) {
                    [mergedNames,j,byName,left] mergedNames[j] = byName[left];
                    [left] left = left+1;
                } else {
                    [mergedNames,j,byName,right] mergedNames[j] = byName[right];
                    [right] right = right+1;
                }
                [j] j = j+1;
            }
            [i,stop] while (i<stop) {
                [byName,i,mergedNames] byName[i] = mergedNames[i];
                [i] i = i+1;
            }
        }
        [width] width = width*2;
    }
    [put] put("{\"version\":1,\"contracts\":[");
    [] i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [i] if (i>1) { [put] put(","); }
        [byName,i] var f = byName[i];
        [showSource,f] showSource(f,2);
        [i] i = i+1;
    }
    [put] return put("]}");
}
unverified proc enforce(strict,lock,accessLock,preview) uses [strictViolation,projectPolicy,multiResult,spec,intentLine,intentName,nf,pureCount,exempt,issue,fnLine,fnName,baselinePath,capture,effects,contracts,matchFile] {
    [] var f = 1;
    [strict,projectPolicy,f,nf] while ((strict || projectPolicy[0]) && f<=nf[0]) {
        [spec,f] var s = spec[f];
        [strictViolation,f,pureCount,exempt,multiResult,s] var fault = strictViolation(f,pureCount[0],exempt[f],multiResult[s]);
        [fault] if (fault) {
            [issue,fault,fnLine,f,intentLine,s,fnName,intentName] issue(fault==1 ? fnLine[f] : intentLine[s],
                fault==1 ? "unverified-forbidden" : "unique-intent-required",fault==1 ? fnName[f] : intentName[s]);
        }
        [f] f = f+1;
    }
    // Each pair checks contracts first, then effects.
    [] var pos = 0;
    [pos] while (pos<4) {
        [baselinePath,pos,preview,projectPolicy,lock,accessLock] var path = baselinePath(pos,preview,projectPolicy[1,2],lock,accessLock);
        [path] if (path) {
            [capture] capture();
            [pos] if (pos%2) { [effects] effects(); } else { [contracts] contracts(); }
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
unverified proc diagnosticError(at,code,detail) uses [paramUnit,put,showLocation,quote,currentFn,fnName,pureCount,spec,intentName,arity,parameter,showNumber,low] {
    [put] put("{\"ok\":false,\"location\":"); [showLocation,at] showLocation(at);
    [put] put(",\"code\":"); [quote,code] quote(code);
    [put] put(",\"detail\":"); [quote,detail] quote(detail);
    [currentFn] var f = currentFn[0];
    [f] if (f) {
        [put] put(",\"function\":"); [quote,fnName,f] quote(fnName[f]);
        [f,pureCount] if (f<=pureCount[0]) {
            [spec,f] var s = spec[f];
            [put] put(",\"intent\":"); [quote,intentName,s] quote(intentName[s]);
            [code] if (code=="postcondition") {
                [put] put(",\"counterexample\":{");
                [] var j = 0;
                [j,arity,f] while (j<arity[f]) {
                    [j] if (j) { [put] put(","); }
                    [quote,parameter,s,j] quote(parameter[s*8+j]); [put] put(":");
                    [paramUnit,s,j] if (paramUnit[s*8+j]=="$string") { [quote] quote(""); }
                    else { [showNumber,low,j] showNumber(low[j],1); }
                    [j] j = j+1;
                }
                [put] put("}");
            }
        }
    }
    [put] return put("}\n");
}
unverified proc diagnosticOK() uses [isExempt,multiResult,spec,put,num,pureCount,nf,exempt,quote,fnName] {
    [put] put("{\"ok\":true,\"contracted\":"); [num,pureCount] num(pureCount[0]);
    [put] put(",\"exemptions\":[");
    [] var f = 1;
    [] var found = 0;
    [f,nf] while (f<=nf[0]) {
        [isExempt,f,pureCount,exempt] if (isExempt(1,f,pureCount[0],exempt[f])) {
            [found] if (found) { [put] put(","); }
            [quote,fnName,f] quote(fnName[f]);
            [] found = 1;
        }
        [f] f = f+1;
    }
    [] f = 1;
    [] found = 0;
    [f,pureCount] while (f<=pureCount[0]) {
        [multiResult,spec,f,exempt] if (multiResult[spec[f]] && !exempt[f]) {
            [put,found] put(found ? "," : "],\"relations\":[");
            [quote,fnName,f] quote(fnName[f]);
            [] found = 1;
        }
        [f] f = f+1;
    }
    [put] return put("]}\n");
}

unverified proc main() uses [installNames,builtinNames,diagnostics,diagnosticOK,emitModule,effects,nargs,warn,arg,incremental,cacheOpen,loadProgram,enforce,nf,pureCount,warnNum,complete,contracts,put,context,contextMode,optionMode,localGraph,commandMode,len,reportProcs,fnIndex,issue,emitProcs,emitPure,runPure] {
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
    [preview,command] command = preview ? (command=="preview-contracts" ? "contracts" : "effects") : command;
    [] var strict = 0;
    [] var lock = 0;
    [] var accessLock = 0;
    [] var cache = 0;
    [] var option = 1;
    [option,argc] while (option>0 && argc>3) {
        [arg,argc] var last = arg(argc-1);
        // A path or run argument can exceed the string bound. Such a word
        // cannot be a flag. Keep its original value for positional use.
        [optionMode,argc,len,arg,command,last,cache,preview,lock,accessLock] option =
            optionMode(argc,len(arg(argc-2))>4096 ? "" : arg(argc-2),command=="run" && last=="--",last=="--strict",
                !last,cache || preview,lock!=0,accessLock!=0);
        [option] if (option==-2) { [] return 2; }
        [option] if (option==1) { [] strict = 1; }
        [option] if (option==2) { [last] cache = last; }
        [option] if (option==3) { [last] lock = last; }
        [option] if (option==4) { [last] accessLock = last; }
        [argc,option] argc = argc-(option>1 ? 2 : option!=0);
    }
    [cache] if (cache) {
        [incremental,cacheOpen,cache] incremental[0] = cacheOpen(cache);
        [incremental] if (!incremental[0]) { [warn] warn("cache unavailable, full compilation\n"); }
    }
    [command,arg,argc] var links = command=="context" && argc>3 && arg(argc-1)=="--links";
    [argc,links] argc = argc-links;
    // Keep the original length check for a three-word report request.
    [commandMode,argc,len,command,links] var mode = commandMode(argc!=3 && len(command)>4096 ? "" : command,argc,links);
    [mode] if (mode<0) { [] return 2; }
    [diagnostics,command] diagnostics[0] = command=="diagnose";
    [loadProgram,arg] var seq = loadProgram(arg(2));
    [enforce,strict,lock,accessLock,preview] enforce(strict,lock,accessLock,preview);
    [preview] if (preview) { [warn] warn("candidate only: project baselines not compared\n"); }
    [diagnostics] if (diagnostics[0]) { [complete,diagnosticOK] return complete(diagnosticOK()); }
    [seq,command] if (seq && command!="check") {
        [warn] warn("unverified procedures: "); [warnNum,nf,pureCount] warnNum(nf[0]-pureCount[0]); [warn] warn("\n");
    }
    [command] if (command=="effects") { [effects] effects(); [complete,put] return complete(put("\n")); }
    [command] if (command=="contracts") { [contracts] contracts(); [complete,put] return complete(put("\n")); }
    [mode] if (mode==6) {
        // Argument 3 exists even for a batch --links query. Only the
        // effective count has changed, the argument vector is intact.
        [contextMode,argc,links,arg] var query = contextMode(argc,links,arg(3)=="--locals",arg(3)=="--links",
            argc==5 && (arg(4)=="--locals" || arg(4)=="--links"));
        [query] if (query<0) { [] return 2; }
        [query] if (!query) { [complete,context,arg] return complete(context(arg(3))); }
        [query] if (query==2) {
            [put,links] put(links ? "{\"version\":2,\"functions\":[" : "{\"version\":1,\"functions\":[");
            [] var i = 1;
            [i,nf] while (i<=nf[0]) {
                [i] if (i>1) { [put] put(","); }
                [localGraph,i,links] localGraph(i,"--locals",links);
                [i] i = i+1;
            }
            [complete,put] return complete(put("]}\n"));
        }
    }
    [mode] if (!mode) { [complete,reportProcs,command,seq] return complete(reportProcs(command=="graph",seq,command=="check")); }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) { [issue,mode,arg] issue(1,mode==6 ? "unknown-symbol" : "unknown-entry",arg(3)); }
    [mode] if (mode==6) {
        [localGraph,f,argc,arg,links] localGraph(f,argc==5 ? arg(4) : "--locals",links);
        [complete,put] return complete(put("\n"));
    }
    [mode] if (mode>=3) { [complete,emitModule,f,mode] return complete(emitModule(f,mode-3)); }
    [mode] if (mode==2) { [complete,f,pureCount,emitProcs,emitPure] return complete(f>pureCount[0] ? emitProcs(f) : emitPure(f)); }
    [f,pureCount] if (f>pureCount[0]) { [issue] return issue(1,"emit-c","compile procedures with the runtime"); }
    [complete,runPure,f,argc] return complete(runPure(f,argc));
}
