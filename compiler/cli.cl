// A reviewed contract snapshot lives outside the disposable cache. Compare
// the public pure function interfaces even when every proof is reusable.
buffer byName[1025];
buffer mergedNames[1025];
unverified proc precedes(a,b) uses [byte] {
    [] var i = 0;
    [byte,a,i] var x = byte(a,i);
    [byte,b,i] var y = byte(b,i);
    [x,y] while (x && x==y) {
        [i] i = i+1;
        [byte,a,i] x = byte(a,i);
        [byte,b,i] y = byte(b,i);
    }
    [x,y] return x<y;
}
// Sort the index, never the declarations. Ten merge passes suffice
// even for 1024 reverse-ordered names with a long common prefix.
unverified proc contracts() uses [pureCount,byName,mergedNames,min,precedes,fnName,put,showContract,spec] {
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
        [showContract,f,spec] showContract(f,spec[f],1);
        [put] put("}");
        [i] i = i+1;
    }
    [put] return put("]}");
}
unverified proc enforce(strict,lock,accessLock,preview) uses [isExempt,projectPolicy,multiResult,spec,intentLine,intentName,nf,pureCount,exempt,issue,fnLine,fnName,compareLock] {
    [strict,projectPolicy] if (strict || projectPolicy[0]) {
        [] var f = 1;
        [f,nf] while (f<=nf[0]) {
            [isExempt,f,pureCount,exempt] if (isExempt(1,f,pureCount[0],exempt[f])) {
                [issue,fnLine,f,fnName] issue(fnLine[f],"unverified-forbidden",fnName[f]);
            }
            [spec,f] var s = spec[f];
            [multiResult,s] if (multiResult[s]) { [issue,intentLine,s,intentName] issue(intentLine[s],"unique-intent-required",intentName[s]); }
            [f] f = f+1;
        }
    }
    // Explicit command-line requirements can add to a project policy, never replace it.
    [preview] if (!preview) {
        [projectPolicy,lock] if (projectPolicy[1] && projectPolicy[1]!=lock) { [compareLock,projectPolicy] compareLock(projectPolicy[1],0); }
        [projectPolicy,accessLock] if (projectPolicy[2] && projectPolicy[2]!=accessLock) { [compareLock,projectPolicy] compareLock(projectPolicy[2],1); }
    }
    [lock] if (lock) { [compareLock,lock] compareLock(lock,0); }
    [accessLock] if (accessLock) { [compareLock,accessLock] compareLock(accessLock,1); }
    [] return 0;
}
unverified proc compareLock(lock,access) uses [capture,contracts,effects,matchFile,issue] {
    [capture] capture();
    [access] if (access) { [effects] effects(); } else { [contracts] contracts(); }
    [matchFile,lock] if (!matchFile(lock)) {
        [issue,lock,access] issue(1,access ? "effect-mismatch" : "contract-mismatch",lock);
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

unverified proc main() uses [installNames,builtinNames,diagnostics,diagnosticOK,emitModule,effects,nargs,warn,arg,incremental,cacheOpen,loadProgram,enforce,nf,pureCount,warnNum,complete,contracts,put,context,variableContext,reportProcs,report,fnIndex,issue,emitProcs,emitPure,runPure] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc] if (argc<3) {
        [warn] warn("clc check|diagnose|contracts|effects|graph|source FILE\nclc preview-contracts|preview-effects FILE\nclc context FILE SYMBOL|--locals\nclc context FILE FUNCTION VARIABLE|--locals\nclc context FILE [FUNCTION [VARIABLE]] --links\nclc run FILE FUNCTION [ARGS]\nclc emit-c|emit-module|emit-header|emit-parallel FILE ENTRY\n");
        [warn] warn("Optional suffix: [--strict] [--require-contracts FILE] [--require-effects FILE] [--incremental PATH.clcache]\n");
        [] return 2;
    }
    [arg] var command = arg(1);
    [command] var preview = command=="preview-contracts" || command=="preview-effects";
    [preview] if (preview) { [command] command = command=="preview-contracts" ? "contracts" : "effects"; }
    [command] var entry = command=="run" || command=="emit-c" || command=="context" || command=="emit-module" || command=="emit-header" || command=="emit-parallel";
    [] var strict = 0;
    [] var lock = 0;
    [] var accessLock = 0;
    [] var cache = 0;
    [] var options = 1;
    [options,argc] while (options && argc>3) {
        [arg,argc] var last = arg(argc-1);
        [arg,argc] var flag = arg(argc-2);
        [command,last] if (command=="run" && last=="--") {
            [] options = 0;
            [argc] argc = argc-1;
        } else { [last] if (last=="--strict") {
            [] strict = 1;
            [argc] argc = argc-1;
        } else {
            [argc,flag] if (argc>=5 && (flag=="--incremental" || flag=="--require-contracts" || flag=="--require-effects")) {
                [last] if (!last) { [] return 2; }
                [flag] if (flag=="--incremental") {
                    [cache,preview] if (cache || preview) { [] return 2; }
                    [last] cache = last;
                } else {
                    [flag] if (flag=="--require-effects") {
                        [accessLock] if (accessLock) { [] return 2; }
                        [last] accessLock = last;
                    } else {
                        [lock] if (lock) { [] return 2; }
                        [last] lock = last;
                    }
                }
                [argc] argc = argc-2;
            } else { [] options = 0; }
        } }
    }
    [cache] if (cache) {
        [incremental,cacheOpen,cache] incremental[0] = cacheOpen(cache);
        [incremental] if (!incremental[0]) { [warn] warn("cache unavailable, full compilation\n"); }
    }
    [command,arg,argc] var links = command=="context" && argc>3 && arg(argc-1)=="--links";
    [links] if (links) { [argc] argc = argc-1; }
    [entry] if (entry) {
        [argc,command,links] if ((argc<4 && !links) || (command!="run" && argc!=4 && !(command=="context" && (argc==5 || (links && argc==3))))) { [] return 2; }
    } else {
        [argc,command] if (argc!=3 || (command!="check" && command!="diagnose" && command!="contracts" && command!="effects" && command!="source" && command!="graph")) { [] return 2; }
    }
    [diagnostics,command] diagnostics[0] = command=="diagnose";
    [loadProgram,arg] var seq = loadProgram(arg(2));
    [enforce,strict,lock,accessLock,preview] enforce(strict,lock,accessLock,preview);
    [preview] if (preview) { [warn] warn("candidate only: project baselines not compared\n"); }
    [diagnostics] if (diagnostics[0]) { [complete,diagnosticOK] return complete(diagnosticOK()); }
    [seq] if (seq) {
        [command] if (command!="check") {
            [warn] warn("unverified procedures: "); [warnNum,nf,pureCount] warnNum(nf[0]-pureCount[0]); [warn] warn("\n");
        }
    }
    [command] if (command=="effects") { [effects] effects(); [complete,put] return complete(put("\n")); }
    [command] if (command=="contracts") { [contracts] contracts(); [complete,put] return complete(put("\n")); }
    [command] if (command=="context") {
        [links] if (links) {
            [argc] if (argc==3) { [complete,variableContext] return complete(variableContext(0,0,1,1)); }
            [arg,argc] if (arg(3)=="--locals" || arg(3)=="--links" || (argc==5 && (arg(4)=="--locals" || arg(4)=="--links"))) { [] return 2; }
            [complete,variableContext,arg,argc] return complete(variableContext(arg(3),argc==5 ? arg(4) : "--locals",0,1));
        }
        [argc] if (argc==5) { [complete,variableContext,arg] return complete(variableContext(arg(3),arg(4),0,0)); }
        [arg] if (arg(3)=="--locals") { [complete,variableContext] return complete(variableContext(0,0,1,0)); }
        [complete,context,arg] return complete(context(arg(3)));
    }
    [entry] if (!entry) { [complete,seq,reportProcs,command,report] return complete(seq ? reportProcs(command) : report(command)); }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) { [issue,arg] issue(1,"unknown-entry",arg(3)); }
    [command] if (command=="emit-module" || command=="emit-header" || command=="emit-parallel") { [complete,emitModule,f,command] return complete(emitModule(f,command=="emit-header" ? 1 : command=="emit-parallel" ? 2 : 0)); }
    [command] if (command=="emit-c") { [complete,f,pureCount,emitProcs,emitPure] return complete(f>pureCount[0] ? emitProcs(f) : emitPure(f)); }
    [f,pureCount] if (f>pureCount[0]) { [issue] return issue(1,"emit-c","compile procedures with the runtime"); }
    [complete,runPure,f,argc] return complete(runPure(f,argc));
}
