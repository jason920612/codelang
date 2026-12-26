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
