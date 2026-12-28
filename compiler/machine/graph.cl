// A one-hop view for an editor. Never expand the bodies of other functions.
intent MachineShowLocation<i64>(at: 0..129048577) -> 0..0 {
    uses [SourceOwner, SourceNumber, GenericKey, GenericReport];
    effects [mRecords, mModuleName, mFileModule, files, mSourcePages, put, quote, num, len];
    ensures result == 0;
}
proc showLocation implements MachineShowLocation {
    [mSourcePages, at] var tag: 0..65568 = mSourcePages[at / 32768];
    [mSourceOwner, at, tag] var owner: 0..1024 = mSourceOwner(at, tag);
    [put] put("{\"file\":");
    [quote, files, owner] quote(files[owner]);
    [put] put(",\"line\":");
    [num, mSourceNumber, at, tag] num(mSourceNumber(at, tag));
    [mRecords] if (mRecords["@generic"] != 0) {
        [mModuleName, mFileModule, owner] var instance: 0..65535 = mModuleName[mFileModule[owner]];
        [instance, len] if (instance != 0 && len(instance) > 0 && len(instance) <= 63) {
            [mGenericKey, instance] var gk: 0..65535 = mGenericKey(instance);
            [mRecords, gk] var descriptor: -9223372036854775808..9223372036854775807 = mRecords[gk];
            [descriptor] if (descriptor > 0) {
                [descriptor] var elem: 0..65535 = descriptor % 65536;
                [descriptor] var fld: 0..9223372036854775807 = descriptor / 65536;
                [fld, elem, len] if (fld <= 65535 && len(elem) > 0 && len(elem) <= 63 && len(fld) <= 63) {
                    [put, mGenericReport, instance, elem, fld] put(mGenericReport(instance, elem, fld, 1));
                }
            }
        }
    }
    [put] put("}");
    [] return 0;
}

// Source and graph blocks publish one linked sequence. At the outer
// checked source block the caller owns the optional proof and closing brace.
unverified proc graphBlock(depth,safe) uses [realUnchecked,laneExpand,error,wire,need,readWord,peek,currentToken,procBlock,after,action,invLine,row,invDeps,edges,invExpr,graphExpr,rankLine,rankDeps,rankExpr,yes,graphBlock,no] {
    [depth] if (depth>48) { [error] error("limit"); }
    [wire] var json = wire[0]!=0;
    [need,json] need(json ? "[" : "{");
    [] var first = 0;
    [] var tail = 0;
    [json,readWord] var more = !json || !readWord("]");
    [json,more,safe,depth,peek,currentToken,readWord] while (json ? more : safe && !depth ? peek(currentToken,"$string")=="[" : !readWord("}")) {
        // procBlock parses exactly one statement. Nested blocks follow later.
        [realUnchecked,safe] realUnchecked[0] = !safe;
        [procBlock,safe,json] var i = procBlock(safe,json);
        [realUnchecked] realUnchecked[0] = 0;
        [tail] if (tail) { [after,tail,i] after[tail] = i; } else { [i] first = i; }
        [laneExpand,i,safe] tail = laneExpand(i,safe);
        [action,i] var k = action[i];
        [k] if (k=="if" || k=="while") {
            [safe,k] if (safe && k=="while") {
                [invLine,i,row,currentToken] invLine[i] = row(currentToken);
                [json] if (json) { [need] need("["); }
                else { [readWord] if (!readWord("invariant")) { [error] error("loop-invariant"); } }
                [invDeps,i,edges] invDeps[i] = edges();
                [json] if (json) { [need] need(","); }
                [invExpr,i,json,graphExpr] invExpr[i] = graphExpr(json);
                [need,json] need(json ? "," : ";");
                [rankLine,i,row,currentToken] rankLine[i] = row(currentToken);
                [json,readWord] if (!json && !readWord("decreases")) { [error] error("loop-decreases"); }
                [rankDeps,i,edges] rankDeps[i] = edges();
                [json] if (json) { [need] need(","); }
                [rankExpr,i,json,graphExpr] rankExpr[i] = graphExpr(json);
                [json] if (json) { [need] need("]"); }
                [need,json] need(json ? "," : ";");
            }
            [yes,i,graphBlock,depth,safe] yes[i] = graphBlock(depth+1,safe);
            [k,json,readWord] if (k=="if" && (json || readWord("else"))) {
                [json] if (json) { [need] need(","); }
                [no,i,graphBlock,depth,safe] no[i] = graphBlock(depth+1,safe);
            }
        }
        [json] if (json) { [need] need("]"); [readWord] more = readWord(","); }
    }
    [json,first] if (json && first) { [need] need("]"); }
    [first] return first;
}

// Modes 0..3 print source, graph, checks and effects. Effects list
// buffers first. Source and graph list them before the raw procedures.
// Checks visit the scheduled prefix only and summarize the raw suffix.
// Modes 4..7 report a fresh, cached, failed or denied proof as it happens.
unverified proc reportProcs(mode) uses [mCatalog,mByName,mQueue,precedes,mSavedContract,mSavedEffect,mReportOrder,mSignature,mReportPaths,mReportSplit,currentFn,mFileModule,mSourcePages,mSourceOwner,fnLine,mProofSite,warn,mProofCostLabel,mModuleName,warnNum,mProofCost,steps,proofStart,mFlags,files,mSourceNumber,put,showSource,num,nf,pureCount,nb,schedule,spec,bufName,size,reportHead,reportPaths,fnName,contract,exempt,multiResult,rawSummary,paths,split,bufferLabel,effectRecord,reportOpening,reportSeparator,reportIndex] {
    // Windowed projects keep only the requested reports. The proof
    // and effects follow global admission order. Contracts use the
    // normal lexical name ordering. Mode 8 emits that contract list.
    [mCatalog,mode] if (mCatalog[0]>1024 && (mode<4 || mode==8)) {
        [mCatalog] var total = mCatalog[0];
        [mode,mByName] if (mode==8 && !mByName[1]) {
            [] var index = 1;
            [index,total] while (index<=total) {
                [mByName,index] mByName[index] = index;
                [index] index = index+1;
            }
            [] var width = 1;
            [width,total] while (width<total) {
                [] index = 1;
                [index,width,total] while (index+width<=total) {
                    [index,width] var mid = index+width;
                    [mid,width,total] var stop = mid+width<=total ? mid+width : total+1;
                    [index] var right = index;
                    [right,mid] while (right<mid) {
                        [mQueue,right,index,mByName] mQueue[right-index] = mByName[right];
                        [right] right = right+1;
                    }
                    [] var left = 0;
                    [left,width] while (left<width) {
                        [right,stop,precedes,mCatalog,mQueue,left,mByName] if (right==stop ||
                                precedes(mCatalog[mQueue[left]],mCatalog[mByName[right]])) {
                            [mByName,index,mQueue,left] mByName[index] = mQueue[left];
                            [left] left = left+1;
                        } else {
                            [mByName,index,right] mByName[index] = mByName[right];
                            [right] right = right+1;
                        }
                        [index] index = index+1;
                    }
                    [stop] index = stop;
                }
                [width] width = width*2;
            }
        }
        [mode] if (mode==8) { [put] put("{\"version\":1,\"contracts\":["); }
        [mode] if (mode==3) { [put] put("{\"version\":1,\"buffers\":[],\"functions\":["); }
        [] var j = 1;
        [j,total] while (j<=total) {
            [mode] if (mode==2) {
                [mReportOrder,j] var g = mReportOrder[j];
                [put,reportHead,mCatalog,g,mSignature] stream put(reportHead(mCatalog[g],mSignature[g],0,0));
                [put,reportPaths,mReportPaths,g,mReportSplit] stream put(reportPaths("0123456789",mReportPaths[g],mReportSplit[g]));
            } else {
                [j] if (j>1) { [put] put(","); }
                [put,mode,mSavedContract,mByName,j,mSavedEffect,mReportOrder] put(mode==8 ? mSavedContract[mByName[j]] : mSavedEffect[mReportOrder[j]]);
            }
            [j] j = j+1;
        }
        [mode,put] return mode==2 ? 0 : put("]}");
    }
    // Cost reports stream on stderr so stdout still carries a correct
    // program, diagnostic JSON or verification report. No per-function log.
    [mode] if (mode>=4) {
        [currentFn] var ownerId = currentFn[0];
        [mFileModule,mSourcePages,mSourceOwner,fnLine,ownerId] var memberId = mFileModule[mSourceOwner(fnLine[ownerId],mSourcePages[fnLine[ownerId]/32768])];
        [mode,mProofSite,fnLine,ownerId] var at = mode>=6 ? mProofSite[0] : fnLine[ownerId];
        [warn,mProofCostLabel,mModuleName,memberId,fnName,ownerId,mode] warn(mProofCostLabel(
            mModuleName[memberId],fnName[ownerId],mode-4));
        [warnNum,mProofCost,steps,proofStart,mFlags] warnNum(mProofCost(steps[0],proofStart[0],mFlags[19],0));
        [warn] warn(" paths="); [warnNum,paths,ownerId] warnNum(paths[ownerId]);
        [warn] warn(" used="); [warnNum,mProofCost,steps,proofStart,mFlags] warnNum(mProofCost(steps[0],proofStart[0],mFlags[19],1));
        [warn] warn(" limit="); [warnNum,mFlags] warnNum(mFlags[19] ? mFlags[19] : 10000000);
        [warn,mFlags] warn(mFlags[12] && mFlags[19] ? " scope=module" : " scope=project");
        [mode] if (mode>=6) { [warn] warn(" error="); [warn,mProofSite] warn(mProofSite[2]); }
        [mode] if (mode==7) { [warn] warn(" required="); [warnNum,mProofSite] warnNum(mProofSite[1]); }
        [warn] warn(" at="); [warn,files,mSourcePages,mSourceOwner,at] warn(files[mSourceOwner(at,mSourcePages[at/32768])]);
        [warn] warn(":"); [warnNum,mSourcePages,mSourceNumber,at] warnNum(mSourceNumber(at,mSourcePages[at/32768])); [warn] return warn("\n");
    }
    [pureCount] var n = pureCount[0];
    [nf,n] var raw = nf[0]-n;
    [put,reportOpening,mode,raw] stream put(reportOpening(mode,raw));
    [] var i = 0;
    [i,mode,n,nf] while (i<(mode==2 ? n : nf[0])) {
        [i,mode,n] if (i==(mode==3 ? 0 : n)) {
            [mode] if (mode==1) { [put] put("],\"buffers\":["); }
            [] var b = 1;
            [b,nb] while (b<=nb[0]) {
                [put,bufferLabel,bufName,b,mode] stream put(bufferLabel(bufName[b],b,mode%2));
                [num,size,b] num(size[b]);
                [put,mode] put(mode ? "]" : "];\n");
                [b] b = b+1;
            }
        }
        [reportIndex,i,n,schedule] var f = reportIndex(i,n,i<n ? schedule[i] : 0);
        [mode] if (mode==2) {
            [put,reportHead,fnName,f,contract,exempt,multiResult,spec]
                stream put(reportHead(fnName[f],contract[f],exempt[f],multiResult[spec[f]]));
            [put,reportPaths,paths,f,split] stream put(reportPaths("0123456789",paths[f],split[f]));
        } else {
            [put,reportSeparator,mode,i,n,raw] stream put(reportSeparator(mode,i,n,raw));
            [mode] if (mode==3) { [effectRecord,f] effectRecord(f,2); }
            else { [showSource,f,mode] showSource(f,mode); }
        }
        [i] i = i+1;
    }
    [put,rawSummary,mode,raw,nb] stream put(rawSummary("0123456789",raw,nb[0],mode));
    [] return 0;
}
