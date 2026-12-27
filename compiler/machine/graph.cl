// Checked declarations never use the raw suffix. After the pure
// prefix has been verified, extra procedure labels may occupy the gap
// below the first boundary stub (67001). Buffer IDs start at 71001.
intent ProcedureLimit(checkedCount:0..1024) -> 1024..1408 {
    uses [];
    ensures result==(checkedCount<384 ? checkedCount+1024 : 1408) &&
        result-checkedCount<=1024 && 65536+result<67001 &&
        result*64+63<90176 && result*8+7<11272;
}
fn mProcedureLimit implements ProcedureLimit {
    return [checkedCount] = checkedCount>=384 ? 1408 : checkedCount+1024;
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
// Source permits buffers between procedures. A version 2 graph puts
// buffers first, then requires at least one explicit unverified procedure.
// Each path enters readProcs just before the procedure name.
unverified proc graphProcs(json) uses [mProcedureLimit,pureCount,nf,nb,nextIndex,error,bufLine,row,readWord,builtin,len,builtinNames,registerSymbol,bufIndex,bufName,issue,need,size,integer,currentToken,readProcs,peek,field] {
    [nf,mProcedureLimit,pureCount] nf[1] = mProcedureLimit(pureCount[0]);
    [json] if (json) { [field] field("buffers",0); [need] need("["); }
    [json,readWord] var more = json && !readWord("]");
    [more,json,peek,currentToken] while (json ? more : peek(currentToken,"$string")) {
        [json,readWord] if (json || readWord("buffer")) {
            [json] if (json) { [need] need("["); }
            [nb,nextIndex] var b = nextIndex(nb[0],513);
            [b] if (!b) { [error] error("limit"); }
            [row,currentToken] var at = row(currentToken);
            [readWord] var name = readWord(-2);
            [] var inserted = 0;
            [builtin,len,builtinNames,name] if (builtin(name,len(name),builtinNames)<0) {
                [registerSymbol,bufIndex,name,bufName,b,nb,bufLine,at] inserted =
                    registerSymbol(bufIndex[name,1],bufName[b,1],nb,bufLine[b,1],name,b,at);
            }
            [inserted] if (!inserted) { [issue,at,name] issue(at,"duplicate",name); }
            [need,json] need(json ? "," : "[");
            [size,b,integer] size[b] = integer(0);
            [size,b] if (size[b]<1 || size[b]>1048576) { [error] error("buffer-size"); }
            [need] need("]");
            [json] if (json) {
                [readWord] more = readWord(",");
                [more] if (!more) { [need] need("]"); }
            } else { [need] need(";"); }
        } else {
            [need] need("unverified"); [need] need("proc"); [readProcs] readProcs(0);
        }
    }
    [json] if (json) {
        [field] field("procedures",","); [need] need("[");
        [] more = 1;
        [more] while (more) {
            [field] field("unverified","{"); [need] need("true"); [field] field("proc",",");
            [readProcs] readProcs(1);
            [need] need("}");
            [readWord] more = readWord(",");
        }
        [need] need("]");
    }
    [] return 0;
}
unverified proc showBlock(i,json,d) uses [groupHead,val,executable,statementAfter,extent,num,showRange,statementHead,proofHead,invExpr,invDeps,rankExpr,rankDeps,put,part,indent,effectRecord,deps,action,variable,showExpr,lhs,rhs,showBlock,yes,no,after] {
    // One space per column, including the deepest statement at level 49.
    [json,part,indent,d] var lead = json ? "[" : part("                                                                         ",0,indent(d+1));
    [put,json] put(json ? "[" : "{\n");
    [json] if (json==2) { [executable,statementAfter,i] i = executable(i,statementAfter[i]); }
    [i] while (i) {
        [put,lead] put(lead);
        [json] if (json!=2) { [effectRecord,deps,i,json] effectRecord(deps[i],json); }
        [action,i] var k = action[i];
        [k] var branch = k=="if" || k=="while";
        // Only assignments have a left operand. Calls group the callee instead.
        [groupHead,val,k,rhs,i,lhs] var grouped = groupHead(val[k=="do" ? rhs[i] : lhs[i]]);
        [put,statementHead,k,variable,i,json,grouped] stream put(statementHead(k,variable[i],json,grouped));
        [k] if (k=="var") {
            [json] if (json==2) { [num,extent,i] num(extent[i]); [put] put(","); }
            else {
                [showRange,i,json] showRange(i,0,json);
                [json] if (!json) { [put] put(" = "); }
            }
        }
        [lhs,i] if (lhs[i]) {
            [showExpr,lhs,i,json] showExpr(lhs[i],json==1);
            [put,json,grouped] put(json ? "," : grouped ? ") = " : " = ");
        }
        [showExpr,rhs,i,json] showExpr(rhs[i],json==1);
        [branch] if (branch) {
            [put,json] put(json ? "," : ") ");
            [json,invExpr,i] if (json!=2 && invExpr[i]) {
                [] var j = 0;
                [j] while (j<2) {
                    [put,proofHead,json,j] stream put(proofHead(json,j));
                    [effectRecord,j,rankDeps,i,invDeps,json] effectRecord(j ? rankDeps[i] : invDeps[i],json);
                    [put,json] put(json ? "," : " ");
                    [showExpr,j,rankExpr,i,invExpr,json] showExpr(j ? rankExpr[i] : invExpr[i],json);
                    [j] j = j+1;
                }
                [put,json] put(json ? "]," : "; ");
            }
            [showBlock,yes,i,json,d] showBlock(yes[i],json,d+1);
            [json,k,no,i] if (json ? k=="if" : no[i]) {
                [put,json] put(json ? "," : " else ");
                [showBlock,no,i,json,d] showBlock(no[i],json,d+1);
            }
        }
        [put,json,branch,k,grouped] put(json ? "]" : branch ? "\n" : k=="do" && grouped ? ");\n" : ";\n");
        [json,executable,statementAfter,after,i] i = json==2 ? executable(after[i],statementAfter[after[i]]) : after[i];
        [json,i] if (json && i) { [put] put(","); }
    }
    // Outer source blocks are closed by their owner after any proof.
    [json] if (json) { [put] return put("]"); }
    [d] if (!d) { [] return 0; }
    [put,part,lead,indent,d] put(part(lead,0,indent(d)));
    [put] return put("}");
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
        [warn] warn(" limit="); [warnNum,mFlags] warnNum(mFlags[19] ? mFlags[19] : 1000000);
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

// A one-hop view for an editor. Never expand the bodies of other functions.
unverified proc showLocation(at) uses [mRecords,mGenericKey,mModuleName,mFileModule,mGenericReport,put,files,quote,num,mSourcePages,mSourceOwner,mSourceNumber] {
    [put] put("{\"file\":"); [quote,files,mSourcePages,mSourceOwner,at] quote(files[mSourceOwner(at,mSourcePages[at/32768])]);
    [put] put(",\"line\":"); [num,mSourcePages,mSourceNumber,at] num(mSourceNumber(at,mSourcePages[at/32768]));
    [mRecords] if (mRecords["@generic"]) {
        [mModuleName,mFileModule,mSourceOwner,at,mSourcePages] var instance=mModuleName[mFileModule[mSourceOwner(at,mSourcePages[at/32768])]];
        [instance,mRecords,mGenericKey] var descriptor=instance ? mRecords[mGenericKey(instance)] : 0;
        [descriptor] if (descriptor) {
            [put,mGenericReport,instance,descriptor] stream put(mGenericReport(instance,descriptor%65536,descriptor/65536,1));
        }
    }
    [put] return put("}");
}
