// Bind exactly the interval (prior,last]. The first pass has registered
// all names. Only a separate build still needs to parse the bodies.
// All three representations share the same checks and dependency order.
unverified proc resolve(prior,last,separate) uses [mEventId,mEventPolicy,mEventReference,parameter,op,count,child,val,slot,loc,stTop,mBodyStart,mModuleResume,mBodyEnd,mIsProc,nodeCount,cursor,currentToken,tokens,body,graphBlock,error,readFn,readWord,need,splitLine,row,split,cut,integer,markStatement,statementAfter,after,action,currentFn,spec,arity,nodeName,fnIndex,issue,nodeIdLine,addLocal,local,nameSlots,indexLocal,parameterRow,declSlot,viewSlot,extent,splitSlot,localIndex,pre,bindName,intentLine,bindUpdate,post,mentions,height,bindFlow,fnLine,fnName,visit,wave,nodeLine,has,uses,sourceFile,mFileModule,mModuleDefinition,mModuleLeft,mModulePublic,edge,impl,seen,mModuleAccess,mModuleUse,mModuleCell,checkUnits,ownedText,sortFn,verify] {
    [separate,stTop] var earlier = separate ? stTop[0] : 0;
    [prior] var f = prior+1;
    [separate,f,last] while (separate && f<=last) {
        [mBodyStart,f] var pos = mBodyStart[f];
        [mModuleResume,pos,mBodyEnd,f,mIsProc,nodeCount,cursor,currentToken,tokens] var block =
            mModuleResume(pos,mBodyEnd[f],mIsProc[f],nodeCount[f,1],cursor,currentToken,tokens[pos]);
        [block] if (block) {
            [body,f,graphBlock] body[f] = graphBlock(0,1);
            [body,f] if (!body[f]) { [error] error("missing-return"); }
        } else {
            [readFn,f] readFn(f,0);
        }
        [readWord] if (readWord("proof")) {
            [need] need("{"); [need] need("split");
            [splitLine,f,row,currentToken] splitLine[f] = row(currentToken);
            [split,f,readWord] split[f] = readWord(-2);
            [need] need("at");
            [cut,f,integer] cut[f] = integer(2);
            [need] need(";"); [need] need("}");
        }
        [need] need("}");
        [cursor,mBodyEnd,f] if (cursor[0]!=mBodyEnd[f]) { [error] error("module-body"); }
        [f] f = f+1;
    }
    // Later statements already know the first live sibling in their block.
    [stTop] var point = stTop[0];
    [point,earlier] while (point>earlier) {
        [markStatement,statementAfter,point,after,action] markStatement(
            statementAfter[point,1],point,after[point],statementAfter[after[point]],action[point],"assert","seal","release");
        [point] point = point-1;
    }
    [prior] f = prior+1;
    [f,last] while (f<=last) {
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        // Parameters and any prelinked lets need fresh index hints.
        // Deferred lets are added in declaration order before binding.
        [] var j = 0;
        [j,arity,f,nodeCount] while (j<arity[f]+nodeCount[f]-1) {
            [j,arity,f,separate] if (j>=arity[f] && separate) {
                [f,j,arity] var rowId = f*32+j-arity[f];
                [nodeName,rowId] var name = nodeName[rowId];
                [name,fnIndex] if (name=="result" || fnIndex[name]) { [issue,nodeIdLine,rowId,name] issue(nodeIdLine[rowId],"reserved",name); }
                [addLocal,local,f,j,name,nameSlots] j = addLocal(local[f*64,64],j,name,nameSlots[name/2,1]);
                [j] if (!j) { [issue,nodeIdLine,rowId,name] issue(nodeIdLine[rowId],"duplicate",name); }
            } else {
                [local,f,j] var key = local[f*64+j];
                [indexLocal,nameSlots,key,j] indexLocal(nameSlots[key/2,1],key,j);
                [j,arity,f] if (j<arity[f]) {
                    [parameterRow,declSlot,j,viewSlot,s,extent] declSlot[j] = viewSlot(s,j,extent[parameterRow(s*8+j)]);
                }
                [j] j = j+1;
            }
        }
        [separate] if (separate) { [local,f,j] local[f*64+j] = "result"; }
        // The proof and its dependency report refer to the same parameter.
        [split,f] if (split[f]) {
            [splitSlot,f,localIndex,local,arity,split,nameSlots] splitSlot[f] = localIndex(local[f*64,64],arity[f],split[f],nameSlots[split[f]/2]);
        }
        [pre,s,bindName,f] if (pre[s] && !bindName(pre[s],f,0,0)) { [issue,intentLine,s] issue(intentLine[s],"type","requires"); }
        [mEventId,f] if (mEventId[0]==f) {
            // Each source expression is a contiguous postorder tree.
            // Start at its leftmost leaf, including nested index and
            // slice operands. Check the list even on a proof cache hit.
            [pre,s] var first = pre[s];
            [first,count] while (first && count[first]) { [first,child] first = child[first*8]; }
            [first,pre,s] while (first && first<=pre[s]) {
                [mEventReference,op,first,slot,arity,f] var mark = mEventReference(op[first],slot[first],arity[f]);
                [mark] if (mark<0) { [issue,loc,first,val] issue(loc[first],"event-input-invariant",val[first]); }
                [mark] if (mark) {
                    [has,mEventPolicy,parameter,s,mark,loc,first] has(mEventPolicy[3],parameter[s*8+mark-1],loc[first],mark,0);
                }
                [first] first = first+1;
            }
            [has,mEventPolicy] has(mEventPolicy[3],0,mEventPolicy[0],0,0);
        }
        [bindUpdate,f,s] bindUpdate(f,s);
        [bindName,post,s,f,mentions,height] if (!bindName(post[s],f,-1,0) || !mentions(height[post[s]])) { [issue,intentLine,s] issue(intentLine[s],"contract","ensures"); }
        [body,f] if (body[f]) {
            [bindFlow,f,body,arity] if (!bindFlow(f,body[f],arity[f],0,0,0)) { [issue,fnLine,f,fnName] issue(fnLine[f],"missing-return",fnName[f]); }
        } else {
            [visit,f,nodeCount] visit(f,f*32+nodeCount[f]-1,0);
            [] var i = 0;
            [i,nodeCount,f] while (i<nodeCount[f]) {
                [f,i] var n = f*32+i;
                [wave,n] if (!wave[n]) { [issue,nodeLine,n,nodeName] issue(nodeLine[n],"dead-node",nodeName[n]); }
                [i] i = i+1;
            }
        }
        [has,uses,s,intentLine] has(uses[s],0,intentLine[s],0,1);
        // Validate the current manifest before visiting a provider.
        [sourceFile,fnLine,f] var home = sourceFile(fnLine[f]);
        [mFileModule,home] var owner = mFileModule[home];
        [owner] if (owner) {
            [sourceFile,intentLine,s] var declaredIn = sourceFile(intentLine[s]);
            [mModuleDefinition,mModuleLeft,owner,mFileModule,declaredIn,mModulePublic,fnName,f] var valid =
                mModuleDefinition(mModuleLeft[owner,1],owner,mFileModule[declaredIn],mModulePublic[fnName[f]]);
            [valid] if (valid<0) {
                [issue,fnLine,f,valid,fnName] return issue(fnLine[f],
                    valid== -2 ? "split-module-definition" : "wrong-export-owner",fnName[f]);
            }
        }
        [uses,s] var d = uses[s];
        [owner,edge,d] while (owner && edge[d]) {
            [impl,seen,d] var g = impl[seen[d]];
            [sourceFile,fnLine,g] var otherFile = sourceFile(fnLine[g]);
            [mModuleAccess,mModuleUse,mModuleCell,home,otherFile,owner,mFileModule,mModulePublic,fnName,g] var access =
                mModuleAccess(mModuleUse[mModuleCell(home,otherFile),1],owner,mFileModule[otherFile],mModulePublic[fnName[g]]);
            [access] if (access<0) {
                [issue,fnLine,f,access,fnName,g] return issue(fnLine[f],
                    access== -2 ? "private-function" : "missing-import",fnName[g]);
            }
            [d] d = d+1;
        }
        [checkUnits,f,s] checkUnits(f,s);
        [ownedText,f] if (ownedText[f]) { [ownedText] ownedText[0] = 1; }
        [f] f = f+1;
    }
    [currentFn] currentFn[0] = 0;
    [prior] f = prior+1;
    [f,last] while (f<=last) {
        [sortFn,f] sortFn(f);
        [f] f = f+1;
    }
    [verify,prior,last] return verify(prior,last);
}

// Keep a distinct EOF per file. All pure definitions precede the procedure
// index, even when the first file contains only an entry point or buffers.
unverified proc loadProgram(root,entryName,windows,separate) uses [mSourceAdvance,mSourceWindow,byte,mEventPolicy,mEventId,arity,mStartup,extent,parameterRow,parameter,mModuleEntry,mModulePublic,mModuleIndex,mFlags,sourceFile,fnLine,mEventBinding,files,lex,read,setToken,cursor,currentToken,tokens,readWord,manifest,mFileModule,issue,field,wire,integer,error,need,fileCount,mModuleBytes,len,sourcePosition,peek,graphFn,readDeclaration,contract,mModuleHeader,mIsProc,mBodyStart,mBodyEnd,nodeCount,mModuleBrace,tails,nf,readPure,ns,pureCount,link,fnIndex,pushEffect,reached,pending,uses,spec,edge,impl,intentIndex,mInit,mJump,eTop,resolve,mFunction,mModuleClear,child,slot,target,evalValue,mModuleRetire,op,val,loc,height,count,writeSite,mProofRange,scheduled,mProofProgress,graphProcs,checkProcs] {
    [files,root] files[0] = root;
    [] var seq = 0;
    [] var next = 0;
    [] var total = 0;
    [] var i = 0;
    // File zero is a single input or the project itself. Its token
    // range can be reused after all manifest fields have been bound.
    [i,fileCount] while (i<=fileCount[0]) {
        [read,files,i] var src = read(files[i]);
        [len,src] var bytes = len(src);
        [i] if (i) {
            [mModuleBytes,total,bytes] total = mModuleBytes(total,bytes);
            [total] if (total<0) { [issue,sourcePosition,i] issue(sourcePosition(i,1),"limit","project bytes"); }
        }
        [mSourceAdvance,mSourceWindow,bytes] var scan = mSourceAdvance(mSourceWindow,bytes,-1);
        [scan] while (scan>0) {
            [mSourceAdvance,mSourceWindow,bytes,byte,src,scan] scan = mSourceAdvance(mSourceWindow,bytes,byte(src,scan-1));
        }
        [scan] if (scan<0) { [issue,sourcePosition,i] issue(sourcePosition(i,1),"limit","source lines"); }
        [lex,src,next,i] var end = lex(src,next,i);
        [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
        [i] if (i) {
            [end] next = end+1;
            [peek,currentToken] if (peek(currentToken,"$string")=="project" || peek(currentToken,"$string")=="{") { [error] error("expected-source"); }
        } else {
            [readWord] if (readWord("project")) { [manifest,root] manifest(root); }
            else {
                [readWord] if (readWord("{")) {
                    [field] field("version",0);
                    [wire,integer] wire[0] = integer(3);
                    [wire] if (wire[0]!=1 && wire[0]!=2) { [error] error("graph-version"); }
                    [need] need(",");
                }
            }
            [separate,mFileModule] if (separate && !mFileModule[1]) { [issue,root] issue(1,"expected-modules",root); }
        }
        // tails holds either the first raw token or the last declaration.
        [i,fileCount] if (i || !fileCount[0]) {
            [separate] if (separate) {
                [cursor,end] while (cursor[0]<end) {
                    [peek,currentToken] var kind = peek(currentToken,"$string");
                    [kind] if (kind=="intent") {
                        [graphFn] graphFn(0);
                    } else {
                        [kind] if (kind=="unverified" || kind=="buffer") { [error] error("unverified-forbidden"); }
                        [readWord] var block = readWord("proc");
                        [block] if (!block) { [need] need("fn"); }
                        [readDeclaration] var id = readDeclaration(0);
                        [need] need("implements");
                        [contract,id,readWord] contract[id] = readWord(-2);
                        [need] need("{");
                        [mModuleHeader,mIsProc,id,mBodyStart,mBodyEnd,nodeCount,block,cursor] var depth = mModuleHeader(
                            mIsProc[id,1],mBodyStart[id,1],mBodyEnd[id,1],nodeCount[id,1],block,cursor[0]);
                        [depth] while (depth) {
                            [mBodyEnd,id,end] if (mBodyEnd[id]>=end) { [error] error("unterminated-body"); }
                            [mModuleBrace,depth,tokens,mBodyEnd,id,end] depth =
                                mModuleBrace(depth,tokens[mBodyEnd[id]],"{","}",mBodyEnd[id,1],end);
                        }
                        [setToken,cursor,currentToken,mBodyEnd,id,tokens] setToken(cursor,currentToken,mBodyEnd[id],tokens[mBodyEnd[id]]);
                    }
                }
                [tails,i,nf] tails[i] = nf[0];
            } else {
                [readPure] readPure();
                [tails,i,cursor] tails[i] = cursor[0];
                [seq,wire,peek,currentToken] seq = seq || wire[0]==2 || peek(currentToken,"$string");
            }
        }
        [i] i = i+1;
    }
    [ns,nf,seq] if (!ns[0] && (nf[0] || !seq)) { [error] error("missing-intent"); }
    [pureCount,nf] pureCount[0] = nf[0];
    [link] link();
    [mEventPolicy] if (mEventPolicy[1]) {
        [mEventPolicy] var handler = mEventPolicy[1];
        [fnIndex,handler] var candidate = fnIndex[handler];
        [arity,candidate] var params = arity[candidate];
        [spec,candidate,params] var input = params ? spec[candidate]*8+params-1 : 0;
        [mStartup,params,extent,parameterRow,input] var startup = mStartup(params,input ? extent[parameterRow(input)] : 0,1);
        [candidate,mFileModule,sourceFile,fnLine] var owner = candidate ? mFileModule[sourceFile(fnLine[candidate])] : 0;
        [owner,mModuleEntry,mModulePublic,handler,mModuleIndex,mFlags] var visible =
            !owner || mModuleEntry(owner,mModulePublic[handler],mModuleIndex[mFlags[10]]);
        [mEventBinding,candidate,entryName,handler,visible,startup,input,parameter,mEventPolicy] var bound = mEventBinding(
            candidate,!entryName || entryName==handler,visible,startup,input && parameter[input]==mEventPolicy[2]);
        [bound] if (bound<0) {
            [issue,mEventPolicy,bound,handler] return issue(mEventPolicy[0],bound== -1 ? "event-entry" :
                bound== -2 ? "module-entry" : "event-parameter",bound== -3 ? mEventPolicy[2] : handler);
        }
        [mEventId,bound] mEventId[0] = bound;
    }
    // A declared edge can plan inclusion but cannot discharge a use.
    // Binding below must still find every reference in the actual body.
    [separate,entryName] if (separate && entryName) {
        [fnIndex,entryName] var rootId = fnIndex[entryName];
        [rootId] if (!rootId) { [issue,entryName] issue(1,"unknown-entry",entryName); }
        [pushEffect,reached,rootId,pending] var tail = pushEffect(reached[rootId,1],pending[0,1],0,rootId);
        [] var head = 0;
        [head,tail] while (head<tail) {
            [uses,spec,pending,head] var dep = uses[spec[pending[head]]];
            [edge,dep] while (edge[dep]) {
                [impl,intentIndex,edge,dep] var callee = impl[intentIndex[edge[dep]]];
                [callee] if (callee) {
                    [pushEffect,reached,callee,pending,tail] tail = pushEffect(reached[callee,1],pending[tail,1],tail,callee);
                }
                [dep] dep = dep+1;
            }
            [head] head = head+1;
        }
        [mInit,windows] mInit(windows);
        [mJump] mJump("module:entry");
    }
    [separate] if (separate) {
        [eTop] var floorId = eTop[0];
        [] var fileId = 1;
        [] var prior = 0;
        [fileId,fileCount] while (fileId<=fileCount[0]) {
            [tails,fileId] var last = tails[fileId];
            [resolve,prior,last] resolve(prior,last,1);
            [prior] var f = prior+1;
            [f,last] while (f<=last) {
                [reached,f] if (reached[f]) { [mFunction,f] mFunction(f); }
                [f] f = f+1;
            }
            [eTop] var e = eTop[0];
            [fileId,fileCount,e,floorId] while (fileId<fileCount[0] && e>floorId) {
                [mModuleClear,child,e,slot,target,evalValue] mModuleClear(child[e*8,8],slot[e,1],target[e,1],evalValue[e,1]);
                [mModuleRetire,eTop,floorId,op,e,val,loc,height,count,writeSite] e = mModuleRetire(
                    eTop,floorId,op[e,1],val[e,1],loc[e,1],height[e,1],count[e,1],writeSite[e,1]);
            }
            [last] prior = last;
            [fileId] fileId = fileId+1;
        }
    } else {
        [resolve,nf] resolve(0,nf[0],0);
    }
    // No unexamined suffix may remain, even with an empty final batch.
    [mProofRange,nf,scheduled,mProofProgress] if (!mProofRange(nf[0],nf[0],nf[0],scheduled[0],mProofProgress[0])) {
        [error] error("module-order");
    }
    [seq] if (seq) {
        [fileCount] var j = fileCount[0]!=0;
        [j,fileCount] while (j<=fileCount[0]) {
            [setToken,cursor,currentToken,tails,j,tokens] setToken(cursor,currentToken,tails[j],tokens[tails[j]]);
            [graphProcs,wire] graphProcs(wire[0]);
            [j] j = j+1;
        }
        [wire] if (wire[0]) {
            [need] need("}");
            [peek,currentToken] if (peek(currentToken,"$string")) { [error] error("trailing-data"); }
        }
        [nf,pureCount] if (nf[0]==pureCount[0]) { [error] error("missing-procedure"); }
        [checkProcs] checkProcs();
    }
    [seq] return seq;
}
