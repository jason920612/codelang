// A package may have more members than a single compilation. Imports
// always point to an earlier member. The last slot of every row stays
// zero, so reading a full row still has an in-bounds terminator.
intent ModuleRow(owner:1..1024, ordinal:0..63) -> 0..65535 {
    uses [];
    ensures result == (owner-1)*64+ordinal &&
        result/64+1 == owner && result%64 == ordinal;
}
fn mModuleRow implements ModuleRow {
    return [owner,ordinal] = (owner-1)*64+ordinal;
}

// Visibility is indexed by selected file numbers, not manifest ordinals.
intent ModuleCell(consumer:1..64, provider:1..64) -> 0..4095 {
    uses [ModuleRow];
    ensures result == (consumer-1)*64+provider-1 &&
        result/64+1 == consumer && result%64+1 == provider;
}
fn mModuleCell implements ModuleCell {
    return [mModuleRow,consumer,provider] = mModuleRow(consumer,provider-1);
}

// A name or path belongs to exactly one member. A second occurrence,
// including a second export by the same member, preserves the first.
intent ModuleClaim(cell[1]:0..1024, owner:1..1024) -> 0..1 {
    uses [];
    updates cell[0] = cell[0]==0 ? owner : cell[0];
    ensures result == (cell[0]==0 ? 1 : 0);
}
proc mModuleClaim implements ModuleClaim {
    [cell] var prior = cell[0];
    [cell,prior,owner] cell[0] = prior==0 ? owner : prior;
    [prior] return prior==0 ? 1 : 0;
}

// Reject an unknown or forward reference before writing the graph.
// A provider can be imported only once in each module.
intent ModuleImport(last[1]:0..1024, edgeCell[1]:0..1024, owner:1..1024,
                    provider:0..1024) -> -1..1 {
    uses [];
    requires edgeCell[0]==0 && last[0]<=owner;
    updates last[0] = provider>0 && provider<owner && last[0]<owner ? owner : last[0];
    updates edgeCell[0] = provider>0 && provider<owner && last[0]<owner ? provider : 0;
    ensures result == (provider==0 || provider>=owner ? -1 : last[0]==owner ? 0 : 1);
}
proc mModuleImport implements ModuleImport {
    [provider,owner] var known = provider!=0 && provider<owner ? 1 : 0;
    [known,last,owner] var status = known==0 ? -1 : last[0]==owner ? 0 : 1;
    [edgeCell,status,provider] edgeCell[0] = status==1 ? provider : 0;
    [last,status,owner] last[0] = status==1 ? owner : last[0];
    [status] return status;
}

// The reverse scan propagates selection down the dependency order.
// Selection is idempotent, including when two consumers share a provider.
intent ModuleSelect(slotCell[1]:0..1, owner:1..1024, provider:1..1024,
                    chosen:0..1) -> 0..1 {
    uses [];
    requires provider<owner;
    updates slotCell[0] = chosen==1 ? 1 : slotCell[0];
    ensures result == (chosen==1 || slotCell[0]==1 ? 1 : 0);
}
proc mModuleSelect implements ModuleSelect {
    [slotCell,chosen] slotCell[0] = slotCell[0]==1 ? 1 : chosen;
    [slotCell] return slotCell[0];
}

// Compact into the ordinary file table. An unselected member consumes
// no parser space. Overflow cannot advance the count or alias a file.
intent ModuleSlot(total[1]:0..64, slotCell[1]:0..64, allMembers:0..1) -> -1..64 {
    uses [];
    requires slotCell[0]<=1;
    updates total[0] = (allMembers==1 || slotCell[0]==1) && total[0]<64 ? total[0]+1 : total[0];
    updates slotCell[0] = allMembers==0 && slotCell[0]==0 ? 0 : total[0]==64 ? slotCell[0] : total[0]+1;
    ensures result == (allMembers==0 && slotCell[0]==0 ? 0 : total[0]==64 ? -1 : total[0]+1);
}
proc mModuleSlot implements ModuleSlot {
    [allMembers,slotCell,total] var next = allMembers==0 && slotCell[0]==0 ? 0 : total[0]==64 ? -1 : total[0]+1;
    [slotCell,next] slotCell[0] = next>0 ? next : slotCell[0];
    [total,next] total[0] = next>0 ? next : total[0];
    [next] return next;
}

// Each export is discharged by its unique local implementation. Both
// the intent and implementation must come from the owning file.
intent ModuleDefinition(pendingCell[1]:0..1024, owner:1..1024, declarer:1..1024,
                        publisher:0..1024) -> -2..1 {
    uses [];
    updates pendingCell[0] = declarer==owner && publisher==owner && pendingCell[0]>0 ?
        pendingCell[0]-1 : pendingCell[0];
    ensures result == (declarer!=owner ? -2 : publisher==0 ? 0 :
        publisher!=owner || pendingCell[0]==0 ? -1 : 1);
}
proc mModuleDefinition implements ModuleDefinition {
    [owner,declarer,publisher,pendingCell] var status = declarer!=owner ? -2 : publisher==0 ? 0 :
        owner==publisher && pendingCell[0]>0 ? 1 : -1;
    [pendingCell,status] pendingCell[0] = status==1 ? pendingCell[0]-1 : pendingCell[0];
    [status] return status;
}

// 0 = absent, 1 = declared, 2 = used. A transitive import grants no
// direct access. Only a public call across a declared edge consumes it.
intent ModuleAccess(accessCell[1]:0..2, owner:1..1024, provider:1..1024,
                    publisher:0..1024) -> -2..1 {
    uses [];
    updates accessCell[0] = owner!=provider && publisher==provider && accessCell[0]!=0 ? 2 : accessCell[0];
    ensures result == (owner==provider ? 0 : publisher!=provider ? -2 : accessCell[0]==0 ? -1 : 1);
}
proc mModuleAccess implements ModuleAccess {
    [owner,provider,publisher,accessCell] var status = owner==provider ? 0 :
        publisher!=provider ? -2 : accessCell[0]==0 ? -1 : 1;
    [accessCell,status] accessCell[0] = status==1 ? 2 : accessCell[0];
    [status] return status;
}

intent ModuleEntry(owner:1..1024, publisher:0..1024, requested:0..1024) -> 0..1 {
    uses [];
    ensures result == (publisher==owner && (requested==0 || requested==owner) ? 1 : 0);
}
fn mModuleEntry implements ModuleEntry {
    return [owner,publisher,requested] = publisher!=owner ? 0 : requested==0 || requested==owner ? 1 : 0;
}

// The header pass reads each source exactly once. A delimiter inside a
// literal never changes brace depth. The ordinary parser must consume the
// exact same token span on the second pass, including an optional proof.
intent ModuleBrace<i64>(level:1..1048575, word:524288..67658620665855,
        opening:1..65535, closing:1..65535, position[1]:0..1048575, stop:1..1048575) -> 0..1048575 {
    uses [TokenKind,TokenText];
    requires opening!=closing && level<=position[0] && position[0]<stop;
    updates position[0] = position[0]+1;
    ensures result==((word/65536)%8!=4 ? level : word%65536==opening ? level+1 :
            word%65536==closing ? level-1 : level)
        && result<=position[0]+1 && position[0]+1<=stop;
}
proc mModuleBrace implements ModuleBrace {
    [position] position[0] = position[0]+1;
    [tokenKind,word] if (tokenKind(word)!=4) { [level] return level; }
    [tokenText,word] var tag = tokenText(word);
    [tag,opening,closing,level] return tag==opening ? level+1 : tag==closing ? level-1 : level;
}

// Move one proof-order row between the current module and the complete
// report. A missing or already occupied row is never silently overwritten.
intent ModuleOrder(source[1]:0..1024, destination[1]:0..1024,
                   first:1..1024, last:1..1024) -> 0..1 {
    uses [];
    requires first<=last;
    updates source[0] = source[0]>=first && source[0]<=last && destination[0]==0 ? 0 : source[0];
    updates destination[0] = source[0]>=first && source[0]<=last && destination[0]==0 ? source[0] : destination[0];
    ensures result == (source[0]>=first && source[0]<=last && destination[0]==0 ? 1 : 0);
}
proc mModuleOrder implements ModuleOrder {
    [first,last,source,destination] var ok = source[0]>=first && source[0]<=last && destination[0]==0 ? 1 : 0;
    [destination,source,ok] destination[0] = ok==1 ? source[0] : destination[0];
    [source,ok] source[0] = ok==1 ? 0 : source[0];
    [ok] return ok;
}

// The prefix contains only contracts. Retire nodes from the top down,
// keeping every contract root and all of its children at stable offsets.
intent ModuleRetire<i64>(topCell[1]:0..131071, floorId:0..131071,
        tagCell[1]:0..65535, payloadCell[1]:-9223372036854775808..9223372036854775807,
        locationCell[1]:0..129048577, levelCell[1]:-64..64,
        arityCell[1]:0..8, writeCell[1]:0..16383) -> 0..131070 {
    uses [];
    requires topCell[0]>floorId;
    updates topCell[0] = topCell[0]-1;
    updates tagCell[0] = 0;
    updates payloadCell[0] = 0;
    updates locationCell[0] = 0;
    updates levelCell[0] = 0;
    updates arityCell[0] = 0;
    updates writeCell[0] = 0;
    ensures result==topCell[0]-1 && result>=floorId;
}
proc mModuleRetire implements ModuleRetire {
    [tagCell] tagCell[0] = 0;
    [payloadCell] payloadCell[0] = 0;
    [locationCell] locationCell[0] = 0;
    [levelCell] levelCell[0] = 0;
    [arityCell] arityCell[0] = 0;
    [writeCell] writeCell[0] = 0;
    [topCell] topCell[0] = topCell[0]-1;
    [topCell] return topCell[0];
}

intent ModuleClear<i64>(children[8]:0..131071,
        slotCell[1]:-9223372036854775808..9223372036854775807,
        targetCell[1]:-9223372036854775808..9223372036854775807,
        valueCell[1]:-9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    updates children[0] = 0;
    updates children[1] = 0;
    updates children[2] = 0;
    updates children[3] = 0;
    updates children[4] = 0;
    updates children[5] = 0;
    updates children[6] = 0;
    updates children[7] = 0;
    updates slotCell[0] = 0;
    updates targetCell[0] = 0;
    updates valueCell[0] = 0;
    ensures result==0;
}
proc mModuleClear implements ModuleClear {
    [children] children[0] = 0;
    [children] children[1] = 0;
    [children] children[2] = 0;
    [children] children[3] = 0;
    [children] children[4] = 0;
    [children] children[5] = 0;
    [children] children[6] = 0;
    [children] children[7] = 0;
    [slotCell] slotCell[0] = 0;
    [targetCell] targetCell[0] = 0;
    [valueCell] valueCell[0] = 0;
    [] return 0;
}

// These tables describe only the manifest. The ordinary tokenizer,
// verifier and emitter see dense file numbers for selected members.
buffer mModuleIndex[65536];
buffer mModulePathOwner[65536];
buffer mModuleName[1025];
buffer mModulePath[1025];
buffer mModuleFile[1025];
buffer mModuleLock[1];
buffer mModuleLine[1025];
buffer mModuleImports[65536];
buffer mModuleLast[1025];
buffer mModulePublic[65536];
buffer mModuleLeft[1025];
buffer mModuleSlots[1025];
buffer mFileModule[65];
buffer mModuleUse[4096];

unverified proc manifest(root) uses [projectPolicy,need,len,byte,part,fileCount,error,memberPath,readWord,files,issue,row,peek,currentToken,mFlags,mModuleIndex,mModulePathOwner,mModuleName,mModulePath,mModuleLine,mModuleClaim,mModuleRow,mModuleImport,mModuleImports,mModuleLast,mModulePublic,mModuleLeft,mModuleSlots,mModuleSelect,mModuleSlot,mFileModule,mModuleUse,mModuleCell,mModuleFile,mModuleLock] {
    [readWord] var modular = readWord("modules");
    [modular,mFlags] if (!modular && (mFlags[10] || mFlags[11])) { [issue,root] issue(1,"expected-modules",root); }
    [need] need("[");
    [len,root] var prefix = len(root);
    [prefix,byte,root] while (prefix && byte(root,prefix-1)!=47 && byte(root,prefix-1)!=92) { [prefix] prefix = prefix-1; }
    [part,root,prefix] var directory = part(root,0,prefix);
    [] var more = 1;
    [] var i = 0;
    [more] while (more) {
        [i] i = i+1;
        [i,modular] if (i>(modular ? 1024 : 64)) { [error] error("limit"); }
        [row,currentToken] var at = row(currentToken);
        [modular] if (modular) {
            [readWord] var id = readWord(-2);
            [mModuleClaim,mModuleIndex,id,i] var uniqueName = mModuleClaim(mModuleIndex[id,1],i);
            [uniqueName] if (!uniqueName) {
                [issue,at,id] issue(at,"duplicate-module",id);
            }
            [mModuleName,i,id] mModuleName[i] = id;
            [mModuleLine,i,at] mModuleLine[i] = at;
        }
        [readWord] var relative = readWord(-1);
        [memberPath,directory,relative] var path = memberPath(directory,relative,0);
        [mModuleFile,i,relative] mModuleFile[i] = relative;
        [mModuleClaim,mModulePathOwner,path,i] var uniquePath = mModuleClaim(mModulePathOwner[path,1],i);
        [uniquePath] if (!uniquePath) {
            [issue,at,path] issue(at,"duplicate-source",path);
        }
        [mModulePath,i,path] mModulePath[i] = path;
        [modular] if (modular) {
            [need] need("uses"); [need] need("[");
            [] var n = 0;
            [readWord] var next = !readWord("]");
            [next] while (next) {
                [n] if (n>=63) { [error] error("limit"); }
                [readWord] var dep = readWord(-2);
                [mModuleIndex,dep] var provider = mModuleIndex[dep];
                [mModuleImport,mModuleLast,provider,mModuleImports,mModuleRow,i,n] var ok = mModuleImport(
                    mModuleLast[provider,1],mModuleImports[mModuleRow(i,n),1],i,provider);
                [ok] if (ok!=1) { [issue,at,ok,dep] issue(at,ok ? "unknown-or-late-module" : "duplicate-import",dep); }
                [n] n = n+1;
                [readWord] next = readWord(",");
                [next] if (!next) { [need] need("]"); }
            }
            [need] need("exports"); [need] need("[");
            [] next = 1;
            [next] while (next) {
                [readWord] var key = readWord(-2);
                [mModuleClaim,mModulePublic,key,i] var uniqueExport = mModuleClaim(mModulePublic[key,1],i);
                [uniqueExport] if (!uniqueExport) {
                    [issue,at,key] issue(at,"duplicate-export",key);
                }
                [mModuleLeft,i] if (mModuleLeft[i]>=1024) { [error] error("limit"); }
                [mModuleLeft,i] mModuleLeft[i] = mModuleLeft[i]+1;
                [readWord] next = readWord(",");
            }
            [need] need("]");
        }
        [readWord] more = readWord(",");
    }
    [need] need("]"); [need] need(";");
    [peek,currentToken] while (peek(currentToken,"$string")) {
        [] var fieldIndex = 0;
        [readWord] if (!readWord("strict")) {
            [readWord] if (readWord("contracts")) { [] fieldIndex = 1; }
            else {
                [readWord] if (readWord("effects")) { [] fieldIndex = 2; }
                else {
                    [modular,readWord] if (!modular || !readWord("modules")) { [error] error("trailing-data"); }
                    [] fieldIndex = 3;
                }
            }
        }
        [fieldIndex] if (fieldIndex==3) {
            [mModuleLock] if (mModuleLock[0]) { [error] error("duplicate-policy"); }
            [mModuleLock,memberPath,directory,readWord] mModuleLock[0] = memberPath(directory,readWord(-1),1);
        } else {
            [projectPolicy,fieldIndex] if (projectPolicy[fieldIndex]) { [error] error("duplicate-policy"); }
            [projectPolicy,fieldIndex,memberPath,directory,readWord] projectPolicy[fieldIndex] = fieldIndex ? memberPath(directory,readWord(-1),1) : 1;
        }
        [need] need(";");
    }

    [modular] if (modular) { [projectPolicy] projectPolicy[0] = 1; }
    [mFlags] var focus = mFlags[10];
    [focus] if (focus) {
        [mModuleIndex,focus] var chosen = mModuleIndex[focus];
        [chosen] if (!chosen) { [issue,focus] issue(1,"unknown-module",focus); }
        [mModuleSlots,chosen] mModuleSlots[chosen] = 1;
        [chosen] var j = chosen;
        [j] while (j) {
            [mModuleSlots,j] if (mModuleSlots[j]) {
                [mModuleRow,j] var d = mModuleRow(j,0);
                [mModuleImports,d] while (mModuleImports[d]) {
                    [mModuleImports,d] var targetId = mModuleImports[d];
                    [mModuleSelect,mModuleSlots,targetId,j] mModuleSelect(mModuleSlots[targetId,1],j,targetId,mModuleSlots[j]);
                    [d] d = d+1;
                }
            }
            [j] j = j-1;
        }
    }
    [] var member = 1;
    [member,i] while (member<=i) {
        [mModuleSlot,fileCount,mModuleSlots,member,focus] var fileId = mModuleSlot(fileCount,mModuleSlots[member,1],!focus);
        [fileId] if (fileId<0) { [issue,mModuleLine,member] issue(mModuleLine[member],"limit","selected modules"); }
        [fileId] if (fileId) {
            [files,fileId,mModulePath,member] files[fileId] = mModulePath[member];
            [modular] if (modular) {
                [mFileModule,fileId,member] mFileModule[fileId] = member;
                [mModuleRow,member] var pos = mModuleRow(member,0);
                [mModuleImports,pos] while (mModuleImports[pos]) {
                    [mModuleSlots,mModuleImports,pos] var fromSlot = mModuleSlots[mModuleImports[pos]];
                    [mModuleUse,mModuleCell,fileId,fromSlot] mModuleUse[mModuleCell(fileId,fromSlot)] = 1;
                    [pos] pos = pos+1;
                }
            }
        }
        [member] member = member+1;
    }
    // A whole-project lock may never be weakened by selecting a subset.
    [fileCount,i,projectPolicy,mModuleLock] if (fileCount[0]!=i && (projectPolicy[1] || projectPolicy[2] || mModuleLock[0])) {
        [issue,focus] issue(1,"module-requires-full-project",focus);
    }
    [] return 0;
}

buffer mBodyStart[1025];
buffer mBodyEnd[1025];
buffer mIsProc[1025];
buffer mFullOrder[1025];

// All modules share the same symbol, contract and relocation tables.
// Only the body expressions and the active proof schedule are recycled.
// Keep the graph, raw procedure and ordinary project readers unchanged.
unverified proc mSeparate(root,entryName,windows) uses [files,lex,read,setToken,cursor,currentToken,tokens,readWord,issue,manifest,mFileModule,fileCount,len,sourcePosition,peek,graphFn,error,need,readDeclaration,contract,nodeCount,mIsProc,mBodyStart,mModuleBrace,mBodyEnd,tails,nf,ns,pureCount,link,fnIndex,pushEffect,reached,pending,uses,spec,edge,impl,intentIndex,mInit,mFresh,mNext,mJump,eTop,stTop,body,graphBlock,readFn,splitLine,row,split,cut,integer,markStatement,statementAfter,after,action,currentFn,arity,local,indexLocal,nameSlots,parameterRow,declSlot,viewSlot,extent,nodeName,nodeIdLine,addLocal,splitSlot,localIndex,pre,bindName,intentLine,bindUpdate,post,mentions,height,bindFlow,fnLine,fnName,visit,wave,nodeLine,has,seen,checkUnits,ownedText,sortFn,scheduled,verify,mModuleOrder,schedule,mFullOrder,mFunction,mModuleClear,child,slot,target,evalValue,mModuleRetire,op,val,loc,count,writeSite] {
    [files,root] files[0] = root;
    [lex,read,root] lex(read(root),0,0);
    [setToken,cursor,currentToken,tokens] setToken(cursor,currentToken,0,tokens[0]);
    [readWord] if (!readWord("project")) { [issue,root] issue(1,"expected-modules",root); }
    [manifest,root] manifest(root);
    [mFileModule] if (!mFileModule[1]) { [issue,root] issue(1,"expected-modules",root); }
    [] var fileId = 1;
    [] var next = 0;
    [] var total = 0;
    [fileId,fileCount] while (fileId<=fileCount[0]) {
        [read,files,fileId] var src = read(files[fileId]);
        [total,len,src] total = total+len(src);
        [total] if (total>1048576) { [issue,sourcePosition,fileId] issue(sourcePosition(fileId,1),"limit","project bytes"); }
        [lex,src,next,fileId] var end = lex(src,next,fileId);
        [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
        [end] next = end+1;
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
                [nodeCount,id] nodeCount[id] = 1;
                [mIsProc,id,block] mIsProc[id] = block;
                [mBodyStart,id,cursor] mBodyStart[id] = cursor[0];
                [need] need("{");
                [mBodyEnd,id,cursor] mBodyEnd[id] = cursor[0];
                [] var depth = 1;
                [depth] while (depth) {
                    [mBodyEnd,id,end] if (mBodyEnd[id]>=end) { [error] error("unterminated-body"); }
                    [mModuleBrace,depth,tokens,mBodyEnd,id,end] depth =
                        mModuleBrace(depth,tokens[mBodyEnd[id]],"{","}",mBodyEnd[id,1],end);
                }
                [setToken,cursor,currentToken,mBodyEnd,id,tokens] setToken(cursor,currentToken,mBodyEnd[id],tokens[mBodyEnd[id]]);
            }
        }
        [tails,fileId,nf] tails[fileId] = nf[0];
        [fileId] fileId = fileId+1;
    }
    [nf] var allFns = nf[0];
    [ns] if (!ns[0]) { [error] error("missing-intent"); }
    [pureCount,allFns] pureCount[0] = allFns;
    [link] link();
    // A declared edge can plan inclusion but cannot discharge a use.
    // Binding below must still find every reference in the actual body.
    [] var startLabel = 0;
    [entryName] if (entryName) {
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
        [mFresh,mNext] startLabel = mFresh(mNext);
        [mJump,startLabel] mJump(startLabel);
    }

    [eTop] var floorId = eTop[0];
    [] fileId = 1;
    [] var prior = 0;
    [fileId,fileCount] while (fileId<=fileCount[0]) {
        [tails,fileId] var last = tails[fileId];
        [stTop] var earlier = stTop[0];
        [prior] var f = prior+1;
        [f,last] while (f<=last) {
            [mBodyStart,f] var pos = mBodyStart[f];
            [setToken,cursor,currentToken,pos,tokens] setToken(cursor,currentToken,pos,tokens[pos]);
            [mIsProc,f] if (mIsProc[f]) {
                [body,f,graphBlock] body[f] = graphBlock(0,1);
                [body,f] if (!body[f]) { [error] error("missing-return"); }
            } else {
                [nodeCount,f] nodeCount[f] = 0;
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
            // link() installed the parameters before the body was available.
            // Rebuild the lookup hints before adding the local dataflow nodes.
            [] var j = 0;
            [j,arity,f] while (j<arity[f]) {
                [local,f,j] var key = local[f*64+j];
                [indexLocal,nameSlots,key,j] indexLocal(nameSlots[key/2,1],key,j);
                [parameterRow,declSlot,j,viewSlot,s,extent] declSlot[j] = viewSlot(s,j,extent[parameterRow(s*8+j)]);
                [j] j = j+1;
            }
            [j,arity,f,nodeCount] while (j<arity[f]+nodeCount[f]-1) {
                [f,j,arity] var rowId = f*32+j-arity[f];
                [nodeName,rowId] var name = nodeName[rowId];
                [name,fnIndex] if (name=="result" || fnIndex[name]) { [issue,nodeIdLine,rowId,name] issue(nodeIdLine[rowId],"reserved",name); }
                [addLocal,local,f,j,name,nameSlots] j = addLocal(local[f*64,64],j,name,nameSlots[name/2,1]);
                [j] if (!j) { [issue,nodeIdLine,rowId,name] issue(nodeIdLine[rowId],"duplicate",name); }
            }
            [local,f,j] local[f*64+j] = "result";
            // The proof and its dependency report refer to the same parameter.
            [split,f] if (split[f]) {
                [splitSlot,f,localIndex,local,arity,split,nameSlots] splitSlot[f] = localIndex(local[f*64,64],arity[f],split[f],nameSlots[split[f]/2]);
            }
            [pre,s,bindName,f] if (pre[s] && !bindName(pre[s],f,0,0)) { [issue,intentLine,s] issue(intentLine[s],"type","requires"); }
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
            // A later module has no available proof. Never let sortFn cross
            // that boundary even when both declarations are already visible.
            [uses,s] var edgeId = uses[s];
            [edge,edgeId] while (edge[edgeId]) {
                [impl,seen,edgeId] var provider = impl[seen[edgeId]];
                [provider,last] if (provider>last) { [issue,fnLine,f,fnName,provider] issue(fnLine[f],"missing-import",fnName[provider]); }
                [edgeId] edgeId = edgeId+1;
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
        // verify reads nf as the length of schedule. Function IDs in
        // that array, and in the proof and native caches, stay global.
        [scheduled,last,prior] if (scheduled[0]!=last-prior) { [error] error("module-order"); }
        [nf,scheduled] nf[0] = scheduled[0];
        [verify] verify();
        [nf,allFns] nf[0] = allFns;
        [] var k = 0;
        [k,scheduled] while (k<scheduled[0]) {
            [mModuleOrder,schedule,k,mFullOrder,prior,last] var moved = mModuleOrder(schedule[k,1],mFullOrder[prior+k,1],prior+1,last);
            [moved] if (!moved) { [error] error("module-order"); }
            [k] k = k+1;
        }
        [scheduled] scheduled[0] = 0;
        [prior] f = prior+1;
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
    [] var index = 0;
    [index,allFns] while (index<allFns) {
        [mModuleOrder,mFullOrder,index,schedule,allFns] var restored = mModuleOrder(mFullOrder[index,1],schedule[index,1],1,allFns);
        [restored] if (!restored) { [error] error("module-order"); }
        [index] index = index+1;
    }
    [scheduled,allFns] scheduled[0] = allFns;
    [startLabel] return startLabel;
}
