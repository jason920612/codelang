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
// direct access. A later provider is forbidden even with a stale cell.
intent ModuleAccess(accessCell[1]:0..2, owner:1..1024, provider:1..1024,
                    publisher:0..1024) -> -2..1 {
    uses [];
    updates accessCell[0] = provider<owner && publisher==provider && accessCell[0]!=0 ? 2 : accessCell[0];
    ensures result == (owner==provider ? 0 : publisher!=provider ? -2 : provider>owner || accessCell[0]==0 ? -1 : 1);
}
proc mModuleAccess implements ModuleAccess {
    [owner,provider,publisher,accessCell] var status = owner==provider ? 0 :
        publisher!=provider ? -2 : provider>owner || accessCell[0]==0 ? -1 : 1;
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

// Reserve a body span only after seeing its opening brace. The same
// position initializes the eventual end scan and locates the parser.
// link() needs one result slot until a dataflow body is materialized.
intent ModuleHeader(form[1]:0..1, startCell[1]:0..1048575, endCell[1]:0..1048575,
    sizeCell[1]:0..32, procedure:0..1, position:1..1048575) -> 1..1 {
    uses [];
    requires form[0]==0 && startCell[0]==0 && endCell[0]==0 && sizeCell[0]==0;
    updates form[0] = procedure;
    updates startCell[0] = position-1;
    updates endCell[0] = position;
    updates sizeCell[0] = 1;
    ensures result==1;
}
proc mModuleHeader implements ModuleHeader {
    [form,procedure] form[0] = procedure;
    [startCell,position] startCell[0] = position-1;
    [endCell,position] endCell[0] = position;
    [sizeCell] sizeCell[0] = 1;
    [] return 1;
}

// Enter the exact saved token range. Procedures have a single result
// slot. The dataflow parser counts its own nodes, including the result.
intent ModuleResume<i64>(startAt:0..1048575, endAt:0..1048575, form:0..1,
        sizeCell[1]:0..32, position[1]:0..1048575, active[1]:0..67658620665855,
        word:524288..67658620665855) -> 0..1 {
    uses [SetToken];
    requires startAt<endAt && sizeCell[0]==1;
    updates sizeCell[0] = form;
    updates position[0] = startAt;
    updates active[0] = word;
    ensures result == form;
}
proc mModuleResume implements ModuleResume {
    [setToken,position,active,startAt,word] var oldText = setToken(position,active,startAt,word);
    [sizeCell,form] sizeCell[0] = form;
    [form] return form;
}

// Every new member consumes the bytes of one immutable snapshot.
// The limit applies to the entire selection, including separate builds.
intent ModuleBytes(total:0..2097152, bytes:0..2097152) -> -1..2097152 {
    uses [];
    ensures result==(total+bytes>2097152 ? -1 : total+bytes);
}
fn mModuleBytes implements ModuleBytes {
    return [total,bytes] = bytes>2097152-total ? -1 : total+bytes;
}

// A single file may now contain more bytes than the position codec
// can represent as lines. Stop as soon as even an all-LF suffix fits.
// A positive answer is the next one-based byte, -1 rejects excess LF.
intent SourceDecision(scanned:0..2097152, lines:0..2097152,
                      bytes:0..2097152) -> -1..2097152 {
    uses [];
    requires lines<=scanned && scanned<=bytes;
    ensures result==(lines>1048576 ? -1 : bytes-scanned+lines<=1048576 ? 0 : scanned+1)
        && (result<=0 || result<=bytes)
        && (result!=0 || bytes-scanned+lines<=1048576);
}
proc mSourceDecision implements SourceDecision {
    [lines] if (lines>1048576) { [] return -1; }
    [bytes,scanned,lines] if (bytes-scanned+lines<=1048576) { [] return 0; }
    [scanned] return scanned+1;
}

// -1 starts a new file. A subsequent byte counts at most one LF.
// Publish both counters before returning the next byte position.
intent SourceAdvance(progress[2]:0..2097152, bytes:0..2097152, ch:-1..255) -> -1..2097152 {
    uses [SourceDecision];
    requires ch<0 || progress[1]<=progress[0] && progress[0]<bytes;
    updates progress[0] = ch<0 ? 0 : progress[0]+1;
    updates progress[1] = ch<0 ? 0 : ch==10 ? progress[1]+1 : progress[1];
    ensures result==(ch<0 ? (bytes<=1048576 ? 0 : 1) :
        (ch==10 ? progress[1]+1 : progress[1])>1048576 ? -1 :
        bytes-(progress[0]+1)+(ch==10 ? progress[1]+1 : progress[1])<=1048576 ? 0 : progress[0]+1+1);
}
proc mSourceAdvance implements SourceAdvance {
    [ch] if (ch<0) {
        [progress] progress[0] = 0;
        [progress] progress[1] = 0;
        [mSourceDecision,bytes] return mSourceDecision(0,0,bytes);
    }
    [progress] progress[0] = progress[0]+1;
    [progress,ch] progress[1] = ch==10 ? progress[1]+1 : progress[1];
    [mSourceDecision,progress,bytes] return mSourceDecision(progress[0],progress[1],bytes);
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

// Common fields occupy slots 0..2. Modules and event declarations
// keep their own metadata and cannot index the common policy array.
intent ProjectField(keyword:string, modular:0..1) -> -1..4 {
    uses [];
    ensures result==(keyword=="strict" ? 0 : keyword=="contracts" ? 1 :
        keyword=="effects" ? 2 : keyword=="modules" && modular==1 ? 3 :
        keyword=="events" ? 4 : -1);
}
fn mProjectField implements ProjectField {
    return [keyword,modular] = keyword=="strict" ? 0 : keyword=="contracts" ? 1 :
        keyword=="effects" ? 2 : keyword=="modules" && modular==1 ? 3 :
        keyword=="events" ? 4 : -1;
}

// Entry points for inductive streams are selected by the manifest.
// A declared status channel consumes two scalar positions. The producer
// can deliver any of the six outcomes, so the tagged interval is exact.
// Return 0 for a bad payload, -1 for a bad status and 1 for a valid pair.
intent EventInputs<i64>(named:0..1, reported:0..1, text:0..1, statusNamed:0..1,
                        tagged:0..1, minCode:-9223372036854775808..9223372036854775807,
                        maxCode:-9223372036854775808..9223372036854775807, width:0..1024) -> -1..1 {
    uses [];
    ensures result==(named==0 ? 0 : reported==0 ? (width==0 ? 1 : 0) : text==0 ? 0 :
        width==0 && statusNamed==1 && tagged==1 && minCode==0 && maxCode==5 ? 1 : -1);
}
proc mEventInputs implements EventInputs {
    [named] if (named==0) { [] return 0; }
    [reported] if (reported==0) { [width] return width==0 ? 1 : 0; }
    [text] if (text==0) { [] return 0; }
    [width,statusNamed,tagged,minCode,maxCode] return width==0 && statusNamed==1 && tagged==1 && minCode==0 && maxCode==5 ? 1 : -1;
}

intent EventBinding(candidate:0..1024, sameEntry:0..1, visible:0..1,
                    startup:-1..8, sameInput:0..1) -> -3..1024 {
    uses [];
    ensures result==(candidate==0 || sameEntry==0 ? -1 : visible==0 ? -2 :
        startup<0 || startup>=8 || sameInput==0 ? -3 : candidate)
        && (result<=0 || result==candidate && startup>=0 && startup<8);
}
proc mEventBinding implements EventBinding {
    [sameEntry,candidate] if (sameEntry==0 || candidate==0) { [] return -1; }
    [visible] if (visible==0) { [] return -2; }
    [startup,sameInput] if (startup<0 || startup>=8 || sameInput==0) { [] return -3; }
    [candidate] return candidate;
}

// Binding has already rejected calls and slices in a precondition.
// Only persistent parameters can supply direct invariant dependencies.
// A positive mark is one plus the actual argument slot.
intent EventReference(kind:string, position:0..63, persistent:0..7) -> -1..7 {
    uses [];
    ensures result==(kind=="id" || kind=="at" || kind=="span" ?
        (position<persistent ? position+1 : -1) : 0)
        && (result<=0 || result<=persistent);
}
proc mEventReference implements EventReference {
    [kind] if (kind!="id" && kind!="at" && kind!="span") { [] return 0; }
    [position,persistent] return position>=persistent ? -1 : position+1;
}

// Phase 0 emits the single startup check. Phase 1 emits the ordinary
// call guard. Phase 2 checks live stores on each returning write path.
// Both induction obligations must use the same predicate. An ordinary
// call still checks its predicate for each invocation.
intent EventGuard(callee:1..1024, handler:0..1024, predicate:0..131071,
                  phase:0..2) -> 0..131071 {
    uses [];
    ensures result==(callee==handler ? (phase==1 ? 0 : predicate) :
        (phase==1 ? predicate : 0));
}
proc mEventGuard implements EventGuard {
    [phase] if (phase==1) { [callee,handler,predicate] return callee==handler ? 0 : predicate; }
    [callee,handler,predicate] return callee!=handler ? 0 : predicate;
}

buffer mSourceWindow[2];
// Manifest line, handler name, input name and dependency list.
// Source row, handler, line parameter, invariant list, optional status
// parameter and the exclusive end of the persistent argument prefix.
buffer mEventPolicy[6];
buffer mEventId[1];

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

unverified proc manifest(root) uses [mProjectField,mEventPolicy,edges,projectPolicy,need,len,byte,part,fileCount,error,memberPath,readWord,files,issue,row,peek,currentToken,mFlags,mModuleIndex,mModulePathOwner,mModuleName,mModulePath,mModuleLine,mModuleClaim,mModuleRow,mModuleImport,mModuleImports,mModuleLast,mModulePublic,mModuleLeft,mModuleSlots,mModuleSelect,mModuleSlot,mFileModule,mModuleUse,mModuleCell,mModuleFile,mModuleLock] {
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
        [peek,currentToken] var fieldName = peek(currentToken,"$string");
        [mProjectField,fieldName,len,modular] var fieldIndex = mProjectField(len(fieldName)>4096 ? "" : fieldName,modular);
        [fieldIndex] if (fieldIndex<0) { [error] error("trailing-data"); }
        [need,fieldName] need(fieldName);
        [fieldIndex] if (fieldIndex==4) {
            [mEventPolicy] if (mEventPolicy[1]) { [error] error("duplicate-policy"); }
            [mEventPolicy,row,currentToken] mEventPolicy[0] = row(currentToken);
            [mEventPolicy,readWord] mEventPolicy[1] = readWord(-2);
            [need] need("(");
            [mEventPolicy,readWord] mEventPolicy[2] = readWord(-2);
            [readWord] if (readWord(",")) {
                [mEventPolicy,readWord] mEventPolicy[4] = readWord(-2);
            }
            [need] need(")");
            [need] need("reads"); [need] need("["); [need] need("stdin"); [need] need("]");
            [need] need("writes"); [need] need("["); [need] need("stdout"); [need] need("]");
            [need] need("invariant");
            [mEventPolicy,edges] mEventPolicy[3] = edges();
            [mFlags] mFlags[9] = 1;
        } else {
            [fieldIndex] if (fieldIndex==3) {
                [mModuleLock] if (mModuleLock[0]) { [error] error("duplicate-policy"); }
                [mModuleLock,memberPath,directory,readWord] mModuleLock[0] = memberPath(directory,readWord(-1),1);
            } else {
                [projectPolicy,fieldIndex] if (projectPolicy[fieldIndex]) { [error] error("duplicate-policy"); }
                [projectPolicy,fieldIndex,memberPath,directory,readWord] projectPolicy[fieldIndex] = fieldIndex ? memberPath(directory,readWord(-1),1) : 1;
            }
        }
        [need] need(";");
    }

    [modular,mEventPolicy] if (modular || mEventPolicy[1]) { [projectPolicy] projectPolicy[0] = 1; }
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
                [mEventReference,op,first,slot,mEventPolicy] var mark = mEventReference(op[first],slot[first],mEventPolicy[5]);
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
unverified proc loadProgram(root,entryName,windows,separate) uses [mSourceAdvance,mSourceWindow,byte,mEventPolicy,mEventId,arity,mStartup,extent,parameterRow,parameter,mModuleEntry,mModulePublic,mModuleIndex,mFlags,sourceFile,fnLine,mEventBinding,mEventInputs,paramUnit,lower,upper,files,lex,read,setToken,cursor,currentToken,tokens,readWord,manifest,mFileModule,issue,field,wire,integer,error,need,fileCount,mModuleBytes,len,sourcePosition,peek,graphFn,readDeclaration,contract,mModuleHeader,mIsProc,mBodyStart,mBodyEnd,nodeCount,mModuleBrace,tails,nf,readPure,ns,pureCount,link,fnIndex,pushEffect,reached,pending,uses,spec,edge,impl,intentIndex,mInit,mJump,eTop,resolve,mFunction,mModuleClear,child,slot,target,evalValue,mModuleRetire,op,val,loc,height,count,writeSite,mProofRange,scheduled,mProofProgress,graphProcs,checkProcs] {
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
        [mEventPolicy] var reported = mEventPolicy[4]!=0;
        [extent,parameterRow,input] var lastWidth = input ? extent[parameterRow(input)] : 0;
        [mStartup,params,lastWidth,reported] var startup = mStartup(params,lastWidth,1,reported);
        [params,input,reported] var payload = params<=reported ? 0 : input-reported;
        [mEventInputs,payload,parameter,mEventPolicy,reported,paramUnit,input,lower,upper,lastWidth] var validInput =
            mEventInputs(payload && parameter[payload]==mEventPolicy[2],reported,paramUnit[payload]=="$string",
                parameter[input]==mEventPolicy[4],paramUnit[input]=="InputStatus",lower[input],upper[input],lastWidth);
        [candidate,mFileModule,sourceFile,fnLine] var owner = candidate ? mFileModule[sourceFile(fnLine[candidate])] : 0;
        [owner,mModuleEntry,mModulePublic,handler,mModuleIndex,mFlags] var visible =
            !owner || mModuleEntry(owner,mModulePublic[handler],mModuleIndex[mFlags[10]]);
        [mEventBinding,candidate,entryName,handler,visible,startup,validInput] var bound = mEventBinding(
            candidate,!entryName || entryName==handler,visible,startup,validInput==1);
        [bound] if (bound<0) {
            [issue,mEventPolicy,bound,handler,validInput] return issue(mEventPolicy[0],bound== -1 ? "event-entry" :
                bound== -2 ? "module-entry" : "event-parameter",bound== -3 ? mEventPolicy[validInput<0 ? 4 : 2] : handler);
        }
        [mEventId,bound] mEventId[0] = bound;
        [mEventPolicy,startup] mEventPolicy[5] = startup;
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
