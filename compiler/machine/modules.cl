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

// Link a literal node back to its declaration using the inverse of
// EnumOrdinal. The graph never needs an extra value or callable binding.
intent EnumMember(first:1..65534, enumWidth:1..65534, ordinal:0..65533) -> 1..65534 {
    uses [EnumOrdinal];
    requires first+enumWidth<=65535 && ordinal<enumWidth;
    ensures result==first+ordinal && result<first+enumWidth;
}
proc mEnumMember implements EnumMember {
    [first,ordinal] var position = first+ordinal;
    [mEnumOrdinal,first,enumWidth,position,ordinal] assert mEnumOrdinal(first,enumWidth,position)==ordinal;
    [position] return position;
}

// A declared edge and its usage mark share one slot. Every row has
// a zero terminator. A failed search therefore sees an absent mark
// inside its own row, never a mark belonging to a different consumer.
intent ModuleCell(owner:1..1024, ordinal:0..63, declared:0..1024, provider:1..1024) -> -1..65535 {
    uses [ModuleRow];
    requires ordinal<63 || declared==0;
    ensures result==(declared==0 || declared==provider ? (owner-1)*64+ordinal : -1)
        && (result!= -1 || ordinal<63);
}
fn mModuleCell implements ModuleCell {
    return [declared,provider,mModuleRow,owner,ordinal] =
        declared!=0 && declared!=provider ? -1 : mModuleRow(owner,ordinal);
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
intent ModuleSlot(total[1]:0..1024, slotCell[1]:0..1024, allMembers:0..1, capacity:64..1024) -> -1..1024 {
    uses [];
    requires slotCell[0]<=1 && total[0]<=capacity;
    updates total[0] = (allMembers==1 || slotCell[0]==1) && total[0]<capacity ? total[0]+1 : total[0];
    updates slotCell[0] = allMembers==0 && slotCell[0]==0 ? 0 : total[0]==capacity ? slotCell[0] : total[0]+1;
    ensures result == (allMembers==0 && slotCell[0]==0 ? 0 : total[0]==capacity ? -1 : total[0]+1);
}
proc mModuleSlot implements ModuleSlot {
    [allMembers,slotCell,total,capacity] var next = allMembers==0 && slotCell[0]==0 ? 0 : total[0]==capacity ? -1 : total[0]+1;
    [slotCell,next] slotCell[0] = next>0 ? next : slotCell[0];
    [total,next] total[0] = next>0 ? next : total[0];
    [next] return next;
}

// A retained declaration is identified by its one-based token position.
// Its implementation may precede it. Either duplicate is rejected before
// advancing a cursor or publishing a partial row.
intent CatalogIntent(total[1]:0..4096, first[1]:0..1048575, token:0..1048574) -> -1..1 {
    uses [];
    updates total[0] = first[0]==0 && total[0]<4096 ? total[0]+1 : total[0];
    updates first[0] = first[0]==0 && total[0]<4096 ? token+1 : first[0];
    ensures result==(first[0]!=0 ? -1 : total[0]==4096 ? 0 : 1);
}
proc mCatalogIntent implements CatalogIntent {
    [first,total] var status = first[0]!=0 ? -1 : total[0]==4096 ? 0 : 1;
    [total,status] total[0] = status==1 ? total[0]+1 : total[0];
    [first,status,token] first[0] = status==1 ? token+1 : first[0];
    [status] return status;
}

intent CatalogDefinition(total[1]:0..4096, forward[1]:0..4096, provider[1]:0..4096,
        reverse[1]:0..65535, required[1]:0..65535, name:1..65535, signature:1..65535) -> -1..4096 {
    uses [];
    requires reverse[0]==0 && required[0]==0 && total[0]<4096;
    updates total[0] = forward[0]==0 && provider[0]==0 ? total[0]+1 : total[0];
    updates forward[0] = forward[0]==0 && provider[0]==0 ? total[0]+1 : forward[0];
    updates provider[0] = forward[0]==0 && provider[0]==0 ? total[0]+1 : provider[0];
    updates reverse[0] = forward[0]==0 && provider[0]==0 ? name : 0;
    updates required[0] = forward[0]==0 && provider[0]==0 ? signature : 0;
    ensures result==(forward[0]!=0 ? -1 : provider[0]!=0 ? 0 : total[0]+1);
}
proc mCatalogDefinition implements CatalogDefinition {
    [forward,provider,total] var id = forward[0]!=0 ? -1 : provider[0]!=0 ? 0 : total[0]+1;
    [total,id] total[0] = id>0 ? id : total[0];
    [forward,id] forward[0] = id>0 ? id : forward[0];
    [provider,id] provider[0] = id>0 ? id : provider[0];
    [reverse,id,name] reverse[0] = id>0 ? name : 0;
    [required,id,signature] required[0] = id>0 ? signature : 0;
    [id] return id;
}

// The queue has one spare cell. A repeated edge never consumes it or
// changes the work already queued. Cycles are checked by the normal DFS.
intent CatalogReach(mark[1]:0..1, item[1]:0..4096, tail:0..4096, callee:1..4096) -> 0..4096 {
    uses [];
    requires item[0]==0 && (mark[0]!=0 || tail<4096);
    updates item[0] = mark[0]==0 ? callee : 0;
    updates mark[0] = 1;
    ensures result==(mark[0]==0 ? tail+1 : tail);
}
proc mCatalogReach implements CatalogReach {
    [mark] var fresh = mark[0]==0 ? 1 : 0;
    [item,fresh,callee] item[0] = fresh==1 ? callee : 0;
    [mark] mark[0] = 1;
    [fresh,tail] return fresh==1 ? tail+1 : tail;
}

// Only a completed proof can publish a contract for a later member.
// Keep the maximum retained cell count and the interface hit together.
// A zero stamp is never a valid imported contract, even for a leaf.
intent CatalogPublish(cell[1]:0..2097154, rank:0..1024, prefix:0..1024,
        last:0..1024, retainedCells:0..1048576, matched:0..1) -> 0..1 {
    uses [];
    updates cell[0] = cell[0]==0 && prefix<rank && rank<=last ? retainedCells*2+matched+1 : cell[0];
    ensures result==(cell[0]==0 && prefix<rank && rank<=last ? 1 : 0);
}
proc mCatalogPublish implements CatalogPublish {
    [cell,rank,prefix,last] var ok = cell[0]==0 && rank>prefix && rank<=last ? 1 : 0;
    [cell,retainedCells,matched,ok] cell[0] = ok==1 ? retainedCells*2+matched+1 : cell[0];
    [ok] return ok;
}

intent CatalogImport(stamp:1..2097154, id:1..1024, stateCell[1]:-1..65535,
        rank[1]:0..1024, orderCell[1]:0..1024, cells[1]:0..1048576, matched[1]:0..1) -> 0..1048576 {
    uses [];
    requires stateCell[0]==0 && rank[0]==0 && orderCell[0]==0 && cells[0]==0 && matched[0]==0;
    updates stateCell[0] = -1;
    updates rank[0] = id;
    updates orderCell[0] = id;
    updates cells[0] = (stamp-1)/2;
    updates matched[0] = (stamp-1)%2;
    ensures result==(stamp-1)/2;
}
proc mCatalogImport implements CatalogImport {
    [stateCell] stateCell[0] = -1;
    [rank,id] rank[0] = id;
    [orderCell,id] orderCell[0] = id;
    [cells,stamp] cells[0] = (stamp-1)/2;
    [matched,stamp] matched[0] = (stamp-1)%2;
    [cells] return cells[0];
}

// First schedule the local graph with zero cost at its imported leaves.
// Once the order is fixed, propagate actual provider peaks exactly once.
// Disjoint sibling frames never add to each other.
intent CatalogPeak(current:0..1048576 @Cells, caller:0..1024 @Cells, provider:0..1048576 @Cells) -> -1..1048576 @Cells {
    uses [];
    ensures result==(caller+provider>1048576 ? -1 : current>=caller+provider ? current : caller+provider);
}
proc mCatalogPeak implements CatalogPeak {
    [caller,provider] var needed:0..1049600 @Cells = caller+provider;
    [needed,current] return needed>1048576 ? -1 : needed>current ? needed : current;
}

// Imports occupy a prefix. All definitions in the current file follow
// in source order. Duplicate direct imports use the same live row.
intent CatalogStage(tag[1]:0..1024, batch:1..1024, ordinal:1..4096,
        before:0..4096, last:0..4096, stamp:0..2097154, live:0..1024) -> -2..1024 {
    uses [];
    requires before<=last && tag[0]<=batch;
    updates tag[0] = ordinal<=last && (ordinal>before || stamp>0) &&
        tag[0]!=batch && live<1024 ? batch : tag[0];
    ensures result==(ordinal>last || ordinal<=before && stamp==0 ? -2 :
        tag[0]==batch ? 0 : live==1024 ? -1 : live+1);
}
proc mCatalogStage implements CatalogStage {
    [ordinal,before,last,stamp] var known = ordinal>last || ordinal<=before && stamp==0 ? 0 : 1;
    [known,tag,batch,live] var next = known==0 ? -2 : tag[0]==batch ? 0 : live==1024 ? -1 : live+1;
    [tag,next,batch] tag[0] = next>0 ? batch : tag[0];
    [next] return next;
}

// Both halves of the edge lookup table can refer to an old contract.
// Invalidate the active ranges before the next list is indexed.
intent CatalogEdge<i64>(key[1]:0..4294967295, active[4]:0..65535) -> 0..0 {
    uses [];
    updates key[0] = 0;
    updates active[1] = 0;
    updates active[3] = 0;
    ensures result==0;
}
proc mCatalogEdge implements CatalogEdge {
    [key] key[0] = 0;
    [active] active[1] = 0;
    [active] active[3] = 0;
    [] return 0;
}

// Separate builds assign all public rows first. Inserting a private
// implementation cannot move any public proof, native row or call label.
// A duplicate admission or an exhausted table leaves both cells intact.
intent ModuleLinkSlot(total[1]:0..4096, assigned[1]:0..4096, exported:0..1, pass:0..1) -> -1..4096 {
    uses [];
    updates total[0] = pass==exported && assigned[0]==0 && total[0]<4096 ? total[0]+1 : total[0];
    updates assigned[0] = pass==exported && assigned[0]==0 && total[0]<4096 ? total[0]+1 : assigned[0];
    ensures result==(pass!=exported ? 0 : assigned[0]!=0 || total[0]==4096 ? -1 : total[0]+1)
        && (result<=0 || result>total[0] && assigned[0]==0);
}
proc mAssignSlot implements ModuleLinkSlot {
    [pass,exported,assigned,total] var slotId = pass!=exported ? 0 : assigned[0]!=0 || total[0]==4096 ? -1 : total[0]+1;
    [assigned,slotId] assigned[0] = slotId>0 ? slotId : assigned[0];
    [total,slotId] total[0] = slotId>0 ? slotId : total[0];
    [slotId] return slotId;
}

// Single-pass and raw compilations keep the original identity mapping.
intent ModuleLinkId(localId:1..1024, assigned:0..4096) -> 1..4096 {
    uses [];
    ensures result==(assigned==0 ? localId : assigned);
}
fn mLinkId implements ModuleLinkId {
    return [localId,assigned] = assigned!=0 ? assigned : localId;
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

// Form 0 is fn, 1 is proc and 2+n is match with n arm openings.
// Count integer and identifier labels, excluding the final proof block.
intent MatchOpening<i64>(form[1]:2..1048576, level:1..1048575, word:524288..67658620665855,
        opening:1..65535, proofWord:1..65535, previous:524288..67658620665855) -> 0..0 {
    uses [TokenKind,TokenText];
    requires form[0]<1048576;
    updates form[0] = level==1 && (word/65536)%8==4 && word%65536==opening &&
        ((previous/65536)%8==2 || (previous/65536)%8==1 && previous%65536!=proofWord) ? form[0]+1 : form[0];
    ensures result==0;
}
proc mMatchOpening implements MatchOpening {
    [form,level,tokenKind,word,tokenText,opening,previous,proofWord] form[0] = level==1 &&
        tokenKind(word)==4 && tokenText(word)==opening &&
        (tokenKind(previous)==2 || tokenKind(previous)==1 && tokenText(previous)!=proofWord) ? form[0]+1 : form[0];
    [] return 0;
}

// A match is a checked procedure whose selector is an explicit scalar
// parameter. Defer it until link() has resolved its intent. Later
// procedure bodies wait as well to retain declaration order in traces.
intent ModuleForm(kind:string, separate:0..1, deferred:0..1) -> -1..2 {
    uses [];
    ensures result==(kind=="match" ? 2 : kind=="map" || kind=="proc" && (separate==1 || deferred==1) ? 1 :
        separate==1 && kind!="intent" ? 0 : -1);
}
proc mModuleForm implements ModuleForm {
    [kind] if (kind=="match") { [] return 2; }
    [kind,separate,deferred] if (kind=="map" || kind=="proc" && (separate==1 || deferred==1)) { [] return 1; }
    [separate,kind] return separate==1 && kind!="intent" ? 0 : -1;
}

// An accepted arm consumes precisely the next nonempty closed interval.
// Positive means there must be a next arm, zero means full coverage.
intent MatchInterval<i64>(expected:-9223372036854775808..9223372036854775807,
    start:-9223372036854775808..9223372036854775807, stop:-9223372036854775808..9223372036854775807,
    minimum:-9223372036854775808..9223372036854775807, ceiling:-9223372036854775808..9223372036854775807) -> -3..1 {
    uses [];
    ensures result==(start<minimum || start>stop || stop>ceiling ? -3 : start<expected ? -2 :
        start>expected ? -1 : stop==ceiling ? 0 : 1)
        && (result<0 || start==expected && start<=stop && stop<=ceiling)
        && (result!=1 || stop<ceiling);
}
proc mMatchInterval implements MatchInterval {
    [start,stop,ceiling,minimum] if (start<minimum || start>stop || stop>ceiling) { [] return -3; }
    [start,expected] if (start<expected) { [] return -2; }
    [start,expected] if (start>expected) { [] return -1; }
    [stop,ceiling] return stop==ceiling ? 0 : 1;
}

// Never form INT64_MAX+1, even for a single full-width arm.
intent MatchNext<i64>(stop:-9223372036854775808..9223372036854775807,
    ceiling:-9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    requires stop<ceiling;
    ensures result==stop+1 && result<=ceiling;
}
fn mMatchNext implements MatchNext {
    return [stop] = stop+1;
}

// A binary decision tree for n intervals has n assertion leaves and
// n-1 comparisons. Reserve its entire preorder span before the arms.
// Zero and failed reservations leave both cursors untouched.
intent MatchSpace(total[1]:0..16383, root[1]:0..16383, arms:0..1048575) -> -1..8192 {
    uses [];
    requires root[0]==0;
    updates total[0] = arms==0 || arms>8192 || total[0]>16382 || total[0]+2*arms>16384 ? total[0] : total[0]+2*arms-1;
    updates root[0] = arms==0 || arms>8192 || total[0]>16382 || total[0]+2*arms>16384 ? 0 : total[0]+1;
    ensures result==(arms==0 ? 0 : arms>8192 || total[0]>16382 || total[0]+2*arms>16384 ? -1 : arms);
}
proc mMatchSpace implements MatchSpace {
    [arms,total] if (arms==0 || arms>8192 || total[0]>16382 || total[0]+2*arms>16384) {
        [total] total[0] = total[0];
        [root] root[0] = 0;
        [arms] return arms==0 ? 0 : -1;
    }
    [root,total] root[0] = total[0]+1;
    [total,arms] total[0] = total[0]+2*arms-1;
    [arms] return arms;
}

// The shared cursor holds the statement, the ordinal within its
// subtree, and the number of arms in that subtree. A fresh traversal
// visits exactly one root-to-leaf path, without a temporary stack.
intent MatchBegin(path[3]:0..16383, root:1..16383, ordinal:0..8191, arms:1..8192) -> 1..16383 {
    uses [];
    requires root+2*arms<=16385 && ordinal<arms;
    updates path[0] = root;
    updates path[1] = ordinal;
    updates path[2] = arms;
    ensures result==root;
}
proc mMatchBegin implements MatchBegin {
    [path,root] path[0] = root;
    [path,ordinal] path[1] = ordinal;
    [path,arms] path[2] = arms;
    [root] return root;
}

// A subtree occupies 2*width-1 rows. The right child follows the full
// left subtree. The last arm on the left supplies the inclusive pivot.
// Each descent retains a valid ordinal and strictly reduces the width.
intent MatchBranch(path[3]:0..16383, left[1]:0..16383, right[1]:0..16383, half:1..4096) -> 0..1 {
    uses [];
    requires 2*half<=path[2] && path[2]<=2*half+1 && path[1]<path[2] &&
        path[0]>=1 && path[0]+2*half<=16383 && path[0]+2*path[2]<=16385;
    updates left[0] = path[0]+1;
    updates right[0] = path[0]+2*half;
    updates path[0] = path[1]<half ? path[0]+1 : path[0]+2*half;
    updates path[1] = path[1]<half ? path[1] : path[1]-half;
    updates path[2] = path[1]<half ? half : path[2]-half;
    ensures result==(path[1]+1==half ? 1 : 0);
}
proc mMatchBranch implements MatchBranch {
    [path] var here = path[0];
    [path] var rank = path[1];
    [path] var width = path[2];
    [left,here] left[0] = here+1;
    [right,here,half] right[0] = here+2*half;
    [rank,half] if (rank<half) {
        [path,here] path[0] = here+1;
        [path,rank] path[1] = rank;
        [path,half] path[2] = half;
    } else {
        [path,here,half] path[0] = here+2*half;
        [path,rank,half] path[1] = rank-half;
        [path,width,half] path[2] = width-half;
    }
    [path,width] assert path[1]<path[2] && path[2]<width;
    [path,here] assert path[0]>here;
    [path,here,width] assert (path[0]-here)<=2*(width-path[2]);
    [rank,half] return rank+1==half ? 1 : 0;
}

// Every leaf has a proof obligation preserved by source and graph
// export. An assertion adds no runtime test.
intent MatchStatement(where[1]:0..129048577, edgesCell[1]:0..65535, kind[1]:0..65535,
    value[1]:0..131071, at:1..129048577, list:1..65535, tag:1..65535, predicate:1..131071) -> 0..0 {
    uses [];
    requires where[0]==0 && edgesCell[0]==0 && kind[0]==0 && value[0]==0;
    updates where[0] = at;
    updates edgesCell[0] = list;
    updates kind[0] = tag;
    updates value[0] = predicate;
    ensures result==0;
}
proc mMatchStatement implements MatchStatement {
    [where,at] where[0] = at;
    [edgesCell,list] edgesCell[0] = list;
    [kind,tag] kind[0] = tag;
    [value,predicate] value[0] = predicate;
    [] return 0;
}

// Reserve a body span only after seeing its opening brace. The same
// position initializes the eventual end scan and locates the parser.
// link() needs one result slot until a dataflow body is materialized.
intent ModuleHeader(form[1]:0..2, startCell[1]:0..1048575, endCell[1]:0..1048575,
    procedure:0..2, position:1..1048575) -> 1..1 {
    uses [];
    requires form[0]==0 && startCell[0]==0 && endCell[0]==0;
    updates form[0] = procedure;
    updates startCell[0] = position-1;
    updates endCell[0] = position;
    ensures result==1;
}
proc mModuleHeader implements ModuleHeader {
    [form,procedure] form[0] = procedure;
    [startCell,position] startCell[0] = position-1;
    [endCell,position] endCell[0] = position;
    [] return 1;
}

// Enter the exact saved token range. Procedures have a single result
// slot. The dataflow parser counts its own nodes, including the result.
intent ModuleResume<i64>(startAt:0..1048575, endAt:0..1048575, form:0..1048576,
        sizeCell[1]:0..32, position[1]:0..1048575, active[1]:0..67658620665855,
        word:524288..67658620665855) -> 0..1048576 {
    uses [SetToken];
    requires startAt<endAt && sizeCell[0]==1;
    updates sizeCell[0] = form==0 ? 0 : 1;
    updates position[0] = startAt;
    updates active[0] = word;
    ensures result == form;
}
proc mModuleResume implements ModuleResume {
    [setToken,position,active,startAt,word] var oldText = setToken(position,active,startAt,word);
    [sizeCell,form] sizeCell[0] = form==0 ? 0 : 1;
    [form] return form;
}

// Separate builds recycle the read window after lexing each member.
// Retain a per-request byte budget as well as the per-file limit.
intent ModuleBytes(total:0..67108864, bytes:0..2097152, separate:0..1) -> -1..67108864 {
    uses [];
    ensures result==(total+bytes>(separate==1 ? 67108864 : 2097152) ? -1 : total+bytes);
}
fn mModuleBytes implements ModuleBytes {
    return [total,bytes,separate] = bytes>(separate==1 ? 67108864 : 2097152)-total ? -1 : total+bytes;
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
        valueCell[1]:-9223372036854775808..9223372036854775807,
        spelling[1]:0..65535, realKind[1]:0..2) -> 0..0 {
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
    updates spelling[0] = 0;
    updates realKind[0] = 0;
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
    [spelling] spelling[0] = 0;
    [realKind] realKind[0] = 0;
    [] return 0;
}

// Only the contract prefix survives. Statement rows include pointers,
// signed bounds, unit and array descriptors, loop facts and floating tags.
// Clear each group before returning the row to the parser.
intent ModuleClearFields<i64>(a[1]:-9223372036854775808..9223372036854775807,
        b[1]:-9223372036854775808..9223372036854775807,
        c[1]:-9223372036854775808..9223372036854775807,
        d[1]:-9223372036854775808..9223372036854775807,
        e[1]:-9223372036854775808..9223372036854775807,
        f[1]:-9223372036854775808..9223372036854775807,
        g[1]:-9223372036854775808..9223372036854775807,
        h[1]:-9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    updates a[0] = 0;
    updates b[0] = 0;
    updates c[0] = 0;
    updates d[0] = 0;
    updates e[0] = 0;
    updates f[0] = 0;
    updates g[0] = 0;
    updates h[0] = 0;
    ensures result==0;
}
proc mClearFields implements ModuleClearFields {
    [a] a[0] = 0;
    [b] b[0] = 0;
    [c] c[0] = 0;
    [d] d[0] = 0;
    [e] e[0] = 0;
    [f] f[0] = 0;
    [g] g[0] = 0;
    [h] h[0] = 0;
    [] return 0;
}

intent ModuleStatement(topCell[1]:0..16383, lowText[1]:0..65535, highText[1]:0..65535,
        unitCell[1]:0..65535, indexCell[1]:0..65535) -> 0..16382 {
    uses [];
    requires topCell[0]>0;
    updates lowText[0] = 0;
    updates highText[0] = 0;
    updates unitCell[0] = 0;
    updates indexCell[0] = 0;
    updates topCell[0] = topCell[0]-1;
    ensures result==topCell[0]-1;
}
proc mPopStatement implements ModuleStatement {
    [lowText] lowText[0] = 0;
    [highText] highText[0] = 0;
    [unitCell] unitCell[0] = 0;
    [indexCell] indexCell[0] = 0;
    [topCell] topCell[0] = topCell[0]-1;
    [topCell] return topCell[0];
}

// The low word indexes statement references. The high word indexes the
// permanent uses lists and enum members and must not be invalidated.
intent ModuleBodyEdge<i64>(topCell[1]:0..65535, floorId:0..65535,
        name[1]:0..65535, binding[1]:0..1024, positions[1]:0..4294967295,
        active[4]:0..65535) -> 0..65534 {
    uses [];
    requires topCell[0]>floorId;
    updates positions[0] = positions[0]/65536*65536;
    updates active[0] = 0;
    updates active[2] = 0;
    updates name[0] = 0;
    updates binding[0] = 0;
    updates topCell[0] = topCell[0]-1;
    ensures result==topCell[0]-1 && result>=floorId;
}
proc mPopEdge implements ModuleBodyEdge {
    [positions] positions[0] = positions[0]/65536*65536;
    [active] active[0] = 0;
    [active] active[2] = 0;
    [name] name[0] = 0;
    [binding] binding[0] = 0;
    [topCell] topCell[0] = topCell[0]-1;
    [topCell] return topCell[0];
}

// A project enum gives stable names to a nominal interval. Its ordered
// member list uses the same checked, disjoint edge arena as declarations.
// An empty or duplicate declaration never replaces existing metadata.
// Keep the base and width together. A single lookup by nominal tag
// identifies a complete list. Zero is reserved for an ordinary unit.
intent EnumLayout<i64>(first:1..65534, stop:2..65535) -> 65537..4294967295 {
    uses [];
    requires first<stop;
    ensures result%65536==first && result/65536==stop-first &&
        result==(stop-first)*65536+first;
}
fn mEnumLayout implements EnumLayout {
    return [stop,first] = (stop-first)*65536+first;
}

intent EnumDeclare<i64>(total[1]:0..1024, layoutCell[1]:0..4294967295,
        tagCell[1]:0..65535, tag:1..65535, first:1..65535, stop:1..65535) -> -1..1 {
    uses [EnumLayout];
    requires total[0]<1024 && first<=stop && tagCell[0]==0;
    updates total[0] = layoutCell[0]==0 && first<stop ? total[0]+1 : total[0];
    updates layoutCell[0] = layoutCell[0]==0 && first<stop ? (stop-first)*65536+first : layoutCell[0];
    updates tagCell[0] = layoutCell[0]==0 && first<stop ? tag : 0;
    ensures result==(layoutCell[0]!=0 ? -1 : first==stop ? 0 : 1);
}
proc mEnumDeclare implements EnumDeclare {
    [layoutCell,first,stop] var status = layoutCell[0]!=0 ? -1 : first==stop ? 0 : 1;
    [layoutCell,status,mEnumLayout,first,stop] layoutCell[0] = status==1 ? mEnumLayout(first,stop) : layoutCell[0];
    [tagCell,status,tag] tagCell[0] = status==1 ? tag : 0;
    [total,status] total[0] = status==1 ? total[0]+1 : total[0];
    [status] return status;
}

// Zero denotes an ordinary unit. A declared enum in a signature must
// expose its entire zero-based integer domain, even in functions without match.
intent EnumRange<i64>(enumWidth:0..65534, floating:0..1, minimum:-9223372036854775808..9223372036854775807,
        maximum:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result==(enumWidth==0 || floating==0 && minimum==0 && maximum==enumWidth-1 ? 1 : 0);
}
fn mEnumRange implements EnumRange {
    return [enumWidth,floating,minimum,maximum] = enumWidth==0 || floating==0 && minimum==0 && maximum==enumWidth-1 ? 1 : 0;
}

// No index outside this exact list can be translated into an ordinal.
intent EnumOrdinal(first:1..65534, enumWidth:1..65534, position:0..65534) -> -1..65533 {
    uses [];
    requires first+enumWidth<=65535;
    ensures result==(position<first || position>=first+enumWidth ? -1 : position-first)
        && (result<0 || result<enumWidth && first+result==position);
}
proc mEnumOrdinal implements EnumOrdinal {
    [position,first,enumWidth] if (position<first || position>=first+enumWidth) { [] return -1; }
    [position,first] return position-first;
}

// Resolve only actual identifier-dot-identifier triples. Match labels
// end at an opening brace or a range separator. Their selector supplies
// the required domain later, after all signatures have been linked.
intent EnumExpression<i64>(words[4]:524288..67658620665855, dot:1..65535,
        brace:1..65535, intervalTag:1..65535) -> 0..1 {
    uses [TokenKind,TokenText];
    ensures result==((words[0]/65536)%8==1 && (words[1]/65536)%8==4 && words[1]%65536==dot &&
        (words[2]/65536)%8==1 && ((words[3]/65536)%8!=4 ||
        words[3]%65536!=brace && words[3]%65536!=intervalTag) ? 1 : 0);
}
proc mEnumExpression implements EnumExpression {
    [tokenKind,words,tokenText,dot] if (tokenKind(words[0])!=1 || tokenKind(words[1])!=4 ||
        tokenText(words[1])!=dot || tokenKind(words[2])!=1) { [] return 0; }
    [tokenKind,words] if (tokenKind(words[3])!=4) { [] return 1; }
    [tokenText,words,brace,intervalTag] return tokenText(words[3])==brace || tokenText(words[3])==intervalTag ? 0 : 1;
}

// A qualified name cannot be spelled by a single identifier. A quoted
// string of the same spelling is a different expression kind.
intent EnumName(tag:string, member:string) -> string {
    uses [];
    requires #tag>0 && #tag<=63 && #member>0 && #member<=63;
    ensures result==tag+"."+member;
}
fn mEnumName implements EnumName {
    return [tag,member] = tag+"."+member;
}

// Keep token counts and positions stable. Use the shared parser's
// nullary expression form until a complete expression has been parsed.
// The negative name entry is disjoint from positive domain layouts.
intent EnumCode<i64>(tag:1..65535, ordinal:0..65533) -> 65536..4294967293 {
    uses [];
    ensures result==tag*65536+ordinal && result/65536==tag && result%65536==ordinal;
}
fn mEnumCode implements EnumCode {
    return [tag,ordinal] = tag*65536+ordinal;
}

intent EnumTokens<i64>(words[3]:524288..67658620665855, key:1..65535, left:1..65535, right:1..65535,
        indexCell[1]:-4294967293..4294967295, code:65536..4294967293) -> 0..0 {
    uses [EncodeToken,TokenPosition];
    requires indexCell[0]==0 || indexCell[0]== -code;
    updates words[0] = (words[0]/65536/8*8+1)*65536+key;
    updates words[1] = (words[1]/65536/8*8+4)*65536+left;
    updates words[2] = (words[2]/65536/8*8+4)*65536+right;
    updates indexCell[0] = -code;
    ensures result==0;
}
proc mEnumTokens implements EnumTokens {
    [words,encodeToken,tokenPosition,key] words[0] = encodeToken(tokenPosition(words[0]),1,key);
    [words,encodeToken,tokenPosition,left] words[1] = encodeToken(tokenPosition(words[1]),4,left);
    [words,encodeToken,tokenPosition,right] words[2] = encodeToken(tokenPosition(words[2]),4,right);
    [indexCell,code] indexCell[0] = -code;
    [] return 0;
}

// Predicate constants created by match must carry the same unit as a
// named member in an expression. No new literal is needed for the graph.
intent EnumEndpoint<i64>(targetCell[1]:0..65535, tag:0..65535, layout:0..4294967295,
        value:-9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    requires targetCell[0]==0 && (layout==0 || tag>0 && value>=0 && value<layout/65536);
    updates targetCell[0] = layout==0 ? 0 : tag;
    ensures result==0;
}
proc mEnumEndpoint implements EnumEndpoint {
    [targetCell,layout,tag] targetCell[0] = layout==0 ? 0 : tag;
    [] return 0;
}

// Install both the ordinal and its nominal unit before any binding,
// update check or cache lookup. Plain numbers keep a zero target.
intent EnumConstant<i64>(kindCell[1]:1..65535, valueCell[1]:0..65535, unitCell[1]:0..65535,
        code:65536..4294967293, numberTag:1..65535, remaining:1..1048575) -> 0..1048574 {
    uses [];
    requires unitCell[0]==0 && code%65536<=65533;
    updates kindCell[0] = numberTag;
    updates valueCell[0] = code%65536;
    updates unitCell[0] = code/65536;
    ensures result==remaining-1 && result<remaining;
}
proc mEnumConstant implements EnumConstant {
    [kindCell,numberTag] kindCell[0] = numberTag;
    [valueCell,code] valueCell[0] = code%65536;
    [unitCell,code] unitCell[0] = code/65536;
    [remaining] return remaining-1;
}

// InputStatus names have a fixed interpretation at the stdin boundary.
intent EnumInput(ordinal:0..5) -> string {
    uses [];
    ensures result==(ordinal==0 ? "Line" : ordinal==1 ? "End" : ordinal==2 ? "Partial" :
        ordinal==3 ? "Invalid" : ordinal==4 ? "TooLong" : "ReadError");
}
fn mEnumInput implements EnumInput {
    return [ordinal] = ordinal==0 ? "Line" : ordinal==1 ? "End" : ordinal==2 ? "Partial" :
        ordinal==3 ? "Invalid" : ordinal==4 ? "TooLong" : "ReadError";
}

// The retained template records the token interval without parentheses
// and a four-bit leaf count. Wide local records need no argument slots.
intent RecordMembers(prior:0..15, indirect:0..1) -> 0..15 {
    uses [];
    ensures result==(prior==15 || prior>=8 && indirect==1 ? 0 : prior+1)
        && (result==0 || result<=8 || indirect==0);
}
proc mRecordMembers implements RecordMembers {
    [prior,indirect] if (prior==15 || prior>=8 && indirect==1) { [] return 0; }
    [prior] return prior+1;
}

// A module's argument is written in the manifest. The template must
// bind a record type and one of its scalar projections explicitly.
intent GenericKey(instance:string) -> string {
    uses [];
    requires #instance>0 && #instance<=63;
    ensures result=="@generic/"+instance;
}
fn mGenericKey implements GenericKey {
    return [instance] = "@generic/"+instance;
}
// A reusable template is an immutable interval of already scanned
// tokens, including EOF. Never retain a borrowed read() result.
intent GenericSpan<i64>(first:0..1048574, stop:1..1048575, bytes:0..2097152) -> 4398046511104..4611686018427387903 {
    uses [];
    requires first<stop;
    ensures result==(stop*1048576+first)*4194304+bytes &&
        result%4194304==bytes && result/4194304%1048576==first && result/4194304/1048576==stop;
}
proc mGenericSpan implements GenericSpan {
    [first,stop,bytes] return (stop*1048576+first)*4194304+bytes;
}
intent GenericSource(instance:string) -> string {
    uses [];
    requires #instance>0 && #instance<=63;
    ensures result=="@template/"+instance;
}
fn mGenericSource implements GenericSource {
    return [instance] = "@template/"+instance;
}
intent GenericReport(instance:string, element:string, fieldName:string, json:0..1) -> string {
    uses [];
    requires #instance>0 && #instance<=63 && #element>0 && #element<=63 && #fieldName<=63;
    ensures result==(json==1 ?
        ",\"instance\":\""+instance+"\",\"element\":\""+element+"\",\"field\":\""+fieldName+"\"" :
        instance+"<"+element+(fieldName=="" ? "" : "."+fieldName)+"> ");
}
fn mGenericReport implements GenericReport {
    return [instance,element,fieldName,json] = json==1 ?
        ",\"instance\":\""+instance+"\",\"element\":\""+element+"\",\"field\":\""+fieldName+"\"" :
        instance+"<"+element+(fieldName=="" ? "" : "."+fieldName)+"> ";
}
intent GenericPath(first:0..1024, previous:0..65535, current:0..65535) -> 0..1 {
    uses [];
    ensures result==(first==0 || previous!=0 && current!=0 ? 1 : 0);
}
fn mGenericPath implements GenericPath {
    return [first,previous,current] = first==0 || previous!=0 && current!=0 ? 1 : 0;
}
intent GenericField(schema:1..65535, kind:0..196608, indirect:0..1,
        first:0..255, second:0..255, distinct:0..1) -> 0..1 {
    uses [];
    ensures result==(kind==schema*3+1 && indirect==0 && distinct==1 &&
        first>=65 && first<=90 && second>=65 && second<=90 ? 1 : 0);
}
fn mGenericField implements GenericField {
    return [schema,kind,indirect,first,second,distinct] = kind==schema*3+1 && indirect==0 && distinct==1 &&
        first>=65 && first<=90 && second>=65 && second<=90 ? 1 : 0;
}
intent GenericName(instance:string, member:string) -> string {
    uses [];
    requires #instance>0 && #instance<=63 && #member>0 && #member<=63;
    ensures result==(#instance+#member<=63 ? instance+member : "");
}
fn mGenericName implements GenericName {
    return [instance,member] = #instance+#member<=63 ? instance+member : "";
}
intent GenericToken<i64>(word:524288..67658620665855, element:1..65535, scalar:1..65535,
        leading:0..255, typeSite:0..1, groupSite:0..1, memberSite:0..1) -> -1..3 {
    uses [];
    ensures result==(word/65536%8!=1 || memberSite==1 ? 0 : word%65536==element ?
        (typeSite==1 || groupSite==1 ? 1 : -1) :
        word%65536==scalar ? (typeSite==1 ? 2 : -1) : leading==95 ? 3 : 0);
}
proc mGenericToken implements GenericToken {
    [word,memberSite] if (word/65536%8!=1 || memberSite==1) { [] return 0; }
    [word,element] if (word%65536==element) { [typeSite,groupSite] return typeSite==1 || groupSite==1 ? 1 : -1; }
    [word,scalar] if (word%65536==scalar) { [typeSite] return typeSite==1 ? 2 : -1; }
    [leading] return leading==95 ? 3 : 0;
}

// Contextual keywords also remain valid identifiers inside expressions.
intent RecordReturnSite(form:0..1, previous:string, kind:0..7, name:string) -> 0..1 {
    uses [];
    ensures result==(kind==1 && name=="return" && (form==1 ? previous=="]" :
        previous=="{" || previous==";") ? 1 : 0);
}
fn mRecordReturnSite implements RecordReturnSite {
    return [name,kind,form,previous] = name!="return" || kind!=1 ? 0 :
        (form==0 ? previous=="{" || previous==";" : previous=="]") ? 1 : 0;
}

// A record-valued return always preserves the declared source. Only
// its chosen leaf is computed by the verified numeric body.
intent RecordReturnPrefix<i64>(words[4]:524288..67658620665855,
        baseName:1..65535, change:1..65535, member:1..65535, equals:1..65535) -> 0..1 {
    uses [TokenKind,TokenText];
    ensures result==(words[0]/65536%8==1 && words[0]%65536==baseName &&
        words[1]/65536%8==1 && words[1]%65536==change &&
        words[2]/65536%8==1 && words[2]%65536==member &&
        words[3]/65536%8==4 && words[3]%65536==equals ? 1 : 0);
}
fn mRecordReturnPrefix implements RecordReturnPrefix {
    return [words,tokenKind,tokenText,baseName,change,member,equals] =
        tokenKind(words[0])==1 && tokenText(words[0])==baseName &&
        tokenKind(words[1])==1 && tokenText(words[1])==change &&
        tokenKind(words[2])==1 && tokenText(words[2])==member &&
        tokenKind(words[3])==4 && tokenText(words[3])==equals ? 1 : 0;
}

intent RecordResultName(schema:string, root:string, member:string) -> string {
    uses [];
    requires #schema>0 && #schema<=63 && #root>0 && #root<=63 && #member>0 && #member<=63;
    ensures result==",\"recordResult\":{\"type\":\""+schema+"\",\"source\":\""+root+
        "\",\"field\":\""+member+"\",\"preserveOthers\":true}";
}
fn mRecordResultName implements RecordResultName {
    return [schema,root,member] = ",\"recordResult\":{\"type\":\""+schema+"\",\"source\":\""+root+
        "\",\"field\":\""+member+"\",\"preserveOthers\":true}";
}

// A map has an ordinary scalar contract plus one named field.
// The untouched fields retain their own types, values and dependency edges.
intent RecordMapName(name:string) -> string {
    uses [];
    requires #name>0 && #name<=63;
    ensures result=="@map/"+name;
}
fn mRecordMapName implements RecordMapName {
    return [name] = "@map/"+name;
}
intent RecordMapField(schema:string, member:string) -> string {
    uses [];
    requires #schema>0 && #schema<=63 && #member>0 && #member<=63;
    ensures result=="@field/"+schema+"/"+member;
}
fn mRecordMapField implements RecordMapField {
    return [schema,member] = "@field/"+schema+"/"+member;
}
intent RecordMapKey<i64>(schema:1..65535, member:1..65535) -> 65537..4294967295 {
    uses [];
    ensures result==65536*schema+member && result/65536==schema && result%65536==member;
}
fn mRecordMapKey implements RecordMapKey {
    return [schema,member] = schema*65536+member;
}
intent RecordMapKind(unit:0..65535, real:0..2, indirect:0..1) -> 0..196608 {
    uses [];
    ensures result==(indirect==1 ? 0 : 1+unit*3+real);
}
fn mRecordMapKind implements RecordMapKind {
    return [unit,real,indirect] = indirect==1 ? 0 : 1+unit*3+real;
}
intent RecordMapSignature(fieldKind:0..196608, input:0..196608, output:0..196608,
        sizeHint:0..8) -> 0..1 {
    uses [];
    ensures result==(fieldKind>0 && sizeHint>0 && fieldKind==input && fieldKind==output ? 1 : 0);
}
fn mRecordMapSignature implements RecordMapSignature {
    return [fieldKind,input,output,sizeHint] = sizeHint>0 && input==fieldKind && output==fieldKind && fieldKind>0 ? 1 : 0;
}

intent RecordLayout<i64>(first:1..1048575, stop:1..1048575, fields:1..15) -> 1..17592186044415 {
    uses [];
    requires stop>=first+4*fields-1;
    ensures result==(first*1048576+stop)*16+fields &&
        result/16/1048576==first && result/16%1048576==stop && result%16==fields;
}
proc mRecordLayout implements RecordLayout {
    [first,stop,fields] return (first*1048576+stop)*16+fields;
}

// The scratch signature exists only while the manifest is open.
intent RecordRetire<i64>(name[1]:0..65535, unit[1]:0..65535, indexTag[1]:0..65535,
        width[1]:0..1024, loCell[1]:-9223372036854775808..9223372036854775807,
        hiCell[1]:-9223372036854775808..9223372036854775807, position[1]:0..129048577,
        realKind[1]:0..2) -> 0..0 {
    uses [];
    updates name[0] = 0;
    updates unit[0] = 0;
    updates indexTag[0] = 0;
    updates width[0] = 0;
    updates loCell[0] = 0;
    updates hiCell[0] = 0;
    updates position[0] = 0;
    updates realKind[0] = 0;
    ensures result==0;
}
proc mRecordRetire implements RecordRetire {
    [name] name[0] = 0;
    [unit] unit[0] = 0;
    [indexTag] indexTag[0] = 0;
    [width] width[0] = 0;
    [loCell] loCell[0] = 0;
    [hiCell] hiCell[0] = 0;
    [position] position[0] = 0;
    [realKind] realKind[0] = 0;
    [] return 0;
}

intent RecordReset(sizeCell[1]:0..8, total[1]:0..1024, text[1]:0..1, full[1]:0..1) -> 0..0 {
    uses [];
    updates sizeCell[0] = 0;
    updates total[0] = 0;
    updates text[0] = 0;
    updates full[0] = 0;
    ensures result==0;
}
proc mRecordReset implements RecordReset {
    [sizeCell] sizeCell[0] = 0;
    [total] total[0] = 0;
    [text] text[0] = 0;
    [full] full[0] = 0;
    [] return 0;
}

// Phase 3 is a source file. In a manifest, only the events clause
// admits field references. Enter it on the first word after a real
// semicolon. A quoted filename or policy path never switches phases.
intent RecordSection<i64>(phase:0..3, word:524288..67658620665855,
                          separator:1..65535, events:1..65535) -> 0..3 {
    uses [TokenKind,TokenText];
    ensures result==(phase==3 ? 3 : word/65536%8==4 && word%65536==separator ? 1 :
        phase==2 || phase==1 && word/65536%8==1 && word%65536==events ? 2 : 0);
}
proc mRecordSection implements RecordSection {
    [phase] if (phase==3) { [] return 3; }
    [tokenKind,word,tokenText,separator] if (tokenKind(word)==4 && tokenText(word)==separator) { [] return 1; }
    [phase,tokenKind,word,tokenText,events] return phase==2 ||
        phase==1 && tokenKind(word)==1 && tokenText(word)==events ? 2 : 0;
}

// A field reference, formal group, or explicit projection into a call.
// Place 1 follows ( or comma. Place 2 follows [. The manifest may
// only fold references, never declarations or whole-record projections.
intent RecordForm<i64>(words[4]:524288..67658620665855, phase:0..3, place:0..2,
        dot:1..65535, colon:1..65535, left:1..65535, right:1..65535) -> 0..3 {
    uses [TokenKind,TokenText];
    ensures result==((words[0]/65536)%8!=1 || (words[1]/65536)%8!=4 || (words[2]/65536)%8!=1 ? 0 :
        words[1]%65536==dot ? (phase==3 || phase==2 && place>0 ? 1 : 0) :
        phase!=3 || place!=1 ? 0 : words[1]%65536==colon ? 2 :
        words[1]%65536==left && (words[3]/65536)%8==4 && (words[3]%65536==right || words[3]%65536==dot) ? 3 : 0);
}
proc mRecordForm implements RecordForm {
    [tokenKind,words] if (tokenKind(words[0])!=1 || tokenKind(words[1])!=4 || tokenKind(words[2])!=1) { [] return 0; }
    [tokenText,words] var middle = tokenText(words[1]);
    [middle,dot] if (middle==dot) { [phase,place] return phase==3 || phase==2 && place>0 ? 1 : 0; }
    [phase,place] if (phase!=3 || place!=1) { [] return 0; }
    [middle,colon] if (middle==colon) { [] return 2; }
    [middle,left,tokenKind,words,tokenText,right,dot] return middle==left && tokenKind(words[3])==4 &&
        (tokenText(words[3])==right || tokenText(words[3])==dot) ? 3 : 0;
}

// Prefix and member were separately checked as source identifiers.
// Retain a single binding, including the dot, throughout verification.
intent RecordKey(prefix:string, member:string) -> string {
    uses [];
    requires #prefix>0 && #prefix<=63 && #member>0 && #member<=63;
    ensures result==(#prefix+#member<=62 ? prefix+"."+member : "");
}
fn mRecordKey implements RecordKey {
    return [prefix,member] = #prefix+#member<=62 ? prefix+"."+member : "";
}

// A single negative word temporarily replaces one occurrence. All
// ordinary tokens are positive. Restore the exact use-site position,
// instance, schema and mode without an auxiliary token stream.
intent RecordMarker<i64>(position:1..129048577, instance:1..65535, schema:1..65535, project:0..1) -> 1..1152921504606846975 {
    uses [];
    ensures result==((position*65536+instance)*65536+schema)*2+project &&
        result%2==project && result/2%65536==schema &&
        result/2/65536%65536==instance && result/2/65536/65536==position;
}
fn mRecordMarker implements RecordMarker {
    return [position,instance,schema,project] = ((position*65536+instance)*65536+schema)*2+project;
}

intent RecordWidth(first:1..1048575, stop:1..1048575, fields:1..8, project:0..1) -> 1..1048575 {
    uses [];
    requires stop>=first+4*fields-1;
    ensures result==(project==1 ? 2*fields-1 : stop-first) && result<=stop-first;
}
proc mRecordWidth implements RecordWidth {
    [project] if (project==1) { [fields] return fields+fields-1; }
    [first,stop] return stop-first;
}

// Keep one slot for EOF and reject expansion before moving anything
// beyond the source bank. Each compacted token yields at least one word.
intent RecordEnd(stop:0..1048575, width:1..1048575) -> -1..1048575 {
    uses [];
    ensures result==(stop+width>1048575 ? -1 : stop+width) &&
        (result<0 || result>stop);
}
proc mRecordEnd implements RecordEnd {
    [stop,width] if (width>1048575-stop) { [] return -1; }
    [stop,width] return stop+width;
}

// These keys live outside the source identifier space. A colon
// separates a type from its qualified name. A slash associates the
// root with its intent, even if the implementation is parsed first.
// @ selects a direct member and > selects the leaf's type trail.
intent RecordSymbol(owner:string, name:string, space:0..3) -> string {
    uses [];
    requires #owner>0 && #owner<=63 && #name>0 && #name<=63;
    ensures result==owner+(space==0 ? "/" : space==1 ? ":" : space==2 ? "@" : ">")+name;
}
fn mRecordSymbol implements RecordSymbol {
    return [owner,space,name] = owner+(space==0 ? "/" : space==1 ? ":" : space==2 ? "@" : ">")+name;
}

// Positive entries have a declaration, negative ones require a later
// declaration. Use 1 for a plain parameter, schema + 1 for a record.
intent RecordClaim(cell[1]:-65536..65536, schema:0..65535, project:0..1) -> 0..1 {
    uses [];
    requires project==0 || schema>0;
    updates cell[0] = project==1 ? (cell[0]==0 ? -1-schema : cell[0]) :
        (cell[0]==0 || cell[0]== -1-schema ? schema+1 : cell[0]);
    ensures result==(project==1 ? (cell[0]==0 || cell[0]== -1-schema || cell[0]==schema+1 ? 1 : 0) :
        (cell[0]==0 || cell[0]== -1-schema ? 1 : 0));
}
proc mRecordClaim implements RecordClaim {
    [cell] var prior = cell[0];
    [schema] var id = schema+1;
    [project] if (project==1) {
        [cell,prior,id] cell[0] = prior==0 ? -id : prior;
        [prior,id] return prior==0 || prior== -id || prior==id ? 1 : 0;
    }
    [prior,id] var valid = prior==0 || prior== -id ? 1 : 0;
    [cell,valid,id,prior] cell[0] = valid==1 ? id : prior;
    [valid] return valid;
}

// Type and one-based field ordinal must both agree at each call.
// The low 16 bits recover the precise field binding after the check.
intent RecordField<i64>(schema:1..65535, ordinal:1..8, key:1..65535) -> 1..68719476735 {
    uses [];
    ensures result==(schema*16+ordinal)*65536+key && result%65536==key &&
        result/65536%16==ordinal && result/65536/16==schema;
}
fn mRecordField implements RecordField {
    return [schema,ordinal,key] = (schema*16+ordinal)*65536+key;
}

intent RecordArgument<i64>(formal:0..1048575, actual:-68719476735..17592186044415,
        kind:0..1) -> -1..65535 {
    uses [];
    ensures result==(formal==0 ? (actual<0 ? -1 : 0) :
        (kind==1 && actual<0 && (-actual)/65536==formal ? (-actual)%65536 : -1));
}
proc mRecordArgument implements RecordArgument {
    [formal] if (formal==0) { [actual] return actual<0 ? -1 : 0; }
    [kind,actual,formal] if (kind==0 || actual>=0 || (-actual)/65536!=formal) { [] return -1; }
    [actual] return (-actual)%65536;
}

// An ordinary field reference may not introduce a name or type.
intent RecordReference(before:string, afterName:string, inInputs:0..1) -> 0..1 {
    uses [];
    ensures result==(inInputs==1 || before=="var" || before=="let" || before=="intent" ||
        before=="fn" || before=="proc" || before=="map" || before=="match" || before=="implements" ||
        before=="buffer" || before=="@" || afterName=="(" ? 0 : 1);
}
fn mRecordReference implements RecordReference {
    return [before,afterName,inInputs] = inInputs==1 || before=="var" || before=="let" || before=="intent" ||
        before=="fn" || before=="proc" || before=="map" || before=="match" || before=="implements" ||
        before=="buffer" || before=="@" || afterName=="(" ? 0 : 1;
}

// Keep the next definition in the consumed record keyword. The low
// bit distinguishes templates that need a flattened copy. An unfinished
// type starts with the negative position of its opening parenthesis.
intent RecordRegister<i64>(head[1]:0..1048575, entry[1]:-1048575..0, linkCell[1]:0..67658620665855,
        opening:2..1048575, nested:0..1) -> 0..0 {
    uses [];
    requires head[0]<opening && entry[0]==0;
    updates entry[0] = -opening;
    updates linkCell[0] = head[0]*2+nested;
    updates head[0] = opening;
    ensures result==0;
}
proc mRecordRegister implements RecordRegister {
    [head] var prior = head[0];
    [linkCell,prior,nested] linkCell[0] = prior*2+nested;
    [entry,opening] entry[0] = -opening;
    [head,opening] head[0] = opening;
    [linkCell,prior,nested,opening] assert linkCell[0]/2==prior && linkCell[0]%2==nested && prior<opening;
    [] return 0;
}

// A positive return starts a visit. The active entry holds the
// parent's position plus one until publication. Re-entering an active
// type is a cycle. A completed layout is never visited twice.
intent RecordVisit<i64>(entry[1]:-1048575..17592186044415, parent:0..1048575) -> -2..1048575 {
    uses [];
    updates entry[0] = entry[0]<0 ? parent+1 : entry[0];
    ensures result==(entry[0]<0 ? -entry[0] : entry[0]==0 ? -2 : entry[0]<=1048576 ? -1 : 0);
}
proc mRecordVisit implements RecordVisit {
    [entry] var old = entry[0];
    [entry,old,parent] entry[0] = old<0 ? parent+1 : old;
    [old] if (old<0) { [old] return -old; }
    [old] return old==0 ? -2 : old<=1048576 ? -1 : 0;
}

intent RecordPublish<i64>(entry[1]:1..17592186044415, layout:16777216..17592186044415) -> 0..1048575 {
    uses [];
    requires entry[0]<=1048576;
    updates entry[0] = layout;
    ensures result==entry[0]-1;
}
proc mRecordPublish implements RecordPublish {
    [entry] var parent = entry[0]-1;
    [entry,layout] entry[0] = layout;
    [parent] return parent;
}

// Materialize a single word beyond the retained input. The exclusive
// limit protects the next free cell for the trailing end marker.
intent RecordAppend<i64>(cell[1]:0..67658620665855, originalEnd:0..1048575,
        dest:0..1048575, stop:1..1048575, word:524288..67658620665855) -> 1..1048575 {
    uses [];
    requires originalEnd<dest && dest<stop;
    updates cell[0] = word;
    ensures result==dest+1 && result<=stop && result>originalEnd;
}
proc mRecordAppend implements RecordAppend {
    [cell,word] cell[0] = word;
    [dest] return dest+1;
}

// Neither a qualified leaf nor a formal descriptor identifies the
// boundary of a projection. Distinguish T{x}.p.q from T{x.p}.q.
intent RecordProjection(schema:string, instance:string, member:string) -> string {
    uses [];
    requires #schema>0 && #schema<=63 && #instance>0 && #instance<=63 && #member>0 && #member<=63;
    ensures result==schema+":"+instance+"/"+member;
}
fn mRecordProjection implements RecordProjection {
    return [schema,instance,member] = schema+":"+instance+"/"+member;
}

// Check every intermediate instance against its parent's declared
// field. A preceding projection leaves a negative type claim.
intent RecordChild(declared:0..65536, claim:-65536..65536) -> 0..65535 {
    uses [];
    ensures result==(declared>1 && (claim==0 || claim== -declared) ? declared-1 : 0);
}
proc mRecordChild implements RecordChild {
    [declared] if (declared<=1) { [] return 0; }
    [claim,declared] return claim==0 || claim== -declared ? declared-1 : 0;
}

// A qualified name fits in 63 bytes. With at least one byte per
// component and one dot between names, a map can retain 31 ancestors.
// Each contributes up to 66 bytes including the separator and quotes.
intent RecordTrail(prior:string, childName:string) -> string {
    uses [];
    requires #prior<=1980 && #childName>0 && #childName<=63;
    ensures result==prior+(prior=="" ? "\"" : ",\"")+childName+"\"";
}
fn mRecordTrail implements RecordTrail {
    return [prior,childName] = prior+(prior=="" ? "\"" : ",\"")+childName+"\"";
}

// Publishing the signature needs both the right schema and the exact
// field name. A class cannot silently degrade to a scalar parameter.
intent RecordShape<i64>(cell[1]:0..1048575, schema:1..65535, key:1..65535,
        descriptor:1..68719476735) -> 0..0 {
    uses [];
    requires cell[0]==0 && descriptor%65536==key && descriptor/65536/16==schema &&
        descriptor/65536%16>=1 && descriptor/65536%16<=8;
    updates cell[0] = descriptor/65536;
    ensures result==0;
}
proc mRecordShape implements RecordShape {
    [cell,descriptor] cell[0] = descriptor/65536;
    [cell,schema] assert cell[0]/16==schema;
    [] return 0;
}

// Single reverse write. The compacted cells strictly below the source
// are still live. The overwritten cell may itself contain a marker.
intent RecordToken<i64>(cell[1]:-1152921504606846975..67658620665855,
        source:0..1048574, stop:1..1048575, word:524288..67658620665855) -> 0..1048574 {
    uses [];
    requires source<stop;
    updates cell[0] = word;
    ensures result==stop-1 && result>=source && result<stop;
}
proc mRecordToken implements RecordToken {
    [cell,word] cell[0] = word;
    [stop] return stop-1;
}

// Each variant has an enum tag and one shared integer word. The
// declared branch determines the only local name for that word.
intent VariantName(schema:string) -> string {
    uses [];
    requires #schema>0 && #schema<=63;
    ensures result=="@variant/"+schema;
}
fn mVariantName implements VariantName {
    return [schema] = "@variant/"+schema;
}
intent VariantMember(schema:string, label:string) -> string {
    uses [];
    requires #schema>0 && #schema<=63 && #label>0 && #label<=63;
    ensures result=="@case/"+schema+"/"+label;
}
fn mVariantMember implements VariantMember {
    return [schema,label] = "@case/"+schema+"/"+label;
}
intent VariantClaim(binding[1]:0..65535, name:1..65535, prior:0..65534) -> 0..65534 {
    uses [];
    updates binding[0]=binding[0]!=0 || prior==65534 ? binding[0] : name;
    ensures result==(binding[0]!=0 || prior==65534 ? 0 : prior+1);
}
proc mVariantClaim implements VariantClaim {
    [binding,prior] if (binding[0]!=0 || prior==65534) { [binding] binding[0]=binding[0]; [] return 0; }
    [binding,name] binding[0]=name;
    [prior] return prior+1;
}
intent VariantField(position:1..15, key:string, plain:0..1, cases:1..65534, sizeHint:0..65534) -> 0..1 {
    uses [];
    ensures result==(plain==1 && (position==1 && key=="tag" && cases==sizeHint ||
        position==2 && key=="value" && sizeHint==0) ? 1 : 0);
}
proc mVariantField implements VariantField {
    [plain] if (plain==0) { [] return 0; }
    [position,key,cases,sizeHint] return position==1 && key=="tag" && cases==sizeHint ||
        position==2 && key=="value" && sizeHint==0 ? 1 : 0;
}

// Preserve the order of the tag domain even if the field names were
// listed in a different order. IDs match context --links.
intent VariantEntry(label:string, fieldName:string) -> string {
    uses [];
    requires #label>0 && #label<=63 && #fieldName>0 && #fieldName<=63;
    ensures result=="{\"case\":\""+label+"\",\"field\":\""+fieldName+"\"}";
}
fn mVariantEntry implements VariantEntry {
    return [label,fieldName] = "{\"case\":\""+label+"\",\"field\":\""+fieldName+"\"}";
}
intent VariantHeader(instance:string, schema:string, slotId:1..7, digits:string) -> string {
    uses [];
    requires #instance>0 && #instance<=63 && #schema>0 && #schema<=63 && digits=="0123456789";
    ensures result==",\"variant\":{\"record\":\""+instance+"\",\"type\":\""+schema+
        "\",\"tagBinding\":"+digits[slotId:slotId+1]+",\"valueBinding\":"+digits[slotId+1:slotId+2]+",\"cases\":[";
}
fn mVariantHeader implements VariantHeader {
    return [instance,schema,digits,slotId] = ",\"variant\":{\"record\":\""+instance+"\",\"type\":\""+schema+
        "\",\"tagBinding\":"+digits[slotId:slotId+1]+",\"valueBinding\":"+digits[slotId+1:slotId+2]+",\"cases\":[";
}

// A constructor occupies the same two consecutive input slots as the
// matching variant. Convert its label only after checking nominal identity.
intent VariantArgument(kindCell[1]:1..65535, valueCell[1]:0..65535, unitCell[1]:1..65535,
        shapes[2]:0..1048575, unitId:0..65535, ordinal:-1..65533, numberTag:1..65535) -> 0..1 {
    uses [];
    updates kindCell[0]=shapes[0]==unitCell[0]*16+1 && shapes[1]==unitCell[0]*16+2 && unitId>0 && ordinal>=0 ? numberTag : kindCell[0];
    updates valueCell[0]=shapes[0]==unitCell[0]*16+1 && shapes[1]==unitCell[0]*16+2 && unitId>0 && ordinal>=0 ? ordinal : valueCell[0];
    updates unitCell[0]=shapes[0]==unitCell[0]*16+1 && shapes[1]==unitCell[0]*16+2 && unitId>0 && ordinal>=0 ? unitId : unitCell[0];
    ensures result==(shapes[0]==unitCell[0]*16+1 && shapes[1]==unitCell[0]*16+2 && unitId>0 && ordinal>=0 ? 1 : 0);
}
proc mVariantArgument implements VariantArgument {
    [shapes,unitCell,unitId,ordinal] if (shapes[0]!=unitCell[0]*16+1 || shapes[1]!=unitCell[0]*16+2 || unitId==0 || ordinal<0) {
        [kindCell] kindCell[0]=kindCell[0];
        [valueCell] valueCell[0]=valueCell[0];
        [unitCell] unitCell[0]=unitCell[0];
        [] return 0;
    }
    [kindCell,numberTag] kindCell[0]=numberTag;
    [valueCell,ordinal] valueCell[0]=ordinal;
    [unitCell,unitId] unitCell[0]=unitId;
    [] return 1;
}

intent VariantAccess(ctx:-65536..32799, position:8..8199,
        marker:0..24583, direct:0..1) -> 0..1 {
    uses [];
    ensures result==(ctx==0 || ctx== -1 || ctx< -1 && direct==1 && marker==position ? 1 : 0);
}
fn mVariantAccess implements VariantAccess {
    return [ctx,direct,marker,position] = ctx==0 || ctx== -1 ||
        ctx< -1 && direct==1 && position==marker ? 1 : 0;
}

intent VariantLocal(nameCell[1]:0..65535, lineCell[1]:0..129048577, typeCell[1]:0..1,
        mark[1]:0..24583, path:1..65535, at:1..129048577, position:8..8199) -> 0..0 {
    uses [];
    updates nameCell[0]=path;
    updates lineCell[0]=at;
    updates typeCell[0]=1;
    updates mark[0]=position;
    ensures result==0;
}
proc mVariantLocal implements VariantLocal {
    [nameCell,path] nameCell[0]=path;
    [lineCell,at] lineCell[0]=at;
    [typeCell] typeCell[0]=1;
    [mark,position] mark[0]=position;
    [] return 0;
}

// A returned variant uses one nonnegative i32. Its payload interval
// must start at zero. No unused values lie between consecutive cases.
intent VariantStride<i64>(lowerBound:-9223372036854775808..9223372036854775807,
        upperBound:-9223372036854775808..9223372036854775807, unitId:0..65535, cases:1..65534) -> 0..65536 {
    uses [];
    ensures result==(lowerBound==0 && upperBound>=0 && upperBound<=65535 &&
        unitId==0 && cases<=32768 ? upperBound+1 : 0);
}
proc mVariantStride implements VariantStride {
    [lowerBound,upperBound,unitId,cases] if (lowerBound!=0 || upperBound<0 || upperBound>65535 ||
        unitId!=0 || cases>32768) { [] return 0; }
    [upperBound] return upperBound+1;
}
intent VariantLimit<i64>(cases:1..32768, stride:1..65536) -> 0..2147483647 {
    uses [];
    ensures result==cases*stride-1;
}
fn mVariantLimit implements VariantLimit {
    return [cases,stride] = cases*stride-1;
}
intent VariantOffset(ordinal:0..32767, stride:1..65536) -> 0..2147418112 {
    uses [];
    ensures result==ordinal*stride;
}
fn mVariantOffset implements VariantOffset {
    return [ordinal,stride] = ordinal*stride;
}

// Internal result units start with @. Neither plain literals nor
// multiplication or division can cross this nominal boundary.
intent VariantPair(a:0..65536, b:0..65536, mode:-1..1, tagged:0..1) -> 0..1 {
    uses [];
    ensures result==(tagged==0 || mode==0 && a==b ? 1 : 0);
}
fn mVariantPair implements VariantPair {
    return [tagged,mode,a,b] = tagged==0 || mode==0 && a==b ? 1 : 0;
}
intent VariantConsumer(shape[2]:0..1048575, schema:1..65535, arityCount:0..8) -> 0..1 {
    uses [];
    ensures result==(arityCount==2 && shape[0]==schema*16+1 && shape[1]==schema*16+2 ? 1 : 0);
}
fn mVariantConsumer implements VariantConsumer {
    return [arityCount,shape,schema] = arityCount==2 && shape[0]==schema*16+1 &&
        shape[1]==schema*16+2 ? 1 : 0;
}

// Use the same constructor identity in the proof key and link report.
// A changed stride invalidates even the zero-offset constructor.
intent VariantNote(schema:string, label:string, fieldName:string, trace:0..1) -> string {
    uses [];
    requires #schema>0 && #schema<=63 && #label>0 && #label<=63 && #fieldName>0 && #fieldName<=63;
    ensures result==(trace==1 ?
        ",\"variant\":\""+schema+"\",\"case\":\""+label+"\",\"field\":\""+fieldName+"\"" :
        "[\"variant\",\""+schema+"\",\""+label+"\",\""+fieldName+"\",");
}
fn mVariantNote implements VariantNote {
    return [trace,schema,label,fieldName] = trace==1 ?
        ",\"variant\":\""+schema+"\",\"case\":\""+label+"\",\"field\":\""+fieldName+"\"" :
        "[\"variant\",\""+schema+"\",\""+label+"\",\""+fieldName+"\",";
}
intent VariantOutput(schema:string, tag:string) -> string {
    uses [];
    requires #schema>0 && #schema<=63 && #tag>0 && #tag<=63;
    ensures result=="\"variant\",\""+schema+"\",{\"tag\":\""+tag+"\",\"stride\":";
}
fn mVariantOutput implements VariantOutput {
    return [schema,tag] = "\"variant\",\""+schema+"\",{\"tag\":\""+tag+"\",\"stride\":";
}

// Common fields occupy slots 0..2. Modules and event declarations
// keep their own metadata and cannot index the common policy array.
intent ProjectField(keyword:string, modular:0..1) -> -1..8 {
    uses [];
    ensures result==(keyword=="strict" ? 0 : keyword=="contracts" ? 1 :
        keyword=="effects" ? 2 : keyword=="modules" && modular==1 ? 3 :
        keyword=="events" ? 4 : keyword=="enum" ? 5 : keyword=="enums" ? 6 : keyword=="record" ? 7 : keyword=="variant" ? 8 : -1);
}
fn mProjectField implements ProjectField {
    return [keyword,modular] = keyword=="strict" ? 0 : keyword=="contracts" ? 1 :
        keyword=="effects" ? 2 : keyword=="modules" && modular==1 ? 3 :
        keyword=="events" ? 4 : keyword=="enum" ? 5 : keyword=="enums" ? 6 : keyword=="record" ? 7 : keyword=="variant" ? 8 : -1;
}

// The host delivers one fixed-size byte block and a signed
// byte count. All terminal events have a fully zeroed payload.
intent FileEventInputs<i64>(payload:0..1,countName:0..1,plain:0..2,cellsIn:0..1024,
        lowByte:-9223372036854775808..9223372036854775807,highByte:-9223372036854775808..9223372036854775807,
        minCount:-9223372036854775808..9223372036854775807,maxCount:-9223372036854775808..9223372036854775807) -> -1..1 {
    uses [];
    ensures result==(payload==0 || plain==0 || cellsIn==0 || lowByte!=0 || highByte!=255 ? 0 :
        countName==0 || minCount!= -4*plain || maxCount!=cellsIn ? -1 : 1);
}
proc mFileEventInputs implements FileEventInputs {
    [payload,plain,cellsIn,lowByte,highByte] if (payload==0 || plain==0 || cellsIn==0 || lowByte!=0 || highByte!=255) { [] return 0; }
    [countName,minCount,maxCount,cellsIn,plain] return countName==1 && minCount== -4*plain && maxCount==cellsIn ? 1 : -1;
}

// The fresh-file sink acknowledges progress on the preceding block.
// Neither this count nor the source block belongs to persistent state.
intent FileEventOutput<i64>(scalar:0..1,integerResult:0..1,capacity:0..1024,
        lowAck:-9223372036854775808..9223372036854775807,highAck:-9223372036854775808..9223372036854775807,
        minResult:-9223372036854775808..9223372036854775807,maxResult:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result==(scalar==1 && integerResult==1 && capacity>0 && lowAck==0 &&
        highAck==capacity && minResult>= -8 && maxResult<=capacity && minResult<=maxResult ? 1 : 0);
}
proc mFileEventOutput implements FileEventOutput {
    [scalar,integerResult,capacity,lowAck,highAck] if (scalar==0 || integerResult==0 || capacity==0 || lowAck!=0 || highAck!=capacity) { [] return 0; }
    [minResult,maxResult,capacity] return minResult>= -8 && minResult<=maxResult && maxResult<=capacity ? 1 : 0;
}

// Entry points for inductive streams are selected by the manifest.
// A declared status channel consumes two scalar positions. The producer
// can deliver any of the six outcomes, so the tagged interval is exact.
// Return 0 for a bad payload, -1 for a bad status and 1 for a valid pair.
// Mode 2 binds a fixed numeric provider reply, without a status slot.
intent EventInputs<i64>(named:0..1, reported:0..2, text:0..1, statusNamed:0..1,
                        integerStatus:0..1, minCode:-9223372036854775808..9223372036854775807,
                        maxCode:-9223372036854775808..9223372036854775807, width:0..1024) -> -1..1 {
    uses [];
    ensures result==(named==0 ? 0 : reported==2 ? (text==0 ? 1 : 0) : reported==0 ? (width==0 ? 1 : 0) : text==0 ? 0 :
        width==0 && statusNamed==1 && integerStatus==1 && minCode==0 && maxCode==5 ? 1 : -1);
}
proc mEventInputs implements EventInputs {
    [named] if (named==0) { [] return 0; }
    [reported] if (reported==2) { [text] return text==0 ? 1 : 0; }
    [reported] if (reported==0) { [width] return width==0 ? 1 : 0; }
    [text] if (text==0) { [] return 0; }
    [width,statusNamed,integerStatus,minCode,maxCode] return width==0 && statusNamed==1 && integerStatus==1 && minCode==0 && maxCode==5 ? 1 : -1;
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

// An event may grow one named view before dispatch. The payload must
// be a plain integer in the same units as its immutable length. The
// supplied capacity name is checked against the view declaration.
intent EventReservation(view:0..8199, startup:0..7, length:0..7,
        named:0..1, zeroFits:0..1, integerInput:0..1, sameInput:0..1,
        sameUnit:0..1) -> 0..7 {
    uses [];
    ensures result==(view>=8 && length<view%8 && view%8<startup && named==1 &&
        zeroFits==1 && integerInput==1 && sameInput==1 && sameUnit==1 ? view%8 : 0)
        && (result==0 || length<result && result<startup);
}
proc mEventReservation implements EventReservation {
    [view,length,startup] if (view<8 || length>=view%8 || view%8>=startup) { [] return 0; }
    [named,zeroFits,integerInput,sameInput,sameUnit,view] return
        named==1 && zeroFits==1 && integerInput==1 && sameInput==1 && sameUnit==1 ? view%8 : 0;
}

// A stronger capacity preserves a lower bound on the capacity.
// Other occurrences are rejected, including any reference to a
// replaced mapping. An unrelated predicate is unchanged by growth.
intent EventGrowthReference(view:0..7, length:0..7, position:0..6,
        comparison:string, directRight:0..1) -> 0..1 {
    uses [];
    ensures result==(view==0 || position!=view && (position!=length ||
        directRight==1 && (comparison=="<" || comparison=="<=")) ? 1 : 0);
}
proc mEventGrowthReference implements EventGrowthReference {
    [view] if (view==0) { [] return 1; }
    [view,position] if (view==position) { [] return 0; }
    [position,length,directRight,comparison] return position!=length ||
        directRight==1 && (comparison=="<" || comparison=="<=") ? 1 : 0;
}

// Two baseline paths, the package mode, then five cells per module.
// Row zero holds the manifest fingerprint. The remaining rows use
// project ordinals even when only a dependency closure is selected.
intent PackageRow(member:0..1024) -> 3..5123 {
    uses [];
    ensures result==3+member*5 && (result-3)/5==member && result+4<5128;
}
fn mPackageRow implements PackageRow {
    return [member] = 3+member*5;
}

// This detects source changes in a local graph. It is not a signature.
// Each component includes every input byte, including line endings.
intent PackageStep<i64>(stateKey:0..4611686014132420608,octet:0..255) -> 0..4611686014132420608 {
    uses [];
    ensures result==(stateKey/2147483647*1000003+octet+1)%2147483647*2147483647+
        (stateKey%2147483647*1000033+octet+1)%2147483647;
}
fn mPackageStep implements PackageStep {
    return [stateKey,octet] = (stateKey/2147483647*1000003+octet+1)%2147483647*2147483647+
        (stateKey%2147483647*1000033+octet+1)%2147483647;
}

// Preserve the first request and the first different request so that
// the order in which consumers are visited cannot hide a conflict.
intent PackageNeed(requests[2]:0..67174399,consumer:1..1024,versionId:1..65535) -> 0..0 {
    uses [];
    updates requests[0]=requests[0]==0 ? consumer*65536+versionId : requests[0];
    updates requests[1]=requests[0]!=0 && requests[0]%65536!=versionId && requests[1]==0 ?
        consumer*65536+versionId : requests[1];
    ensures result==0;
}
proc mPackageNeed implements PackageNeed {
    [requests,consumer,versionId] var other=requests[0]!=0 && requests[0]%65536!=versionId && requests[1]==0 ?
        consumer*65536+versionId : requests[1];
    [requests,consumer,versionId] requests[0]=requests[0]==0 ? consumer*65536+versionId : requests[0];
    [requests,other] requests[1]=other;
    [] return 0;
}

intent PackageConflict(requests[2]:0..67174399,versionId:1..65535) -> 0..1 {
    uses [];
    ensures result==(requests[1]!=0 || requests[0]!=0 && requests[0]%65536!=versionId ? 1 : 0);
}
fn mPackageConflict implements PackageConflict {
    return [requests,versionId] = requests[1]!=0 || requests[0]!=0 && requests[0]%65536!=versionId ? 1 : 0;
}

buffer mSourceWindow[2];
// Manifest line, handler name, input name and dependency list.
// Source row, handler, line parameter, invariant list, optional status
// parameter and the exclusive end of the persistent argument prefix.
// Optional reservation: view, capacity, request and resolved view slot.
// File input flag, block size and optional output progress parameter.
// A named, host-provided read callback is mutually exclusive with file/stdin.
buffer mEventPolicy[14];
buffer mEventId[1];

// These tables describe only the manifest. The ordinary tokenizer,
// verifier and emitter see dense file numbers for selected members.
buffer mModuleIndex[65536];
buffer mModulePathOwner[65536];
buffer mModuleName[1025];
buffer mModulePath[1025];
buffer mModuleFile[1025];
// Baseline paths, package flag, version/digest/bytes and two requests.
buffer mProjectLocks[5128];
buffer mModuleLine[1025];
buffer mModuleImports[65536];
buffer mModuleLast[1025];
buffer mModulePublic[65536];
buffer mModuleLeft[1025];
buffer mModuleSlots[1025];
// Cell zero counts assignments, then selects the current proof cache row.
buffer mLinkSlot[1025];
// Persistent rows are indexed by project ordinal. The intent and
// function name spaces are independent, including identical spellings.
buffer mCatalog[4097];
buffer mCatalogName[65536];
buffer mProvider[65536];
buffer mSignature[4097];
buffer mHeaderAt[4097];
buffer mIntentAt[65536];
buffer mUseAt[65536];
buffer mIntentEnd[65536];
buffer mObject[4097];
buffer mNeeded[4097];
buffer mQueue[4097];
// Row zero gives the imported prefix length. Only local definitions
// can publish new stamps. The other rows map back to the catalog.
buffer mLive[1025];
buffer mImportPeak[1025];
buffer mStaged[4097];
buffer mStamp[4097];
// Original descriptors of record fields in declaration order.
buffer mSavedField[32776];
buffer mReportOrder[4097];
buffer mReportPaths[4097];
buffer mReportSplit[4097];
buffer mSavedContract[4097];
buffer mSavedEffect[4097];
buffer mByName[4097];
buffer mFileModule[1025];
buffer mModuleUse[65536];
// Count and up to 1024 tags in manifest order.
buffer mEnums[1025];
buffer mEnumIndex[65536];
// Record templates refer to the retained manifest tokens. Slot zero
// enables expansion only for projects that actually declare records.
// Plain identifiers select layouts. Qualified spellings denote roots,
// type:root.member stores a negative formal descriptor, type:path/member
// a projection, and intent/path a declaration or pending claim. Direct
// members use type@member and type>key retains intermediate type names.
// Slots 65536+p hold the formal shapes.
// 73736+i stores +(type*65536+root) on the first local leaf and
// its negative on later leaves. Copy assignments use type*65536.
buffer mRecords[90120];

unverified proc manifest(root,limitId) uses [quote,wordLimit,mGenericSource,mGenericKey,mGenericPath,mVariantStride,mVariantEntry,capture,put,finish,mVariantField,mVariantClaim,mVariantName,mVariantMember,edge,mRecordMapKind,mRecordMapField,lengthName,realVar,nextIndex,mRecordVisit,mRecordRegister,mRecordPublish,mRecordClaim,mRecordAppend,mRecordEnd,mRecordKey,mRecordSymbol,encodeToken,setToken,tokenKind,tokenText,tokenPosition,tokens,mEnumRange,mRecords,cursor,wide,mRecordMembers,readRange,bounds,nextToken,inputs,mRecordLayout,parameterRow,parameter,argLine,mRecordRetire,paramUnit,indexUnit,extent,lower,upper,mRecordReset,viewCells,strings,mEnums,mEnumIndex,mEnumDeclare,edgeTop,has,mProjectField,mEventPolicy,edges,projectPolicy,need,len,byte,part,fileCount,error,memberPath,readWord,files,issue,row,peek,currentToken,mFlags,mModuleIndex,mModulePathOwner,mModuleName,mModulePath,mModuleLine,mModuleClaim,mModuleRow,mModuleImport,mModuleImports,mModuleLast,mModulePublic,mModuleLeft,mModuleSlots,mModuleSelect,mModuleSlot,mFileModule,mModuleUse,mModuleFile,mProjectLocks] {
    [readWord,mProjectLocks] var modular = readWord(mProjectLocks[2] ? "packages" : "modules");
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
        [] var argument=0;
        [modular,readWord] if (modular && readWord("for")) {
            [readWord] argument=readWord(-2);
            [mRecords,mGenericKey,mModuleName,i,argument] mRecords[mGenericKey(mModuleName[i])]=argument;
            [mRecords] mRecords["@generic"]=1;
        }
        [mModulePathOwner,path] var firstOwner=mModulePathOwner[path];
        [mModuleClaim,mModulePathOwner,path,i] var uniquePath = mModuleClaim(mModulePathOwner[path,1],i);
        [uniquePath,mGenericPath,firstOwner,modular,mRecords,mGenericKey,mModuleName,argument] if (!uniquePath &&
                !mGenericPath(firstOwner,modular ? mRecords[mGenericKey(mModuleName[firstOwner])] : 0,argument)) {
            [issue,at,path] issue(at,"duplicate-source",path);
        }
        [uniquePath] if (!uniquePath) {
            [mRecords,mGenericSource,mModuleName,firstOwner] mRecords[mGenericSource(mModuleName[firstOwner])]= -1;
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
    // Record declarations include preserved map fields whose ranges and
    // units do not appear in any projected scalar argument. Snapshot the
    // policy tokens before the layout pass reuses record header slots.
    [mProjectLocks] if (mProjectLocks[2]) {
        [capture] capture();
        [put] put("[");
        [cursor] var pos=cursor[0];
        [pos,limitId] while (pos<limitId) {
            [cursor,pos] if (pos!=cursor[0]) { [put] put(","); }
            [put] put("[");
            [pos] var start=pos;
            [pos,limitId,tokenText,tokens,tokenKind] while (pos<limitId &&
                    (tokenKind(tokens[pos])==3 || tokenText(tokens[pos])!=";")) {
                [pos,start] if (pos!=start) { [put] put(","); }
                [quote,tokenText,tokens,pos] quote(tokenText(tokens[pos]));
                [pos] pos=pos+1;
            }
            [put] put("]");
            [pos] pos=pos+1;
        }
        [put] put("]");
        [mProjectLocks,finish] mProjectLocks[3]=finish();
    }
    [peek,currentToken] while (peek(currentToken,"$string")) {
        [peek,currentToken] var fieldName = peek(currentToken,"$string");
        [mProjectField,fieldName,len,modular] var fieldIndex = mProjectField(len(fieldName)>4096 ? "" : fieldName,modular);
        [fieldIndex] if (fieldIndex<0) { [error] error("trailing-data"); }
        [need,fieldName] need(fieldName);
        [fieldIndex] if (fieldIndex==7 || fieldIndex==8) {
            [row,currentToken] var schemaLine = row(currentToken);
            [readWord] var schema = readWord(-2);
            [schema,mRecords,mEnumIndex,wordLimit] if (wordLimit(schema) || schema=="string" || schema=="f32" || schema=="f64" || mRecords[schema] || mEnumIndex[schema]) {
                [issue,schemaLine,schema] issue(schemaLine,"record-name",schema);
            }
            // Index complete top-level names first, including unused
            // declarations. The ordinary parameter reader checks all
            // leaf syntax and ranges after the type graph is available.
            [cursor] var opening = cursor[0];
            [need] need("(");
            [] var nested = 0;
            [] var another = 1;
            [peek,currentToken] if (peek(currentToken,"$string")==")") { [issue,schemaLine,schema] issue(schemaLine,"empty-record",schema); }
            // The layout encodes at most fifteen terminal fields.
            // Bound the number of child visits before expansion starts.
            [] var members = 0;
            [another] while (another) {
                [members,nextIndex] members = nextIndex(members,16);
                [members] if (!members) { [error] error("arity"); }
                [readWord] var fieldKey = readWord(-2);
                [] var childType = 0;
                [readWord,tokenKind,currentToken,tokenText,wordLimit] if (readWord(":") && tokenKind(currentToken[0])==1 &&
                        !wordLimit(tokenText(currentToken[0])) &&
                        tokenText(currentToken[0])!="string" && tokenText(currentToken[0])!="f32" && tokenText(currentToken[0])!="f64") {
                    [readWord] childType = readWord(-2);
                    [] nested = 1;
                } else {
                    [peek,currentToken] var partWord = peek(currentToken,"$string");
                    [partWord] while (partWord && partWord!="," && partWord!=")" && partWord!=";") {
                        [tokenKind,currentToken] if (tokenKind(currentToken[0])==3) { [error] error("record-syntax"); }
                        [readWord] readWord(0);
                        [peek,currentToken] partWord = peek(currentToken,"$string");
                    }
                }
                [mRecordClaim,mRecords,mRecordSymbol,schema,fieldKey,childType] var accepted = mRecordClaim(
                        mRecords[mRecordSymbol(schema,fieldKey,2),1],childType,0);
                [accepted] if (!accepted) {
                    [issue,schemaLine,fieldKey] issue(schemaLine,"duplicate-field",fieldKey);
                }
                [readWord] another = readWord(",");
            }
            [need] need(")");
            [fieldIndex] if (fieldIndex==8) {
                [nested,members] if (nested || members!=2) { [issue,schemaLine,schema] issue(schemaLine,"variant-layout",schema); }
                [need] need("[");
                [] var cases=0;
                [] var again=1;
                [again] while (again) {
                    [readWord] var label=readWord(-2);
                    [need] need("(");
                    [readWord] var name=readWord(-2);
                    [need] need(")");
                    [mVariantClaim,mRecords,mVariantMember,schema,label,name,cases] cases=
                        mVariantClaim(mRecords[mVariantMember(schema,label),1],name,cases);
                    [cases] if (!cases) { [issue,schemaLine,label] issue(schemaLine,"variant-duplicate",label); }
                    [readWord] again=readWord(",");
                }
                [need] need("]");
                [mRecords,mVariantName,schema,cases] mRecords[mVariantName(schema)]=cases;
                [mRecords] mRecords["@variant"]=1;
            }
            [mRecordRegister,mRecords,schema,tokens,opening,nested] mRecordRegister(
                mRecords[0,1],mRecords[schema,1],tokens[opening-2,1],opening,nested);
        } else {
            [fieldIndex] if (fieldIndex==5) {
                [row,currentToken] var enumLine = row(currentToken);
                [readWord] var tag = readWord(-2);
                [mRecords,tag] if (mRecords[tag]) { [issue,enumLine,tag] issue(enumLine,"record-name",tag); }
                [edges] var first = edges();
                [mEnums] var ordinal = mEnums[0]+1;
                [ordinal] if (ordinal>1024) { [error] error("limit"); }
                [mEnumDeclare,mEnums,mEnumIndex,tag,ordinal,first,edgeTop] var added = mEnumDeclare(
                    mEnums[0,1],mEnumIndex[tag,1],mEnums[ordinal,1],tag,first,edgeTop[0]);
                [added] if (added!=1) { [issue,enumLine,added,tag] issue(enumLine,added ? "duplicate-enum" : "empty-enum",tag); }
                [has,first,enumLine] if (has(first,"proof",enumLine,-1,1)) { [issue,enumLine] issue(enumLine,"reserved","proof"); }
            } else {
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
                    [need] need("reads"); [need] need("[");
                    [readWord] if (readWord("foreign")) {
                        [need] need("("); [mEventPolicy,readWord] mEventPolicy[13]=readWord(-2); [need] need(")");
                        [mEventPolicy,len] if (mEventPolicy[4] || len(mEventPolicy[13])>63) { [error] error("event-import"); }
                    } else {
                        [mEventPolicy,readWord] mEventPolicy[10]=readWord("file");
                        [mEventPolicy] if (!mEventPolicy[10]) { [need] need("stdin"); }
                    }
                    [need] need("]");
                    [need] need("writes"); [need] need("[");
                    [readWord] if (readWord("newfile")) {
                        [mEventPolicy] if (!mEventPolicy[10]) { [error] error("event-output"); }
                        [need] need("("); [mEventPolicy,readWord] mEventPolicy[12]=readWord(-2);
                        [need] need(")"); [need] need(",");
                    }
                    [need,mEventPolicy] need(mEventPolicy[13] ? "result" : "stdout"); [need] need("]");
                    [need] need("invariant");
                    [mEventPolicy,edges] mEventPolicy[3] = edges();
                    [readWord] if (readWord("reserve")) {
                        [mEventPolicy] if (mEventPolicy[10] || mEventPolicy[13]) { [error] error("event-reserve"); }
                        [mEventPolicy,readWord] mEventPolicy[6]=readWord(-2);
                        [need] need("(");
                        [mEventPolicy,readWord] mEventPolicy[7]=readWord(-2);
                        [need] need(",");
                        [mEventPolicy,readWord] mEventPolicy[8]=readWord(-2);
                        [need] need(")");
                    }
                    [mFlags] mFlags[9] = 1;
                } else {
                    [fieldIndex] if (fieldIndex==3 || fieldIndex==6) {
                        [fieldIndex] var lockId = fieldIndex==6;
                        [mProjectLocks,lockId] if (mProjectLocks[lockId]) { [error] error("duplicate-policy"); }
                        [mProjectLocks,lockId,memberPath,directory,readWord] mProjectLocks[lockId] = memberPath(directory,readWord(-1),1);
                    } else {
                        [projectPolicy,fieldIndex] if (projectPolicy[fieldIndex]) { [error] error("duplicate-policy"); }
                        [projectPolicy,fieldIndex,memberPath,directory,readWord] projectPolicy[fieldIndex] = fieldIndex ? memberPath(directory,readWord(-1),1) : 1;
                    }
                }
            }
        }
        [need] need(";");
    }

    // Resolve child layouts before publishing the enclosing layout.
    // The active entries themselves carry the return addresses. Retry
    // only this definition when a child finishes. Incomplete copies
    // at the tail are disposable and never visible to any signature.
    [limitId] var tail = limitId+1;
    [mRecords] var head = mRecords[0];
    [head] while (head) {
        [mRecordVisit,mRecords,tokenText,tokens,head] var opening = mRecordVisit(mRecords[tokenText(tokens[head-1]),1],0);
        [opening] while (opening>0) {
            [tokenText,tokens,opening] var schema = tokenText(tokens[opening-1]);
            [opening] var begin = opening;
            [] var wait = 0;
            [tokens,opening] if (tokens[opening-2]%2) {
                [tail] if (tail>1048575) { [issue,schema] issue(1,"limit",schema); }
                [tail] begin = tail;
                [tail] var dest = tail;
                [opening] var pos = opening;
                [] var copying = 1;
                [copying,wait] while (copying && !wait) {
                    [tokens,pos] var word = tokens[pos];
                    [tokenText,word] var name = tokenText(word);
                    [tokenKind,word,name] copying = tokenKind(word)!=4 || name!=")";
                    [pos] var first = pos;
                    [pos] var stop = pos+1;
                    [] var childType = 0;
                    [pos,opening,peek,tokens] if (pos==opening+1 || peek(tokens[pos-1,1],"$string")==",") {
                        [mRecords,mRecordSymbol,schema,name] childType = mRecords[mRecordSymbol(schema,name,2)]-1;
                    }
                    [childType] if (childType) {
                        [mRecords,mVariantName,childType] if (mRecords["@variant"] && mRecords[mVariantName(childType)]) {
                            [issue,tokenPosition,word,childType] issue(tokenPosition(word),"variant-nesting",childType);
                        }
                        [mRecordVisit,mRecords,childType,opening] wait = mRecordVisit(mRecords[childType,1],opening);
                        [wait] if (wait<0) {
                            [issue,tokenPosition,word,wait,childType] issue(tokenPosition(word),wait== -1 ? "record-cycle" : "record-type",childType);
                        }
                        [wait] if (!wait) {
                            [mRecords,childType] first = mRecords[childType]/16/1048576;
                            [mRecords,childType] stop = mRecords[childType]/16%1048576;
                        }
                    }
                    [wait] if (!wait) {
                        [mRecordEnd,dest,stop,first] var bound = mRecordEnd(dest,stop-first);
                        [bound] if (bound<0) { [issue,tokenPosition,word,schema] issue(tokenPosition(word),"limit",schema); }
                        [first] var src = first;
                        [src,stop] while (src<stop) {
                            [tokens,src] var copied = tokens[src];
                            [childType,src,first,peek,tokens] if (childType && (src==first || peek(tokens[src-1,1],"$string")==",")) {
                                [mRecordKey,name,tokenText,copied] var path = mRecordKey(name,tokenText(copied));
                                [path] if (!path) { [issue,tokenPosition,word,name] issue(tokenPosition(word),"record-field-limit",name); }
                                [encodeToken,tokenPosition,word,path] copied = encodeToken(tokenPosition(word),1,path);
                            }
                            [mRecordAppend,tokens,dest,limitId,bound,copied] dest = mRecordAppend(tokens[dest,1],limitId,dest,bound,copied);
                            [src] src = src+1;
                        }
                        [pos,childType] pos = pos+(childType ? 3 : 1);
                    }
                }
                [wait] if (!wait) {
                    [tokens,dest,limitId] tokens[dest] = tokens[limitId];
                    [dest] tail = dest;
                }
            }
            [wait] if (wait) { [wait] opening = wait; }
            else {
                [setToken,cursor,currentToken,begin,tokens] setToken(cursor,currentToken,begin,tokens[begin]);
                [wide] wide[1] = 1;
                // Validate one field at a time in a scratch row. A template
                // can be wider than an actual function's parameter list.
                [need] need("(");
                [mRecords,mVariantName,schema] var variant=mRecords["@variant"] ? mRecords[mVariantName(schema)] : 0;
                [] var fieldCount=0;
                [] var indirect=0;
                [] var moreFields=1;
                [moreFields] while (moreFields) {
                    [] var p=8;
                    [parameterRow,p] var d = parameterRow(p);
                    [argLine,p,row,currentToken] argLine[p]=row(currentToken);
                    [parameter,p,readWord] parameter[p]=readWord(-2);
                    [peek,currentToken,tokens,nextToken,cursor,tokenKind] if (peek(currentToken,"$string")=="[" &&
                        tokenKind(tokens[nextToken(cursor,currentToken)])==1) { [issue,argLine,p,parameter] issue(argLine[p],"record-length",parameter[p]); }
                    [readRange,d] readRange(d);
                    [need] need(":");
                    [bounds,p] bounds(1,p);
                    [paramUnit,p,extent,d] if (paramUnit[p]=="$string" && extent[d]) { [error] error("string-array"); }
                    [paramUnit,p,extent,d] if (paramUnit[p]=="$string" || extent[d]) { [] indirect=1; }
                    [mRecords,mRecordMapField,schema,parameter,p,mRecordMapKind,paramUnit,realVar,d,indirect] mRecords[mRecordMapField(schema,parameter[p])]=
                        mRecordMapKind(paramUnit[p],realVar[d],indirect);
                    [fieldCount,mRecordMembers,indirect] fieldCount=mRecordMembers(fieldCount,indirect);
                    [fieldCount] if (!fieldCount) { [error] error("arity"); }
                    [variant] if (variant) {
                        [paramUnit,p,mEnumIndex] var domain=mEnumIndex[paramUnit[p]];
                        [fieldCount,domain] if (fieldCount==1 && domain>0) {
                            [mRecords,mVariantMember,schema,paramUnit,p] mRecords[mVariantMember(schema,"#")]=paramUnit[p];
                            [capture] capture();
                            [domain] var entry=domain%65536;
                            [edge,entry] while (edge[entry]) {
                                [mRecords,mVariantMember,schema,edge,entry] if (!mRecords[mVariantMember(schema,edge[entry])]) {
                                    [issue,argLine,p,edge,entry] issue(argLine[p],"variant-case",edge[entry]);
                                }
                                [entry,domain] if (entry!=domain%65536) { [put] put(","); }
                                [put,mVariantEntry,edge,entry,mRecords,mVariantMember,schema] stream put(mVariantEntry(
                                    edge[entry],mRecords[mVariantMember(schema,edge[entry])]));
                                [entry] entry=entry+1;
                            }
                            [put] put("]}");
                            [mRecords,mVariantMember,schema,finish] mRecords[mVariantMember(schema,"@")]=finish();
                        }
                        [mVariantField,fieldCount,parameter,p,indirect,realVar,d,variant,domain] if (!mVariantField(
                                fieldCount,parameter[p],!indirect && !realVar[d],variant,domain/65536)) {
                            [issue,argLine,p,parameter] issue(argLine[p],"variant-field",parameter[p]);
                        }
                        [fieldCount] if (fieldCount==2) {
                            [mRecords,mVariantMember,schema,mVariantStride,lower,p,upper,paramUnit,variant]
                                mRecords[mVariantMember(schema,":")]=mVariantStride(lower[p],upper[p],paramUnit[p],variant);
                        }
                    }
                    [readWord] moreFields=readWord(",");
                    [lengthName,d] if (lengthName[d]) { [issue,argLine,p,parameter] issue(argLine[p],"record-length",parameter[p]); }
                    [mEnumRange,mEnumIndex,paramUnit,p,realVar,d,lower,upper] if (!mEnumRange(
                        mEnumIndex[paramUnit[p]]/65536,realVar[d]!=0,lower[p],upper[p])) {
                        [issue,argLine,p,paramUnit] issue(argLine[p],"enum-range",paramUnit[p]);
                    }
                    [mRecordRetire,parameter,p,paramUnit,indexUnit,d,extent,lower,upper,argLine,realVar] mRecordRetire(
                        parameter[p,1],paramUnit[p,1],indexUnit[d,1],extent[d,1],lower[p,1],upper[p,1],argLine[p,1],realVar[d,1]);
                }
                [need] need(")");
                [indirect,variant] if (indirect || variant) { [mRecords,mRecordMapField,schema] mRecords[mRecordMapField(schema,"@")]=1; }
                [mRecordPublish,mRecords,schema,mRecordLayout,begin,cursor,fieldCount] opening = mRecordPublish(
                    mRecords[schema,1],mRecordLayout(begin+1,cursor[0]-1,fieldCount));
                [mRecordReset,inputs,viewCells,strings,wide] mRecordReset(inputs[1,1],viewCells[1,1],strings[0,1],wide[1,1]);
            }
        }
        [tokens,head] head = tokens[head-2]/2;
    }
    [setToken,cursor,currentToken,limitId,tokens] setToken(cursor,currentToken,limitId,tokens[limitId]);
    [modular,mEventPolicy,mEnums,mRecords] if (modular || mEventPolicy[1] || mEnums[0] || mRecords[0]) { [projectPolicy] projectPolicy[0] = 1; }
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
        [mModuleLast,member] mModuleLast[member]=0;
        [mModuleSlot,fileCount,mModuleSlots,member,focus,mFlags] var fileId = mModuleSlot(fileCount,mModuleSlots[member,1],!focus,mFlags[12] ? 1024 : 64);
        [fileId] if (fileId<0) { [issue,mModuleLine,member] issue(mModuleLine[member],"limit","selected modules"); }
        [fileId] if (fileId) {
            [files,fileId,mModulePath,member] files[fileId] = mModulePath[member];
            [modular] if (modular) {
                [mFileModule,fileId,member] mFileModule[fileId] = member;
                [mModuleRow,member] var pos = mModuleRow(member,0);
                [mModuleImports,pos] while (mModuleImports[pos]) {
                    [mModuleLast,mModuleImports,pos,member] mModuleLast[mModuleImports[pos]]=member;
                    [mModuleUse,pos] mModuleUse[pos] = 1;
                    [pos] pos = pos+1;
                }
            }
        }
        [member] member = member+1;
    }
    // Contracts, effects and module reports shrink under selection. The
    // enum report always covers every declaration in the manifest.
    [fileCount,i,projectPolicy,mProjectLocks] if (fileCount[0]!=i && (projectPolicy[1] || projectPolicy[2] || mProjectLocks[0])) {
        [issue,focus] issue(1,"module-requires-full-project",focus);
    }
    [tail] return tail;
}

buffer mBodyStart[4097];
buffer mBodyEnd[4097];
buffer mBodyForm[4097];
buffer mMatchPath[3];

// Bind exactly the interval (prior,last]. The first pass has registered
// all names. Resume any bodies deferred by match or separate builds.
// All three representations share the same checks and dependency order.
unverified proc resolve(prior,last,separate,floorId,remaining,importedEnd) uses [mRecordReturnSite,mRecordSymbol,mRecordMapName,tokenPosition,tokenKind,mRecordReturnPrefix,outUnit,byte,part,len,mVariantConsumer,mVariantArgument,mVariantName,mVariantMember,mVariantLocal,mRecordKey,storeRow,variable,varLine,typed,storeBounds,varLo,varHi,varUnit,mEventReservation,mEventGrowthReference,writeTarget,lengthName,lengthSlot,mImportPeak,mCatalogPeak,schedule,mLive,mLinkId,mCatalogName,cellsUsed,peakCells,realVar,mRecords,mRecordArgument,eTop,mEnumConstant,mEnumEndpoint,target,tokenText,nextToken,mEnumIndex,mEnumOrdinal,capture,put,num,finish,edges,paramUnit,lower,upper,peek,mMatchInterval,mMatchSpace,mMatchBegin,mMatchPath,mMatchBranch,no,make,readOperands,mMatchStatement,stLine,deps,rhs,yes,mMatchNext,mEventId,mEventPolicy,mEventReference,parameter,op,count,child,val,slot,loc,stTop,mBodyStart,mModuleResume,mBodyEnd,mBodyForm,nodeCount,cursor,currentToken,tokens,body,graphBlock,error,readFn,readWord,need,splitLine,row,split,cut,integer,markStatement,statementAfter,after,action,currentFn,spec,arity,nodeName,fnIndex,issue,nodeIdLine,addLocal,local,nameSlots,indexLocal,parameterRow,declSlot,viewSlot,extent,splitSlot,localIndex,pre,bindName,intentLine,bindUpdate,post,mentions,height,bindFlow,fnLine,fnName,visit,wave,nodeLine,has,uses,mSourcePages,mSourceOwner,mFileModule,mModuleDefinition,mModuleLeft,mModulePublic,edge,impl,seen,mModuleAccess,mModuleUse,mModuleCell,mModuleRow,mModuleImports,checkUnits,ownedText,sortFn,verify] {
    [separate,stTop] var earlier = separate ? stTop[0] : 0;
    [prior] var f = prior+1;
    [f,last] while (f<=last) {
        [mLinkId,f,mLive] var object = mLinkId(f,mLive[f]);
        [] var variant=0;
        [] var payload=0;
        [mRecords] if (mRecords["@variant"]) {
            [outUnit,spec,f] var output=outUnit[spec[f]];
            [output,byte] if (output && byte(output,0)==64) {
                [mRecords,mVariantMember,fnName,f,part,output,len] mRecords[mVariantMember(fnName[f],"$")]=part(output,9,len(output)-9);
            }
            [spec,f] var pos=spec[f]*8;
            [pos,spec,f,arity] while (pos<spec[f]*8+arity[f]) {
                [mRecords,pos] var shape=mRecords[65536+pos];
                [shape,mRecords,mVariantName] if (shape%16==1 && mRecords[mVariantName(shape/16)]) {
                    [variant,mBodyForm,object] if (variant || mBodyForm[object]<2) {
                        [issue,fnLine,fnName,f] issue(fnLine[f],"variant-match",fnName[f]);
                    }
                    [shape] variant=shape/16;
                    [pos] payload=pos+1;
                }
                [pos] pos=pos+1;
            }
        }
        [separate,mBodyStart,object] if (separate || mBodyStart[object]) {
            [currentFn,f] currentFn[0]=f;
            [mBodyStart,object] var pos = mBodyStart[object];
            // Require the same whole-record source and field on every
            // return. Drop only the checked prefix, keeping source spans.
            [mRecords,mRecordSymbol,fnName,f] var root=mRecords["@result"] ? mRecords[mRecordSymbol(fnName[f],"@whole",0)] : 0;
            [root] if (root) {
                [mRecords,mRecordMapName,fnName,f] var leaf=mRecords[mRecordMapName(fnName[f])]%65536;
                [mBodyForm,object] var form=mBodyForm[object];
                [form] if (form>=2) { [issue,fnLine,f,fnName] issue(fnLine[f],"record-result-context",fnName[f]); }
                [pos] var scan=pos;
                [pos] var dest=pos;
                [mBodyEnd,object] var limitId=mBodyEnd[object];
                [scan,limitId] while (scan<limitId) {
                    [tokens,scan] var word=tokens[scan];
                    [tokens,dest,word] tokens[dest]=word;
                    [dest] dest=dest+1;
                    [scan] scan=scan+1;
                    [scan,pos,mRecordReturnSite,form,tokenText,tokens,tokenKind,word] if (scan>pos+1 &&
                            mRecordReturnSite(form,tokenText(tokens[scan-2]),tokenKind(word),tokenText(word))) {
                        [form] if (!form) {
                            [scan,limitId,tokenText,tokens] while (scan<limitId && tokenText(tokens[scan])!="=") {
                                [tokens,dest,scan] tokens[dest]=tokens[scan];
                                [dest] dest=dest+1;
                                [scan] scan=scan+1;
                            }
                            [scan,limitId] if (scan>=limitId) { [error] error("record-return"); }
                            [tokens,dest,scan] tokens[dest]=tokens[scan];
                            [dest] dest=dest+1;
                            [scan] scan=scan+1;
                        }
                        [scan,limitId,mRecordReturnPrefix,tokens,root,leaf] if (scan+4>=limitId ||
                                !mRecordReturnPrefix(tokens[scan,4],root,"with",leaf,"=")) {
                            [issue,tokenPosition,word,leaf] issue(tokenPosition(word),"record-return",leaf);
                        }
                        [scan] scan=scan+4;
                    }
                }
                [dest,tokens,limitId] tokens[dest]=tokens[limitId];
                [mBodyEnd,object,dest] mBodyEnd[object]=dest;
            }
            [mModuleResume,pos,mBodyEnd,object,f,mBodyForm,nodeCount,cursor,currentToken,tokens] var block =
                mModuleResume(pos,mBodyEnd[object],mBodyForm[object],nodeCount[f,1],cursor,currentToken,tokens[pos]);
            [block] if (block>=2) {
                [need] need("{");
                [edges] var selection = edges();
                [edge,selection] var selector = edge[selection];
                [selector,edge,selection] if (!selector || edge[selection+1]) { [error] error("match-selector"); }
                [spec,f] var argId = spec[f]*8;
                [argId,arity,f] var limitId = argId+arity[f];
                [argId,limitId,parameter,selector] while (argId<limitId && parameter[argId]!=selector) { [argId] argId = argId+1; }
                [argId,limitId,paramUnit,extent,parameterRow,realVar] if (argId==limitId || paramUnit[argId]=="$string" ||
                        extent[parameterRow(argId)] || realVar[parameterRow(argId)]) {
                    [issue,row,currentToken,selector] issue(row(currentToken),"match-selector",selector);
                }
                [paramUnit,argId] var tag = paramUnit[argId];
                [mEnumIndex,tag] var domain = mEnumIndex[tag];
                [domain] var members = domain%65536;
                [lower,argId] var expected = lower[argId];
                [upper,argId] var ceiling = upper[argId];
                [] var values=0;
                [variant] if (variant) {
                    [argId,payload] if (argId+1!=payload) { [issue,row,currentToken,selector] issue(row(currentToken),"variant-match",selector); }
                    [need] need("payload");
                    [edges] values=edges();
                    [edge,values,parameter,payload] if (edge[values]!=parameter[payload] || edge[values+1]) {
                        [issue,row,currentToken,parameter,payload] issue(row(currentToken),"variant-payload",parameter[payload]);
                    }
                }
                [mMatchSpace,stTop,body,f,block] var arms = mMatchSpace(stTop,body[f,1],block-2);
                [arms] if (arms<0) { [error] error("limit"); }
                [] var ordinal = 0;
                [] var more = 1;
                [more] while (more) {
                    [row,currentToken] var at = row(currentToken);
                    [peek,currentToken,tokens,nextToken,tokenText,cursor] var absent = peek(currentToken,"$string")=="}" ||
                        peek(currentToken,"$string")=="proof" && tokenText(tokens[nextToken(cursor,currentToken)])=="{";
                    [] var start = 0;
                    [] var stop = 0;
                    [absent] var labels = !absent;
                    [labels] while (labels) {
                        [domain] if (domain) {
                            [readWord] var member = readWord(-2);
                            [readWord] if (readWord(".")) {
                                [member,tag] if (member!=tag) { [issue,at,member] issue(at,"match-domain",member); }
                                [readWord] member = readWord(-2);
                            }
                            [mEnumOrdinal,members,domain,has,member,at] stop =
                                mEnumOrdinal(members,domain/65536,has(members,member,at,-1,1));
                            [stop] if (stop<0) { [issue,at,member] issue(at,"match-member",member); }
                        } else {
                            [integer] stop = integer(2);
                        }
                        [labels] if (labels==1) { [stop] start = stop; }
                        [labels,readWord] labels = labels==1 && readWord("..") ? 2 : 0;
                        [variant,labels] if (variant && labels) { [issue,at,selector] issue(at,"variant-range",selector); }
                    }
                    [absent,mMatchInterval,expected,start,stop,lower,argId,ceiling] more = absent ? -1 :
                        mMatchInterval(expected,start,stop,lower[argId],ceiling);
                    [more] if (more<0) {
                        [capture] capture();
                        [put,selector] put(selector); [put] put(" expected ");
                        [domain] if (domain) { [put,edge,members,expected] put(edge[members+expected]); }
                        else { [num,expected] num(expected); }
                        [issue,at,more,finish] issue(at,more== -1 ? "match-gap" : more== -2 ? "match-overlap" : "match-range",finish());
                    }
                    [ordinal,arms] if (ordinal>=arms) { [error] error("match-extra"); }
                    // Descend by source ordinal. Exactly one interval ends
                    // the left half at each fork. Its inclusive upper
                    // bound is the only runtime comparison at that fork.
                    [mMatchBegin,mMatchPath,body,f,ordinal,arms] var statement = mMatchBegin(mMatchPath,body[f],ordinal,arms);
                    [] var nesting = 0;
                    [mMatchPath] while (mMatchPath[2]>1) {
                        [mMatchBranch,yes,statement,no,mMatchPath] var pivot = mMatchBranch(
                            mMatchPath,yes[statement,1],no[statement,1],mMatchPath[2]/2);
                        [pivot] if (pivot) {
                            [make,selector,at] var keyExpr = make("id",selector,at,0,0);
                            [make,stop,at] var boundary = make("num",stop,at,0,0);
                            [mEnumEndpoint,target,boundary,tag,domain,stop] mEnumEndpoint(target[boundary,1],tag,domain,stop);
                            [readOperands,keyExpr,at,boundary] var fork = readOperands("<=",-keyExpr,at,boundary,0,0);
                            [mMatchStatement,stLine,statement,deps,action,rhs,at,selection,fork] mMatchStatement(
                                stLine[statement,1],deps[statement,1],action[statement,1],rhs[statement,1],at,selection,"if",fork);
                        }
                        [mMatchPath] statement = mMatchPath[0];
                        [nesting] nesting = nesting+1;
                    }
                    [make,selector,at] var ref = make("id",selector,at,0,0);
                    [make,start,at] var endpoint = make("num",start,at,0,0);
                    [mEnumEndpoint,target,endpoint,tag,domain,start] mEnumEndpoint(target[endpoint,1],tag,domain,start);
                    [readOperands,start,stop,ref,at,endpoint] var predicate =
                        readOperands(start==stop ? "==" : ">=",-ref,at,endpoint,0,0);
                    [start,stop] if (start!=stop) {
                        [make,selector,at] ref = make("id",selector,at,0,0);
                        [make,stop,at] endpoint = make("num",stop,at,0,0);
                        [mEnumEndpoint,target,endpoint,tag,domain,stop] mEnumEndpoint(target[endpoint,1],tag,domain,stop);
                        [readOperands,ref,at,endpoint] var boundTest = readOperands("<=",-ref,at,endpoint,0,0);
                        [readOperands,predicate,at,boundTest] predicate = readOperands("&&",-predicate,at,boundTest,0,0);
                    }
                    [mMatchStatement,stLine,statement,deps,action,rhs,at,selection,predicate] mMatchStatement(
                        stLine[statement,1],deps[statement,1],action[statement,1],rhs[statement,1],at,selection,"assert",predicate);
                    [variant] if (variant) {
                        [edge,members,start] var label=edge[members+start];
                        [mRecordKey,mRecords,selector,label] var path=mRecordKey(mRecords[selector],label);
                        [path] if (path) {
                            [mRecordKey,path,mRecords,mVariantMember,variant,label] path=mRecordKey(path,mRecords[mVariantMember(variant,label)]);
                        }
                        [path] if (!path) { [issue,at,selector] issue(at,"record-field-limit",selector); }
                        [storeRow,stTop] var binding=storeRow(stTop,16383);
                        [binding] if (!binding) { [error] error("limit"); }
                        [make,parameter,payload,at] var leaf=make("id",parameter[payload],at,0,0);
                        [mVariantLocal,variable,binding,varLine,typed,target,leaf,path,at,payload] mVariantLocal(
                            variable[binding,1],varLine[binding,1],typed[binding,1],target[leaf,1],path,at,payload);
                        [storeBounds,varLo,binding,varHi,varUnit,lower,payload,upper,paramUnit] storeBounds(
                            varLo[binding,1],varHi[binding,1],varUnit[binding,1],lower[payload],upper[payload],paramUnit[payload],1);
                        [mMatchStatement,stLine,binding,deps,action,rhs,at,values,leaf] mMatchStatement(
                            stLine[binding,1],deps[binding,1],action[binding,1],rhs[binding,1],at,values,"var",leaf);
                        [after,statement,binding] after[statement]=binding;
                        [binding] statement=binding;
                    }
                    [graphBlock,nesting] var arm = graphBlock(nesting,1);
                    [arm] if (!arm) { [issue,at,selector] issue(at,"match-empty",selector); }
                    [nesting] if (!nesting) { [need] need("}"); }
                    [after,statement,arm] after[statement] = arm;
                    [ordinal] ordinal = ordinal+1;
                    [more] if (more) { [mMatchNext,stop,ceiling] expected = mMatchNext(stop,ceiling); }
                }
                [ordinal,arms,peek,currentToken] if (ordinal!=arms || peek(currentToken,"$string")!="}" && peek(currentToken,"$string")!="proof") { [error] error("match-extra"); }
            } else {
                [block] if (block) {
                    [body,f,graphBlock] body[f] = graphBlock(0,1);
                    [body,f] if (!body[f]) { [error] error("missing-return"); }
                } else {
                    [readFn,f] readFn(f,0);
                }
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
            [cursor,mBodyEnd,object] if (cursor[0]!=mBodyEnd[object]) { [error] error("module-body"); }
        }
        [f] f = f+1;
    }
    // The first batch owns the permanent contract expressions too.
    // Later batches can only materialize newly parsed body expressions.
    [floorId] var literal = floorId+1;
    [remaining,literal,eTop,importedEnd] while ((remaining || literal<=importedEnd) && literal<=eTop[0]) {
        [op,literal] if (op[literal]=="call") {
            [mEnumIndex,val,literal] var entry = mEnumIndex[val[literal]];
            [entry] if (entry<0) {
                [count,literal] if (count[literal]) { [issue,loc,literal,val] issue(loc[literal],"enum-expression",val[literal]); }
                [mEnumConstant,op,literal,val,target,entry,remaining,importedEnd] var nextCount = mEnumConstant(
                    op[literal,1],val[literal,1],target[literal,1],-entry,"num",literal<=importedEnd ? 1 : remaining);
                [literal,importedEnd] if (literal>importedEnd) { [nextCount] remaining = nextCount; }
            }
        }
        [literal] literal = literal+1;
    }
    // A projected name exists only as a direct argument of a call to a
    // matching formal group. All other occurrences remain unbindable.
    [mRecords] if (mRecords[0]) {
        [floorId] var callId = floorId+1;
        [callId,eTop] while (callId<=eTop[0]) {
            [op,callId] if (op[callId]=="call") {
                [spec,fnIndex,val,callId] var callee = spec[fnIndex[val[callId]]];
                [] var j = 0;
                [j,count,callId] while (j<count[callId]) {
                    [child,callId,j] var input = child[callId*8+j];
                    [op,input,target] if (op[input]=="/" && target[input]) {
                        [mVariantConsumer,mRecords,callee,target,input,arity,fnIndex,val,callId] if (!mVariantConsumer(
                                mRecords[65536+callee*8,2],target[input],arity[fnIndex[val[callId]]])) {
                            [issue,loc,input,val,callId] issue(loc[input],"variant-handler",val[callId]);
                        }
                        [] j=2;
                    } else {
                        [op,input] if (op[input]=="case") {
                            [callee,j] var pos=callee*8+j;
                            [paramUnit,pos] var unitId=paramUnit[pos];
                            [mEnumIndex,unitId] var domain=mEnumIndex[unitId];
                            [domain,mEnumOrdinal,has,val,input,loc] var ordinal=domain>0 ?
                                mEnumOrdinal(domain%65536,domain/65536,has(domain%65536,val[input],loc[input],-1,1)) : -1;
                            [mVariantArgument,op,input,val,target,mRecords,pos,unitId,ordinal] var accepted=mVariantArgument(
                                    op[input,1],val[input,1],target[input,1],mRecords[65536+pos,2],unitId,ordinal,"num");
                            [accepted] if (!accepted) {
                                [issue,loc,input,val,callId] issue(loc[input],"variant-argument",val[callId]);
                            }
                            [j] j=j+2;
                        } else {
                            [op,input] var named = op[input]=="id";
                            [mRecordArgument,mRecords,callee,j,named,val,input] var key = mRecordArgument(
                                mRecords[65536+callee*8+j],named ? mRecords[val[input]] : 0,named);
                            [key] if (key<0) { [issue,loc,input,val,callId] issue(loc[input],"record-argument",val[callId]); }
                            [key] if (key) { [val,input,key] val[input] = key; }
                            [j] j = j+1;
                        }
                    }
                }
            }
            [callId] callId = callId+1;
        }
    }
    // Later statements already know the first live sibling in their block.
    [stTop] var point = stTop[0];
    [point,earlier] while (point>earlier) {
        [markStatement,statementAfter,point,after,action] markStatement(
            statementAfter[point,1],point,after[point],statementAfter[after[point]],action[point],"assert","seal","release");
        [point] point = point-1;
    }
    // Rebind the imported contracts in the same local coordinate space.
    // No provider body or transitive dependency is materialized.
    [prior,mLive] f = mLive[0] ? 1 : prior+1;
    [f,last] while (f<=last) {
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        // Parameters and any prelinked lets need fresh index hints.
        // Deferred lets are added in declaration order before binding.
        [] var j = 0;
        [j,arity,f,nodeCount] while (j<arity[f]+nodeCount[f]-1) {
            [j,arity,f,separate,mBodyStart] if (j>=arity[f] && (separate || mBodyStart[f])) {
                [f,j,arity] var rowId = f*32+j-arity[f];
                [nodeName,rowId] var name = nodeName[rowId];
                [name,fnIndex,mCatalogName] if (name=="result" || fnIndex[name] || mCatalogName[name]) { [issue,nodeIdLine,rowId,name] issue(nodeIdLine[rowId],"reserved",name); }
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
        [separate,mBodyStart,f] if (separate || mBodyStart[f]) { [local,f,j] local[f*64+j] = "result"; }
        // The proof and its dependency report refer to the same parameter.
        [split,f] if (split[f]) {
            [splitSlot,f,localIndex,local,arity,split,nameSlots] splitSlot[f] = localIndex(local[f*64,64],arity[f],split[f],nameSlots[split[f]/2]);
        }
        [pre,s,bindName,f] if (pre[s] && !bindName(pre[s],f,0,0)) { [issue,intentLine,s] issue(intentLine[s],"type","requires"); }
        [mEventId,f] if (mEventId[0]==f) {
            [] var sizeSlot=0;
            [mEventPolicy] if (mEventPolicy[6]) {
                [writeTarget,parameter,s,mEventPolicy] var outputPos=writeTarget(parameter[s*8,8],s,mEventPolicy[6]);
                [outputPos] var viewRow=16384+outputPos;
                [s,mEventPolicy] var requestPos=s*8+mEventPolicy[5];
                [lengthSlot,viewRow] sizeSlot=lengthSlot[viewRow];
                [mEventPolicy,mEventReservation,outputPos,sizeSlot,lengthName,viewRow,lower,upper,realVar,requestPos,paramUnit,s] mEventPolicy[9]=
                    mEventReservation(outputPos,mEventPolicy[5],sizeSlot,lengthName[viewRow]==mEventPolicy[7],
                        lower[outputPos]<=0 && upper[outputPos]>=0,
                        !mEventPolicy[4] && !realVar[16384+requestPos] && paramUnit[requestPos]!="$string",
                        mEventPolicy[8]==mEventPolicy[2],paramUnit[requestPos]==paramUnit[s*8+sizeSlot]);
                [mEventPolicy] if (!mEventPolicy[9]) { [issue,mEventPolicy] issue(mEventPolicy[0],"event-reserve",mEventPolicy[6]); }
                // Never change the bound of a second mapping.
                [s] var otherPos=s*8;
                [otherPos,requestPos] while (otherPos<requestPos) {
                    [otherPos,outputPos,lengthName,mEventPolicy] if (otherPos!=outputPos && lengthName[16384+otherPos]==mEventPolicy[7]) {
                        [issue,mEventPolicy,parameter,otherPos] issue(mEventPolicy[0],"event-shared-length",parameter[otherPos]);
                    }
                    [otherPos] otherPos=otherPos+1;
                }
            }
            // Each source expression is a contiguous postorder tree.
            // Start at its leftmost leaf, including nested index and
            // slice operands. Check the list even on a proof cache hit.
            [pre,s] var first = pre[s];
            [first,count] while (first && count[first]) { [first,child] first = child[first*8]; }
            [first,pre,s] while (first && first<=pre[s]) {
                [mEventReference,op,first,slot,mEventPolicy] var mark = mEventReference(op[first],slot[first],mEventPolicy[5]);
                [mark] if (mark<0) { [issue,loc,first,val] issue(loc[first],"event-input-invariant",val[first]); }
                [mark] if (mark) {
                    [mEventGrowthReference,mEventPolicy,sizeSlot,mark,op,pre,s,first,child] if (!mEventGrowthReference(
                        mEventPolicy[9],sizeSlot,mark-1,op[pre[s]],first==child[pre[s]*8+1])) {
                        [issue,loc,first,val] issue(loc[first],"event-growth-invariant",val[first]);
                    }
                    [has,mEventPolicy,parameter,s,mark,loc,first] has(mEventPolicy[3],parameter[s*8+mark-1],loc[first],mark,0);
                }
                [first] first = first+1;
            }
            [has,mEventPolicy] has(mEventPolicy[3],0,mEventPolicy[0],0,0);
        }
        [bindUpdate,f,s] bindUpdate(f,s);
        [bindName,post,s,f,mentions,height] if (!bindName(post[s],f,-1,0) || !mentions(height[post[s]])) { [issue,intentLine,s] issue(intentLine[s],"contract","ensures"); }
        [f,mLive] if (f>mLive[0]) {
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
            [mSourcePages,mSourceOwner,fnLine,f] var home = mSourceOwner(fnLine[f],mSourcePages[fnLine[f]/32768]);
            [mFileModule,home] var owner = mFileModule[home];
            [owner] if (owner) {
                [mSourcePages,mSourceOwner,intentLine,s] var declaredIn = mSourceOwner(intentLine[s],mSourcePages[intentLine[s]/32768]);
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
                [mSourcePages,mSourceOwner,fnLine,g] var otherFile = mSourceOwner(fnLine[g],mSourcePages[fnLine[g]/32768]);
                [mFileModule,otherFile] var provider = mFileModule[otherFile];
                [] var ordinal = 0;
                [] var mark = -1;
                [mark] while (mark<0) {
                    [mModuleCell,owner,ordinal,mModuleImports,mModuleRow,provider] mark =
                        mModuleCell(owner,ordinal,mModuleImports[mModuleRow(owner,ordinal)],provider);
                    [ordinal] ordinal = ordinal+1;
                }
                [mModuleAccess,mModuleUse,mark,owner,provider,mModulePublic,fnName,g] var access =
                    mModuleAccess(mModuleUse[mark,1],owner,provider,mModulePublic[fnName[g]]);
                [access] if (access<0) {
                    [issue,fnLine,f,access,fnName,g] return issue(fnLine[f],
                        access== -2 ? "private-function" : "missing-import",fnName[g]);
                }
                [d] d = d+1;
            }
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
    [mLive] if (mLive[0]) {
        [] var rank = 1;
        [rank,last] while (rank<=last) {
            [schedule,rank] var member = schedule[rank-1];
            [rank,prior] if (rank<=prior) {
                [peakCells,member,mImportPeak] peakCells[member] = mImportPeak[member];
            } else {
                [uses,spec,member] var dep = uses[spec[member]];
                [edge,dep] while (edge[dep]) {
                    [impl,seen,dep] var provider = impl[seen[dep]];
                    [mCatalogPeak,peakCells,member,cellsUsed,provider] var needCells =
                        mCatalogPeak(peakCells[member],cellsUsed[member],peakCells[provider]);
                    [needCells] if (needCells<0) { [issue,fnLine,member,fnName] issue(fnLine[member],"module-cells",fnName[member]); }
                    [peakCells,member,needCells] peakCells[member] = needCells;
                    [dep] dep = dep+1;
                }
            }
            [rank] rank = rank+1;
        }
    }
    [verify,prior,last] verify(prior,last);
    [remaining] return remaining;
}

// Keep a distinct EOF per file. All pure definitions precede the procedure
// index, even when the first file contains only an entry point or buffers.
unverified proc loadProgram(root,entryName,windows,separate,preview) uses [mFileEventOutput,mFileEventInputs,put,mProjectLocks,mModuleRow,mModuleImports,mModuleLast,mModuleLine,mPackageRow,mPackageStep,mPackageNeed,mPackageConflict,quote,mGenericSpan,mSourceNumber,mGenericSource,mModulePathOwner,row,mGenericKey,mGenericField,mGenericToken,mGenericName,mModuleName,mRecordMapName,mRecordMapKey,mRecordMapField,mRecordMapKind,mRecordMapSignature,boundaryUse,mSavedField,mCatalogIntent,mCatalogDefinition,mCatalogReach,mCatalog,mProvider,mCatalogName,mSignature,mHeaderAt,mIntentAt,mUseAt,mIntentEnd,mObject,mNeeded,mQueue,mAssignSlot,mLinkSlot,mClearFields,mPopStatement,mPopEdge,stTop,edgeTop,edgeWindow,edgeIndex,seen,action,stLine,deps,lhs,rhs,yes,no,after,variable,varLine,varLo,varHi,extent,lengthName,lengthSlot,heapCells,typed,varSlot,memOffset,invDeps,invExpr,rankDeps,rankExpr,scopeAt,invLine,rankLine,statementAfter,lastStore,havocTag,loopKind,realTyped,realLow,realHigh,varUnit,indexUnit,realVar,realOutLow,realText,realExpr,mRecordProjection,mRecordChild,mRecordTrail,part,mRecordSection,mRecords,mRecordShape,mRecordToken,intentName,mRecordClaim,mRecordReference,mRecordSymbol,mRecordField,mRecordForm,mRecordKey,encodeToken,mRecordMarker,mRecordWidth,mRecordEnd,tokenKind,tokenText,tokenPosition,mEnumExpression,mEnumOrdinal,has,mEnumTokens,mEnumCode,mEnumName,mEnums,mEnumRange,mEnumIndex,mEnumInput,intentLine,inputs,outUnit,outLo,outHi,sourceSection,nextToken,mModuleForm,mSourceAdvance,mSourceWindow,byte,mEventPolicy,mEventId,arity,mStartup,parameterRow,parameter,mModuleEntry,mModulePublic,mModuleIndex,mFlags,mSourcePages,mSourceOwner,fnLine,mEventBinding,mEventInputs,paramUnit,lower,upper,files,lex,read,setToken,cursor,currentToken,tokens,readWord,manifest,mFileModule,issue,field,wire,integer,error,need,fileCount,mModuleBytes,len,mCoordinate,mSourcePage,mSourceTag,peek,graphFn,readDeclaration,contract,mModuleHeader,mBodyForm,mBodyStart,mBodyEnd,nodeCount,mMatchOpening,mModuleBrace,tails,nf,readPure,ns,pureCount,link,fnIndex,reached,spec,edge,mInit,mRip,eTop,resolve,mFunction,mModuleClear,child,slot,target,evalValue,mModuleRetire,op,val,loc,height,count,writeSite,mProofRange,scheduled,mProofProgress,graphProcs,checkProcs,mStaged,mLive,mStamp,mCatalogStage,mCatalogPublish,mCatalogImport,mCatalogEdge,mReportOrder,mReportPaths,mReportSplit,mSavedContract,mSavedEffect,proofHits,fnName,interfaceMatch,mProofRank,state,schedule,peakCells,argLine,multiResult,paths,split,arg,projectPolicy,capture,showSource,effectRecord,finish,mMark,mApplication,updateCount,local,updateSize,updateParam,updateIndex,updateValue,updateLine,nodeName,nodeLine,nodeExpr,nodeDeps,nodeIdLine,order,wave,declaredUnit,nodeUnit,realNode,intentIndex,impl,wide,pre,post,realOutHigh,realUse,preLine,postLine,body,splitSlot,cut,splitLine,visitParent,orderedUse,solution,cellsUsed,viewCells,writeCount,ownedText,exempt,mImportPeak,uses] {
    [files,root] files[0] = root;
    [] var seq = 0;
    [] var remaining = 0;
    [] var deferred = 0;
    [] var next = 0;
    [] var total = 0;
    [] var i = 0;
    // File zero is a single input or the project itself. Its token
    // range can be reused unless it holds active record templates.
    [i,fileCount] while (i<=fileCount[0]) {
        // The first selected instance reads the template once. Later
        // instances share that exact input, even under --module selection.
        [] var sourceKey=0;
        [i,mRecords,mGenericKey,mModuleName,mFileModule] if (i && mRecords["@generic"] &&
                mRecords[mGenericKey(mModuleName[mFileModule[i]])]) {
            [mGenericSource,mModuleName,mModulePathOwner,files,i] sourceKey=mGenericSource(mModuleName[mModulePathOwner[files[i]]]);
        }
        [sourceKey,mRecords] var saved=sourceKey ? mRecords[sourceKey] : 0;
        [saved,read,files,i] var src=saved>0 ? 0 : read(files[i]);
        [saved,len,src] var bytes=saved>0 ? saved%4194304 : len(src);
        [] var page = 0;
        [i] if (i) {
            [separate] if (separate) {
                [mSourcePage,i,total] page = mSourcePage(i,total);
                [] var offset = 0;
                [offset,bytes] while (offset<=32 && offset<=bytes/32768) {
                    [mSourceTag,mSourcePages,page,offset,i] var tag = mSourceTag(mSourcePages[page+offset,1],i,offset);
                    [tag] if (!tag) {
                        [issue,root] issue(1,"source-overlap",root);
                    }
                    [offset] offset = offset+1;
                }
            }
            [mModuleBytes,total,bytes,separate] total = mModuleBytes(total,bytes,separate);
            [total] if (total<0) { [issue,mCoordinate,i,page] issue(mCoordinate(i,page,1),"limit","project bytes"); }
        }
        [] var end=0;
        [saved] if (saved<=0) {
            [mSourceAdvance,mSourceWindow,bytes] var scan = mSourceAdvance(mSourceWindow,bytes,-1);
            [scan] while (scan>0) {
                [mSourceAdvance,mSourceWindow,bytes,byte,src,scan] scan = mSourceAdvance(mSourceWindow,bytes,byte(src,scan-1));
            }
            [scan] if (scan<0) { [issue,mCoordinate,i,page] issue(mCoordinate(i,page,1),"limit","source lines"); }
            [lex,src,next,i,page] end = lex(src,next,i,page);
            // The next read or capture retires src. Hash the exact bytes
            // used by the lexer, without reopening any source.
            [i,next,end,tokenKind,tokens,tokenText] if (!i && next+1<end &&
                    tokenKind(tokens[next])==1 && tokenText(tokens[next])=="project" &&
                    tokenKind(tokens[next+1])==1 && tokenText(tokens[next+1])=="packages") {
                [mProjectLocks] mProjectLocks[2]=1;
            }
            [mProjectLocks] if (mProjectLocks[2]) {
                [mPackageRow,i,mModulePathOwner,files] var recordId=mPackageRow(i ? mModulePathOwner[files[i]] : 0);
                [] var stateKey=0;
                [] var atByte=0;
                [atByte,bytes] while (atByte<bytes) {
                    [mPackageStep,stateKey,byte,src,atByte] stateKey=mPackageStep(stateKey,byte(src,atByte));
                    [atByte] atByte=atByte+1;
                }
                [mProjectLocks,recordId,stateKey] mProjectLocks[recordId+1]=stateKey;
                [mProjectLocks,recordId,bytes] mProjectLocks[recordId+2]=bytes;
            }
            [saved] if (saved<0) {
                [end,next] if (end==next || end==1048575) { [issue,mCoordinate,i,page] issue(mCoordinate(i,page,1),"generic-template","empty or too large"); }
                [mGenericSpan,next,end,bytes] saved=mGenericSpan(next,end,bytes);
                [mRecords,sourceKey,saved] mRecords[sourceKey]=saved;
                [end] next=end+1;
            }
        }
        [saved] if (saved>0) {
            [saved] var first=saved/4194304%1048576;
            [saved] var stop=saved/4194304/1048576;
            [mRecordEnd,next,stop,first] end=mRecordEnd(next,stop-first);
            [end] if (end<0) { [issue,mCoordinate,i,page] issue(mCoordinate(i,page,1),"limit","generic tokens"); }
            [next] var dest=next;
            [first,stop] while (first<=stop) {
                [tokens,first] var word=tokens[first];
                [tokenPosition,word] var tokenAt=tokenPosition(word);
                [mSourceNumber,tokenAt,mSourcePages] var lineId=mSourceNumber(tokenAt,mSourcePages[tokenAt/32768]);
                [tokens,dest,encodeToken,mCoordinate,i,page,lineId,tokenKind,word,tokenText] tokens[dest]=
                    encodeToken(mCoordinate(i,page,lineId),tokenKind(word),tokenText(word));
                [first] first=first+1;
                [dest] dest=dest+1;
            }
        }
        [i,mProjectLocks] if (i && mProjectLocks[2]) {
            [mFileModule,i] var unit=mFileModule[i];
            [mModulePathOwner,files,i] var packageOwner=mModulePathOwner[files[i]];
            [mPackageRow,unit] var recordId=mPackageRow(unit);
            [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
            [need] need("package");
            [mModuleName,packageOwner,readWord] if (readWord(-2)!=mModuleName[packageOwner]) {
                [issue,row,currentToken,mModuleName,packageOwner] issue(row(currentToken),"package-name",mModuleName[packageOwner]);
            }
            [readWord] var release=readWord(-1);
            [len,release] if (!len(release)) { [error] error("package-version"); }
            [mProjectLocks,recordId,release] mProjectLocks[recordId]=release;
            [mProjectLocks,recordId,mPackageRow,packageOwner] mProjectLocks[recordId+1]=mProjectLocks[mPackageRow(packageOwner)+1];
            [mProjectLocks,recordId,mPackageRow,packageOwner] mProjectLocks[recordId+2]=mProjectLocks[mPackageRow(packageOwner)+2];
            [need] need("uses");
            [need] need("[");
            [mModuleRow,unit] var depAt=mModuleRow(unit,0);
            [depAt,mModuleImports] while (mModuleImports[depAt]) {
                [mModuleImports,depAt] var provider=mModuleImports[depAt];
                [mModuleName,provider,readWord] if (readWord(-2)!=mModuleName[provider]) {
                    [issue,row,currentToken,mModuleName,provider] issue(row(currentToken),"package-edge",mModuleName[provider]);
                }
                [readWord] var requested=readWord(-1);
                [len,requested] if (!len(requested)) { [error] error("package-version"); }
                [mPackageNeed,mProjectLocks,mPackageRow,provider,unit,requested] mPackageNeed(
                    mProjectLocks[mPackageRow(provider)+3,2],unit,requested);
                [depAt] depAt=depAt+1;
                [mModuleImports,depAt] if (mModuleImports[depAt]) { [need] need(","); }
            }
            [need] need("]");
            [need] need(";");
            [cursor] next=cursor[0];
        }
        // Expand only the explicitly selected instance, in the same
        // token bank as the source. No generated file or implicit import.
        [i,mRecords] if (i && mRecords["@generic"]) {
            [mModuleName,mFileModule,i] var instance=mModuleName[mFileModule[i]];
            [mRecords,mGenericKey,instance] var schema=mRecords[mGenericKey(instance)];
            [schema] if (schema) {
                [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
                [row,currentToken] var site=row(currentToken);
                [need] need("generic");
                [readWord] var element=readWord(-2);
                [need] need("(");
                [readWord] var member=readWord(-2);
                [need] need(":");
                [readWord] var scalar=readWord(-2);
                [need] need(")"); [need] need(";");
                [mRecords,mGenericKey,instance,mRecordMapKey,member,schema] mRecords[mGenericKey(instance)]=mRecordMapKey(member,schema);
                [mRecords,schema,mGenericField,mRecordMapField,member,byte,element,scalar] if (!mRecords[schema] ||
                        !mGenericField(schema,mRecords[mRecordMapField(schema,member)],mRecords[mRecordMapField(schema,"@")],
                            byte(element,0),byte(scalar,0),element!=scalar)) {
                    [issue,site,member] issue(site,"generic-field",member);
                }
                [mRecords,schema] var layout=mRecords[schema];
                [layout] var stop=layout/16%1048576;
                [layout] var first=layout/16/1048576;
                [first,stop,tokenText,tokens,member] while (first<stop && tokenText(tokens[first])!=member) {
                    [first,stop,tokenText,tokens] while (first<stop && tokenText(tokens[first])!=",") { [first] first=first+1; }
                    [first] first=first+1;
                }
                [first,stop,tokenText,tokens] if (first+2>=stop || tokenText(tokens[first+1])!=":") {
                    [issue,site,member] issue(site,"generic-field",member);
                }
                [first] first=first+2;
                [first] var last=first;
                [last,stop,tokenText,tokens] while (last<stop && tokenText(tokens[last])!=",") { [last] last=last+1; }
                [cursor] next=cursor[0];
                [next] var pos=next;
                [end] var expanded=end;
                [pos,end] while (pos<end) {
                    [tokens,pos] var word=tokens[pos];
                    [tokenText,word] var name=tokenText(word);
                    [tokenText,tokens,pos] var before=tokenText(tokens[pos-1]);
                    [mGenericToken,word,element,scalar,tokenKind,byte,name,before,tokenText,tokens,pos,next] var form=mGenericToken(
                        word,element,scalar,tokenKind(word)==1 ? byte(name,0) : 0,
                        before==":" || before=="->",tokenText(tokens[pos+1])=="{" ||
                            before=="on" && tokenText(tokens[pos+1])=="(",
                        before=="." || before=="@" || before=="(" && pos>=next+3 && tokenText(tokens[pos-3])=="on");
                    [form] if (form<0) { [issue,tokenPosition,word,name] issue(tokenPosition(word),"generic-type",name); }
                    [form] if (form==2) {
                        // A field type is complete. Do not compose its
                        // trailing unit with factors from the template.
                        [tokenText,tokens,pos] var delimiter=tokenText(tokens[pos+1]);
                        [tokenKind,tokens,pos,delimiter] if (tokenKind(tokens[pos+1])!=4 ||
                                delimiter!="," && delimiter!=")" && delimiter!="{" && delimiter!="=") {
                            [issue,tokenPosition,word,name] issue(tokenPosition(word),"generic-type",name);
                        }
                        [tokens,pos,encodeToken,tokenPosition,word] tokens[pos]=encodeToken(tokenPosition(word),2,"@generic");
                        [mRecordEnd,expanded,last,first] expanded=mRecordEnd(expanded,last-first-1);
                        [expanded] if (expanded<0) { [error] error("limit"); }
                    }
                    [form] if (form==1 || form==3) {
                        [form,schema,mGenericName,instance,name] var concrete=form==1 ? schema : mGenericName(instance,name);
                        [concrete] if (!concrete) { [issue,tokenPosition,word,name] issue(tokenPosition(word),"generic-name",name); }
                        [tokens,pos,encodeToken,tokenPosition,word,concrete] tokens[pos]=encodeToken(tokenPosition(word),1,concrete);
                    }
                    [pos] pos=pos+1;
                }
                [expanded,end] if (expanded==end) { [issue,site,scalar] issue(site,"generic-unused",scalar); }
                [tokens,expanded,end] tokens[expanded]=tokens[end];
                [expanded] end=expanded;
                [pos,next] while (pos>next) {
                    [pos] pos=pos-1;
                    [tokens,pos] var word=tokens[pos];
                    [tokenKind,word,tokenText] if (tokenKind(word)==2 && tokenText(word)=="@generic") {
                        [last] var fieldEnd=last;
                        [fieldEnd,first] while (fieldEnd>first) {
                            [fieldEnd] fieldEnd=fieldEnd-1;
                            [tokens,fieldEnd] var piece=tokens[fieldEnd];
                            [mRecordToken,tokens,expanded,pos,encodeToken,tokenPosition,word,tokenKind,piece,tokenText]
                                expanded=mRecordToken(tokens[expanded-1,1],pos,expanded,
                                    encodeToken(tokenPosition(word),tokenKind(piece),tokenText(piece)));
                        }
                    } else {
                        [mRecordToken,tokens,expanded,pos,word] expanded=mRecordToken(tokens[expanded-1,1],pos,expanded,word);
                    }
                }
                [expanded,next] if (expanded!=next) { [error] error("generic-layout"); }
            }
        }
        // Compact references and parameter groups in place. Each marker
        // yields at least one token, so backward expansion never overwrites
        // a marker or an ordinary source word which is still needed.
        [i,mRecords,tokenKind,tokens,next,tokenText] if (i ? mRecords[0] :
                tokenKind(tokens[next])==1 && tokenText(tokens[next])=="project") {
            [i] var phase = i ? 3 : 0;
            [next] var from = next;
            [next] var compact = next;
            [next] var expanded = next;
            [] var scope = 0;
            [] var inInputs = 0;
            [] var inClause = 0;
            [from,end] while (from<end) {
                [tokens,from] var word = tokens[from];
                [from,next,tokenText,tokens] var prev = from==next ? 0 : tokenText(tokens[from-1]);
                [phase,mRecordSection,word] phase = mRecordSection(phase,word,";","events");
                [from,end,mRecordForm,tokens,prev,phase] var form = phase>=2 && from+3<=end ?
                    mRecordForm(tokens[from,4],phase,prev=="(" || prev=="," ? 1 : prev=="[" ? 2 : 0,".",":","{","}") : 0;
                [i,word,tokenText,prev,from,next,tokenKind] if (i && (from==next || prev=="}") &&
                        tokenKind(word)==1 && tokenText(word)=="intent") {
                    [tokens,from,tokenText] scope = tokenText(tokens[from+1]);
                    [] inInputs = 1;
                }
                [i,prev,word,tokenKind,tokens,from,tokenText] if (i && prev=="implements" && tokenKind(word)==1 &&
                        (tokenText(tokens[from+1])=="{" || tokenText(tokens[from+1])=="on")) { [tokenText,word] scope = tokenText(word); }
                [word,tokenText] if (tokenText(word)==")") { [] inInputs = 0; }
                [inInputs,prev,tokenKind,word,form] if (inInputs && (prev=="(" || prev==",") && tokenKind(word)==1 && form==0) {
                    [] form = 4;
                }
                // The first parameter may identify a single numeric update
                // of a whole record. Keep the type at both signature sites.
                [form,inInputs,prev,from,end,tokenKind,tokens,tokenText,scope] if (
                        form==2 && inInputs && prev=="(" && from+4<end && scope &&
                        tokenKind(tokens[from+3])==1 && tokenText(tokens[from+3])=="with") {
                    [tokenPosition,word] var at=tokenPosition(word);
                    [tokenText,word] var rootName=tokenText(word);
                    [tokens,from] var colon=tokens[from+1];
                    [tokens,from] var typeWord=tokens[from+2];
                    [tokenText,typeWord] var schema=tokenText(typeWord);
                    [setToken,cursor,currentToken,from,tokens] setToken(cursor,currentToken,from+4,tokens[from+4]);
                    [readWord] var member=readWord(-2);
                    [readWord] while (readWord(".")) {
                        [mRecordKey,member,readWord] member=mRecordKey(member,readWord(-2));
                        [member] if (!member) { [issue,at,rootName] issue(at,"record-field-limit",rootName); }
                    }
                    [mRecordKey,rootName,member] var qualified=mRecordKey(rootName,member);
                    [mRecords,mRecordMapField,schema,member,qualified,rootName,mEnumIndex,mRecordKey] if (
                            !qualified || !mRecordKey("result",member) || rootName=="result" || mEnumIndex[rootName] ||
                            !mRecords[mRecordMapField(schema,member)] || mRecords[mRecordMapField(schema,"@")]) {
                        [issue,at,member] issue(at,"record-return-field",member);
                    }
                    [mRecordClaim,mRecords,mRecordSymbol,scope,rootName] var claimed=mRecordClaim(
                            mRecords[mRecordSymbol(scope,rootName,0),1],0,0);
                    [claimed] if (!claimed) { [issue,at,rootName] issue(at,"record-binding",rootName); }
                    [mRecords,mRecordSymbol,scope,mRecordMapKey,schema,member] mRecords[mRecordSymbol(scope,"@result",0)]=mRecordMapKey(schema,member);
                    [mRecords,mRecordSymbol,scope,rootName] mRecords[mRecordSymbol(scope,"@base",0)]=rootName;
                    [mRecords] mRecords["@result"]=1;
                    [mRecords] mRecords["@map"]=1;
                    [encodeToken,at,qualified] word=encodeToken(at,1,qualified);
                    [cursor] from=cursor[0]-3;
                    [tokens,from,colon] tokens[from+1]=colon;
                    [tokens,from,typeWord] tokens[from+2]=typeWord;
                    [] form=0;
                }
                [word,tokenKind,tokenText,prev] if (prev==";" && tokenKind(word)==1 &&
                        (tokenText(word)=="ensures" || tokenText(word)=="allows")) { [] inClause=1; }
                [word,tokenKind,tokenText] if (tokenKind(word)==4 && tokenText(word)==";") { [] inClause=0; }
                [form,scope,word,tokenKind,tokenText,mRecords,mRecordSymbol,inClause,prev] if (inClause && prev!="." && !form && scope &&
                        tokenKind(word)==1 && tokenText(word)=="result" && mRecords["@result"] &&
                        mRecords[mRecordSymbol(scope,"@result",0)]) {
                    [issue,tokenPosition,word,scope] issue(tokenPosition(word),"record-result",scope);
                }
                [] var growth = 1;
                [form] if (form) {
                    [tokenText,word] var leftName = tokenText(word);
                    [tokenText,tokens,from,end] var rightName = from+2<=end ? tokenText(tokens[from+2]) : 0;
                    [tokenPosition,word] var where = tokenPosition(word);
                    // Fold the complete source path before inspecting
                    // its closing delimiter or claiming a projection.
                    [form,mEnumIndex,leftName,mRecords] if (form==1 && !mEnumIndex[leftName] || form==3 && mRecords[leftName]) {
                        [from,end,mRecordForm,tokens] while (from+5<=end &&
                                mRecordForm(tokens[from+2,4],3,0,".",":","{","}")==1) {
                            [mRecordKey,rightName,tokenText,tokens,from] rightName = mRecordKey(rightName,tokenText(tokens[from+4]));
                            [rightName] if (!rightName) { [issue,where,leftName] issue(where,"record-field-limit",leftName); }
                            [from] from = from+2;
                        }
                        [form,tokenKind,tokens,from,tokenText] if (form==3 && (tokenKind(tokens[from+3])!=4 || tokenText(tokens[from+3])!="}")) {
                            [issue,where,leftName] issue(where,"record-projection",leftName);
                        }
                    }
                    [form,mEnumIndex,leftName] if (form==1 && !mEnumIndex[leftName]) {
                        [mRecordReference,prev,tokenText,tokens,from,inInputs] if (!mRecordReference(prev,tokenText(tokens[from+3]),inInputs)) {
                            [issue,where,leftName] issue(where,"record-reference",leftName);
                        }
                        [mRecordKey,leftName,rightName] var path = mRecordKey(leftName,rightName);
                        [path] if (!path) { [issue,where,leftName] issue(where,"record-field-limit",leftName); }
                        [inClause,leftName,mRecords,scope,mRecordSymbol] if (inClause && leftName=="result" && mRecords["@result"] && scope &&
                                mRecords[mRecordSymbol(scope,"@result",0)]) {
                            [rightName,mRecords,mRecordSymbol,scope] if (rightName!=mRecords[mRecordSymbol(scope,"@result",0)]%65536) {
                                [issue,where,rightName] issue(where,"record-result",rightName);
                            }
                            [] path="result";
                        }
                        [encodeToken,where,path] word = encodeToken(where,1,path);
                        [from] from = from+2;
                    }
                    [form,inInputs] if ((form==2 || form==4) && inInputs || form==3 && !inInputs) {
                        [form,leftName,rightName] var schema = form==3 ? leftName : form==2 ? rightName : 0;
                        [schema,mRecords] var layout = schema ? mRecords[schema] : 0;
                        [form,leftName,rightName] var instance = form==3 ? rightName : leftName;
                        [scope,form,layout] if (scope && (form!=3 || layout)) {
                            [mRecordSymbol,scope,instance] var ownerKey = mRecordSymbol(scope,instance,0);
                            [mRecordClaim,mRecords,ownerKey,layout,schema,form] var claim = mRecordClaim(
                                mRecords[ownerKey,1],layout ? schema : 0,form==3);
                            [claim] if (!claim) {
                                [issue,where,instance] issue(where,"record-binding",instance);
                            }
                        }
                        [layout] if (layout) {
                            [instance,mEnumIndex] if (instance=="result" || mEnumIndex[instance]) {
                                [issue,where,instance] issue(where,"record-binding",instance);
                            }
                            [layout] if (layout%16>8) { [issue,where,schema] issue(where,"record-arity",schema); }
                            [mRecordMarker,where,instance,schema,form] word = -mRecordMarker(where,instance,schema,form-2);
                            [mRecordWidth,layout,form] growth = mRecordWidth(layout/16/1048576,layout/16%1048576,layout%16,form-2);
                            [from,form] from = from+form;
                        }
                    }
                }
                [mRecordEnd,expanded,growth] expanded = mRecordEnd(expanded,growth);
                [expanded] if (expanded<0) { [issue,files,i] issue(1,"limit",files[i]); }
                [tokens,compact,word] tokens[compact] = word;
                [compact] compact = compact+1;
                [from] from = from+1;
            }
            [tokens,expanded,end] tokens[expanded] = tokens[end];
            [expanded] end = expanded;
            // The manifest has only contractions. Its record templates
            // will be indexed after compaction by the signature reader.
            [i,compact,next] while (i && compact>next) {
                [compact] compact = compact-1;
                [tokens,compact] var code = -tokens[compact];
                [code] if (code<0) {
                    [mRecordToken,tokens,expanded,compact,code] expanded = mRecordToken(
                        tokens[expanded-1,1],compact,expanded,-code);
                } else {
                    [code] var where = code/2/65536/65536;
                    [code] var instance = code/2/65536%65536;
                    [mRecords,code] var layout = mRecords[code/2%65536];
                    [layout] var start = layout/16/1048576;
                    [layout] var pos = layout/16%1048576;
                    [layout] var ordinal = layout%16;
                    [pos,start] while (pos>start) {
                        [pos] pos = pos-1;
                        [tokenText,tokens,pos] var name = tokenText(tokens[pos]);
                        [pos,start,tokenText,tokens] var isField = pos==start || tokenText(tokens[pos-1])==",";
                        [isField] if (isField) {
                            [mRecordKey,instance,name] name = mRecordKey(instance,name);
                            [name] if (!name) { [issue,where,instance] issue(where,"record-field-limit",instance); }
                            [mRecordProjection,code,instance,tokenText,tokens,pos,mRecordSymbol,name] var typedName = code%2 ?
                                mRecordProjection(code/2%65536,instance,tokenText(tokens[pos])) : mRecordSymbol(code/2%65536,name,1);
                            [mRecords,typedName,mRecordField,code,ordinal,name] mRecords[typedName] =
                                -mRecordField(code/2%65536,ordinal,name);
                            [ordinal] ordinal = ordinal-1;
                            [code] if (code%2) { [typedName] name = typedName; }
                            else { [mRecords,name,instance] mRecords[name] = instance; }
                        }
                        [code,isField,name] if (!(code%2) || isField || name==",") {
                            [mRecordToken,tokens,expanded,compact,encodeToken,where,tokenKind,pos,name] expanded = mRecordToken(
                                tokens[expanded-1,1],compact,expanded,encodeToken(where,tokenKind(tokens[pos]),name));
                        }
                    }
                }
            }
            [i,expanded,next] if (i && expanded!=next) { [issue,files,i] issue(1,"record-layout",files[i]); }
        }
        [mEnums] if (mEnums[0]) {
            [next] var pos = next;
            [pos,end] while (pos+3<=end) {
                [tokens,pos,tokenText,mEnumExpression] if (tokenText(tokens[pos+1])=="." &&
                        mEnumExpression(tokens[pos,4],".","{","..")) {
                    [tokenText,tokens,pos] var tag = tokenText(tokens[pos]);
                    [tokenText,tokens,pos] var member = tokenText(tokens[pos+2]);
                    [tokenPosition,tokens,pos] var at = tokenPosition(tokens[pos]);
                    [mEnumIndex,tag] var layout = mEnumIndex[tag];
                    [layout] if (layout<=0) { [issue,at,tag] issue(at,"enum-domain",tag); }
                    [layout] var first = layout%65536;
                    [mEnumOrdinal,first,layout,has,member,at] var ordinal =
                        mEnumOrdinal(first,layout/65536,has(first,member,at,-1,1));
                    [ordinal] if (ordinal<0) { [issue,at,member] issue(at,"enum-member",member); }
                    [mEnumName,tag,member] var key = mEnumName(tag,member);
                    [mEnumTokens,tokens,pos,key,mEnumIndex,mEnumCode,tag,ordinal] mEnumTokens(
                        tokens[pos,3],key,"(",")",mEnumIndex[key,1],mEnumCode(tag,ordinal));
                    [remaining] remaining = remaining+1;
                    [pos] pos = pos+2;
                }
                [pos] pos = pos+1;
            }
        }
        [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
        [i] if (i) {
            [end] next = end+1;
            [peek,currentToken] if (peek(currentToken,"$string")=="project" || peek(currentToken,"$string")=="{") { [error] error("expected-source"); }
        } else {
            [readWord] if (readWord("project")) {
                [manifest,root,end] var retained = manifest(root,end);
                [mRecords] if (mRecords[0]) { [retained] next = retained; }
            }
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
            [wire] if (wire[0]) { [readPure] readPure(); }
            else {
                [cursor,end,separate,sourceSection,currentToken,tokens,nextToken] while (cursor[0]<end &&
                    (separate || sourceSection(currentToken,tokens[nextToken(cursor,currentToken)],"buffer","unverified","proc"))) {
                    [peek,currentToken] var kind = peek(currentToken,"$string");
                    [mModuleForm,len,kind,separate,deferred,mRecords] var block = mModuleForm(len(kind)>4096 ? "" : kind,separate,deferred || mRecords[0]);
                    // Plain record projects may put the implementation in
                    // an earlier file than its record-valued intent.
                    [mRecords,kind] if (mRecords[0] && kind=="fn") { [] block=0; }
                    [block,separate] if (block<0 && separate) {
                        [cursor] var startAt = cursor[0];
                        [need] need("intent");
                        [readWord] var name = readWord(-2);
                        [mCatalogIntent,mIntentAt,name,startAt] var added =
                            mCatalogIntent(mIntentAt[0,1],mIntentAt[name,1],startAt);
                        [added] if (!added) { [error] error("limit"); }
                        [added] if (added<0) { [issue,tokenPosition,tokens,startAt,name] issue(tokenPosition(tokens[startAt]),"duplicate",name); }
                        // Discover only the first list. The regular parser
                        // will validate all tokens up to the saved endpoint.
                        [readWord] while (!readWord("{")) {
                            [cursor,end] if (cursor[0]>=end) { [error] error("expected-intent"); }
                            [readWord] readWord(0);
                        }
                        [need] need("uses");
                        [need] need("[");
                        [mUseAt,name,cursor] mUseAt[name] = cursor[0];
                        [mIntentEnd,name,cursor] mIntentEnd[name] = cursor[0];
                        [] var depth = 1;
                        [depth] while (depth) {
                            [mIntentEnd,name,end] if (mIntentEnd[name]>=end) { [error] error("unterminated-intent"); }
                            [mModuleBrace,depth,tokens,mIntentEnd,name,end] depth =
                                mModuleBrace(depth,tokens[mIntentEnd[name]],"{","}",mIntentEnd[name,1],end);
                        }
                        [setToken,cursor,currentToken,mIntentEnd,name,tokens] setToken(cursor,currentToken,mIntentEnd[name],tokens[mIntentEnd[name]]);
                    } else {
                        [block] if (block<0) {
                            [graphFn] graphFn(0);
                        } else {
                            [kind] if (kind=="unverified" || kind=="buffer") { [error] error("unverified-forbidden"); }
                            [need,block,kind] need(kind=="map" ? "map" : block==2 ? "match" : block ? "proc" : "fn");
                            [] deferred = 1;
                            [] var id = 0;
                            [cursor] var nameAt = cursor[0];
                            [] var key = 0;
                            [] var signature = 0;
                            [separate] if (separate) {
                                [readWord] key = readWord(-2);
                                [need] need("implements");
                                [readWord] signature = readWord(-2);
                                [mCatalog] id = mCatalog[0]+1;
                                [id] if (id>4096) { [error] error("limit"); }
                            } else {
                                [readDeclaration] id = readDeclaration(0);
                                [need] need("implements");
                                [contract,id,readWord] contract[id] = readWord(-2);
                                [nodeCount,id] nodeCount[id] = 1;
                            }
                            [kind] if (kind=="map") {
                                [separate] if (!separate) { [fnName,id] key=fnName[id]; }
                                [need] need("on");
                                [readWord] var schema=readWord(-2);
                                [need] need("(");
                                [readWord] var member=readWord(-2);
                                [need] need(")");
                                [mRecords,mRecordMapField,schema,member] if (!mRecords[mRecordMapField(schema,member)] || mRecords[mRecordMapField(schema,"@")]) {
                                    [issue,tokenPosition,tokens,nameAt,member] issue(tokenPosition(tokens[nameAt]),"record-map-field",member);
                                }
                                [mRecords,mRecordMapName,key,mRecordMapKey,schema,member] mRecords[mRecordMapName(key)]=mRecordMapKey(schema,member);
                                [mRecords] mRecords["@map"]=1;
                            }
                            [need] need("{");
                            [mModuleHeader,mBodyForm,id,mBodyStart,mBodyEnd,block,cursor] var depth = mModuleHeader(
                                mBodyForm[id,1],mBodyStart[id,1],mBodyEnd[id,1],block,cursor[0]);
                            [depth] while (depth) {
                                [mBodyEnd,id,end] if (mBodyEnd[id]>=end) { [error] error("unterminated-body"); }
                                [block] if (block==2) {
                                    [mMatchOpening,mBodyForm,id,depth,tokens,mBodyEnd] mMatchOpening(
                                        mBodyForm[id,1],depth,tokens[mBodyEnd[id]],"{","proof",tokens[mBodyEnd[id]-1]);
                                }
                                [mModuleBrace,depth,tokens,mBodyEnd,id,end] depth =
                                    mModuleBrace(depth,tokens[mBodyEnd[id]],"{","}",mBodyEnd[id,1],end);
                            }
                            [separate] if (separate) {
                                [mCatalogDefinition,mCatalog,mCatalogName,key,mProvider,signature,id,mSignature] var registered =
                                    mCatalogDefinition(mCatalog[0,1],mCatalogName[key,1],mProvider[signature,1],
                                        mCatalog[id,1],mSignature[id,1],key,signature);
                                [registered] if (registered<=0) {
                                    [issue,tokenPosition,tokens,nameAt,registered,key,signature] issue(tokenPosition(tokens[nameAt]),"duplicate",registered ? key : signature);
                                }
                                [mHeaderAt,id,nameAt] mHeaderAt[id] = nameAt;
                            }
                            [setToken,cursor,currentToken,mBodyEnd,id,tokens] setToken(cursor,currentToken,mBodyEnd[id],tokens[mBodyEnd[id]]);
                        }
                    }
                }
            }
            [separate] if (separate) { [tails,i,mCatalog] tails[i] = mCatalog[0]; }
            else {
                [tails,i,cursor] tails[i] = cursor[0];
                [seq,wire,peek,currentToken] seq = seq || wire[0]==2 || peek(currentToken,"$string");
            }
        }
        [i] i = i+1;
    }
    [separate] if (separate) {
        // Check the bijection before following a single declared edge.
        [mIntentAt] if (!mIntentAt[0]) { [error] error("missing-intent"); }
        [] var g = 1;
        [g,mCatalog] while (g<=mCatalog[0]) {
            [mIntentAt,mSignature,g] if (!mIntentAt[mSignature[g]]) {
                [issue,tokenPosition,tokens,mHeaderAt,g,mSignature] issue(tokenPosition(tokens[mHeaderAt[g]]),"unknown-intent",mSignature[g]);
            }
            [g] g = g+1;
        }
        [mIntentAt,mCatalog] if (mIntentAt[0]!=mCatalog[0]) {
            [] var key = 1;
            [mIntentAt,key,mProvider] while (key<65535 && (!mIntentAt[key] || mProvider[key])) { [key] key = key+1; }
            [issue,tokenPosition,tokens,mIntentAt,key] issue(tokenPosition(tokens[mIntentAt[key]-1]),"missing-implementation",key);
        }
        [mEventPolicy,mCatalogName,entryName] if (mEventPolicy[1] && (!mCatalogName[mEventPolicy[1]] ||
                entryName && entryName!=mEventPolicy[1])) {
            [issue,mEventPolicy] issue(mEventPolicy[0],"event-entry",mEventPolicy[1]);
        }
        [] var pass = 1;
        [pass] while (pass>=0) {
            [] g = 1;
            [g,mCatalog] while (g<=mCatalog[0]) {
                [mAssignSlot,mObject,g,mModulePublic,mCatalog,pass] var assigned = mAssignSlot(
                    mObject[0,1],mObject[g,1],mModulePublic[mCatalog[g]]!=0,pass);
                [assigned] if (assigned<0) { [error] error("module-link"); }
                [g] g = g+1;
            }
            [pass] pass = pass-1;
        }
        [mObject,mCatalog] if (mObject[0]!=mCatalog[0]) { [error] error("module-link"); }
        // Plan native inclusion only. Binding and proof admission still
        // check the real calls and their exact declared dependencies.
        [entryName] if (entryName) {
            [mCatalogName,entryName] var rootId = mCatalogName[entryName];
            [rootId] if (!rootId) { [issue,entryName] issue(1,"unknown-entry",entryName); }
            [mCatalogReach,mNeeded,rootId,mQueue] var tail = mCatalogReach(mNeeded[rootId,1],mQueue[0,1],0,rootId);
            [] var head = 0;
            [head,tail] while (head<tail) {
                [mUseAt,mSignature,mQueue,head] var list = mUseAt[mSignature[mQueue[head]]];
                [setToken,cursor,currentToken,list,tokens] setToken(cursor,currentToken,list,tokens[list]);
                [readWord] if (!readWord("]")) {
                    [] var more = 1;
                    [more] while (more) {
                        [mProvider,readWord] var callee = mProvider[readWord(-2)];
                        [callee] if (callee) {
                            [mCatalogReach,mNeeded,callee,mQueue,tail] tail = mCatalogReach(mNeeded[callee,1],mQueue[tail,1],tail,callee);
                        }
                        [readWord] more = readWord(",");
                    }
                    [need] need("]");
                }
                [head] head = head+1;
            }
            [mInit,windows] mInit(windows);
            [mRip] mRip("jmp","module:entry");
        }
    }
    [mProjectLocks] if (mProjectLocks[2]) {
        [] var fileIndex=1;
        [fileIndex,fileCount] while (fileIndex<=fileCount[0]) {
            [mFileModule,fileIndex] var provider=mFileModule[fileIndex];
            [mPackageRow,provider] var base=mPackageRow(provider);
            [mPackageConflict,mProjectLocks,base] if (mPackageConflict(mProjectLocks[base+3,2],mProjectLocks[base])) {
                [capture] capture();
                [] var which=0;
                [which] while (which<2) {
                    [mProjectLocks,base,which] var claim=mProjectLocks[base+3+which];
                    [which] if (which) { [put] put(" vs "); }
                    [put,mModuleName,provider] put(mModuleName[provider]);
                    [put] put("@");
                    [quote,claim,mProjectLocks,base] quote(claim ? claim%65536 : mProjectLocks[base]);
                    [claim] var hop=claim/65536;
                    [hop] while (hop) {
                        [put] put(" <- ");
                        [put,mModuleName,hop] put(mModuleName[hop]);
                        [mModuleLast,hop] hop=mModuleLast[hop];
                    }
                    [which] which=which+1;
                }
                [issue,mModuleLine,provider,finish] issue(mModuleLine[provider],"package-conflict",finish());
            }
            [fileIndex] fileIndex=fileIndex+1;
        }
        [preview,mProjectLocks,mFlags] if (!preview && !mProjectLocks[0] && !mFlags[11]) {
            [issue,root] issue(1,"package-lock-required",root);
        }
    }
    // Small projects keep the shared contract prefix. Larger projects
    // link one file at a time, with only its direct providers in memory.
    [mCatalog] var rolling = mCatalog[0]>1024;
    [arg] var cmd = arg(1);
    [cmd,mFlags,preview,projectPolicy,mProjectLocks] var wantContracts = mProjectLocks[2] || cmd=="contracts" || cmd=="preview-contracts" || mFlags[5] || !preview && projectPolicy[1];
    [cmd,mFlags,preview,projectPolicy,mProjectLocks] var wantEffects = mProjectLocks[2] || cmd=="effects" || cmd=="preview-effects" || mFlags[6] || !preview && projectPolicy[2];
    [edgeTop] var permanent = edgeTop[0];
    [] var hitTotal = 0;
    [] var batch = 1;
    [batch] while (batch) {
        [rolling,tails,batch] var before = rolling ? tails[batch-1] : 0;
        [rolling,tails,batch,mCatalog] var stopAt = rolling ? tails[batch] : mCatalog[0];
        [] var importedEnd = 0;
        [separate] if (separate) {
            [before] var sourceId = before+1;
            [rolling,sourceId,stopAt] while (rolling && sourceId<=stopAt) {
                [mUseAt,mSignature,sourceId] var pos = mUseAt[mSignature[sourceId]];
                [setToken,cursor,currentToken,pos,tokens] setToken(cursor,currentToken,pos,tokens[pos]);
                [readWord] if (!readWord("]")) {
                    [] var more = 1;
                    [more] while (more) {
                        [readWord] var requested = readWord(-2);
                        [mProvider,requested] var index = mProvider[requested];
                        [index,before,stopAt] if (index && (index<=before || index>stopAt)) {
                            [mCatalogStage,mStaged,index,batch,before,stopAt,mStamp,mLive] var staged =
                                mCatalogStage(mStaged[index,1],batch,index,before,stopAt,mStamp[index],mLive[0]);
                            [staged] if (staged== -2) { [issue,tokenPosition,tokens,mHeaderAt,sourceId,requested] issue(tokenPosition(tokens[mHeaderAt[sourceId]]),"missing-import",requested); }
                            [staged] if (staged<0) { [issue,tokenPosition,tokens,mHeaderAt,sourceId] issue(tokenPosition(tokens[mHeaderAt[sourceId]]),"limit","module signatures"); }
                            [staged] if (staged) {
                                [mLive,staged,index] mLive[staged] = index;
                                [mLive,staged] mLive[0] = staged;
                            }
                        }
                        [readWord] more = readWord(",");
                    }
                    [need] need("]");
                }
                [sourceId] sourceId = sourceId+1;
            }
            [stopAt,before,mLive] var liveCount = stopAt-before+mLive[0];
            [liveCount] if (liveCount>1024) { [issue,tokenPosition,tokens,mHeaderAt,stopAt] issue(tokenPosition(tokens[mHeaderAt[stopAt]]),"limit","module signatures"); }
            [] var rowId = 1;
            [rowId,liveCount] while (rowId<=liveCount) {
                [rowId,mLive] var imported = rowId<=mLive[0];
                [imported,mLive,rowId,before] var g = imported ? mLive[rowId] : before+rowId-mLive[0];
                [mLive,rowId,g] mLive[rowId] = g;
                [mSignature,g] var key = mSignature[g];
                [mIntentAt,key] var start = mIntentAt[key]-1;
                [setToken,cursor,currentToken,start,tokens] setToken(cursor,currentToken,start,tokens[start]);
                [graphFn] graphFn(0);
                [cursor,mIntentEnd,key] if (cursor[0]!=mIntentEnd[key]) { [error] error("module-intent"); }
                [mHeaderAt,g] var at = mHeaderAt[g];
                [setToken,cursor,currentToken,at,tokens] setToken(cursor,currentToken,at,tokens[at]);
                [readDeclaration] var f = readDeclaration(0);
                [contract,f,key] contract[f] = key;
                [nodeCount,f] nodeCount[f] = 1;
                [mLinkSlot,f,mObject,g] mLinkSlot[f] = mObject[g];
                [reached,f,mNeeded,g] reached[f] = mNeeded[g];
                [f,rowId,ns,fnName,mCatalog,g,intentName,key] if (f!=rowId || ns[0]!=f || fnName[f]!=mCatalog[g] || intentName[f]!=key) {
                    [error] error("module-link");
                }
                [imported] if (imported) {
                    [mCatalogImport,mStamp,g,f,state,mProofRank,schedule,mImportPeak,interfaceMatch] mCatalogImport(
                        mStamp[g],f,state[f,1],mProofRank[f,1],schedule[f-1,1],mImportPeak[f,1],interfaceMatch[f,1]);
                    [eTop] importedEnd = eTop[0];
                }
                // An out-of-window function name is still reserved.
                [] var p = 0;
                [rolling,p,inputs,f] while (rolling && p<inputs[f]) {
                    [parameter,f,p] var param = parameter[f*8+p];
                    [mCatalogName,param] if (mCatalogName[param]) { [issue,argLine,f,p,param] issue(argLine[f*8+p],"reserved",param); }
                    [p] p = p+1;
                }
                [rowId] rowId = rowId+1;
            }
            [scheduled,mLive] scheduled[0] = mLive[0];
            [mProofProgress,mLive] mProofProgress[0] = mLive[0];
        }
        [rolling,ns,nf,seq] if (!rolling && !ns[0] && (nf[0] || !seq)) { [error] error("missing-intent"); }
        [pureCount,nf] pureCount[0] = nf[0];
        // Capture group identity at each parameter before linking plain
        // field names. Slot 65536+p is disjoint from every interned name.
        [mRecords] if (mRecords[0]) {
            [] var owner = 1;
            [owner,ns] while (owner<=ns[0]) {
                [] var n = 0;
                [n,inputs,owner] while (n<inputs[owner]) {
                    [owner,n] var p = owner*8+n;
                    [parameter,p] var key = parameter[p];
                    [mRecords,key] var prefix = mRecords[key];
                    [mRecords,mRecordSymbol,intentName,owner,n] if (!n && mRecords["@result"] && mRecords[mRecordSymbol(intentName[owner],"@result",0)]) { [] prefix=0; }
                    [prefix] if (prefix>0 && prefix<=65535) {
                        [mRecords,mRecordSymbol,intentName,owner,prefix] var schema =
                            mRecords[mRecordSymbol(intentName[owner],prefix,0)]-1;
                        [mRecords,mRecordSymbol,schema,key] var descriptor = -mRecords[mRecordSymbol(schema,key,1)];
                        [mRecordShape,mRecords,p,schema,key,descriptor] mRecordShape(mRecords[65536+p,1],schema,key,descriptor);
                        [rolling,owner,mLive] if (rolling && owner>mLive[0]) {
                            [mSavedField,mLive,owner,n,descriptor] mSavedField[mLive[owner]*8+n] = descriptor;
                        }
                        // A nested projection may precede the formal. Walk
                        // only this leaf's actual parents before any reuse.
                        [schema] var parent = schema;
                        [len,prefix] var start = len(prefix)+1;
                        [start] var k = start;
                        [] var trail = 0;
                        [byte,key,k] while (byte(key,k)) {
                            [byte,key,k] if (byte(key,k)==46) {
                                [part,key,k] var branch = part(key,0,k);
                                [mRecordChild,mRecords,mRecordSymbol,parent,part,key,start,k,intentName,owner,branch] parent = mRecordChild(
                                    mRecords[mRecordSymbol(parent,part(key,start,k-start),2)],
                                    mRecords[mRecordSymbol(intentName[owner],branch,0)]);
                                [parent] if (!parent) { [issue,intentLine,owner,branch] issue(intentLine[owner],"record-binding",branch); }
                                [mRecordTrail,trail,parent] trail = mRecordTrail(trail,parent);
                                [k] start = k+1;
                            }
                            [k] k = k+1;
                        }
                        [trail] if (trail) { [mRecords,mRecordSymbol,schema,key,trail] mRecords[mRecordSymbol(schema,key,3)] = trail; }
                    }
                    [n] n = n+1;
                }
                [owner] owner = owner+1;
            }
        }
        [link] link();
        [mRecords] if (mRecords["@map"]) {
            [] var f=1;
            [f,nf] while (f<=nf[0]) {
                [mRecords,mRecordMapName,fnName,f] var mapKey=mRecords[mRecordMapName(fnName[f])];
                [mRecords,contract,f,mRecordSymbol] var full=mRecords["@result"] ? mRecords[mRecordSymbol(contract[f],"@result",0)] : 0;
                [full] if (full) {
                    [mapKey,mRecords,mRecordSymbol,entryName,fnName,f,mEventPolicy] if (
                            mapKey && !mRecords[mRecordSymbol(fnName[f],"@whole",0)] || entryName==fnName[f] || mEventPolicy[1]==fnName[f]) {
                        [issue,fnLine,f,fnName] issue(fnLine[f],"record-result-context",fnName[f]);
                    }
                    [full] mapKey=full;
                    [mRecords,mRecordMapName,fnName,f,full] mRecords[mRecordMapName(fnName[f])]=full;
                    [mRecords,mRecordSymbol,fnName,f,contract] mRecords[mRecordSymbol(fnName[f],"@whole",0)]=mRecords[mRecordSymbol(contract[f],"@base",0)];
                }
                [mapKey] if (mapKey) {
                    [spec,f] var s=spec[f];
                    [s] var p=s*8;
                    [mRecords,mRecordMapField,mapKey] var fieldType=mRecords[mRecordMapField(mapKey/65536,mapKey%65536)];
                    [mRecordMapKind,paramUnit,p,realVar,parameterRow] var first=mRecordMapKind(paramUnit[p],realVar[parameterRow(p)],0);
                    [mRecordMapKind,outUnit,s,realOutLow] var output=mRecordMapKind(outUnit[s],realOutLow[s]<0 ? 2 : realOutLow[s]!=0,0);
                    [mRecordMapSignature,fieldType,first,output,arity,f] if (!mRecordMapSignature(fieldType,first,output,arity[f])) {
                        [issue,fnLine,f,fnName] issue(fnLine[f],"record-map-type",fnName[f]);
                    }
                    [p,s,arity,f] while (p<s*8+arity[f]) {
                        [extent,parameterRow,p,paramUnit,mRecords] if (extent[parameterRow(p)] || paramUnit[p]=="$string" || mRecords[65536+p]) {
                            [issue,fnLine,f,fnName] issue(fnLine[f],"record-map-parameter",fnName[f]);
                        }
                        [p] p=p+1;
                    }
                }
                [f] f=f+1;
            }
        }
        [mEnums] if (mEnums[0]) {
            [] var s = 1;
            [s,ns] while (s<=ns[0]) {
                [] var n = 0;
                [n,inputs,s] while (n<=inputs[s]) {
                    [n,inputs,s] var output = n==inputs[s];
                    [s,n] var p = s*8+n;
                    [output,outUnit,s,paramUnit,p] var unit = output ? outUnit[s] : paramUnit[p];
                    [mEnumIndex,unit] var enumWidth = mEnumIndex[unit]/65536;
                    [mEnumRange,enumWidth,output,realOutLow,s,realVar,parameterRow,p,outLo,lower,outHi,upper] if (!mEnumRange(
                            enumWidth,output ? realOutLow[s]!=0 : realVar[parameterRow(p)]!=0,
                            output ? outLo[s] : lower[p],output ? outHi[s] : upper[p])) {
                        [issue,intentLine,s,unit] issue(intentLine[s],"enum-range",unit);
                    }
                    [n] n = n+1;
                }
                [s] s = s+1;
            }
        }
        [mEventPolicy,rolling,fnIndex,mLive] if (mEventPolicy[1] && (!rolling || fnIndex[mEventPolicy[1]]>mLive[0])) {
            [mEventPolicy] var handler = mEventPolicy[1];
            [fnIndex,handler] var candidate = fnIndex[handler];
            [arity,candidate] var params = arity[candidate];
            [spec,candidate,params] var input = params ? spec[candidate]*8+params-1 : 0;
            [mEventPolicy] var reported = mEventPolicy[4]!=0;
            [extent,parameterRow,input] var lastWidth = input ? extent[parameterRow(input)] : 0;
            [params,input,reported] var payload = params<=reported ? 0 : input-reported;
            [mStartup,params,lastWidth,reported,mRecords,payload,input,mEventPolicy] var startup =
                mStartup(params,mEventPolicy[13] ? 0 : lastWidth,1,reported,mRecords[65536+payload],mRecords[65536+input]);
            [mEventInputs,payload,parameter,mEventPolicy,reported,paramUnit,input,realVar,parameterRow,lower,upper,lastWidth] var validInput =
                mEventInputs(payload && parameter[payload]==mEventPolicy[2],mEventPolicy[13] ? 2 : reported,paramUnit[payload]=="$string",
                    parameter[input]==mEventPolicy[4],input && paramUnit[input]=="InputStatus" && !realVar[parameterRow(input)],
                    lower[input],upper[input],lastWidth);
            [mEventPolicy,candidate] if (mEventPolicy[13] && candidate) {
                [outUnit,spec,candidate] var resultKind=outUnit[spec[candidate]];
                [payload,updateCount,mRecords,resultKind,byte] if (!payload || updateCount[payload] ||
                        mRecords[65536+payload] || resultKind=="$string" || resultKind && byte(resultKind,0)==64) {
                    [issue,mEventPolicy] issue(mEventPolicy[0],"event-import",mEventPolicy[2]);
                }
                [spec,candidate] var abiField=spec[candidate]*8;
                [abiField,input] while (abiField<=input) {
                    [paramUnit,lengthName,parameterRow,abiField] if (paramUnit[abiField]=="$string" || lengthName[parameterRow(abiField)]) {
                        [issue,mEventPolicy,parameter,abiField] issue(mEventPolicy[0],"event-import",parameter[abiField]);
                    }
                    [abiField] abiField=abiField+1;
                }
            }
            [mEventPolicy,candidate] if (mEventPolicy[10] && candidate) {
                [reported,payload] if (!reported || !payload) {
                    [issue,mEventPolicy,handler] issue(mEventPolicy[0],"event-parameter",handler);
                }
                [mEventPolicy,extent,parameterRow,payload] mEventPolicy[11]=extent[parameterRow(payload)];
                [mEventPolicy] if (mEventPolicy[12]) {
                    [startup] if (startup<1) { [issue,mEventPolicy,handler] issue(mEventPolicy[0],"event-output",handler); }
                    [payload] var ack=payload-1;
                    [spec,candidate] var resultId=spec[candidate];
                    [mFileEventOutput,parameter,ack,mEventPolicy,paramUnit,extent,parameterRow,realVar,mRecords,outUnit,realOutLow,resultId,lower,upper,outLo,outHi] if (!mFileEventOutput(
                            parameter[ack]==mEventPolicy[12] && !paramUnit[ack] && !extent[parameterRow(ack)] &&
                            !realVar[parameterRow(ack)] && !mRecords[65536+ack],
                            !outUnit[resultId] && !realOutLow[resultId],mEventPolicy[11],
                            lower[ack],upper[ack],outLo[resultId],outHi[resultId])) {
                        [issue,mEventPolicy] issue(mEventPolicy[0],"event-output",mEventPolicy[12]);
                    }
                    [startup] startup=startup-1;
                }
                [mFileEventInputs,payload,parameter,mEventPolicy,input,paramUnit,realVar,parameterRow,lower,upper,indexUnit,lengthName,lastWidth,updateCount] validInput =
                    mFileEventInputs(parameter[payload]==mEventPolicy[2],
                        parameter[input]==mEventPolicy[4] && !paramUnit[input] && !realVar[parameterRow(input)] && !lastWidth,
                        !paramUnit[payload] && !realVar[parameterRow(payload)] && (mEventPolicy[12] || !updateCount[payload]) &&
                        !indexUnit[parameterRow(payload)] && !lengthName[parameterRow(payload)] ? (mEventPolicy[12] ? 2 : 1) : 0,
                        mEventPolicy[11],lower[payload],upper[payload],lower[input],upper[input]);
            }
            [candidate,mFileModule,mSourcePages,mSourceOwner,fnLine] var owner = candidate ? mFileModule[mSourceOwner(fnLine[candidate],mSourcePages[fnLine[candidate]/32768])] : 0;
            [owner,mModuleEntry,mModulePublic,handler,mModuleIndex,mFlags] var visible =
                !owner || mModuleEntry(owner,mModulePublic[handler],mModuleIndex[mFlags[10]]);
            [mEventBinding,candidate,entryName,handler,visible,startup,validInput] var bound = mEventBinding(
                candidate,!entryName || entryName==handler,visible,startup,validInput==1);
            [bound] if (bound<0) {
                [issue,mEventPolicy,bound,handler,validInput] return issue(mEventPolicy[0],bound== -1 ? "event-entry" :
                    bound== -2 ? "module-entry" : "event-parameter",bound== -3 ? mEventPolicy[validInput<0 ? 4 : 2] : handler);
            }
            [mEnumIndex] var statusId = mEnumIndex["InputStatus"]%65536;
            [reported,statusId,mEventPolicy] if (reported && statusId && !mEventPolicy[10]) {
                [] var code = 0;
                [code] while (code<6) {
                    [mEnumInput,code] var label = mEnumInput(code);
                    [edge,statusId,code,label] if (edge[statusId+code]!=label) {
                        [issue,mEventPolicy,label] issue(mEventPolicy[0],"event-enum",label);
                    }
                    [code] code = code+1;
                }
            }
            [mEventId,bound] mEventId[0] = bound;
            [mEventPolicy,startup] mEventPolicy[5] = startup;
        }
        [separate] if (separate) {
            [eTop,rolling] var floorId = rolling ? 0 : eTop[0];
            [edgeTop,rolling,permanent] var edgeFloor = rolling ? permanent : edgeTop[0];
            [batch] var fileId = batch;
            [mLive] var prior = mLive[0];
            [fileId,fileCount,rolling,batch] while (fileId<=(rolling ? batch : fileCount[0])) {
                [tails,fileId,rolling,nf] var last = rolling ? nf[0] : tails[fileId];
                [resolve,prior,last,fileId,floorId,remaining,importedEnd] remaining = resolve(prior,last,1,fileId==1 ? 0 : floorId,remaining,importedEnd);
                [prior] var f = prior+1;
                [f,last] while (f<=last) {
                    [rolling] if (rolling) {
                        [mLive,f] var g = mLive[f];
                        [multiResult,f] if (multiResult[f]) {
                            [issue,intentLine,f,intentName] issue(intentLine[f],"unique-intent-required",intentName[f]);
                        }
                        [mCatalogPublish,mStamp,g,mProofRank,f,prior,last,peakCells,interfaceMatch] var published =
                            mCatalogPublish(mStamp[g,1],mProofRank[f],prior,last,peakCells[f],interfaceMatch[f]);
                        [published] if (!published) { [error] error("module-order"); }
                        [mReportOrder,before,mProofRank,f,prior,g] mReportOrder[before+mProofRank[f]-prior] = g;
                        [mReportOrder] mReportOrder[0] = mReportOrder[0]+1;
                        [mReportPaths,g,paths,f] mReportPaths[g] = paths[f];
                        [mReportSplit,g,split,f] mReportSplit[g] = split[f];
                        [mEventId,f,wantContracts] if (f==mEventId[0] || wantContracts) {
                            [capture] capture();
                            [showSource,f] showSource(f,2);
                            [mSavedContract,g,finish] mSavedContract[g] = finish();
                        }
                        [mEventId,f,wantEffects] if (f==mEventId[0] || wantEffects) {
                            [capture] capture();
                            [effectRecord,f] effectRecord(f,2);
                            [mSavedEffect,g,finish] mSavedEffect[g] = finish();
                        }
                    }
                    [reached,f] if (reached[f]) { [mFunction,f] mFunction(f); }
                    [f] f = f+1;
                }
                // Generate the entry before discarding its guard, but publish
                // nothing until all members and all requested locks pass.
                [rolling,entryName] if (rolling && entryName) {
                    [fnIndex,entryName] var candidate = fnIndex[entryName];
                    [candidate,prior] if (candidate>prior) {
                        [mModuleEntry,mFileModule,fileId,mModulePublic,entryName,mModuleIndex,mFlags] if (!mModuleEntry(
                                mFileModule[fileId],mModulePublic[entryName],mModuleIndex[mFlags[10]])) {
                            [issue,fnLine,candidate,entryName] issue(fnLine[candidate],"module-entry",entryName);
                        }
                        [mMark] mMark("module:entry");
                        [mApplication,candidate] mApplication(candidate);
                    }
                }
                [eTop] var e = eTop[0];
                [fileId,fileCount,e,floorId] while (fileId<fileCount[0] && e>floorId) {
                    [mModuleClear,child,e,slot,target,evalValue,realText,realExpr] mModuleClear(
                        child[e*8,8],slot[e,1],target[e,1],evalValue[e,1],realText[e,1],realExpr[e,1]);
                    [mModuleRetire,eTop,floorId,op,e,val,loc,height,count,writeSite] e = mModuleRetire(
                        eTop,floorId,op[e,1],val[e,1],loc[e,1],height[e,1],count[e,1],writeSite[e,1]);
                }
                // All reachable bodies have been emitted and every body has
                // been verified. The next batch starts with empty local rows.
                [stTop] var line = stTop[0];
                [fileId,fileCount,line] while (fileId<fileCount[0] && line) {
                    [mClearFields,line,action,stLine,deps,lhs,rhs,yes,no,after] mClearFields(
                        action[line,1],stLine[line,1],deps[line,1],lhs[line,1],rhs[line,1],yes[line,1],no[line,1],after[line,1]);
                    [mRecords,line] mRecords[73736+line]=0;
                    [mClearFields,line,variable,varLine,varLo,varHi,extent,lengthName,lengthSlot,heapCells] mClearFields(
                        variable[line,1],varLine[line,1],varLo[line,1],varHi[line,1],extent[line,1],lengthName[line,1],lengthSlot[line,1],heapCells[line,1]);
                    [mClearFields,line,typed,varSlot,memOffset,invDeps,invExpr,rankDeps,rankExpr,scopeAt] mClearFields(
                        typed[line,1],varSlot[line,1],memOffset[line,1],invDeps[line,1],invExpr[line,1],rankDeps[line,1],rankExpr[line,1],scopeAt[line,1]);
                    [mClearFields,line,invLine,rankLine,statementAfter,lastStore,havocTag,loopKind,realVar,realTyped] mClearFields(
                        invLine[line,1],rankLine[line,1],statementAfter[line,1],lastStore[line,1],havocTag[line,1],loopKind[line,1],realVar[line,1],realTyped[line,1]);
                    [mPopStatement,stTop,line,realLow,realHigh,varUnit,indexUnit] line = mPopStatement(
                        stTop,realLow[line,1],realHigh[line,1],varUnit[line,1],indexUnit[line,1]);
                }
                [edgeTop] var linkId = edgeTop[0];
                [fileId,fileCount,linkId,edgeFloor] while (fileId<fileCount[0] && linkId>edgeFloor) {
                    [edge,linkId] var key = edge[linkId];
                    [rolling] if (rolling) { [mCatalogEdge,edgeIndex,key,edgeWindow] mCatalogEdge(edgeIndex[key,1],edgeWindow); }
                    [mPopEdge,edgeTop,edgeFloor,edge,linkId,seen,edgeIndex,key,edgeWindow] linkId = mPopEdge(
                        edgeTop,edgeFloor,edge[linkId,1],seen[linkId,1],edgeIndex[key,1],edgeWindow);
                }
                [last] prior = last;
                [fileId] fileId = fileId+1;
            }
        } else {
            [resolve,nf,remaining] remaining = resolve(0,nf[0],0,0,remaining,0);
        }
        // No unexamined suffix may remain, even with an empty final batch.
        [mProofRange,nf,scheduled,mProofProgress] if (!mProofRange(nf[0],nf[0],nf[0],scheduled[0],mProofProgress[0])) {
            [error] error("module-order");
        }
        [rolling] if (rolling) {
            [hitTotal,proofHits] hitTotal = hitTotal+proofHits[0];
            [proofHits] proofHits[0] = 0;
        }
        [rolling,batch,fileCount] if (rolling && batch<fileCount[0]) {
            // Clear all fields whose validity was tied to this window.
            // The manifest, tokens, proof stamps and image survive intact.
            [nf] var f = nf[0];
            [f] while (f) {
                [f,inputs] var p = f*8+inputs[f];
                [f,p] while (p>f*8) {
                    [p] p = p-1;
                    [parameterRow,p] var d = parameterRow(p);
                    [mClearFields,p,argLine,parameter,lower,upper,paramUnit,updateCount,mRecords,realTyped,d] mClearFields(
                        argLine[p,1],parameter[p,1],lower[p,1],upper[p,1],paramUnit[p,1],updateCount[p,1],mRecords[65536+p,1],realTyped[d,1]);
                    [mClearFields,d,varLo,varHi,varUnit,indexUnit,extent,realVar,realLow,realHigh] mClearFields(
                        varLo[d,1],varHi[d,1],varUnit[d,1],indexUnit[d,1],extent[d,1],realVar[d,1],realLow[d,1],realHigh[d,1]);
                    [lengthName,d] lengthName[d] = 0;
                    [lengthSlot,d] lengthSlot[d] = 0;
                    [lastStore,d] lastStore[d] = 0;
                }
                [f] var j = f*64;
                [j,f] while (j<f*64+64) {
                    [mClearFields,j,local] mClearFields(
                        local[j,1],local[j+1,1],local[j+2,1],local[j+3,1],local[j+4,1],local[j+5,1],local[j+6,1],local[j+7,1]);
                    [j] j = j+8;
                }
                [f,updateSize] var k = f*16+updateSize[f];
                [k,f] while (k>f*16) {
                    [k] k = k-1;
                    [updateParam,k] updateParam[k] = 0;
                    [updateIndex,k] updateIndex[k] = 0;
                    [updateValue,k] updateValue[k] = 0;
                    [updateLine,k] updateLine[k] = 0;
                }
                [f,nodeCount] var n = f*32+nodeCount[f];
                [n,f] while (n>f*32) {
                    [n] n = n-1;
                    [mClearFields,n,nodeName,nodeLine,nodeExpr,nodeDeps,nodeIdLine,order,wave,declaredUnit] mClearFields(
                        nodeName[n,1],nodeLine[n,1],nodeExpr[n,1],nodeDeps[n,1],nodeIdLine[n,1],order[n,1],wave[n,1],declaredUnit[n,1]);
                    [nodeUnit,n] nodeUnit[n] = 0;
                    [realNode,n] realNode[n] = 0;
                }
                [intentIndex,intentName,f] intentIndex[intentName[f]] = 0;
                [mClearFields,f,mLive,mLinkSlot,reached,mProofRank,interfaceMatch,exempt,mImportPeak,fnIndex,fnName] mClearFields(
                    mLive[f,1],mLinkSlot[f,1],reached[f,1],mProofRank[f,1],interfaceMatch[f,1],exempt[f,1],mImportPeak[f,1],fnIndex[fnName[f],1]);
                [mClearFields,f,fnName,fnLine,arity,uses,intentName,intentLine,spec,impl] mClearFields(
                    fnName[f,1],fnLine[f,1],arity[f,1],uses[f,1],intentName[f,1],intentLine[f,1],spec[f,1],impl[f,1]);
                [mClearFields,f,contract,wide,inputs,outLo,outHi,outUnit,pre,post] mClearFields(
                    contract[f,1],wide[f,1],inputs[f,1],outLo[f,1],outHi[f,1],outUnit[f,1],pre[f,1],post[f,1]);
                [mClearFields,f,realOutLow,realOutHigh,realUse,preLine,postLine,multiResult,nodeCount,body] mClearFields(
                    realOutLow[f,1],realOutHigh[f,1],realUse[f,1],preLine[f,1],postLine[f,1],multiResult[f,1],nodeCount[f,1],body[f,1]);
                [mClearFields,f,split,splitSlot,cut,splitLine,state,visitParent,schedule,orderedUse] mClearFields(
                    split[f,1],splitSlot[f,1],cut[f,1],splitLine[f,1],state[f,1],visitParent[f,1],schedule[f-1,1],orderedUse[f,1]);
                [mClearFields,f,paths,solution,cellsUsed,viewCells,updateSize,writeCount,peakCells,ownedText] mClearFields(
                    paths[f,1],solution[f,1],cellsUsed[f,1],viewCells[f,1],updateSize[f,1],writeCount[f,1],peakCells[f,1],ownedText[f,1]);
                [f] f = f-1;
            }
            [mLive] mLive[0] = 0;
            [ns] ns[0] = 0;
            [nf] nf[0] = 0;
            [mEventId] mEventId[0] = 0;
            [batch] batch = batch+1;
        } else { [] batch = 0; }
    }
    [rolling] if (rolling) {
        [mCatalog,mReportOrder] if (mReportOrder[0]!=mCatalog[0]) { [error] error("module-order"); }
        [mCatalog,pureCount] pureCount[0] = mCatalog[0];
        [proofHits,hitTotal] proofHits[0] = hitTotal;
    }
    [remaining] if (remaining) { [issue,root] issue(1,"enum-expression",root); }
    [seq] if (seq) {
        [eTop] var rawExpr = eTop[0];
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
        // Raw buffers still require a literal slice width. Never allow
        // the interned name to be interpreted as a literal by bindBuffers.
        [rawExpr,eTop] while (rawExpr<eTop[0]) {
            [rawExpr] rawExpr = rawExpr+1;
            [op,rawExpr,child] if (op[rawExpr]=="slice" && op[child[rawExpr*8+1]]!="num") {
                [issue,loc,rawExpr,val] issue(loc[rawExpr],"slice-length",val[rawExpr]);
            }
        }
        [checkProcs] checkProcs();
        [pureCount] var checkedFn = pureCount[0];
        [checkedFn] while (checkedFn) {
            [boundaryUse,checkedFn,arity] var pos = boundaryUse[checkedFn] ? arity[checkedFn] : 0;
            [pos] while (pos) {
                [pos] pos = pos-1;
                [lengthName,parameterRow,spec,checkedFn,pos] if (lengthName[parameterRow(spec[checkedFn]*8+pos)]) {
                    [issue,fnLine,checkedFn,fnName] issue(fnLine[checkedFn],"array-boundary",fnName[checkedFn]);
                }
            }
            [checkedFn] checkedFn = checkedFn-1;
        }
    }
    [seq] return seq;
}
