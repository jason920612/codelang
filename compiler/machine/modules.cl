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
intent EnumMember<i64>(first:1..65534, enumWidth:1..65534, ordinal:0..65533) -> 1..65534 {
    uses [EnumOrdinal];
    requires first+enumWidth<=65535 && ordinal<enumWidth;
    ensures result==first+ordinal && result<first+enumWidth;
}
proc mEnumMember implements EnumMember {
    [first,ordinal] var position = first+ordinal;
    [mEnumOrdinal,enumWidth,first,position,ordinal] assert mEnumOrdinal(enumWidth*65536+first,position)==ordinal;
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
intent ModuleSlot(total[1]:0..1024, slotCell[1]:0..1024, allMembers:0..1) -> -1..1024 {
    uses [];
    requires slotCell[0]<=1;
    updates total[0] = (allMembers==1 || slotCell[0]==1) && total[0]<1024 ? total[0]+1 : total[0];
    updates slotCell[0] = allMembers==0 && slotCell[0]==0 ? 0 : total[0]==1024 ? slotCell[0] : total[0]+1;
    ensures result == (allMembers==0 && slotCell[0]==0 ? 0 : total[0]==1024 ? -1 : total[0]+1);
}
proc mModuleSlot implements ModuleSlot {
    [allMembers,slotCell,total] var next = allMembers==0 && slotCell[0]==0 ? 0 : total[0]==1024 ? -1 : total[0]+1;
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
    requires before<last+1 && tag[0]<batch+1;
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
intent ModuleLinkId(localId:1..1408, assigned:0..4096) -> 1..4096 {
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
    requires opening!=closing && level<position[0]+1 && position[0]<stop;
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
// The width is 2*half or 2*half+1. Strict upper bounds include the
// last legal row without replaying the descent for each equality.
intent MatchBranch(path[3]:0..16383, left[1]:0..16383, right[1]:0..16383, half:1..4096) -> 0..1 {
    uses [];
    requires 2*half<path[2]+1 && path[2]<2*half+2 && path[1]<path[2] &&
        path[0]>0 && path[0]+2*half<16384 && path[0]+2*path[2]<16386;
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
    // Decide the pivot from the incoming ordinal, before the paths split.
    [rank,half] var pivot:0..1 = rank+1==half ? 1 : 0;
    [left,here] left[0] = here+1;
    [right,here,half] right[0] = here+2*half;
    [rank,half] if (rank<half) {
        [path,here] path[0] = here+1;
        [path,rank] path[1] = rank;
        [path,half] path[2] = half;
        // The next row after the left subtree starts the right subtree.
        [path,right] assert path[0]+2*path[2]-1==right[0];
    } else {
        [path,here,half] path[0] = here+2*half;
        [path,rank,half] path[1] = rank-half;
        [path,width,half] path[2] = width-half;
        // The right subtree ends at the parent's last row.
        [path,here,width] assert (path[0]-here)==2*(width-path[2]);
    }
    [path,half] assert path[2]>=half && path[2]<=half+1;
    [path] assert path[1]<path[2];
    [path,width] assert path[2]<width;
    [path,here] assert path[0]>here;
    [path,here,width] assert (path[0]-here)<=2*(width-path[2]);
    [pivot] return pivot;
}

// Every leaf has a proof obligation preserved by source and graph
// export. An assertion adds no runtime test.
intent MatchStatement(where[1]:0..129048577, edgesCell[1]:0..65535, kind[1]:0..65535,
    value[1]:0..262143, at:1..129048577, list:1..65535, tag:1..65535, predicate:1..262143) -> 0..0 {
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
    requires ch<0 || progress[1]<progress[0]+1 && progress[0]<bytes;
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
    // The reset path does not inherit either counter from the previous file.
    proof { split ch at 0; }
}

// The prefix contains only contracts. Retire nodes from the top down,
// keeping every contract root and all of its children at stable offsets.
intent ModuleRetire<i64>(topCell[1]:0..262143, floorId:0..262143,
        tagCell[1]:0..65535, payloadCell[1]:-9223372036854775808..9223372036854775807,
        locationCell[1]:0..129048577, levelCell[1]:-64..64,
        arityCell[1]:0..8, writeCell[1]:0..16383) -> 0..262142 {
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

intent ModuleClear<i64>(children[8]:0..262143,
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
intent EnumOrdinal<i64>(layout:65537..4294967295, position:0..65534) -> -1..65533 {
    uses [];
    requires layout%65536>=1 && layout%65536+layout/65536<=65535;
    ensures result==(position<layout%65536 || position>=layout%65536+layout/65536 ? -1 : position-layout%65536)
        && (result<0 || result<layout/65536 && layout%65536+result==position);
}
fn mEnumOrdinal implements EnumOrdinal {
    return [position,layout] = position<layout%65536 || position>=layout%65536+layout/65536 ? -1 : position-layout%65536;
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
intent GenericField<i64>(schema:1..65535, kind:0..196608, indirect:0..1,
        first:0..255, second:0..255, distinct:0..1, layout:0..17592186044415) -> 0..1 {
    uses [];
    ensures result==(layout>0 && kind==schema*3+1 && indirect==0 && distinct==1 &&
        first>=65 && first<=90 && second>=65 && second<=90 ? 1 : 0);
}
fn mGenericField implements GenericField {
    return [layout,schema,kind,indirect,first,second,distinct] = layout>0 && kind==schema*3+1 && indirect==0 && distinct==1 &&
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
intent GenericBefore(before:string, onCall:0..1) -> 0..3 {
    uses [];
    ensures result==(before=="." || before=="@" || before=="(" && onCall==1 ? 0 :
        before==":" || before=="->" ? 1 : before=="on" ? 2 : 3);
}
proc mGenericBefore implements GenericBefore {
    [before,onCall] if (before=="." || before=="@" || before=="(" && onCall==1) { [] return 0; }
    [before] if (before==":" || before=="->") { [] return 1; }
    [before] return before=="on" ? 2 : 3;
}
intent GenericAfter(nextWord:string, nextKind:0..7) -> 0..4 {
    uses [];
    ensures result==(nextWord=="{" ? (nextKind==4 ? 1 : 2) :
        nextWord=="(" ? 3 :
        nextKind==4 && (nextWord=="," || nextWord==")" || nextWord=="=") ? 4 : 0);
}
proc mGenericAfter implements GenericAfter {
    [nextWord] if (nextWord=="{") { [nextKind] return nextKind==4 ? 1 : 2; }
    [nextWord] if (nextWord=="(") { [] return 3; }
    [nextKind,nextWord] return nextKind==4 && (nextWord=="," || nextWord==")" || nextWord=="=") ? 4 : 0;
}
intent GenericToken<i64>(word:524288..67658620665855, element:1..65535, scalar:1..65535,
        leading:0..255, beforeCode:0..3, afterCode:0..4) -> -1..3 {
    uses [];
    ensures result==(word/65536%8!=1 || beforeCode==0 ? 0 :
        word%65536==element ? (beforeCode==1 || afterCode==1 || afterCode==2 || beforeCode==2 && afterCode==3 ? 1 : -1) :
        word%65536==scalar ? (beforeCode==1 && (afterCode==1 || afterCode==4) ? 2 : -1) :
        leading==95 ? 3 : 0);
}
proc mGenericToken implements GenericToken {
    [word,beforeCode] if (word/65536%8!=1 || beforeCode==0) { [] return 0; }
    [word,element] if (word%65536==element) { [beforeCode,afterCode] return beforeCode==1 || afterCode==1 || afterCode==2 || beforeCode==2 && afterCode==3 ? 1 : -1; }
    [word,scalar] if (word%65536==scalar) { [beforeCode,afterCode] return beforeCode==1 && (afterCode==1 || afterCode==4) ? 2 : -1; }
    [leading] return leading==95 ? 3 : 0;
}

// Contextual keywords also remain valid identifiers inside expressions.
intent RecordReturnSite<i64>(form:0..1, prevWord:524288..67658620665855,
        word:524288..67658620665855, retWord:1..65535, closeWord:1..65535,
        openWord:1..65535, semiWord:1..65535) -> 0..1 {
    uses [TokenKind,TokenText];
    ensures result==((word/65536)%8==1 && word%65536==retWord &&
        (form==1 ? prevWord%65536==closeWord :
            prevWord%65536==openWord || prevWord%65536==semiWord) ? 1 : 0);
}
fn mRecordReturnSite implements RecordReturnSite {
    return [tokenKind,word,tokenText,retWord,form,prevWord,closeWord,openWord,semiWord] =
        tokenKind(word)==1 && tokenText(word)==retWord &&
        (form==1 ? tokenText(prevWord)==closeWord :
            tokenText(prevWord)==openWord || tokenText(prevWord)==semiWord) ? 1 : 0;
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
intent RecordMapSignature<i64>(fieldKind:0..196608, inUnit:0..65535, inReal:0..2,
        outUnitId:0..65535, outReal:-9223372036854775808..9223372036854775807, sizeHint:0..8) -> 0..1 {
    uses [RecordMapKind];
    ensures result==(fieldKind>0 && sizeHint>0 &&
        fieldKind==1+inUnit*3+inReal &&
        fieldKind==1+outUnitId*3+(outReal<0 ? 2 : outReal!=0 ? 1 : 0) ? 1 : 0);
}
proc mRecordMapSignature implements RecordMapSignature {
    [mRecordMapKind,inUnit,inReal] var first = mRecordMapKind(inUnit,inReal,0);
    [mRecordMapKind,outUnitId,outReal] var output = mRecordMapKind(outUnitId,outReal<0 ? 2 : outReal!=0 ? 1 : 0,0);
    [sizeHint,first,fieldKind,output] return sizeHint>0 && first==fieldKind && output==fieldKind && fieldKind>0 ? 1 : 0;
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
intent RecordForm<i64>(words[4]:524288..67658620665855, permit:0..2,
        dot:1..65535, colon:1..65535, left:1..65535, right:1..65535) -> 0..3 {
    uses [];
    ensures result==(permit==0 || words[0]/65536%8!=1 || words[1]/65536%8!=4 || words[2]/65536%8!=1 ? 0 :
        words[1]%65536==dot ? 1 : permit!=2 ? 0 : words[1]%65536==colon ? 2 :
        words[1]%65536==left && words[3]/65536%8==4 && (words[3]%65536==right || words[3]%65536==dot) ? 3 : 0);
}
fn mRecordForm implements RecordForm {
    return [permit,words,dot,colon,left,right] = permit==0 || words[0]/65536%8!=1 || words[1]/65536%8!=4 || words[2]/65536%8!=1 ? 0 :
        words[1]%65536==dot ? 1 : permit!=2 ? 0 : words[1]%65536==colon ? 2 :
        words[1]%65536==left && words[3]/65536%8==4 && (words[3]%65536==right || words[3]%65536==dot) ? 3 : 0;
    // A disabled record context never inspects the token window.
    proof { split permit at 1; }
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

intent RecordArgument<i64>(formal:0..1048575, actual:-68719476735..17592186044415) -> -1..65535 {
    uses [];
    ensures result==(formal==0 ? (actual<0 ? -1 : 0) :
        actual>=0 || (-actual)/65536!=formal ? -1 : (-actual)%65536);
}
fn mRecordArgument implements RecordArgument {
    return [formal,actual] = formal==0 ? (actual<0 ? -1 : 0) :
        actual>=0 || (-actual)/65536!=formal ? -1 : (-actual)%65536;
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

intent VariantAccess(ctx:-65536..45087, position:8..11271,
        marker:0..28168, direct:0..1) -> 0..1 {
    uses [];
    ensures result==(ctx==0 || ctx== -1 || ctx< -1 && direct==1 && marker==position ? 1 : 0);
}
fn mVariantAccess implements VariantAccess {
    return [ctx,direct,marker,position] = ctx==0 || ctx== -1 ||
        ctx< -1 && direct==1 && position==marker ? 1 : 0;
}

intent VariantLocal(nameCell[1]:0..65535, lineCell[1]:0..129048577, typeCell[1]:0..1,
        mark[1]:0..28168, path:1..65535, at:1..129048577, position:8..11271) -> 0..0 {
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
intent FileEventInputs<i64>(names[2]:0..65535, units[2]:0..65535, reals[2]:0..2,
        mins[2]:-9223372036854775808..9223372036854775807,
        maxs[2]:-9223372036854775808..9223372036854775807,
        policy[14]:-9223372036854775808..9223372036854775807,
        plain:0..2, lastWidth:0..1024) -> -1..1 {
    uses [];
    ensures result==(plain==0 || names[0]!=policy[2] || units[0]!=0 || reals[0]!=0 ||
        policy[11]<=0 || policy[11]>1024 || mins[0]!=0 || maxs[0]!=255 ? 0 :
        names[1]==policy[4] && units[1]==0 && reals[1]==0 && lastWidth==0 &&
        mins[1]== -4*plain && maxs[1]==policy[11] ? 1 : -1);
}
proc mFileEventInputs implements FileEventInputs {
    [plain,names,policy,units,reals,mins,maxs] if (plain==0 || names[0]!=policy[2] || units[0]!=0 || reals[0]!=0 ||
        policy[11]<=0 || policy[11]>1024 || mins[0]!=0 || maxs[0]!=255) { [] return 0; }
    [names,policy,units,reals,lastWidth,mins,plain,maxs] return
        names[1]==policy[4] && units[1]==0 && reals[1]==0 && lastWidth==0 &&
        mins[1]== -4*plain && maxs[1]==policy[11] ? 1 : -1;
    proof { split plain at 1; }
}

// The fresh-file sink acknowledges progress on the preceding block.
// Neither this count nor the source block belongs to persistent state.
intent FileEventOutput<i64>(scalar:0..1,integerResult:0..1,outputLimit:0..1024,
        lowAck:-9223372036854775808..9223372036854775807,highAck:-9223372036854775808..9223372036854775807,
        minResult:-9223372036854775808..9223372036854775807,maxResult:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result==(scalar==1 && integerResult==1 && outputLimit>0 && lowAck==0 &&
        highAck==outputLimit && minResult>= -8 && maxResult<=outputLimit && minResult<=maxResult ? 1 : 0);
}
proc mFileEventOutput implements FileEventOutput {
    [scalar,integerResult,outputLimit,lowAck,highAck] if (scalar==0 || integerResult==0 || outputLimit==0 || lowAck!=0 || highAck!=outputLimit) { [] return 0; }
    [minResult,maxResult,outputLimit] return minResult>= -8 && minResult<=maxResult && maxResult<=outputLimit ? 1 : 0;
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

intent EventBinding(candidate:0..1408, sameEntry:0..1, visible:0..1,
                    startup:-1..8, sameInput:0..1) -> -3..1408 {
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
intent EventGuard(callee:1..1408, handler:0..1408, predicate:0..262143,
                  phase:0..2) -> 0..262143 {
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
intent EventReservation<i64>(view:0..11271, length:0..7,
        policy[14]:-9223372036854775808..9223372036854775807,
        lenName:0..65535, loVal:-9223372036854775808..9223372036854775807,
        hiVal:-9223372036854775808..9223372036854775807,
        reqReal:0..2, unitOk:0..1) -> 0..7 {
    uses [];
    ensures result==(view>=8 && length<view%8 && view%8<policy[5] &&
        lenName==policy[7] && loVal<=0 && hiVal>=0 && policy[4]==0 &&
        reqReal==0 && policy[8]==policy[2] && unitOk==1 ? view%8 : 0);
}
proc mEventReservation implements EventReservation {
    [view,length,policy] if (view<8 || length>=view%8 || view%8>=policy[5]) { [] return 0; }
    [lenName,policy,loVal,hiVal,reqReal,unitOk,view] return
        lenName==policy[7] && loVal<=0 && hiVal>=0 && policy[4]==0 &&
        reqReal==0 && policy[8]==policy[2] && unitOk==1 ? view%8 : 0;
}

// Map a diagnostic code to its key: 0=match, 1=module definition, 2=module access.
intent MatchError(code:-3..-1, kind:0..2) -> string {
    uses [];
    ensures result==(kind==0 ? (code== -1 ? "match-gap" : code== -2 ? "match-overlap" : "match-range") :
        kind==1 ? (code== -2 ? "split-module-definition" : "wrong-export-owner") :
        (code== -2 ? "private-function" : "missing-import"));
}
fn mMatchError implements MatchError {
    return [kind,code] = kind==0 ? (code== -1 ? "match-gap" : code== -2 ? "match-overlap" : "match-range") :
        kind==1 ? (code== -2 ? "split-module-definition" : "wrong-export-owner") :
        (code== -2 ? "private-function" : "missing-import");
}

// Check whether match arm parsing ended early or with an unexpected token.
intent MatchStop(ordinal:0..8192, arms:1..8192, word:string) -> 0..1 {
    uses [];
    ensures result==(ordinal!=arms || word!="}" && word!="proof" ? 1 : 0);
}
fn mMatchStop implements MatchStop {
    return [ordinal,arms,word] = ordinal!=arms || word!="}" && word!="proof" ? 1 : 0;
}

// Check whether the next token begins the end of match arms (`}` or `proof {`).
intent MatchAbsent(word:string, nextWord:0..65535, openBrace:1..65535) -> 0..1 {
    uses [];
    ensures result==(word=="}" || word=="proof" && nextWord==openBrace ? 1 : 0);
}
fn mMatchAbsent implements MatchAbsent {
    return [word,nextWord,openBrace] = word=="}" || word=="proof" && nextWord==openBrace ? 1 : 0;
}

// Reject calls to diverges; from non-diverges or effectful from pure contexts.
intent ResolveCallErr(divCallee:0..1, divCaller:0..1, ge:0..65535, ef:0..65535) -> string {
    uses [];
    ensures result==(divCallee==1 && divCaller==0 ? "diverges-context" : ge!=0 && ef==0 ? "effect-context" : "");
}
fn mResolveCallErr implements ResolveCallErr {
    return [divCallee,divCaller,ge,ef] = divCallee==1 && divCaller==0 ? "diverges-context" : ge!=0 && ef==0 ? "effect-context" : "";
}

// A stronger capacity preserves a lower bound on the capacity.
// Other occurrences are rejected, including any reference to a
// replaced mapping. An unrelated predicate is unchanged by growth.
intent EventGrowthReference(view:0..7, length:0..7, mark:1..7,
        comparison:string, first:1..262143, rightChild:0..262143) -> 0..1 {
    uses [];
    ensures result==(view==0 || mark-1!=view && (mark-1!=length ||
        first==rightChild && (comparison=="<" || comparison=="<=")) ? 1 : 0);
}
fn mEventGrowthReference implements EventGrowthReference {
    return [view,mark,length,first,rightChild,comparison] = view==0 || mark-1!=view && (mark-1!=length ||
        first==rightChild && (comparison=="<" || comparison=="<=")) ? 1 : 0;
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

buffer mEventPolicy[14]: -1..2147483647;
buffer mModuleName[1025]: 0..65535;
buffer mFileModule[1025]: 0..1024;
buffer mLinkSlot[1409]: 0..4096;
buffer mRecords[93192]: -9223372036854775808..9223372036854775807;
buffer mEventId[1]: 0..1408;

buffer mSourceWindow[2];
// Manifest line, handler name, input name and dependency list.
// Source row, handler, line parameter, invariant list, optional status
// parameter and the exclusive end of the persistent argument prefix.
// Optional reservation: view, capacity, request and resolved view slot.
// File input flag, block size and optional output progress parameter.
// A named, host-provided read callback is mutually exclusive with file/stdin.

// These tables describe only the manifest. The ordinary tokenizer,
// verifier and emitter see dense file numbers for selected members.
buffer mModuleIndex[65536];
buffer mModulePathOwner[65536];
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
buffer mLive[1409];
buffer mImportPeak[1409];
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
// 76808+i stores +(type*65536+root) on the first local leaf and
// its negative on later leaves. Copy assignments use type*65536.

buffer mBodyStart[4097];
buffer mBodyEnd[4097];
buffer mBodyForm[4097];
buffer mMatchPath[3];

// Bind exactly the interval (prior,last]. The first pass has registered
// all names. Resume any bodies deferred by match or separate builds.
// All three representations share the same checks and dependency order.
unverified proc resolve(prior,last,separate,floorId,remaining,importedEnd) uses [mResolveCallErr,divergesFn,state,scheduled,sharedLenBad,reservedLocal,effectHeaderCheck,matchBadSelector,hasString4,mMatchStop,mMatchAbsent,mMatchError,effectList,wide,bufIndex,builtin,builtinNames,intentName,mRecordReturnSite,mRecordSymbol,mRecordMapName,tokenPosition,mRecordReturnPrefix,outUnit,byte,part,len,mVariantConsumer,mVariantArgument,mVariantName,mVariantMember,mVariantLocal,mRecordKey,storeRow,variable,varLine,typed,storeBounds,varLo,varHi,varUnit,mEventReservation,mEventGrowthReference,writeTarget,lengthName,lengthSlot,mImportPeak,mCatalogPeak,schedule,mLive,mLinkId,mCatalogName,cellsUsed,peakCells,realVar,mRecords,mRecordArgument,eTop,mEnumConstant,mEnumEndpoint,target,tokenText,nextToken,mEnumIndex,mEnumOrdinal,capture,put,num,finish,edges,paramUnit,lower,upper,peek,mMatchInterval,mMatchSpace,mMatchBegin,mMatchPath,mMatchBranch,no,make,readOperands,mMatchStatement,stLine,deps,rhs,yes,mEventId,mEventPolicy,mEventReference,parameter,op,count,child,val,slot,loc,stTop,mBodyStart,mModuleResume,mBodyEnd,mBodyForm,nodeCount,cursor,currentToken,tokens,body,graphBlock,error,readFn,readWord,need,splitLine,row,split,cut,integer,markStatement,statementAfter,after,action,currentFn,spec,arity,nodeName,fnIndex,issue,nodeIdLine,addLocal,local,nameSlots,indexLocal,declSlot,viewSlot,extent,splitSlot,localIndex,pre,bindName,intentLine,bindUpdate,post,mentions,height,bindFlow,fnLine,fnName,visit,wave,nodeLine,has,uses,mSourcePages,mSourceOwner,mFileModule,mModuleDefinition,mModuleLeft,mModulePublic,edge,impl,seen,mModuleAccess,mModuleUse,mModuleImports,checkUnits,ownedText,sortFn,verify] {
    [separate,stTop] var earlier = separate ? stTop[0] : 0;
    [prior] var f = prior+1;
    [f,last] while (f<=last) {
        [mLinkId,f,mLive] var object = mLinkId(f,mLive[f]);
        [fnName,f] var fn = fnName[f];
        [fnLine,f] var fl = fnLine[f];
        [mBodyForm,object] var mbf = mBodyForm[object];
        [] var variant=0;
        [] var payload=0;
        [mRecords] if (mRecords["@variant"]) {
            [spec,f] var s0 = spec[f];
            [outUnit,s0] var output=outUnit[s0];
            [output,byte] if (output && byte(output,0)==64) {
                [mRecords,mVariantMember,fn,part,output,len] mRecords[mVariantMember(fn,"$")]=part(output,9,len(output)-9);
            }
            [s0] var pos=s0*8;
            [pos,s0,arity,f] while (pos<s0*8+arity[f]) {
                [mRecords,pos] var shape=mRecords[65536+pos];
                [shape,mRecords,mVariantName] if (shape%16==1 && mRecords[mVariantName(shape/16)]) {
                    [variant,mbf,issue,fl,fn] if ((variant || mbf<2) && issue(fl,"variant-match",fn)) {}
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
            [mBodyEnd,object] var mbe = mBodyEnd[object];
            [mRecords,mRecordSymbol,fn] var root=mRecords["@result"] ? mRecords[mRecordSymbol(fn,"@whole",0)] : 0;
            [root] if (root) {
                [mRecords,mRecordMapName,fn] var leaf=mRecords[mRecordMapName(fn)]%65536;
                [mbf,issue,fl,fn] if (mbf>=2 && issue(fl,"record-result-context",fn)) {}
                [pos] var scan=pos;
                [pos] var dest=pos;
                [scan,mbe] while (scan<mbe) {
                    [tokens,scan] var word=tokens[scan];
                    [tokens,dest,word] tokens[dest]=word;
                    [dest] dest=dest+1;
                    [scan] scan=scan+1;
                    [scan,pos,mRecordReturnSite,mbf,tokens,word] if (scan>pos+1 &&
                            mRecordReturnSite(mbf,tokens[scan-2],word,"return","]","{",";")) {
                        [mbf] if (!mbf) {
                            [scan,mbe,tokenText,tokens] while (scan<mbe && tokenText(tokens[scan])!="=") {
                                [tokens,dest,scan] tokens[dest]=tokens[scan];
                                [dest] dest=dest+1;
                                [scan] scan=scan+1;
                            }
                            [scan,mbe] if (scan>=mbe) { [error] error("record-return"); }
                        }
                        [scan,mbe,mRecordReturnPrefix,tokens,root,leaf,issue,tokenPosition,word] if ((scan+4>=mbe ||
                                !mRecordReturnPrefix(tokens[scan,4],root,"with",leaf,"=")) &&
                                issue(tokenPosition(word),"record-return",leaf)) {}
                        [scan] scan=scan+4;
                    }
                }
                [dest,tokens,mbe] tokens[dest]=tokens[mbe];
                [mBodyEnd,object,dest] mBodyEnd[object]=dest;
                [dest] mbe=dest;
            }
            [mModuleResume,pos,mbe,mbf,f,nodeCount,cursor,currentToken,tokens] var block =
                mModuleResume(pos,mbe,mbf,nodeCount[f,1],cursor,currentToken,tokens[pos]);
            [block] if (block>=2) {
                [need] need("{");
                [edges] var selection = edges();
                [edge,selection] var selector = edge[selection];
                [selector,edge,selection,error] if ((!selector || edge[selection+1]) && error("match-selector")) {}
                [spec,f] var argId = spec[f]*8;
                [argId,arity,f] var limitId = argId+arity[f];
                [argId,limitId,parameter,selector] while (argId<limitId && parameter[argId]!=selector) { [argId] argId = argId+1; }
                [row,currentToken] var mat = row(currentToken);
                [paramUnit,argId] var tag = paramUnit[argId];
                [matchBadSelector,argId,limitId,tag,extent,realVar,issue,mat,selector] if (matchBadSelector(argId,limitId,tag,"$string",extent[16384+argId],realVar[16384+argId]) && issue(mat,"match-selector",selector)) {}
                [mEnumIndex,tag] var domain = mEnumIndex[tag];
                [domain] var members = domain%65536;
                [lower,argId] var expected = lower[argId];
                [] var values=0;
                [variant] if (variant) {
                    [argId,payload,issue,mat,selector,need] if ((argId+1!=payload && issue(mat,"variant-match",selector)) || need("payload")) {}
                    [edges] values=edges();
                    [edge,values,parameter,payload,issue,mat] if ((edge[values]!=parameter[payload] || edge[values+1]) &&
                        issue(mat,"variant-payload",parameter[payload])) {}
                }
                [mMatchSpace,stTop,body,f,block] var arms = mMatchSpace(stTop,body[f,1],block-2);
                [arms,error] if (arms<0 && error("limit")) {}
                [] var ordinal = 0;
                [] var more = 1;
                [more] while (more) {
                    [row,currentToken] var at = row(currentToken);
                    [mMatchAbsent,peek,currentToken,tokenText,tokens,nextToken,cursor] var absent =
                        mMatchAbsent(peek(currentToken,"$string"),tokenText(tokens[nextToken(cursor,currentToken)]),"{");
                    [] var start = 0;
                    [] var stop = 0;
                    [absent] var labels = !absent;
                    [labels] while (labels) {
                        [domain] if (domain) {
                            [readWord] var member = readWord(-2);
                            [readWord] if (readWord(".")) {
                                [member,tag,issue,at] if (member!=tag && issue(at,"match-domain",member)) {}
                                [readWord] member = readWord(-2);
                            }
                            [mEnumOrdinal,domain,has,members,member,at] stop =
                                mEnumOrdinal(domain,has(members,member,at,-1,1));
                            [stop,issue,at,member] if (stop<0 && issue(at,"match-member",member)) {}
                        } else {
                            [integer] stop = integer(2);
                        }
                        [labels] if (labels==1) {
                            [stop] start = stop;
                            [readWord] labels = readWord("..") ? 2 : 0;
                        } else { [] labels = 0; }
                        [variant,labels,issue,at,selector] if (variant && labels && issue(at,"variant-range",selector)) {}
                    }
                    [absent,mMatchInterval,expected,start,stop,lower,upper,argId] more = absent ? -1 :
                        mMatchInterval(expected,start,stop,lower[argId],upper[argId]);
                    [more,capture,put,selector,domain,edge,members,expected,num,issue,at,mMatchError,finish] if (more<0 && (
                            capture() || put(selector) || put(" expected ") ||
                            (domain ? put(edge[members+expected]) : num(expected)) ||
                            issue(at,mMatchError(more,0),finish()))) {}
                    [ordinal,arms,error] if (ordinal>=arms && error("match-extra")) {}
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
                            [make,stop,at] var pivotExpr = make("num",stop,at,0,0);
                            [mEnumEndpoint,target,pivotExpr,tag,domain,stop] mEnumEndpoint(target[pivotExpr,1],tag,domain,stop);
                            [mMatchStatement,stLine,statement,deps,action,rhs,at,selection,readOperands,keyExpr,pivotExpr] mMatchStatement(
                                stLine[statement,1],deps[statement,1],action[statement,1],rhs[statement,1],at,selection,"if",
                                readOperands("<=",-keyExpr,at,pivotExpr,0,0));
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
                        [readOperands,predicate,at,ref,endpoint] predicate = readOperands("&&",-predicate,at,readOperands("<=",-ref,at,endpoint,0,0),0,0);
                    }
                    [mMatchStatement,stLine,statement,deps,action,rhs,at,selection,predicate] mMatchStatement(
                        stLine[statement,1],deps[statement,1],action[statement,1],rhs[statement,1],at,selection,"assert",predicate);
                    [variant] if (variant) {
                        [edge,members,start] var label=edge[members+start];
                        [mRecordKey,mRecords,selector,label] var path=mRecordKey(mRecords[selector],label);
                        [path] if (path) { [path,mRecordKey,mRecords,mVariantMember,variant,label] path = mRecordKey(path,mRecords[mVariantMember(variant,label)]); }
                        [path,issue,at,selector] if (!path && issue(at,"record-field-limit",selector)) {}
                        [storeRow,stTop] var binding=storeRow(stTop,16383);
                        [binding,error] if (!binding && error("limit")) {}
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
                    [arm,issue,at,selector] if (!arm && issue(at,"match-empty",selector)) {}
                    [nesting] if (!nesting) { [need] need("}"); }
                    [after,statement,arm] after[statement] = arm;
                    [ordinal] ordinal = ordinal+1;
                    [more] if (more) { [stop] expected = stop+1; }
                }
                [mMatchStop,ordinal,arms,peek,currentToken,error] if (mMatchStop(ordinal,arms,peek(currentToken,"$string")) && error("match-extra")) {}
            } else {
                [block] if (block) {
                    [body,f,graphBlock] body[f] = graphBlock(0,1);
                    [body,f,error] if (!body[f] && error("missing-return")) {}
                } else {
                    [readFn,f] readFn(f,0);
                }
            }
            [readWord] if (readWord("proof")) {
                [need] if (need("{") || need("split")) {}
                [splitLine,f,row,currentToken] splitLine[f] = row(currentToken);
                [split,f,readWord] split[f] = readWord(-2);
                [cut,f,need,integer] cut[f] = need("at") ? 0 : integer(2);
                [need] if (need(";") || need("}")) {}
            }
            [need,cursor,mbe,error] if (need("}") || (cursor[0]!=mbe && error("module-body"))) {}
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
                [count,literal,issue,loc,val] if (count[literal] && issue(loc[literal],"enum-expression",val[literal])) {}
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
                [val,callId] var cn = val[callId];
                [spec,fnIndex,cn] var c8 = spec[fnIndex[cn]]*8;
                [c8] var cBase = 65536+c8;
                [] var j = 0;
                [j,count,callId] while (j<count[callId]) {
                    [child,callId,j] var input = child[callId*8+j];
                    [op,input] var ik = op[input];
                    [loc,input] var li = loc[input];
                    [ik,target,input] if (ik=="/" && target[input]) {
                        [mVariantConsumer,mRecords,cBase,target,input,arity,fnIndex,cn,issue,li] if (!mVariantConsumer(
                                mRecords[cBase,2],target[input],arity[fnIndex[cn]]) &&
                                issue(li,"variant-handler",cn)) {}
                        [] j=2;
                    } else {
                        [ik] if (ik=="case") {
                            [c8,j] var pos=c8+j;
                            [mEnumIndex,paramUnit,pos] var domain=mEnumIndex[paramUnit[pos]];
                            [mVariantArgument,op,input,val,target,mRecords,cBase,j,paramUnit,pos,domain,mEnumOrdinal,has,li] var accepted=mVariantArgument(
                                    op[input,1],val[input,1],target[input,1],mRecords[cBase+j,2],paramUnit[pos],
                                    domain>0 ? mEnumOrdinal(domain,has(domain%65536,val[input],li,-1,1)) : -1,"num");
                            [accepted,issue,li,cn] if (!accepted && issue(li,"variant-argument",cn)) {}
                            [j] j=j+2;
                        } else {
                            [mRecordArgument,mRecords,cBase,j,ik,val,input] var key = mRecordArgument(
                                mRecords[cBase+j],ik=="id" ? mRecords[val[input]] : 0);
                            [key,issue,li,cn] if (key<0 && issue(li,"record-argument",cn)) {}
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
            statementAfter[point,1],point,after[point],statementAfter[after[point]],action[point]);
        [point] point = point-1;
    }
    // Rebind the imported contracts in the same local coordinate space.
    // No provider body or transitive dependency is materialized.
    [last] var tail = last;
    [prior,mLive] f = mLive[0] ? 1 : prior+1;
    [f,last] while (f<=last) {
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        [s] var s8 = s*8;
        [f] var f64 = f*64;
        [f] var f32 = f*32;
        [nodeCount,f] var ncf = nodeCount[f];
        [arity,f] var ar = arity[f];
        [fnLine,f] var fl = fnLine[f];
        [intentLine,s] var il = intentLine[s];
        [pre,s] var pr = pre[s];
        [body,f] var bf = body[f];
        [fnName,f] var fn = fnName[f];
        // Parameters and any prelinked lets need fresh index hints.
        // Deferred lets are added in declaration order before binding.
        [] var j = 0;
        [separate,mBodyStart,f] var def = separate || mBodyStart[f];
        [j,ar,ncf] while (j<ar+ncf-1) {
            [j,ar,def] if (j>=ar && def) {
                [f32,j,ar] var rowId = f32+j-ar;
                [nodeName,rowId] var name = nodeName[rowId];
                [reservedLocal,name,fnIndex,mCatalogName,issue,nodeIdLine,rowId] if (reservedLocal(name,"result",fnIndex[name],mCatalogName[name]) && issue(nodeIdLine[rowId],"reserved",name)) {}
                [addLocal,local,f64,j,name,nameSlots] j = addLocal(local[f64,64],j,name,nameSlots[name/2,1]);
                [j,issue,nodeIdLine,rowId,name] if (!j && issue(nodeIdLine[rowId],"duplicate",name)) {}
            } else {
                [local,f64,j] var key = local[f64+j];
                [indexLocal,nameSlots,key,j] indexLocal(nameSlots[key/2,1],key,j);
                [j,ar] if (j<ar) {
                    [declSlot,j,viewSlot,s,s8,extent] declSlot[j] = viewSlot(s,j,extent[16384+s8+j]);
                }
                [j] j = j+1;
            }
        }
        [def] if (def) { [local,f64,j] local[f64+j] = "result"; }
        // The proof and its dependency report refer to the same parameter.
        [split,f] if (split[f]) {
            [splitSlot,f,localIndex,local,f64,ar,split,nameSlots] splitSlot[f] = localIndex(local[f64,64],ar,split[f],nameSlots[split[f]/2]);
        }
        [pr,bindName,f,issue,il] if (pr && !bindName(pr,f,0,0) && issue(il,"type","requires")) {}
        [mEventId,f] if (mEventId[0]==f) {
            [] var sizeSlot=0;
            [mEventPolicy] if (mEventPolicy[6]) {
                [writeTarget,parameter,s8,s,mEventPolicy] var outputPos=writeTarget(parameter[s8,8],s,mEventPolicy[6]);
                [s8,mEventPolicy] var requestPos=s8+mEventPolicy[5];
                [lengthSlot,outputPos] sizeSlot=lengthSlot[16384+outputPos];
                [mEventPolicy,mEventReservation,outputPos,sizeSlot,lengthName,lower,upper,realVar,requestPos,paramUnit,s8] mEventPolicy[9]=
                    mEventReservation(outputPos,sizeSlot,mEventPolicy[0,14],lengthName[16384+outputPos],
                        lower[outputPos],upper[outputPos],realVar[16384+requestPos],paramUnit[requestPos]==paramUnit[s8+sizeSlot]);
                [mEventPolicy,issue] if (!mEventPolicy[9] && issue(mEventPolicy[0],"event-reserve",mEventPolicy[6])) {}
                // Never change the bound of a second mapping.
                [s8] var otherPos=s8;
                [otherPos,requestPos] while (otherPos<requestPos) {
                    [sharedLenBad,otherPos,outputPos,lengthName,mEventPolicy,issue,parameter] if (sharedLenBad(otherPos,outputPos,lengthName[16384+otherPos],mEventPolicy[7]) && issue(mEventPolicy[0],"event-shared-length",parameter[otherPos])) {}
                    [otherPos] otherPos=otherPos+1;
                }
            }
            // Each source expression is a contiguous postorder tree.
            // Start at its leftmost leaf, including nested index and
            // slice operands. Check the list even on a proof cache hit.
            [pr] var first = pr;
            [first,count] while (first && count[first]) { [first,child] first = child[first*8]; }
            [first,pr] while (first && first<=pr) {
                [mEventReference,op,first,slot,mEventPolicy] var mark = mEventReference(op[first],slot[first],mEventPolicy[5]);
                [mark,mEventGrowthReference,mEventPolicy,sizeSlot,op,pr,first,child,issue,loc,val,has,parameter,s8] if (mark && (
                        mark<0 ? issue(loc[first],"event-input-invariant",val[first]) :
                        (!mEventGrowthReference(mEventPolicy[9],sizeSlot,mark,op[pr],first,child[pr*8+1]) && issue(loc[first],"event-growth-invariant",val[first])) ||
                        has(mEventPolicy[3],parameter[s8+mark-1],loc[first],mark,0))) {}
                [first] first = first+1;
            }
            [has,mEventPolicy] has(mEventPolicy[3],0,mEventPolicy[0],0,0);
        }
        [bindUpdate,f,s,bindName,post,mentions,height,issue,il] if (bindUpdate(f,s) || ((!bindName(post[s],f,-1,0) || !mentions(height[post[s]])) && issue(il,"contract","ensures"))) {}
        [f,mLive] if (f>mLive[0]) {
            [bf] if (bf) {
                [bindFlow,f,bf,ar,issue,fl,fn] if (!bindFlow(f,bf,ar,0,0,0) && issue(fl,"missing-return",fn)) {}
            } else {
                [visit,f,f32,ncf] visit(f,f32+ncf-1,0);
                [] var i = 0;
                [i,ncf] while (i<ncf) {
                    [f32,i] var n = f32+i;
                    [wave,n,issue,nodeLine,nodeName] if (!wave[n] && issue(nodeLine[n],"dead-node",nodeName[n])) {}
                    [i] i = i+1;
                }
            }
            [has,uses,s,il] has(uses[s],0,il,0,1);
            [effectList,s] var ef = effectList[s];
            [divergesFn,s] var dv = divergesFn[s];
            [ef,dv] if (ef || dv) {
                [effectHeaderCheck,bf,wide,s,outUnit,hasString4,paramUnit,s8,ef] var eErr = effectHeaderCheck(bf,wide[s],outUnit[s],"$string",hasString4(paramUnit[s8,8],"$string"),ef);
                [eErr,issue,il,intentName,s] if (eErr && issue(il,eErr,intentName[s])) {}
                [dv] if (dv) {
                    [state,f] state[f] = -1;
                    [tail] tail = tail-1;
                    [schedule,tail,f] schedule[tail] = f;
                }
                [ef] var ed = ef;
                [edge,ed] while (edge[ed]) {
                    [edge,ed] var ek = edge[ed];
                    [bufIndex,ek,builtinNames,builtin,len,issue,il] if (!bufIndex[ek] && (!builtinNames[0] || builtin(ek,len(ek),builtinNames)<0) && issue(il,"unknown-effect",ek)) {}
                    [ed] ed = ed+1;
                }
            }
            // Validate the current manifest before visiting a provider.
            [mFileModule,mSourceOwner,fl,mSourcePages] var owner = mFileModule[mSourceOwner(fl,mSourcePages[fl/32768])];
            [owner] if (owner) {
                [mModuleDefinition,mModuleLeft,owner,mFileModule,mSourceOwner,il,mSourcePages,mModulePublic,fn] var valid =
                    mModuleDefinition(mModuleLeft[owner,1],owner,mFileModule[mSourceOwner(il,mSourcePages[il/32768])],mModulePublic[fn]);
                [valid,issue,fl,mMatchError,fn] if (valid<0 && issue(fl,mMatchError(valid,1),fn)) {}
            }
            [uses,s] var d = uses[s];
            [edge,d] while (edge[d]) {
                [impl,seen,d] var g = impl[seen[d]];
                [owner] if (owner) {
                    [mFileModule,mSourceOwner,fnLine,g,mSourcePages] var provider = mFileModule[mSourceOwner(fnLine[g],mSourcePages[fnLine[g]/32768])];
                    [owner] var mark = (owner-1)*64;
                    [mModuleImports,mark,provider] while (mModuleImports[mark] && mModuleImports[mark]!=provider) { [mark] mark = mark+1; }
                    [mModuleAccess,mModuleUse,mark,owner,provider,mModulePublic,fnName,g] var access =
                        mModuleAccess(mModuleUse[mark,1],owner,provider,mModulePublic[fnName[g]]);
                    [access,issue,fl,mMatchError,fnName,g] if (access<0 && issue(fl,mMatchError(access,2),fnName[g])) {}
                }
                [effectList,spec,g] var ge = effectList[spec[g]];
                [mResolveCallErr,divergesFn,spec,g,dv,ge,ef] var ce = mResolveCallErr(divergesFn[spec[g]],dv,ge,ef);
                [ce] if (ce) { [issue,fl,fn,ce] issue(fl,ce,fn); }
                else {
                    [ge,edge] while (ge && edge[ge]) {
                        [has,ef,edge,ge,il] has(ef,edge[ge],il,1,0);
                        [ge] ge = ge+1;
                    }
                }
                [d] d = d+1;
            }
        }
        [checkUnits,f,s] checkUnits(f,s);
        [ownedText,f] ownedText[0] = ownedText[0] || ownedText[f];
        [f] f = f+1;
    }
    [prior] f = prior+1;
    [f,last] while (f<=last) {
        [sortFn,f] sortFn(f);
        [f] f = f+1;
    }
    [scheduled,last] scheduled[0] = last;
    [mLive] if (mLive[0]) {
        [] var rank = 0;
        [rank,last] while (rank<last) {
            [schedule,rank] var member = schedule[rank];
            [rank,prior] if (rank<prior) {
                [peakCells,member,mImportPeak] peakCells[member] = mImportPeak[member];
            } else {
                [uses,spec,member] var dep = uses[spec[member]];
                [edge,dep] while (edge[dep]) {
                    [mCatalogPeak,peakCells,member,cellsUsed,impl,seen,dep] var needCells =
                        mCatalogPeak(peakCells[member],cellsUsed[member],peakCells[impl[seen[dep]]]);
                    [needCells,issue,fnLine,member,fnName] if (needCells<0 && issue(fnLine[member],"module-cells",fnName[member])) {}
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
