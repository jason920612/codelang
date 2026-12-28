// The source is a live local selected by transition. Moving consumes it
// exactly like release, but the destination inherits its access state.
intent MoveOwner<i64>(dest[1]:0..3 @Access, prior:0..3 @Access, sourceSize:0..1048576,
        sameLength:0..1, guarded:0..1, sourceUnit:0..65535,
        destUnit:0..65535, sameRange:0..1) -> string {
    uses [];
    updates dest[0]=sourceSize>0 && prior>0 && prior<3 && (guarded==1 && prior==1 || guarded==0 && sameLength==1) &&
        sourceUnit==destUnit && sameRange==1 ? prior : dest[0];
    ensures result==(sourceSize==0 || prior==0 || prior==3 ? "move-source" :
        guarded==1 && prior==2 ? "read-only" : guarded==0 && sameLength==0 ? "move-length" : sourceUnit!=destUnit ? "index-unit" :
        sameRange==0 ? "array-range" : "");
}
proc moveOwner implements MoveOwner {
    [sourceSize,prior,sameLength,guarded,sourceUnit,destUnit,sameRange] var reason:string =
        sourceSize==0 || prior==0 || prior==3 ? "move-source" :
        guarded==1 && prior==2 ? "read-only" : guarded==0 && sameLength==0 ? "move-length" : sourceUnit!=destUnit ? "index-unit" :
        sameRange==0 ? "array-range" : "";
    [dest,reason,prior] dest[0]=reason=="" ? prior : dest[0];
    [reason] return reason;
}

intent HeapSignature(s:1..1408, n:0..8, named:0..1, dynamic:0..1,
        zeroFits:0..1) -> 0..11271 {
    uses [];
    ensures result==(n>=2 && named==1 && dynamic==1 && zeroFits==1 ? s*8+n-1 : 0)
        && (result==0 || result>=9 && result>=s*8 && result<s*8+8);
}
proc heapSignature implements HeapSignature {
    [n,named,dynamic,zeroFits] if (n<2 || named==0 || dynamic==0 || zeroFits==0) { [] return 0; }
    [s,n] return s*8+n-1;
}

// Entry storage for an owned output is fresh on both ABI paths.
// Borrowed inputs retain the full element range from their contracts.
intent FreshOwner(descriptor:0..28168, owned:0..11271) -> 0..1 {
    uses [];
    ensures result==(owned>=9 && descriptor==16384+owned ? 1 : 0);
}
fn freshOwner implements FreshOwner {
    return [descriptor,owned] = owned>=9 && descriptor-16384==owned ? 1 : 0;
}

// Every return must reference exactly the designated output, never
// a borrowed input, an unrelated local or a scalar pointer value.
intent HeapExit<i64>(position[1]:-1..63, dest[1]:0..65535, p:9..11271,
        kind:string, actual:-9223372036854775808..9223372036854775807, declared:1..65535) -> 0..1 {
    uses [ParameterRow];
    updates position[0]=p%8;
    updates dest[0]=16384+p;
    ensures result==(kind=="id" && actual==declared ? 1 : 0);
}
proc heapExit implements HeapExit {
    [position,p] position[0]=p%8;
    [dest,p,parameterRow] dest[0]=parameterRow(p);
    [kind,actual,declared] return kind=="id" && actual==declared ? 1 : 0;
}

// A constructor is a checked procedure with one writable view, last
// in its signature. It returns this owner or the unit value zero.
// The destination is a fresh local, never an older name from the scope.
intent HeapBuilder(site:0..16383, locals:0..64, supplied:0..8, expected:0..8,
        outputs:0..8, writes:0..16, checkedUnit:0..1, zeroFits:0..1) -> 0..16383 {
    uses [];
    ensures result==(locals<64 && supplied>0 && supplied+1==expected &&
        outputs==1 && writes>0 && checkedUnit==1 && zeroFits==1 ? site : 0)
        && (result==0 || supplied<8 && locals<64);
}
proc heapBuilder implements HeapBuilder {
    [locals,supplied,expected] if (locals==64 || supplied==0 || supplied+1!=expected) { [] return 0; }
    [outputs,writes,checkedUnit,zeroFits,site] return
        outputs==1 && writes>0 && checkedUnit==1 && zeroFits==1 ? site : 0;
}

intent BuilderView(named:0..65535, actual:0..65535, required:0..65535,
        sourceUnit:0..65535, destUnit:0..65535) -> string {
    uses [];
    ensures result==(named==0 || actual!=required || required==0 ? "slice-length" :
        sourceUnit!=destUnit ? "index-unit" : "");
}
proc builderView implements BuilderView {
    [named,actual,required] if (named==0 || actual!=required || required==0) { [] return "slice-length"; }
    [sourceUnit,destUnit] return sourceUnit==destUnit ? "" : "index-unit";
}

// The first declaration of the success arm fixes the interpretation
// of a two-argument reserve: (length,capacity) or (owner,length).
// Return the number of required operands, excluding optional capacity.
intent ReservePair(operands:0..8, marker:0..1048576,
    firstName:0..65535, sourceName:0..65535, requested:0..65535,
    declared:0..65535, act:string) -> 0..2 {
    uses [];
    ensures result==(act=="var" && (operands==marker || operands==marker+1) &&
        requested==declared && requested>0 &&
        (marker==1 || marker==2 && firstName==sourceName && firstName>0) ? marker : 0);
}
proc reservePair implements ReservePair {
    [act,operands,marker,requested,declared] if (act!="var" || operands<marker || operands>marker+1 ||
        requested!=declared || requested==0) { [] return 0; }
    [marker,firstName,sourceName] return marker==1 ? 1 :
        marker==2 && firstName==sourceName && firstName>0 ? 2 : 0;
}

// For heap declarations the offset field is free. Store the immutable
// capacity slot above the low guard bit. Neither a local nor an array
// can supply a capacity. The length and capacity share the index unit.
intent HeapStorage<i64>(position:0..63, total:0..8, real:0..2,
        minimum:-9223372036854775808..9223372036854775807,
        unit:0..65535, index:0..65535) -> -1..15 {
    uses [];
    ensures result==(position>=total || real!=0 || minimum<0 || unit!=0 && unit!=index ?
        -1 : position*2+1) && (result<0 || result%2==1 && result/2==position && result/2<total);
}
proc heapStorage implements HeapStorage {
    [position,total,real,minimum,unit,index] if (position>=total || real!=0 || minimum<0 ||
        unit!=0 && unit!=index) { [] return -1; }
    [position] return position*2+1;
}

// Ordinary moves inherit the original allocation size. Clearing the guard
// bit keeps the move from allocating again or changing the visible length.
intent HeapTransfer(length:0..7, source:0..15, moving:0..1, dyn:0..1, cur:0..15) -> 0..15 {
    uses [];
    ensures result==(dyn==1 && cur==0 ? (moving==1 ? source/2 : length)*2 : cur);
}
fn heapTransfer implements HeapTransfer {
    return [dyn,cur,length,source,moving] = dyn==1 && cur==0 ? (moving==1 ? source/2 : length)*2 : cur;
}

// Only moved arrays have a negative tag. The tag names the first
// declaration, never an intermediate owner or a history version.
intent AllocationOwner<i64>(descriptor:1..28168, tag:-16383..9223372036854775807) -> 1..28168 {
    uses [];
    ensures result==(descriptor<16384 && tag<0 ? -tag : descriptor) &&
        (descriptor>=16384 || result<16384);
}
proc allocationOwner implements AllocationOwner {
    [descriptor,tag] if (descriptor>=16384 || tag>=0) { [descriptor] return descriptor; }
    [tag] return -tag;
}

// Only a heap initializer can transfer ownership (1) or build a new
// allocation through a callee (2). Zero initializers use ordinary stores.
intent HeapAction(kind:string) -> 0..2 {
    uses [];
    ensures result==(kind=="id" ? 1 : kind=="call" ? 2 : 0);
}
fn heapAction implements HeapAction {
    return [kind] = kind=="id" ? 1 : kind=="call" ? 2 : 0;
}

// Move the history head, including a loop mask or a whole-slice update.
// Prior snapshots use their own immutable version and stay readable.
// Second field zero is disjoint from all stored value rows. It marks
// the old exclusive end before a possible loop mask or opaque write.
// A transfer without growth needs no extra row. On overflow no part
// of the transfer is committed, including the allocation identity.
intent MoveHistory<i64>(source[1]:-16383..32767, dest[1]:-16383..32767,
        record[1]:0..158313568272383, used[1]:0..32767, guardRow:0..32767,
        destOrigin[1]:-16383..0, priorOrigin:-16383..0, fromId:1..16383) -> 0..1 {
    uses [HistoryEntry,AllocationOwner];
    requires source[0]<=used[0];
    updates record[0]=guardRow>0 && source[0]!=0 && used[0]<32767 ?
        (source[0]+16384)*1073741824+guardRow*32768 : record[0];
    updates dest[0]=guardRow>0 && source[0]!=0 && used[0]==32767 ? dest[0] :
        guardRow>0 && source[0]!=0 && used[0]<32767 ? used[0]+1 : source[0];
    updates used[0]=guardRow>0 && source[0]!=0 && used[0]<32767 ? used[0]+1 : used[0];
    updates destOrigin[0]=guardRow>0 && source[0]!=0 && used[0]==32767 ? destOrigin[0] :
        priorOrigin<0 ? priorOrigin : -fromId;
    updates source[0]=guardRow>0 && source[0]!=0 && used[0]==32767 ? source[0] : 0;
    ensures result==(guardRow>0 && source[0]!=0 && used[0]==32767 ? 0 : 1);
}
proc moveHistory implements MoveHistory {
    [guardRow,source] var marker=guardRow>0 && source[0]!=0 ? 1 : 0;
    [marker,used] var full=marker==1 && used[0]==32767 ? 1 : 0;
    [marker,used,source,record,guardRow,historyEntry] record[0]=marker==1 && used[0]<32767 ?
        historyEntry(source[0],guardRow,0) : record[0];
    [dest,marker,source,used,full] dest[0]=full==1 ? dest[0] : marker==1 && used[0]<32767 ? used[0]+1 : source[0];
    [used,marker] used[0]=marker==1 && used[0]<32767 ? used[0]+1 : used[0];
    [destOrigin,full,allocationOwner,fromId,priorOrigin] destOrigin[0]=full==1 ? destOrigin[0] : -allocationOwner(fromId,priorOrigin);
    [source,full] source[0]=full==1 ? source[0] : 0;
    [full] return 1-full;
    proof { split guardRow at 1; }
}

// Before a growth boundary the old history covers only the original
// length. An unknown order, or a non-strict upper bound, cannot by
// itself establish that an element was created by growth.
intent GrowthZero<i64>(least:-9223372036854775808..9223372036854775807,
        priorEnd:-9223372036854775808..9223372036854775807, side:-2..3) -> 0..1 {
    uses [];
    ensures result==(least>=priorEnd || side==0 || side==1 || side==2 ? 1 : 0);
}
fn growthZero implements GrowthZero {
    return [least,priorEnd,side] = least>=priorEnd || side>=0 && side<3 ? 1 : 0;
}

// A nonnegative fallback is a saved value or a fresh read. A negative
// fallback is the number of pending element transformations, negated.
// The caller rejects the 33rd transform before descending.
intent MappingDepth(fallback:-31..32767) -> -32..-1 {
    uses [];
    ensures result==(fallback>=0 ? -1 : fallback-1) && result<fallback;
}
fn mappingDepth implements MappingDepth {
    return [fallback] = fallback<0 ? fallback-1 : -1;
}

// Only an empty history of a new allocation has a known zero value.
// Borrowed parameters and opaque versions still need a snapshot.
intent ZeroHistory(head:-1000000..131056, descriptor:1..28168, owned:0..11271) -> 0..1 {
    uses [FreshOwner];
    ensures result==(head==0 && (descriptor<16384 || owned>=9 && descriptor==16384+owned) ? 1 : 0);
}
proc zeroHistory implements ZeroHistory {
    [head] if (head!=0) { [] return 0; }
    [descriptor,freshOwner,owned] return descriptor<16384 ? 1 : freshOwner(descriptor,owned);
}

intent ViewLength<i64>(p:8..11271, q:0..11271, width:0..1024, real:0..1,
        minimum:-9223372036854775808..9223372036854775807,
        maximum:-9223372036854775808..9223372036854775807,
        unit:0..65535, index:0..65535) -> string {
    uses [];
    ensures result==(q==0 || q>=p || q/8!=p/8 ? "unknown-value" :
        width!=0 || real!=0 ? "array-length" :
        minimum<0 || maximum>1048576 ? "array-size" :
        unit!=0 && unit!=index ? "index-unit" : "");
}
proc viewLength implements ViewLength {
    [p,q] if (q==0 || q>=p || q/8!=p/8) { [] return "unknown-value"; }
    [width,real] if (width!=0 || real!=0) { [] return "array-length"; }
    [minimum,maximum] if (minimum<0 || maximum>1048576) { [] return "array-size"; }
    [unit,index] return unit!=0 && unit!=index ? "index-unit" : "";
    // A negative minimum cannot denote a valid length.
    proof { split minimum at 0; }
}
intent ViewTail(named:string, unit:string) -> string {
    uses [ShowUnit];
    requires #unit<=1025 && #named<=63;
    ensures result=="],[\"" + named + "\"" + (#unit==0 ? "" : ",\"" + unit + "\"") + "]]";
}
proc viewTail implements ViewTail {
    [named,showUnit,unit] return "],[\"" + named + "\"" + showUnit(unit,1) + "]]";
}

// A heap array takes its length from an immutable parameter, like a
// named static extent, but may hold up to 1048576 cells. A failed
// declaration preserves the marker left by the parser. A move inherits
// a previously checked length. A reserve guard checks the actual length.
// Empty arrays still need a positive descriptor width.
intent HeapLimit<i64>(maximum:-9223372036854775808..9223372036854775807,
    checkedLength:0..1) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result==(checkedLength==0 ? maximum : maximum<1 ? 1 : maximum>1048576 ? 1048576 : maximum);
}
fn heapLimit implements HeapLimit {
    return [checkedLength,maximum] = checkedLength==0 ? maximum :
        maximum<1 ? 1 : maximum>1048576 ? 1048576 : maximum;
}
intent HeapExtent<i64>(maxCells[1]: 0..1048576, position[1]: -1..7, j: -1..7,
    descriptor: 0..28168, minimum: -9223372036854775808..9223372036854775807,
    maximum: -9223372036854775808..9223372036854775807, unit: 0..65535, index: 0..65535) -> string {
    uses [];
    updates position[0] = j;
    updates maxCells[0] = j >= 0 && descriptor == 0 && minimum >= 0 && maximum >= 1 && maximum <= 1048576 &&
        (unit == 0 || unit == index) ? maximum : maxCells[0];
    ensures result == (j < 0 ? "unknown-value" : descriptor != 0 ? "array-length" :
        minimum < 0 || maximum < 1 || maximum > 1048576 ? "array-size" :
        unit != 0 && unit != index ? "index-unit" : "");
}
proc heapExtent implements HeapExtent {
    [position,j] position[0] = j;
    [j] if (j == -1) { [maxCells] maxCells[0] = maxCells[0]; [] return "unknown-value"; }
    [descriptor,minimum,maximum,unit,index] var status: string =
        descriptor != 0 ? "array-length" :
        minimum <= -1 || maximum <= 0 || maximum >= 1048577 ? "array-size" :
        unit != 0 && unit != index ? "index-unit" : "";
    [maxCells,maximum,status] maxCells[0] = status == "" ? maximum : maxCells[0];
    [status] return status;
}

// Source and graph spell the marker before the length name. The element
// range and both units follow exactly as for a named static extent.
intent HeapHead(named: string, unit: string, json: 0..1, moving:0..1) -> string {
    uses [ShowUnit];
    requires #unit <= 1025 && #named <= 63;
    ensures result == (json == 1 ? "[[\"" + (moving==1 ? "move" : "heap") + "\",\"" + named + "\"]," :
        "[" + (moving==1 ? "move" : "heap") + " " + named + (#unit == 0 ? "" : " @" + unit) + "]: ");
}
proc heapHead implements HeapHead {
    [moving] var key:string = moving==1 ? "move" : "heap";
    [json] if (json == 1) { [key,named] return "[[\"" + key + "\",\"" + named + "\"],"; }
    [key,named,unit,showUnit] return "[" + key + " " + named + showUnit(unit,0) + "]: ";
}

// Full finite range spelling for an inferred binary32 or binary64 local.
intent RealRangePair(single:0..1, json:0..1) -> string {
    uses [];
    ensures result==(json==1 ? (single==1 ? "\"-3.4028234663852886e38\",\"3.4028234663852886e38\"" :
        "\"-1.7976931348623157e308\",\"1.7976931348623157e308\"") :
        (single==1 ? "-3.4028234663852886e38..3.4028234663852886e38" :
        "-1.7976931348623157e308..1.7976931348623157e308"));
}
fn realRangePair implements RealRangePair {
    return [single,json] = json==1 ? (single==1 ? "\"-3.4028234663852886e38\",\"3.4028234663852886e38\"" :
        "\"-1.7976931348623157e308\",\"1.7976931348623157e308\"") :
        (single==1 ? "-3.4028234663852886e38..3.4028234663852886e38" :
        "-1.7976931348623157e308..1.7976931348623157e308");
}

// Compute the callee formal descriptor index for a loop-havoc offset.
intent HavocFormal(isOffset:0..1, isId:0..1, slotVal:-1..63, sig:0..1408) -> 0..11271 {
    uses [];
    ensures result == (isOffset==1 && isId==1 && slotVal>=0 && slotVal<8 ? sig*8+slotVal : 0);
}
fn havocFormal implements HavocFormal {
    return [isOffset,isId,slotVal,sig] = isOffset==1 && isId==1 && slotVal>=0 && slotVal<8 ? sig*8+slotVal : 0;
}

// Select the bound source for havocBlock using a safe nonnegative descriptor.
intent HavocSelect<i64>(isId:0..1, src:0..28168,
        lit:-9223372036854775808..9223372036854775807,
        varB:-9223372036854775808..9223372036854775807,
        lowB:-9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (isId==0 ? lit : src>0 ? varB : lowB);
}
fn havocSelect implements HavocSelect {
    return [isId,src,lit,varB,lowB] = isId==0 ? lit : src>0 ? varB : lowB;
}

// Test whether a descriptor belongs to an outer local or a global buffer.
intent HavocTarget(d:0..28168, vs:0..63, n:0..64) -> 0..1 {
    uses [];
    ensures result == (d>=27656 || d>0 && d<16384 && vs<n ? 1 : 0);
}
fn havocTarget implements HavocTarget {
    return [d,vs,n] = d>=27656 || d>0 && d<16384 && vs<n ? 1 : 0;
}

// Return the region cell limit for a havoc projection step.
intent HavocCell(d:1..28168, offset:0..1, heap:0..1048576) -> 1024..1048576 {
    uses [];
    ensures result == (offset==0 && d<16384 && heap>0 ? 1048576 : 1024);
}
fn havocCell implements HavocCell {
    return [d,offset,heap] = offset==0 && d<16384 && heap>0 ? 1048576 : 1024;
}

// Check whether a candidate builder returns an owned or unit result.
intent BuilderCheck<i64>(sig:0..1408, ex:0..1, hr:0..11271,
        oLo:-9223372036854775808..9223372036854775807,
        oHi:-9223372036854775808..9223372036854775807,
        oU:0..65535, rLo:0..65535) -> 0..1 {
    uses [];
    ensures result == (sig>0 && ex==0 && (hr>0 || oLo==0 && oHi==0 && oU==0 && rLo==0) ? 1 : 0);
}
fn builderCheck implements BuilderCheck {
    return [sig,ex,hr,oLo,oHi,oU,rLo] = sig>0 && ex==0 && (hr>0 || oLo==0 && oHi==0 && oU==0 && rLo==0) ? 1 : 0;
}

// Check whether a local array declaration is missing a duplicate-free zero initializer.
intent ZeroInitFault<i64>(n:0..64, w:0..1048576, mov:0..1, con:0..1, ov:string,
        vv:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (n==0 || w>0 && mov==0 && con==0 && (ov!="num" || vv!=0) ? 1 : 0);
}
fn zeroInitFault implements ZeroInitFault {
    return [n,w,mov,con,ov,vv] = n==0 || w>0 && mov==0 && con==0 && (ov!="num" || vv!=0) ? 1 : 0;
}

// Check whether a typed local array range includes zero.
intent RangeHasZero<i64>(t:0..1, minV:-9223372036854775808..9223372036854775807,
        maxV:-9223372036854775808..9223372036854775807) -> 0..1 {
    uses [];
    ensures result == (t==1 && minV<=0 && maxV>=0 ? 1 : 0);
}
fn rangeHasZero implements RangeHasZero {
    return [t,minV,maxV] = t==1 && minV<=0 && maxV>=0 ? 1 : 0;
}

// Return v when an expression is an identifier, otherwise zero.
intent IdName<i64>(k:string, v:-9223372036854775808..9223372036854775807) -> -9223372036854775808..9223372036854775807 {
    uses [];
    ensures result == (k=="id" ? v : 0);
}
fn idName implements IdName {
    return [k,v] = k=="id" ? v : 0;
}

// Check whether a statement exits via return or the diverging builtin failAt.
intent IsFailAt<i64>(k:string, te:-65535..65535, v:-9223372036854775808..9223372036854775807, tag:1..65535) -> 0..1 {
    uses [];
    ensures result == (k=="return" || k=="do" && te==0 && v==tag ? 1 : 0);
}
fn isFailAt implements IsFailAt {
    return [k,te,v,tag] = k=="return" || k=="do" && te==0 && v==tag ? 1 : 0;
}

// Contracted procedures have only local mutable state. Each local array
// belongs to its declaration, cannot escape and has no aliases.
buffer lengthSlot[28169]: 0..63;
buffer extent[28169]: 0..2097152;
buffer lengthName[28169]: 0..65535;
buffer heapCells[16384]: 0..1048576;
buffer memOffset[16384]: -1..1024;

buffer varLo[28169];
buffer varHi[28169];
// extent is the static allocation bound. A named length is an immutable
// parameter whose actual value is the access bound at every read/write.
// A heap array records its capacity here. Its extent holds at most the
// first 1024 cells, the widest view any other rule can inspect.
buffer typed[16384];
buffer varSlot[16384];
// Temporary descriptors for the current lexical scope only.
buffer declSlot[64];
buffer cellsUsed[1409];
buffer invDeps[16384];
buffer invExpr[16384];
buffer rankDeps[16384];
buffer rankExpr[16384];
buffer scopeAt[16384];
buffer flowScope[1];

// A graph local carries its width and type in one bracketed record.
// Formal views carry a separate width, after the type in a graph and
// before it in source. Named views refer only to an earlier scalar.
// One slot identifies the pointer. All element bounds use its length.
unverified proc readRange(i) uses [mRecords,tokenText,viewLength,writeTarget,parameter,lower,upper,paramUnit,realVar,lengthSlot,rangeBounds,realEdge,heapCells,tokens,nextToken,cursor,tokenKind,cellOwner,declareWidth,viewCells,strings,typeToken,storeBounds,lengthName,dimension,indexUnit,varUnit,readWord,typed,wire,need,extent,error,varLo,varHi,integer,currentToken] {
    [wire] var json = wire[0]!=0;
    [cellOwner,i] var owner = cellOwner(i);
    [owner,json,readWord] if (json ? !owner || readWord(",") : readWord("[")) {
        [json] if (json) { [need] need("["); }
        // A graph nests the marker and the name. In source the marker is
        // a word only when a length name follows it.
        [] var marked = 0;
        [owner,json] if (!owner && json) {
            [readWord] if (readWord("[")) {
                [readWord] var tag = readWord(-1);
                [tag] if (tag!="heap" && tag!="move") { [error] error("expected-heap"); }
                [need] need(",");
                [tag] marked = tag=="move" ? 2 : 1;
            }
        }
        [owner,json,typeToken,currentToken] if (!owner && !json && (typeToken(currentToken,0,"heap") || typeToken(currentToken,0,"move"))) {
            [tokenKind,tokens,nextToken,cursor,currentToken] if (tokenKind(tokens[nextToken(cursor,currentToken)])==1) {
                [readWord] marked = readWord(0)=="move" ? 2 : 1;
            }
        }
        [typeToken,currentToken,json] if (typeToken(currentToken,json,0)) {
            [lengthName,i,readWord] lengthName[i] = readWord(-2);
            [marked] if (marked) {
                [heapCells,i,marked] heapCells[i] = marked;
                [json] if (json) { [need] need("]"); }
            }
        }
        else {
            [marked] if (marked) { [error] error("heap-length"); }
            [declareWidth,extent,i,viewCells,owner,integer,json] var valid =
                declareWidth(extent[i,1],viewCells[owner,1],integer(0),owner,json);
            [valid] if (!valid) { [error] error("array-size"); }
        }
        [json,owner] if (json && !owner) { [need] need(","); }
        else { [indexUnit,i,dimension] indexUnit[i] = dimension(1); [need] need("]"); }
        [owner,lengthName,i] if (owner && lengthName[i]) {
            [writeTarget,parameter,owner,lengthName,i] var q = writeTarget(parameter[owner*8,8],owner,lengthName[i]);
            [viewLength,i,q,extent,realVar,lower,upper,paramUnit,indexUnit] var problem =
                viewLength(i-16384,q,extent[16384+q],realVar[16384+q]!=0,lower[q],upper[q],paramUnit[q],indexUnit[i]);
            [problem] if (problem!="") { [error,problem] error(problem); }
            [declareWidth,extent,i,viewCells,owner,json] var fits = declareWidth(extent[i,1],viewCells[owner,1],1,owner,json);
            [fits] if (!fits) { [error] error("array-size"); }
            [lengthSlot,i,q] lengthSlot[i] = q%8;
        }
    }
    [owner,json,readWord] if (!owner && (json || readWord(":"))) {
        [json,tokenKind,currentToken,mRecords,tokenText] if (!json && tokenKind(currentToken[0])==1 &&
            mRecords[tokenText(currentToken[0])]>=16777216) { [readWord] return readWord(-2); }
        [typed,i] typed[i] = 1;
        [typeToken,currentToken,json] if (typeToken(currentToken,json,"string")) {
            [extent,i,lengthName,indexUnit] if (extent[i] || lengthName[i] || indexUnit[i]) { [error] error("string-array"); }
            [readWord] readWord(0);
            [strings] strings[0] = 1;
            [storeBounds,varLo,i,varHi,varUnit] storeBounds(varLo[i,1],varHi[i,1],varUnit[i,1],0,536870912,"$string",1);
        } else {
            [varLo,i,rangeBounds] varLo[i] = rangeBounds(i,0);
            [varHi,i,realEdge] varHi[i] = realEdge[1];
            [varLo,i,varHi] if (varLo[i]>varHi[i]) { [error] error("range"); }
            [json] if (json) {
                [readWord] if (readWord(",")) {
                    [varUnit,i,readWord,dimension] varUnit[i] = readWord("null") ? 0 : dimension(0);
                    [indexUnit,i,dimension] indexUnit[i] = dimension(1);
                    [indexUnit,i,extent,lengthName] if (indexUnit[i] && !extent[i] && !lengthName[i]) { [error] error("index-unit"); }
                }
            } else { [varUnit,i,dimension] varUnit[i] = dimension(1); }
        }
        [json] if (json) { [need] need("]"); [need] need(","); }
    }
    [] return 0;
}
buffer invLine[16384];
buffer rankLine[16384];
// Positive i describes a parameter or local. Negative i selects the
// output of signature -i. Keep numeric spelling identical across all three.
unverified proc showRange(i,json) uses [realRangePair,mRecords,mVariantMember,mVariantOutput,num,byte,len,part,heapResult,parameter,op,rhs,viewTail,realVar,realLow,realHigh,realOutLow,realOutHigh,outLo,outHi,outUnit,quote,heapCells,heapHead,formalPosition,typed,varUnit,rangeHead,rangeTail,put,indexUnit,extent,lengthName,showNumber,varLo,varHi,showUnit] {
    [i] var s = i<0 ? -i : 0;
    [s,formalPosition,i] var p = s ? 0 : formalPosition(i);
    [i,p,typed] if (i>0 && !p && !typed[i]) { [] return 0; }
    [s,heapResult] if (s && heapResult[s]) {
        [put,json] put(json ? "\"heap\"," : "heap ");
        [parameter,heapResult,s] var outputName=parameter[heapResult[s]];
        [json,quote,put,outputName] return json ? quote(outputName) : put(outputName);
    }
    [s,outUnit,varUnit,i] var u = s ? outUnit[s] : varUnit[i];
    [s,u,json,byte] if (s && json && u && byte(u,0)==64) {
        [part,u,len] var schema=part(u,9,len(u)-9);
        [put,mVariantOutput,schema,mRecords,mVariantMember] stream put(
            mVariantOutput(schema,mRecords[mVariantMember(schema,"#")]));
        [num,mRecords,mVariantMember,schema] num(mRecords[mVariantMember(schema,":")]);
        [put] put(",\"cases\":[");
        [put,mRecords,mVariantMember,schema] return put(mRecords[mVariantMember(schema,"@")]);
    }
    [u] if (u=="$string") {
        [put,s,json,p] return put(s ? (json ? "\"string\"" : "string") : json ? (p ? "\"string\"]]" : "[0,\"string\"],") : ": string");
    }
    [s] if (!s) {
        [p,heapCells,i] if (!p && heapCells[i]) {
            [put,heapHead,lengthName,i,indexUnit,json,op,rhs] stream put(heapHead(lengthName[i],indexUnit[i],json,op[rhs[i]]=="id"));
        } else {
            [put,rangeHead,extent,i,indexUnit,lengthName,json,p]
                stream put(rangeHead("0123456789",extent[i],indexUnit[i],lengthName[i],json,p!=0));
        }
    }
    [s,realOutLow,realVar,i] if (s ? realOutLow[s] : realVar[i]) {
        [s,realOutLow,realLow,i] var first = s ? realOutLow[s] : realLow[i];
        [s,first,realVar,i] var single = s ? first<0 : realVar[i]==2;
        [single] if (single) { [put,json] put(json ? "\"f32\"," : "f32 "); }
        [first] if (!first) {
            [put,realRangePair,single,json] stream put(realRangePair(single,json));
        } else {
            [first] if (first<0) { [first] first = -first; }
            [s,realOutHigh,realHigh,i] var last = s ? realOutHigh[s] : realHigh[i];
            [json] if (json) { [quote,first] quote(first); [put] put(","); [quote,last] quote(last); }
            else { [put,first] put(first); [put] put(".."); [put,last] put(last); }
        }
    } else {
        [put,showNumber,s,outLo,varLo,i,json] stream put(showNumber(s ? outLo[s] : varLo[i],json,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
        [put,json] put(json ? "," : "..");
        [put,showNumber,s,outHi,varHi,i,json] stream put(showNumber(s ? outHi[s] : varHi[i],json,"99989796959493929190898887868584838281807978777675747372717069686766656463626160595857565554535251504948474645444342414039383736353433323130292827262524232221201918171615141312111009080706050403020100010203040506070809101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899"));
    }
    [put,showUnit,u,json] stream put(showUnit(u,json));
    [json,s] if (json && !s) {
        [p,lengthName,i] if (p && lengthName[i]) { [put,viewTail,lengthName,i,indexUnit] return put(viewTail(lengthName[i],indexUnit[i])); }
        [put,rangeTail,extent,i,indexUnit,u,p] stream put(rangeTail("0123456789",extent[i],indexUnit[i],u==0,p!=0));
    }
    [] return 0;
}
// Negative links skip proof annotations. A live statement's link is its
// fall-through continuation, including exits from nested blocks.
buffer statementAfter[16384];
unverified proc bindFlow(f,i,n,depth,used,tail) uses [checkStore,isFailAt,min,rangeHasZero,idName,builderCheck,zeroInitFault,body,currentFn,effectList,edge,bufIndex,lastStore,beginLoopEpoch,regionCount,epoch,error,formalPosition,mVariantName,mRecordCopyType,mLocalRecordCollision,mRecords,heapExit,heapResult,parameter,make,heapBuilder,builderView,outLo,outHi,outUnit,realOutLow,writeCount,exempt,realVar,heapStorage,heapTransfer,heapLimit,reservePair,count,child,yes,moveOwner,mCatalogName,heapCells,heapExtent,prepareLocal,orderedUse,planFlow,statementAfter,executable,local,nameSlots,varLine,requireWrite,loanCount,updateCount,loc,writeRoot,wide,spec,typed,varLo,varHi,lengthName,setExtent,lengthSlot,localIndex,arity,lower,upper,paramUnit,indexUnit,publishLocal,accessState,transition,bindingFault,bindBranches,beginBinding,writeGate,issue,stLine,fnName,action,flowScope,lhs,op,slot,val,target,declSlot,extent,bindName,deps,rhs,has,variable,fnIndex,addLocal,varSlot,memOffset,cellsUsed,scopeAt,invExpr,invDeps,rankExpr,rankDeps,after] {
    [f] if (f<=0) {
        [n] if (n) {
            [action,n,target,rhs,val,isFailAt,checkStore,depth] return action[n]=="do" ? -isFailAt("do",target[rhs[n]],val[rhs[n]],"failAt") : checkStore(n,depth,0,0,0,0);
        }
        [f,i,body,currentFn,effectList,spec] var ed = f ? -f : (i==body[currentFn[0]] ? effectList[spec[currentFn[0]]] : 0);
        [ed,i] if (ed && i== -2) {
            [beginLoopEpoch,regionCount,epoch] i = beginLoopEpoch(regionCount[2,1],epoch);
            [i,error] if (!i && error("proof-budget")) {}
        }
        [ed,edge] while (edge[ed]) {
            [lastStore,bufIndex,edge,ed,f,i] lastStore[27656+bufIndex[edge[ed]]] = f ? -8192-i : 0;
            [ed] ed = ed+1;
        }
        [] return 0;
    }
    [arity,f] var af = arity[f];
    [spec,f] var sf = spec[f];
    [sf] var base = sf*8;
    [f] var f64 = f*64;
    [] var exits = 0;
    [i] while (i) {
        [stLine,i] var at = stLine[i];
        [exits,issue,at,fnName,f] if (exits && issue(at,"dead-node",fnName[f])) {}
        [action,i] var k = action[i];
        [k] var copying=k=="record-copy";
        [copying] if (copying) { [] k="var"; [action,i] action[i]="var"; }
        [k,effectList,sf,issue,at] if (k=="do" && !effectList[sf] && issue(at,"unused-result","call")) {}
        [beginBinding,orderedUse,f,flowScope,n,k,scopeAt,i] var transfer = beginBinding(orderedUse[f,1],flowScope,n,k,scopeAt[i,1]);
        // A named extent is bound only in the immutable parameter prefix.
        // Resolve it before deciding whether an initializer is scalar.
        [lengthName,i] var key = lengthName[i];
        [deps,i] var di = deps[i];
        [indexUnit,i] var iu = indexUnit[i];
        [heapCells,i] var moving = heapCells[i]==2;
        [] var prior = 0;
        [moving] if (moving) { [] transfer = 1; }
        [key] if (key) {
            [has,di,key,at] has(di,key,at,1,0);
            [localIndex,local,f64,af,key,nameSlots] var home = localIndex(local[f64,64],af,key,nameSlots[key/2]);
            [home,mRecords] if (home>=0 && mRecords["@variant"]) {
                [mRecords,base,home] var shape=mRecords[65536+base+home];
                [shape,mRecords,mVariantName,issue,at,key] if (shape%16==2 && mRecords[mVariantName(shape/16)] && issue(at,"variant-access",key)) {}
            }
            [] var status = "";
            [heapCells,i] if (heapCells[i]) {
                [home] var argSlot = home<0 ? 0 : home;
                [base,argSlot] var pSlot = base+argSlot;
                [heapExtent,heapCells,i,lengthSlot,home,declSlot,lower,pSlot,heapLimit,upper,memOffset,moving,paramUnit,iu,argSlot] status =
                    heapExtent(heapCells[i,1],lengthSlot[i,1],home,declSlot[argSlot],
                        lower[pSlot],heapLimit(upper[pSlot],memOffset[i] || moving),paramUnit[pSlot],iu);
                // Rules shared with other targets see at most 1024 cells.
                [status] if (status=="") { [extent,i,min,heapCells] extent[i] = min(heapCells[i],1024); }
            } else {
                [setExtent,extent,i,lengthSlot,home,declSlot,lower,base,upper,paramUnit,iu] status =
                    setExtent(extent[i,1],lengthSlot[i,1],home,
                        declSlot[0,8],lower[base,8],upper[base,8],paramUnit[base,8],iu);
            }
            [status,issue,at,key] if (status!="" && issue(at,status,key)) {}
        }
        [extent,i] var width = extent[i];
        [rhs,i] var value = rhs[i];
        [value] var v8 = value*8;
        [op,value] var ov = op[value];
        [val,value] var vv = val[value];
        [lhs,i,transfer,value] var l = transfer ? value : lhs[i];
        [l] if (l) {
            [op,l] if (op[l]=="id") {
                [val,l] var subject = val[l];
                [localIndex,local,f64,n,subject,nameSlots] var source = localIndex(local[f64,64],n,subject,nameSlots[subject/2]);
                [moving,source,accessState] prior = moving && source>=0 ? accessState[source] : 0;
                [transition,slot,l,target,accessState,declSlot,source,transfer,k] var fault =
                    transition(slot[l,1],target[l,1],accessState,declSlot,source,transfer,k=="seal");
                // Missing dependencies precede released and read-only errors.
                [transfer,target,l,has,di,subject,at] if (transfer && target[l] && has(di,subject,at,1,0)) {}
                [fault,issue,at,bindingFault,subject] if (fault && issue(at,bindingFault(fault),subject)) {}
            } else {
                [transfer,issue,at] if (transfer && issue(at,"resource","array name required")) {}
                [bindName,l,f,di] bindName(l,f,-1-di,0);
                [extent,target,l] var d = extent[target[l]] ? target[l] : 0;
                [requireWrite,loanCount,d,updateCount,formalPosition,accessState,slot,l] var allowed = requireWrite(
                    loanCount,d,d ? updateCount[formalPosition(d)] : 0,accessState[slot[l]]);
                [allowed,issue,d,loc,l,at,val] if (!allowed && issue(d ? loc[l] : at,d ? "read-only" : "immutable",val[l])) {}
            }
        }
        [writeGate,writeRoot,i,k,width,l,op,effectList,sf] var branch = writeGate(writeRoot,i,k,width,op[l]=="id",effectList[sf]!=0);
        [heapCells,i,moving,ov] var constructing=heapCells[i] && !moving && ov=="call";
        [constructing] if (constructing) {
            [fnIndex,vv] var maker=fnIndex[vv];
            [maker,issue,at,mCatalogName,vv] if (!maker && issue(at,mCatalogName[vv] ? "missing-dependency" : "unknown-function",vv)) {}
            [spec,maker] var sig=spec[maker];
            [count,value] var supplied=count[value];
            [sig,supplied] var final=sig*8+supplied%8;
            [heapBuilder,i,n,supplied,arity,maker,writeCount,sig,updateCount,final,builderCheck,exempt,heapResult,outLo,outHi,outUnit,realOutLow,rangeHasZero,typed,varLo,varHi,writeRoot] writeRoot[0]=
                heapBuilder(i,n,supplied,arity[maker],writeCount[sig],updateCount[final],
                    builderCheck(sig,exempt[maker],heapResult[sig],outLo[sig],outHi[sig],outUnit[sig],realOutLow[sig]),
                    rangeHasZero(typed[i],varLo[i],varHi[i]));
            [writeRoot,issue,at,vv] if (!writeRoot[0] && issue(at,"heap-builder",vv)) {}
            [final] var formal=16384+final;
            [child,v8,lengthSlot,formal] var sizeExpr=child[v8+lengthSlot[formal]];
            [builderView,lengthName,formal,idName,op,sizeExpr,val,key,indexUnit,iu] var problem=builderView(
                lengthName[formal],idName(op[sizeExpr],val[sizeExpr]),key,indexUnit[formal],iu);
            [problem,issue,at,vv] if (problem!="" && issue(at,problem,vv)) {}
            // A private ABI operand follows the explicit source arguments.
            // It is never counted as a child in the source dependency graph.
            [make,variable,i,at] var destArg=make("heap-output",variable[i],at,0,0);
            [child,v8,supplied,destArg] child[v8+supplied]=destArg;
            [target,destArg,i] target[destArg]=i;
            [slot,destArg,n] slot[destArg]=n;
            [accessState,n] accessState[n]=1;
        }
        [yes,i] var dest = yes[i];
        [k,ov,vv,fnIndex,mCatalogName] var reserving = k=="if" && ov=="call" &&
            vv=="reserve" && !(fnIndex[vv] || mCatalogName[vv]);
        [reserving] if (reserving) {
            [child,v8] var first = child[v8];
            [heapCells,dest,first,child,v8] var last = heapCells[dest]==2 ? child[v8+1] : first;
            [reservePair,count,value,heapCells,dest,idName,op,first,val,rhs,last,lengthName,action] var pair =
                reservePair(count[value],heapCells[dest],
                    idName(op[first],val[first]),idName(op[rhs[dest]],val[rhs[dest]]),
                    idName(op[last],val[last]),lengthName[dest],action[dest]);
            [pair,issue,at] if (!pair && issue(at,"reserve-pair","expected matching heap or move declaration")) {}
            [has,di,at,pair,val,first] if (has(di,"reserve",at,1,0) || pair==2 && has(di,val[first],at,1,0)) {}
            [bindName,last,f,di] bindName(last,f,-1-di,0);
            [count,value,pair] if (count[value]==pair) {
                // The paired declaration validates the length slot and
                // retains the ordinary heap length diagnostics.
                [memOffset,dest,slot,last] memOffset[dest]=slot[last]*2+1;
            } else {
                [child,v8,pair] var capExpr=child[v8+pair];
                [op,capExpr,issue,at] if (op[capExpr]!="id" && issue(at,"heap-capacity","parameter required")) {}
                [bindName,capExpr,f,di] bindName(capExpr,f,-1-di,0);
                [slot,capExpr] var pos=slot[capExpr];
                [base,pos] var descriptor=base+pos%8;
                [heapStorage,pos,af,realVar,descriptor,lower,paramUnit,indexUnit,dest] var layout=
                    heapStorage(pos,af,realVar[16384+descriptor],lower[descriptor],paramUnit[descriptor],indexUnit[dest]);
                [layout,issue,at,val,capExpr] if (layout<0 && issue(at,"heap-capacity",val[capExpr])) {}
                [memOffset,dest,layout] memOffset[dest]=layout;
            }
            [orderedUse,f] orderedUse[f]=1;
        }
        [k,heapResult,sf] var returning=k=="return" ? heapResult[sf] : 0;
        [returning] if (returning) {
            [heapExit,slot,value,target,returning,ov,vv,parameter] var allowed=heapExit(
                slot[value,1],target[value,1],returning,ov,vv,parameter[returning]);
            [allowed,issue,at,parameter,returning,has,di,vv] if ((!allowed && issue(at,"heap-return",parameter[returning])) || has(di,vv,at,1,0)) {}
        }
        [transfer,reserving,returning] if (!(transfer || reserving || returning)) {
            [writeRoot,bindName,value,f,di,branch,k,issue,at] writeRoot[0] = bindName(value,f,-1-di,0)!=(branch || k=="assert") && issue(at,"type",k);
        }
        [mRecords,i] var mr = mRecords[76808+i];
        [copying,k,mr] if (copying || k=="set" && mr) {
            [l,value,ov,child,v8] var operand=l ? l : ov=="call" ? child[v8] : value;
            [operand] while (operand) {
                [target,operand] var home=target[operand];
                [home,mRecordCopyType,mr,mRecords,operand,l,slot,af,base,issue,at,val] if ((home>=16384 ||
                        !mRecordCopyType(mr,mRecords[76808+home],!home && operand!=l && slot[operand]<af ? mRecords[65536+base+slot[operand]] : 0)) &&
                        issue(at,"record-binding",val[operand])) {}
                [operand,l,value] operand=operand==l ? value : 0;
            }
        }
        [has,di,at] has(di,0,at,0,0);
        [k] if (k=="var") {
            [variable,i] var name = variable[i];
            [mRecords] if (mRecords[0]) {
                // Leaf slots store values. The first also reserves the
                // root for exactly the enclosing lexical scope.
                [mr] var root=mr%65536;
                [root,fnIndex,mCatalogName,issue,at] if (root>0 && (fnIndex[root] || mCatalogName[root]) && issue(at,"reserved",root)) {}
                [af] var live=af;
                [root,live,n] while (root>=0 && live<n) {
                    [mLocalRecordCollision,root,mRecords,declSlot,live,local,f64,name,issue,at] if (mLocalRecordCollision(root,name,mRecords[76808+declSlot[live]]%65536,local[f64+live]) &&
                        issue(at,"duplicate",root ? root : name)) {}
                    [live] live=live+1;
                }
            }
            [prepareLocal,typed,i,varLo,varHi,wide,sf,name,fnIndex,mCatalogName,varSlot,n] var invalid = prepareLocal(
                typed[i,1],varLo[i,1],varHi[i,1],wide[sf],name=="result" || fnIndex[name] || mCatalogName[name],varSlot[i,1],n);
            [invalid,issue,at,varLine,i,name] if (invalid!="" && issue(invalid=="range" ? at : varLine[i],invalid,invalid=="range" ? "i32" : name)) {}
            [addLocal,local,f64,n,name,nameSlots] n = addLocal(local[f64,64],n,name,nameSlots[name/2,1]);
            [zeroInitFault,n,width,moving,constructing,ov,vv,issue,at,varLine,i,name] if (zeroInitFault(n,width,moving,constructing,ov,vv) &&
                issue(n ? at : varLine[i],n ? "zero-initializer" : "duplicate",name)) {}
            // Heap storage reserves no static cells, yet it is a resource
            // with the same access states as any other local array.
            [heapCells,i] var dynamic = heapCells[i]!=0;
            [publishLocal,declSlot,accessState,memOffset,i,cellsUsed,f,n,width,used,dynamic] used = publishLocal(
                declSlot,accessState,memOffset[i,1],cellsUsed[f,1],n,dynamic ? 0 : width,i,used);
            [moving] if (moving) {
                [target,value] var from = target[value];
                [moveOwner,accessState,n,prior,heapCells,from,lengthSlot,i,memOffset,indexUnit,iu,varLo,varHi] var fault = moveOwner(
                    accessState[n-1,1],prior,heapCells[from],lengthSlot[from]==lengthSlot[i],memOffset[i]%2,indexUnit[from],iu,
                    varLo[from]==varLo[i] && varHi[from]==varHi[i]);
                [fault,issue,at,vv] if (fault!="" && issue(at,fault,vv)) {}
            } else { [dynamic] if (dynamic) { [accessState,n] accessState[n-1] = 1; } }
            [memOffset,i,heapTransfer,lengthSlot,moving,target,value,dynamic] memOffset[i]=
                heapTransfer(lengthSlot[i],moving ? memOffset[target[value]] : 0,moving,dynamic,memOffset[i]);
            [used,issue,at,name] if (used<0 && issue(at,"array-size",name)) {}
        }
        [k] if (k=="while") {
            [bindName,invExpr,i,f,invDeps,issue,at,has] if ((!bindName(invExpr[i],f,-1-invDeps[i],0) && issue(at,"type","invariant")) || has(invDeps[i],0,at,0,0)) {}
            [bindName,rankExpr,i,f,rankDeps,issue,at,has] if ((bindName(rankExpr[i],f,-1-rankDeps[i],0) && issue(at,"type","decreases")) || has(rankDeps[i],0,at,0,0)) {}
        }
        [planFlow,statementAfter,i,executable,after,tail,k] var resume = planFlow(statementAfter[i,1],i,
            executable(after[i],statementAfter[after[i]]),tail,k=="while");
        [branch,bindBranches,f,i,n,depth,used,resume,isFailAt,k,target,value,vv] exits = branch ? bindBranches(f,i,n,depth,used,resume) : isFailAt(k,target[value],vv,"failAt");
        // Reuse the binding checked by the move, even if another branch
        // has since reused its destination slot.
        [reserving,op,rhs,dest] if (reserving && op[rhs[dest]]=="id") {
            [target,child,v8,rhs,dest] target[child[v8]]=target[rhs[dest]];
            [slot,child,v8,rhs,dest] slot[child[v8]]=slot[rhs[dest]];
        }
        [after,i] i = after[i];
    }
    [exits] return exits;
}

// A path appends one immutable record per dynamic write, linked to
// earlier writes to the same declaration. Skip disjoint writes,
// stop at a possible alias, and never assume an initial value after havoc.
buffer lastStore[28169];
buffer stores[32768];
buffer axes[1];
// Statement IDs distinguish scalar declarations from arrays for the
// entire project. Scalars record positive havoc epochs. Original arrays
// keep zero and moved arrays keep the negated first declaration ID.
// Project loading clears the slots before IDs can be reused.
buffer localTag[16384];
buffer epoch[1];

// Each region records a possible loop write, independently of the
// actual store executed when proving a step. The table belongs to one
// proof path. An unbounded base or full table hides the entire array under
// a distinct version for this loop. Never recycle a live row.
// Cursors for region records, ordinary stores and whole-array masks.
buffer regionCount[3];
buffer regionHistory[8192];
buffer loopKind[16384];

unverified proc storedCell(d,x,i,at,fallback,window) uses [zeroHistory,heapResult,spec,currentFn,allocationOwner,localTag,growthZero,mappingDepth,formRow,offsetEvidence,knownOrder,storedCell,eachRegion,add,formKind,formA,formB,activeWidth,wide,symbolic,updateValue,issue,liveHistory,regionHistory,stores,historyFirst,historySecond,maskMatch,historyParent,lo,hi,matchCell,snapshotCell,checked,refine,copyVal,interval,walkStep,regionCount,steps,error] {
    // Never cross an unresolved write. Recheck an old index against
    // the saved version only, even if the array was later overwritten.
    // Negative fallback values count pending element transforms.
    // A positive value is an unresolved read from exactly this version.
    // Resolve the allocation once. The caller already selected the
    // version from the local owner, so changing d cannot change i.
    [allocationOwner,d,localTag] d = allocationOwner(d,d<16384 ? localTag[d] : 0);
    [fallback] var revisit = fallback>0;
    [] var match = 0;
    [match,liveHistory,i] while (!match && liveHistory(i)) {
        [walkStep,steps,window,regionCount,i] window = walkStep(steps,window,regionCount,i);
        [window] if (window<0) { [error] error("proof-budget"); }
        [i,regionHistory,window,stores] var entry = i<0 ? regionHistory[window/32768] : stores[i];
        [i] if (i<0) {
            [revisit] if (revisit) {
                [checked,refine,copyVal,x,at] x = checked(refine(copyVal(x,0),at),at);
                [] revisit = 0;
            }
            [maskMatch,lo,x,hi,entry] match = maskMatch(lo[x],hi[x],entry);
        } else {
            [historyFirst,entry] var key = historyFirst(entry);
            [historySecond,entry] var item = historySecond(entry);
            [item] if (!item) {
                // Only stores made after this boundary can affect a new
                // cell. Earlier masks may cover more than the old length.
                [knownOrder,x,key] var side = knownOrder(x,key,0);
                [formRow,x] var shape = formRow[x];
                [side,formKind,shape] if (side==3 && (formKind[shape]=="+" || formKind[shape]=="-")) {
                    [offsetEvidence,formA,formB,shape,formKind,key] side =
                        offsetEvidence(formA[shape],formB[shape],formKind[shape]=="+" ? 1 : -1,key);
                }
                [growthZero,lo,x,hi,key,side] if (growthZero(lo[x],hi[key],side)) {
                    [interval] return interval(0,0,2);
                }
            } else {
                [formKind,item] if (formKind[item]=="each") {
                    [formA,item] var sizeRow = formA[item];
                    [add,x,key,at] var offset = add(x,key,-1,at);
                    [add,offset,sizeRow,at] var past = add(offset,sizeRow,-1,at);
                    [eachRegion,hi,sizeRow,lo,offset,past] match = eachRegion(hi[sizeRow],lo[offset],hi[offset],lo[past],hi[past]);
                    [match] if (match==1) {
                        [fallback] if (fallback<= -32) { [issue,at] issue(at,"proof-budget","nested element transforms"); }
                        // Always replay the older version before the mapping,
                        // never the current chain or the caller's reused frame.
                        [storedCell,d,x,historyParent,i,entry,at,mappingDepth,fallback,window] var old =
                            storedCell(d,x,historyParent(i,entry),at,mappingDepth(fallback),window);
                        [formB,item] var u = formB[item];
                        [activeWidth] var priorWidth = activeWidth[0];
                        [activeWidth,wide,u] activeWidth[0] = wide[u/16];
                        [symbolic,updateValue,u,old] var changed = symbolic(updateValue[u],-old,0);
                        [activeWidth,priorWidth] activeWidth[0] = priorWidth;
                        [changed] return changed;
                    }
                } else {
                    [matchCell,x,key,at] match = matchCell(x,key,at);
                    [match] if (match==1) {
                        [checked,refine,copyVal,item,at] return checked(refine(copyVal(item,0),at),at);
                    }
                }
            }
        }
        // An unresolved alias stops at this exact version, even on a
        // replay. Only a definite miss can move on to the parent.
        [match,historyParent,i,entry] i = match ? i : historyParent(i,entry);
    }
    [match,fallback,zeroHistory,i,d,heapResult,spec,currentFn,interval,snapshotCell,x,at] return
        match && fallback>0 ? fallback : zeroHistory(i,d,heapResult[spec[currentFn[0]]]) ?
        interval(0,0,2) : snapshotCell(d,x,i,at);
}

// A local declaration can survive several iterations. Its declared
// bounds, unlike the current value, apply on every visit. Parameters
// use their immutable input range (including the current split).
unverified proc havocBlock(i,n,site) uses [havocFormal,havocSelect,writeBound,havocTarget,havocCell,projectRegion,effectList,bindFlow,lengthName,rhs,op,spec,target,updateSize,updateParam,varSlot,updateIndex,lower,upper,val,maskRegion,traceOperand,count,child,extent,lhs,localTag,epoch,interval,varLo,varHi,env,yes,no,havocBlock,after,slot,low,high,heapCells,lastStore,regionHistory,regionCount] {
    [i] while (i) {
        [rhs,i] var e = rhs[i];
        // A builder writes only the newly declared array in this block.
        [op,e,spec,target,heapCells,i] var s = op[e]=="call" && !heapCells[i] ? spec[target[e]] : 0;
        // -1 is the direct assignment. Nonnegative entries are the
        // callee's declared writes, in their own parameter coordinates.
        [] var k = -1;
        [k,updateSize,s] while (k<updateSize[s]) {
            // Update rows start at 16. Row zero denotes a direct write.
            [s,k] var u = k<0 ? 0 : s*16+k;
            [updateParam,u] var p = updateParam[u];
            [u,traceOperand,child,e,p,s,count,lhs,i] var ref = u ?
                traceOperand(child[e*8,8],e,p-s*8,count[e]) : lhs[i];
            [updateIndex,u] var idx = updateIndex[u];
            [ref,target] var d = ref ? target[ref] : 0;
            [havocTarget,d,varSlot,n] if (havocTarget(d,d<16384 ? varSlot[d] : 0,n)) {
                [extent,d] if (extent[d]) {
                    // First project a forwarded index as a single cell,
                    // then translate that region by every possible base.
                    // Only a scalar parameter may use the current split.
                    [u,d] var offset = d>=27656 ? -1 : u!=0;
                    [] var span = 0;
                    [offset] while (offset>=0) {
                        // Only a plain index parameter has a declaration to intersect.
                        // Save its callee slot before looking up the caller expression.
                        [havocFormal,offset,op,idx,slot,s] var formal = havocFormal(offset,op[idx]=="id",slot[idx],s);
                        [formal,traceOperand,child,e,count,offset,idx,op,ref] var key = formal ?
                            traceOperand(child[e*8,8],e,formal%8,count[e]) : offset ? idx : op[ref]=="id" ? 0 : child[ref*8];
                        // A whole view starts at zero. Compound expressions have no direct range.
                        [op,key] var isId = op[key]=="id";
                        [isId,key,target] var src = isId ? target[key] : 0;
                        [isId,key,op] var known = isId || !key || op[key]=="num";
                        [d,offset,heapCells,projectRegion,writeBound,havocSelect,havocCell,isId,src,val,key,varLo,low,slot,lower,formal,known,varHi,high,upper,u,extent,p,span] span = projectRegion(
                            writeBound(havocSelect(isId,src,val[key],varLo[src],low[slot[key]]),lower[formal],known,formal!=0,0),
                            writeBound(havocSelect(isId,src,val[key],varHi[src],high[slot[key]]),upper[formal],known,formal!=0,1),
                            offset ? 1 : u ? extent[16384+p] : 1,span/2097152,span%2097152,havocCell(d,offset,heapCells[d]));
                        [offset] offset = offset-1;
                    }
                    [maskRegion,lastStore,d,regionHistory,regionCount,site,u,lengthName,p,span] maskRegion(
                        lastStore[d,1],regionHistory[regionCount[0],1],regionCount[0,1],site,u && lengthName[16384+p] ? 0 : span);
                } else {
                    [localTag,d,epoch] if (localTag[d]!=epoch[0]) {
                        [localTag,d,epoch] localTag[d] = epoch[0];
                        [env,varSlot,d,interval,varLo,varHi] env[varSlot[d]] = interval(varLo[d],varHi[d],1);
                    }
                }
            }
            [k] k = k+1;
        }
        [effectList,s,bindFlow,site] if (effectList[s] && bindFlow(-effectList[s],site,0,0,0,0)) {}
        [yes,i,havocBlock,n,site,no] if ((yes[i] && havocBlock(yes[i],n,site)) || (no[i] && havocBlock(no[i],n,site))) {}
        [after,i] i = after[i];
    }
    [] return 0;
}
unverified proc proveBlock(i) uses [bindFlow,regionCount,nextIndex,stores,hi,narrow,memOffset,compareValues,env,lengthSlot,interval,heapCells,op,heapAction,moveHistory,localTag,lastStore,target,issue,stLine,action,proveLoop,symbolic,rhs,proveBlock,lo,yes,no,after] {
    [bindFlow,i] bindFlow(0,i,0,0,0,0);
    [i] while (i) {
        [action,i] var k = action[i];
        [k] if (k=="while") {
            [proveLoop,i] var loopOut = proveLoop(i);
            [loopOut] if (loopOut) { [loopOut] return loopOut; }
        } else {
            [rhs,i] var e = rhs[i];
            [target,e] var te = target[e];
            [heapAction,heapCells,i,op,e] var mode = heapCells[i] ? heapAction(op[e]) : 0;
            [mode] if (mode==1) {
                [moveHistory,lastStore,te,i,stores,nextIndex,regionCount,memOffset,env,lengthSlot,localTag] var moved =
                    moveHistory(lastStore[te,1],lastStore[i,1],stores[nextIndex(regionCount[1],32768),1],
                        regionCount[1,1],memOffset[i]%2 ? env[lengthSlot[te]] : 0,localTag[i,1],localTag[te],te);
                [moved,issue,stLine,i] if (!moved && issue(stLine[i],"proof-budget","growth history")) {}
            } else { [mode] if (mode==2) {
                // The mapping is zero before the call. Apply the callee's
                // updates to that version without clearing it afterwards.
                [lastStore,i] lastStore[i]=0;
                [symbolic,e] symbolic(e,0,0);
            } else {
                // Only a named owned output may reach a return as a view.
                // Its observable scalar is the declared immutable length.
                [k,op,e,te] if (k=="return" && op[e]=="id" && te>=16384) {
                    [env,lengthSlot,te] return env[lengthSlot[te]];
                }
                [k] if (k!="seal" && k!="release") {
                    [yes,i] var dest = yes[i];
                    [] var v = 0;
                    [k,heapCells,dest,memOffset] if (k=="if" && heapCells[dest] && memOffset[dest]%2) {
                        // Allocation may fail independently on every attempt.
                        // The old owner remains live until the success arm.
                        [stLine,i] var at = stLine[i];
                        [env,lengthSlot,dest] var requested = env[lengthSlot[dest]];
                        [env,memOffset,dest] var reservedSize = env[memOffset[dest]/2];
                        [op,rhs,dest,target] var owner = op[rhs[dest]]=="id" ? target[rhs[dest]] : 0;
                        [owner,env,lengthSlot] var prior = owner ? env[lengthSlot[owner]] : 0;
                        [owner,env,memOffset] var previous = owner ? env[memOffset[owner]/2] : 0;
                        // Equal capacities reuse the mapping and cannot fail
                        // after the logical length checks have passed.
                        [compareValues,reservedSize,interval,at,e,requested,owner,prior,previous] var success =
                            compareValues(reservedSize,interval(1048576,0,2),3,at,e,0) &&
                            (requested==reservedSize || compareValues(requested,reservedSize,3,at,e,0)) &&
                            (!owner || compareValues(prior,requested,3,at,e,0) &&
                                (prior==previous && requested==reservedSize || compareValues(previous,reservedSize,3,at,e,0))) &&
                            (owner && compareValues(previous,reservedSize,2,at,e,0) ||
                                compareValues(interval(0,1,0),interval(1,0,2),2,at,e,0));
                        [success] if (success) {
                            [narrow,lo,reservedSize,hi] narrow(lo[reservedSize,1],hi[reservedSize,1],0,1048576);
                            [narrow,lo,requested,hi] narrow(lo[requested,1],hi[requested,1],0,1048576);
                        }
                        [interval,success] v=interval(success,0,2);
                    } else { [symbolic,e] v = symbolic(e,0,0); }
                    [k] if (k=="return") { [v] return v; }
                    else { [k] if (k=="assert") { [lo,v] if (!lo[v]) { [issue,stLine,i] issue(stLine[i],"assertion","proof required"); } }
                    else {
                        [k,proveBlock,lo,v,yes,i,no,bindFlow] var out = k=="if" ? proveBlock(lo[v] ? yes[i] : no[i]) : bindFlow(0,0,i,v,0,0);
                        [out] if (out) { [out] return out; }
                    } }
                }
            } }
        }
        [after,i] i = after[i];
    }
    [] return 0;
}

// State 1 permits reads and writes, 2 permits reads, 3 is released.
// Branches must agree on every outer resource on paths that rejoin.
// For loops the fall-through state also represents the zero-trip path.
buffer accessState[64];
// A branch at depth d owns one row across both recursive calls.
buffer entryState[3072];
