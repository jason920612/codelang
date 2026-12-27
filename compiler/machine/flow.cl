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

intent HeapSignature(s:1..1024, n:0..8, named:0..1, dynamic:0..1,
        zeroFits:0..1) -> 0..8199 {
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
intent FreshOwner(descriptor:0..24583, owned:0..8199) -> 0..1 {
    uses [];
    ensures result==(owned>=9 && descriptor==16384+owned ? 1 : 0);
}
fn freshOwner implements FreshOwner {
    return [descriptor,owned] = owned>=9 && descriptor-16384==owned ? 1 : 0;
}

// Every return must reference exactly the designated output, never
// a borrowed input, an unrelated local or a scalar pointer value.
intent HeapExit(position[1]:-1..63, dest[1]:0..65535, p:9..8199,
        kind:string, actual:0..65535, declared:1..65535) -> 0..1 {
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

intent BuilderView(named:0..1, actual:0..65535, required:0..65535,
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
    declared:0..65535, valid:0..1) -> 0..2 {
    uses [];
    ensures result==(valid==1 && (operands==marker || operands==marker+1) &&
        requested==declared && requested>0 &&
        (marker==1 || marker==2 && firstName==sourceName && firstName>0) ? marker : 0);
}
proc reservePair implements ReservePair {
    [valid,operands,marker,requested,declared] if (valid==0 || operands<marker || operands>marker+1 ||
        requested!=declared || requested==0) { [] return 0; }
    [marker,firstName,sourceName] return marker==1 ? 1 :
        marker==2 && firstName==sourceName && firstName>0 ? 2 : 0;
}

// For heap declarations the offset field is free. Store the immutable
// capacity slot above the low guard bit. Neither a local nor an array
// can supply a capacity. The length and capacity share the index unit.
intent HeapStorage<i64>(position:0..63, total:0..8, real:0..1,
        minimum:-9223372036854775808..9223372036854775807,
        unit:0..65535, index:0..65535) -> -1..15 {
    uses [];
    ensures result==(position>=total || real==1 || minimum<0 || unit!=0 && unit!=index ?
        -1 : position*2+1) && (result<0 || result%2==1 && result/2==position && result/2<total);
}
proc heapStorage implements HeapStorage {
    [position,total,real,minimum,unit,index] if (position>=total || real==1 || minimum<0 ||
        unit!=0 && unit!=index) { [] return -1; }
    [position] return position*2+1;
}

// Ordinary moves inherit the original allocation size. Clearing the guard
// bit keeps the move from allocating again or changing the visible length.
intent HeapTransfer(length:0..7, source:0..15, moving:0..1) -> 0..14 {
    uses [];
    ensures result==(moving==1 ? source/2 : length)*2 && result%2==0 && result/2==(moving==1 ? source/2 : length);
}
fn heapTransfer implements HeapTransfer {
    return [length,source,moving] = (moving==1 ? source/2 : length)*2;
}

// Only moved arrays have a negative tag. The tag names the first
// declaration, never an intermediate owner or a history version.
intent AllocationOwner<i64>(descriptor:1..24583, tag:-16383..9223372036854775807) -> 1..24583 {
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
intent ZeroHistory(head:-1000000..131056, descriptor:1..24583, owned:0..8199) -> 0..1 {
    uses [FreshOwner];
    ensures result==(head==0 && (descriptor<16384 || owned>=9 && descriptor==16384+owned) ? 1 : 0);
}
proc zeroHistory implements ZeroHistory {
    [head] if (head!=0) { [] return 0; }
    [descriptor,freshOwner,owned] return descriptor<16384 ? 1 : freshOwner(descriptor,owned);
}

intent ViewLength<i64>(p:8..8199, q:0..8199, width:0..1024, real:0..1,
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
    descriptor: 0..24583, minimum: -9223372036854775808..9223372036854775807,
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

// Contracted procedures have only local mutable state. Each local array
// belongs to its declaration, cannot escape and has no aliases.
buffer varLo[24584];
buffer varHi[24584];
// extent is the static allocation bound. A named length is an immutable
// parameter whose actual value is the access bound at every read/write.
buffer extent[24584];
buffer lengthName[24584];
buffer lengthSlot[24584];
// A heap array records its capacity here. Its extent holds at most the
// first 1024 cells, the widest view any other rule can inspect.
buffer heapCells[16384];
buffer typed[16384];
buffer varSlot[16384];
// Temporary descriptors for the current lexical scope only.
buffer declSlot[64];
buffer memOffset[16384];
buffer cellsUsed[1025];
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
// Row i describes a parameter or local. A nonzero signature s instead
// selects its output. Keep numeric spelling identical across all three.
unverified proc showRange(i,s,json) uses [mRecords,mVariantMember,mVariantOutput,num,byte,len,part,heapResult,parameter,op,rhs,viewTail,realVar,realLow,realHigh,realOutLow,realOutHigh,outLo,outHi,outUnit,quote,heapCells,heapHead,formalPosition,typed,varUnit,rangeHead,rangeTail,put,indexUnit,extent,lengthName,showNumber,varLo,varHi,showUnit] {
    [s,formalPosition,i] var p = s ? 0 : formalPosition(i);
    [s,p,typed,i] if (!s && !p && !typed[i]) { [] return 0; }
    [s,heapResult] if (s && heapResult[s]) {
        [put,json] put(json ? "\"heap\"," : "heap ");
        [parameter,heapResult,s] var outputName=parameter[heapResult[s]];
        [json] if (!json) { [put,outputName] return put(outputName); }
        [quote,outputName] return quote(outputName);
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
        [s] if (s) { [put,json] return put(json ? "\"string\"" : "string"); }
        [put,json,p] return put(json ? (p ? "\"string\"]]" : "[0,\"string\"],") : ": string");
    }
    [s] if (!s) {
        [p,heapCells,i] if (!p && heapCells[i]) {
            [put,heapHead,lengthName,i,indexUnit,json,op,rhs] stream put(heapHead(lengthName[i],indexUnit[i],json!=0,op[rhs[i]]=="id"));
        } else {
            [put,rangeHead,extent,i,indexUnit,lengthName,json,p]
                stream put(rangeHead("0123456789",extent[i],indexUnit[i],lengthName[i],json,p!=0));
        }
    }
    [s,realOutLow,realVar,i] if (s ? realOutLow[s] : realVar[i]) {
        [s,realOutLow,realLow,i] var first = s ? realOutLow[s] : realLow[i];
        [s,realOutHigh,realHigh,i] var last = s ? realOutHigh[s] : realHigh[i];
        [s,first,realVar,i] if (s ? first<0 : realVar[i]==2) {
            [put,json] put(json ? "\"f32\"," : "f32 ");
            [first] if (first<0) { [first] first= -first; }
            [first] if (!first) { [] first="-3.4028234663852886e38"; [] last="3.4028234663852886e38"; }
        }
        // An inferred local has no spelling and takes the full finite range.
        [first] if (!first) { [] first = "-1.7976931348623157e308"; [] last = "1.7976931348623157e308"; }
        [json] if (json) { [quote,first] quote(first); } else { [put,first] put(first); }
        [put,json] put(json ? "," : "..");
        [json] if (json) { [quote,last] quote(last); } else { [put,last] put(last); }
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
unverified proc bindFlow(f,i,n,depth,used,tail) uses [mVariantName,mRecordCopyType,mLocalRecordCollision,mRecords,heapExit,heapResult,parameter,make,heapBuilder,builderView,outLo,outHi,outUnit,realOutLow,writeCount,exempt,parameterRow,realVar,heapStorage,heapTransfer,heapLimit,reservePair,count,child,yes,moveOwner,mCatalogName,heapCells,heapExtent,prepareLocal,orderedUse,planFlow,statementAfter,executable,local,nameSlots,varLine,requireWrite,loanCount,updateCount,loc,writeRoot,wide,spec,typed,varLo,varHi,lengthName,setExtent,lengthSlot,localIndex,arity,lower,upper,paramUnit,indexUnit,publishLocal,accessState,transition,bindingFault,bindBranches,beginBinding,writeGate,issue,stLine,fnName,action,flowScope,lhs,op,slot,val,target,declSlot,extent,bindName,deps,rhs,has,variable,fnIndex,addLocal,varSlot,memOffset,cellsUsed,scopeAt,invExpr,invDeps,rankExpr,rankDeps,after] {
    [] var exits = 0;
    [i] while (i) {
        [stLine,i] var at = stLine[i];
        [exits] if (exits) { [issue,at,fnName,f] issue(at,"dead-node",fnName[f]); }
        [action,i] var k = action[i];
        [k] var copying=k=="record-copy";
        [copying] if (copying) { [] k="var"; [action,i,k] action[i]=k; }
        [k] if (k=="do") { [issue,at] issue(at,"unused-result","call"); }
        [beginBinding,orderedUse,f,flowScope,n,k,scopeAt,i] var transfer = beginBinding(orderedUse[f,1],flowScope,n,k,scopeAt[i,1]);
        // A named extent is bound only in the immutable parameter prefix.
        // Resolve it before deciding whether an initializer is scalar.
        [lengthName,i] var key = lengthName[i];
        [heapCells,i] var moving = heapCells[i]==2;
        [] var prior = 0;
        [moving] if (moving) { [] transfer = 1; }
        [key] if (key) {
            [has,deps,i,key,at] has(deps[i],key,at,1,0);
            [spec,f] var base = spec[f]*8;
            [localIndex,local,f,arity,key,nameSlots] var home = localIndex(local[f*64,64],arity[f],key,nameSlots[key/2]);
            [home,mRecords] if (home>=0 && mRecords["@variant"]) {
                [mRecords,base,home] var shape=mRecords[65536+base+home];
                [shape,mRecords,mVariantName] if (shape%16==2 && mRecords[mVariantName(shape/16)]) {
                    [issue,at,key] issue(at,"variant-access",key);
                }
            }
            [] var status = "";
            [heapCells,i] if (heapCells[i]) {
                [home] var argSlot = home<0 ? 0 : home;
                [heapLimit,upper,base,argSlot,memOffset,i,moving] var limit = heapLimit(upper[base+argSlot],memOffset[i] || moving);
                [heapExtent,heapCells,i,lengthSlot,home,declSlot,lower,base,limit,paramUnit,indexUnit,argSlot] status =
                    heapExtent(heapCells[i,1],lengthSlot[i,1],home,declSlot[argSlot],
                        lower[base+argSlot],limit,paramUnit[base+argSlot],indexUnit[i]);
                // Rules shared with other targets see at most 1024 cells.
                [status] if (status=="") {
                    [extent,i,heapCells] extent[i] = heapCells[i]>1024 ? 1024 : heapCells[i];
                }
            } else {
                [setExtent,extent,i,lengthSlot,home,declSlot,lower,base,upper,paramUnit,indexUnit] status =
                    setExtent(extent[i,1],lengthSlot[i,1],home,
                        declSlot[0,8],lower[base,8],upper[base,8],paramUnit[base,8],indexUnit[i]);
            }
            [status] if (status!="") {
                [issue,at,status,key] issue(at,status,key);
            }
        }
        [extent,i] var width = extent[i];
        [rhs,i] var value = rhs[i];
        [lhs,i,transfer,value] var l = transfer ? value : lhs[i];
        [l] if (l) {
            [op,l] if (op[l]=="id") {
                [val,l] var subject = val[l];
                [localIndex,local,f,n,subject,nameSlots] var source = localIndex(local[f*64,64],n,subject,nameSlots[subject/2]);
                [moving,source] if (moving && source>=0) { [accessState,source] prior = accessState[source]; }
                [transition,slot,l,target,accessState,declSlot,source,transfer,k] var fault =
                    transition(slot[l,1],target[l,1],accessState,declSlot,source,transfer,k=="seal");
                // Missing dependencies precede released and read-only errors.
                [transfer,target,l] if (transfer && target[l]) { [has,deps,i,subject,at] has(deps[i],subject,at,1,0); }
                [fault] if (fault) { [issue,at,bindingFault,fault,subject] issue(at,bindingFault(fault),subject); }
            } else {
                [transfer] if (transfer) { [issue,at] issue(at,"resource","array name required"); }
                [bindName,l,f,deps,i] bindName(l,f,-1-deps[i],0);
                [extent,target,l] var d = extent[target[l]] ? target[l] : 0;
                [requireWrite,loanCount,d,updateCount,accessState,slot,l] var allowed = requireWrite(
                    loanCount,d,d>=16384 ? updateCount[d-16384] : 0,accessState[slot[l]]);
                [allowed] if (!allowed) {
                    [issue,loc,l,val,d,at] issue(d ? loc[l] : at,d ? "read-only" : "immutable",val[l]);
                }
            }
        }
        [writeGate,writeRoot,i,k,width,l,op] var branch = writeGate(writeRoot,i,k,width,op[l]=="id",0);
        [heapCells,i,moving,op,value] var constructing=heapCells[i] && !moving && op[value]=="call";
        [constructing] if (constructing) {
            [fnIndex,val,value] var maker=fnIndex[val[value]];
            [maker] if (!maker) {
                [issue,at,mCatalogName,val,value] issue(at,mCatalogName[val[value]] ? "missing-dependency" : "unknown-function",val[value]);
            }
            [spec,maker] var sig=spec[maker];
            [count,value] var supplied=count[value];
            [sig,supplied] var final=sig*8+supplied%8;
            [heapBuilder,i,n,supplied,arity,maker,writeCount,sig,updateCount,final,exempt,heapResult,outLo,outHi,outUnit,realOutLow,typed,varLo,varHi,writeRoot] writeRoot[0]=
                heapBuilder(i,n,supplied,arity[maker],writeCount[sig],updateCount[final],
                    sig && !exempt[maker] && (heapResult[sig] || !outLo[sig] && !outHi[sig] && !outUnit[sig] && !realOutLow[sig]),
                    typed[i] && varLo[i]<=0 && varHi[i]>=0);
            [writeRoot] if (!writeRoot[0]) { [issue,at,val,value] issue(at,"heap-builder",val[value]); }
            [parameterRow,final] var formal=parameterRow(final);
            [child,value,lengthSlot,formal] var sizeExpr=child[value*8+lengthSlot[formal]];
            [builderView,lengthName,formal,op,sizeExpr,val,key,indexUnit,i] var problem=builderView(
                lengthName[formal]!=0,op[sizeExpr]=="id" ? val[sizeExpr] : 0,key,indexUnit[formal],indexUnit[i]);
            [problem] if (problem!="") { [issue,at,problem,val,value] issue(at,problem,val[value]); }
            // A private ABI operand follows the explicit source arguments.
            // It is never counted as a child in the source dependency graph.
            [make,variable,i,at] var destArg=make("heap-output",variable[i],at,0,0);
            [child,value,supplied,destArg] child[value*8+supplied]=destArg;
            [target,destArg,i] target[destArg]=i;
            [slot,destArg,n] slot[destArg]=n;
            [accessState,n] accessState[n]=1;
        }
        [k,op,value,val,fnIndex,mCatalogName] var reserving = k=="if" && op[value]=="call" &&
            val[value]=="reserve" && !fnIndex[val[value]] && !mCatalogName[val[value]];
        [reserving] if (reserving) {
            [yes,i] var dest = yes[i];
            [count,value] var args = count[value];
            [child,value] var first = child[value*8];
            [heapCells,dest,first,child,value] var last = heapCells[dest]==2 ? child[value*8+1] : first;
            [rhs,dest] var sourceExpr = rhs[dest];
            [reservePair,dest,args,heapCells,op,first,val,sourceExpr,last,lengthName,action] var pair =
                reservePair(args,heapCells[dest],
                    op[first]=="id" ? val[first] : 0,op[sourceExpr]=="id" ? val[sourceExpr] : 0,
                    op[last]=="id" ? val[last] : 0,lengthName[dest],action[dest]=="var");
            [pair] if (!pair) { [issue,at] issue(at,"reserve-pair","expected matching heap or move declaration"); }
            [has,deps,i,at] has(deps[i],"reserve",at,1,0);
            [pair] if (pair==2) { [has,deps,i,val,first,at] has(deps[i],val[first],at,1,0); }
            [bindName,last,f,deps,i] bindName(last,f,-1-deps[i],0);
            [args,pair] if (args==pair) {
                // The paired declaration validates the length slot and
                // retains the ordinary heap length diagnostics.
                [memOffset,dest,slot,last] memOffset[dest]=slot[last]*2+1;
            } else {
                [child,value,pair] var capExpr=child[value*8+pair];
                [op,capExpr] if (op[capExpr]!="id") { [issue,at] issue(at,"heap-capacity","parameter required"); }
                [bindName,capExpr,f,deps,i] bindName(capExpr,f,-1-deps[i],0);
                [slot,capExpr] var pos=slot[capExpr];
                [spec,f,pos] var descriptor=spec[f]*8+pos%8;
                [heapStorage,pos,arity,f,realVar,descriptor,lower,paramUnit,indexUnit,dest] var layout=
                    heapStorage(pos,arity[f],realVar[16384+descriptor]!=0,lower[descriptor],paramUnit[descriptor],indexUnit[dest]);
                [layout] if (layout<0) { [issue,at,val,capExpr] issue(at,"heap-capacity",val[capExpr]); }
                [memOffset,dest,layout] memOffset[dest]=layout;
            }
            [orderedUse,f] orderedUse[f]=1;
        }
        [k,heapResult,spec,f] var returning=k=="return" ? heapResult[spec[f]] : 0;
        [returning] if (returning) {
            [heapExit,slot,value,target,returning,op,val,parameter] var allowed=heapExit(
                slot[value,1],target[value,1],returning,op[value],op[value]=="id" ? val[value] : 0,parameter[returning]);
            [allowed] if (!allowed) {
                [issue,at,parameter,returning] issue(at,"heap-return",parameter[returning]);
            }
            [has,deps,i,val,value,at] has(deps[i],val[value],at,1,0);
        }
        [transfer,reserving,returning] if (!transfer && !reserving && !returning) {
            [bindName,value,i,f,deps,branch,k] if (bindName(value,f,-1-deps[i],0)!=(branch || k=="assert")) { [issue,at,k] issue(at,"type",k); }
            [writeRoot] writeRoot[0] = 0;
        }
        [copying,k,mRecords,i] if (copying || k=="set" && mRecords[73736+i]) {
            [l,value,op,child] var operand=l ? l : op[value]=="call" ? child[value*8] : value;
            [operand] while (operand) {
                [target,operand] var home=target[operand];
                [home,operand,l,slot,arity,f,mRecords,spec] var formal=
                    !home && operand!=l && slot[operand]<arity[f] ? mRecords[65536+spec[f]*8+slot[operand]] : 0;
                [home,mRecordCopyType,mRecords,i,formal] if (home>=16384 ||
                        !mRecordCopyType(mRecords[73736+i],mRecords[73736+home],formal)) {
                    [issue,at,val,operand] issue(at,"record-binding",val[operand]);
                }
                [operand,l,value] operand=operand==l ? value : 0;
            }
        }
        [has,deps,i,at] has(deps[i],0,at,0,0);
        [k] if (k=="var") {
            [variable,i] var name = variable[i];
            [mRecords] if (mRecords[0]) {
                // Leaf slots store values. The first also reserves the
                // root for exactly the enclosing lexical scope.
                [mRecords,i] var root=mRecords[73736+i]%65536;
                [root,fnIndex,mCatalogName] if (root>0 && (fnIndex[root] || mCatalogName[root])) { [issue,at,root] issue(at,"reserved",root); }
                [arity,f] var live=arity[f];
                [root,live,n] while (root>=0 && live<n) {
                    [mRecords,declSlot,live] var claimed=mRecords[73736+declSlot[live]]%65536;
                    [mLocalRecordCollision,root,claimed,local,f,live,name] if (mLocalRecordCollision(root,name,claimed,local[f*64+live])) {
                        [issue,at,root,name] issue(at,"duplicate",root ? root : name);
                    }
                    [live] live=live+1;
                }
            }
            [prepareLocal,typed,i,varLo,varHi,wide,spec,f,name,fnIndex,mCatalogName,varSlot,n] var invalid = prepareLocal(
                typed[i,1],varLo[i,1],varHi[i,1],wide[spec[f]],name=="result" || fnIndex[name] || mCatalogName[name],varSlot[i,1],n);
            [invalid] if (invalid!="") {
                [issue,invalid,at,varLine,i,name] issue(invalid=="range" ? at : varLine[i],invalid,invalid=="range" ? "i32" : name);
            }
            [addLocal,local,f,n,name,nameSlots] n = addLocal(local[f*64,64],n,name,nameSlots[name/2,1]);
            [n,width,moving,constructing,op,value,val] if (!n || width && !moving && !constructing && (op[value]!="num" || val[value])) {
                [issue,n,at,varLine,i,name] issue(n ? at : varLine[i],n ? "zero-initializer" : "duplicate",name);
            }
            // Heap storage reserves no static cells, yet it is a resource
            // with the same access states as any other local array.
            [heapCells,i] var dynamic = heapCells[i]!=0;
            [publishLocal,declSlot,accessState,memOffset,i,cellsUsed,f,n,width,used,dynamic] used = publishLocal(
                declSlot,accessState,memOffset[i,1],cellsUsed[f,1],n,dynamic ? 0 : width,i,used);
            [moving] if (moving) {
                [target,value] var from = target[value];
                [moveOwner,accessState,n,prior,heapCells,from,lengthSlot,i,memOffset,indexUnit,varLo,varHi] var fault = moveOwner(
                    accessState[n-1,1],prior,heapCells[from],lengthSlot[from]==lengthSlot[i],memOffset[i]%2,indexUnit[from],indexUnit[i],
                    varLo[from]==varLo[i] && varHi[from]==varHi[i]);
                [fault] if (fault!="") { [issue,at,fault,val,value] issue(at,fault,val[value]); }
            } else { [dynamic] if (dynamic) { [accessState,n] accessState[n-1] = 1; } }
            [dynamic,memOffset,i] if (dynamic && !memOffset[i]) {
                [memOffset,i,heapTransfer,lengthSlot,moving,target,value] memOffset[i]=
                    heapTransfer(lengthSlot[i],moving ? memOffset[target[value]] : 0,moving);
            }
            [used] if (used<0) { [issue,at,name] issue(at,"array-size",name); }
        }
        [k] if (k=="while") {
            [bindName,invExpr,i,f,invDeps] if (!bindName(invExpr[i],f,-1-invDeps[i],0)) { [issue,at] issue(at,"type","invariant"); }
            [has,invDeps,i,at] has(invDeps[i],0,at,0,0);
            [bindName,rankExpr,i,f,rankDeps] if (bindName(rankExpr[i],f,-1-rankDeps[i],0)) { [issue,at] issue(at,"type","decreases"); }
            [has,rankDeps,i,at] has(rankDeps[i],0,at,0,0);
        }
        [planFlow,statementAfter,i,executable,after,tail,k] var resume = planFlow(statementAfter[i,1],i,
            executable(after[i],statementAfter[after[i]]),tail,k=="while");
        [branch,bindBranches,f,i,n,depth,used,resume,k] exits = branch ? bindBranches(f,i,n,depth,used,resume) : k=="return";
        // Reuse the binding checked by the move, even if another branch
        // has since reused its destination slot.
        [reserving,op,rhs,yes,i] if (reserving && op[rhs[yes[i]]]=="id") {
            [child,value] var subjectExpr = child[value*8];
            [rhs,yes,i] var original = rhs[yes[i]];
            [target,subjectExpr,original] target[subjectExpr]=target[original];
            [slot,subjectExpr,original] slot[subjectExpr]=slot[original];
        }
        [after,i] i = after[i];
    }
    [exits] return exits;
}

// A path appends one immutable record per dynamic write, linked to
// earlier writes to the same declaration. Skip disjoint writes,
// stop at a possible alias, and never assume an initial value after havoc.
buffer lastStore[24584];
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
unverified proc havocBlock(i,n,site) uses [lengthName,parameterRow,rhs,op,spec,target,updateSize,updateParam,varSlot,updateIndex,writeBound,lower,upper,val,maskRegion,traceOperand,count,child,extent,lhs,localTag,epoch,interval,varLo,varHi,env,yes,no,havocBlock,after,slot,low,high,heapCells,projectRegion,lastStore,regionHistory,regionCount] {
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
            [u,extent,parameterRow,p] var width = u ? extent[parameterRow(p)] : 1;
            [updateIndex,u] var idx = updateIndex[u];
            [ref,target] var d = ref ? target[ref] : 0;
            [d,varSlot,n] if (d && d<16384 && varSlot[d]<n) {
                [extent,d] if (extent[d]) {
                    // First project a forwarded index as a single cell,
                    // then translate that region by every possible base.
                    // Only a scalar parameter may use the current split.
                    [u] var offset = u!=0;
                    [] var span = 0;
                    [offset] while (offset>=0) {
                        // Only a plain index parameter has a declaration to intersect.
                        // Save its callee slot before looking up the caller expression.
                        [offset,op,idx,slot] var argIndex = offset && op[idx]=="id" ? slot[idx] : -1;
                        [argIndex,s] var formal = argIndex>=0 ? s*8+argIndex : 0;
                        [formal,traceOperand,child,e,argIndex,count,offset,idx,op,ref] var key = formal ?
                            traceOperand(child[e*8,8],e,argIndex,count[e]) : offset ? idx : op[ref]=="id" ? 0 : child[ref*8];
                        // A whole view starts at zero. Compound expressions have no direct range.
                        [op,key,target] var src = op[key]=="id" ? target[key] : -1;
                        [src,key,op] var known = src>=0 || !key || op[key]=="num";
                        [key,val] var value = !key ? 0 : val[key];
                        [heapCells,d,projectRegion,writeBound,src,value,varLo,low,slot,key,lower,formal,known,varHi,high,upper,offset,width,span] span = projectRegion(
                            writeBound(src<0 ? value : src ? varLo[src] : low[slot[key]],lower[formal],known,formal!=0,0),
                            writeBound(src<0 ? value : src ? varHi[src] : high[slot[key]],upper[formal],known,formal!=0,1),
                            offset ? 1 : width,span/2097152,span%2097152,!offset && heapCells[d] ? 1048576 : 1024);
                        [offset] offset = offset-1;
                    }
                    [u,lengthName,parameterRow,p] if (u && lengthName[parameterRow(p)]) { [] span = 0; }
                    [maskRegion,lastStore,d,regionHistory,regionCount,site,span] maskRegion(
                        lastStore[d,1],regionHistory[regionCount[0],1],regionCount[0,1],site,span);
                } else {
                    [localTag,d,epoch] if (localTag[d]!=epoch[0]) {
                        [localTag,d,epoch] localTag[d] = epoch[0];
                        [env,varSlot,d,interval,varLo,varHi] env[varSlot[d]] = interval(varLo[d],varHi[d],1);
                    }
                }
            }
            [k] k = k+1;
        }
        [yes,i] if (yes[i]) { [havocBlock,yes,i,n,site] havocBlock(yes[i],n,site); }
        [no,i] if (no[i]) { [havocBlock,no,i,n,site] havocBlock(no[i],n,site); }
        [after,i] i = after[i];
    }
    [] return 0;
}
// A direct statement supplies i,v. A forwarded write also supplies the
// call, owner, translated index and binding from the caller's frame.
unverified proc checkStore(i,v,e,d,x,binding) uses [writeBorrow,issue,loc,lhs,target,inRange,varLo,varHi,stLine,parameter,variable,extent,env,varSlot,lastStore,proveWindow,recordWrite,remainingWrites,stores,nextIndex,regionCount,spec,currentFn] {
    [e] if (e) {
        [writeBorrow,i,d,x,binding] if (!writeBorrow(i,d,x,binding)) { [issue,loc,e] issue(loc[e],"update-context","borrow"); }
    } else {
        [lhs,i] var l = lhs[i];
        [l,target,i] d = l ? target[l] : i;
        [inRange,v,varLo,d,varHi] if (!inRange(v,varLo[d],varHi[d])) {
            [issue,stLine,i,d,parameter,variable] issue(stLine[i],d>=16384?"update-value":"local-range",d>=16384?parameter[d-16384]:variable[d]);
        }
        [extent,d] if (!extent[d]) { [env,varSlot,d,v] env[varSlot[d]] = v; }
        else {
            [l] if (!l) { [lastStore,d] lastStore[d] = 0; }
            else { [proveWindow,l] x = proveWindow(l,0); }
        }
    }
    [x] if (x) {
        // nextIndex selects the unused row zero when the table is full.
        [recordWrite,remainingWrites,lastStore,d,stores,nextIndex,regionCount,spec,currentFn,x,v] var ok = recordWrite(
            remainingWrites,lastStore[d,1],stores[nextIndex(regionCount[1],32768),1],regionCount[1,1],spec[currentFn[0]],d,x,v);
        [ok] if (ok<0) { [issue,stLine,i] issue(stLine[i],"proof-budget","write history"); }
        [ok] if (!ok) { [issue,stLine,i,parameter,d] issue(stLine[i],"update-multiple",parameter[d-16384]); }
    }
    [] return 0;
}
// A positive row is a function return. Zero falls through, -1 closes an
// induction obligation, with no path from that step directly to the tail.
unverified proc proveLoop(i) uses [loopTurn,storeRow,regionCount,loopKind,lo,symbolic,invExpr,issue,stLine,epoch,havocBlock,yes,scopeAt,corner,rhs,rankExpr,proveBlock,compareValues] {
    [stLine,i] var at = stLine[i];
    [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [issue,at] issue(at,"loop-invariant","entry"); }
    [loopKind,i] var mode = loopKind[i];
    [mode] if (!mode) {
        [symbolic,rhs,i] if (symbolic(rhs[i],0,2)) { [] return 0; }
        // A nested induction can be reached again from a repeated outer
        // body. A whole-array mask must then have a different identity.
        [storeRow,regionCount] var stamp = storeRow(regionCount[2,1],8191);
        [stamp] if (!stamp) { [issue,at] issue(at,"proof-budget","loop regions"); }
        [epoch] epoch[0] = epoch[0]+1;
        [havocBlock,yes,i,scopeAt,stamp] havocBlock(yes[i],scopeAt[i],stamp);
        [corner] corner[0] = 0;
        [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [] return -1; }
    }
    // Sixteen possible body entries plus the final guard at the limit.
    [] var remaining = 17;
    [remaining] while (remaining) {
        [loopTurn,mode,remaining,lo,symbolic,rhs,i] var turn = loopTurn(mode,remaining,lo[symbolic(rhs[i],0,0)]);
        [turn] if (!turn) { [] return 0; }
        [turn] if (turn<0) { [issue,at] issue(at,"update-loop","more than 16 iterations"); }
        [symbolic,rankExpr,i] var before = symbolic(rankExpr[i],0,0);
        [lo,before] if (lo[before]<0) { [issue,at] issue(at,"loop-decreases","negative"); }
        [proveBlock,yes,i] var out = proveBlock(yes[i]);
        [out] if (out) { [out] return out; }
        [lo,symbolic,invExpr,i] if (!lo[symbolic(invExpr[i],0,0)]) { [issue,at] issue(at,"loop-invariant","step"); }
        [symbolic,rankExpr,i] var next = symbolic(rankExpr[i],0,0);
        [compareValues,next,before,at] if (!compareValues(next,before,1,at,0,0)) { [issue,at] issue(at,"loop-decreases","step"); }
        [turn] if (turn==1) { [] return -1; }
        [remaining] remaining = remaining-1;
    }
    [issue,at] return issue(at,"proof-budget","loop iterations");
}
unverified proc proveBlock(i) uses [regionCount,nextIndex,stores,hi,narrow,memOffset,compareValues,env,lengthSlot,interval,heapCells,op,heapAction,moveHistory,localTag,lastStore,target,issue,stLine,action,proveLoop,symbolic,rhs,proveBlock,lo,yes,no,checkStore,after] {
    [i] while (i) {
        [action,i] var k = action[i];
        [k] if (k=="while") {
            [proveLoop,i] var loopOut = proveLoop(i);
            [loopOut] if (loopOut) { [loopOut] return loopOut; }
        } else {
            [rhs,i] var e = rhs[i];
            [heapAction,heapCells,i,op,e] var mode = heapCells[i] ? heapAction(op[e]) : 0;
            [mode] if (mode==1) {
                [target,e] var from=target[e];
                [moveHistory,lastStore,from,i,stores,nextIndex,regionCount,memOffset,env,lengthSlot,localTag] var moved =
                    moveHistory(lastStore[from,1],lastStore[i,1],stores[nextIndex(regionCount[1],32768),1],
                        regionCount[1,1],memOffset[i]%2 ? env[lengthSlot[from]] : 0,localTag[i,1],localTag[from],from);
                [moved] if (!moved) { [issue,stLine,i] issue(stLine[i],"proof-budget","growth history"); }
            }
            [mode] if (mode==2) {
                // The mapping is zero before the call. Apply the callee's
                // updates to that version without clearing it afterwards.
                [lastStore,i] lastStore[i]=0;
                [symbolic,e] symbolic(e,0,0);
            }
            // Only a named owned output may reach a return as a view.
            // Its observable scalar is the declared immutable length.
            [k,op,e,target] if (k=="return" && op[e]=="id" && target[e]>=16384) {
                [env,lengthSlot,target,e] return env[lengthSlot[target[e]]];
            }
            [mode,k] if (!mode && k!="seal" && k!="release") {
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
                        (!owner || compareValues(prior,requested,3,at,e,0)) &&
                        (!owner || prior==previous && requested==reservedSize || compareValues(previous,reservedSize,3,at,e,0)) &&
                        (owner && compareValues(previous,reservedSize,2,at,e,0) ||
                            compareValues(interval(0,1,0),interval(1,0,2),2,at,e,0));
                    [success] if (success) {
                        [narrow,lo,reservedSize,hi] narrow(lo[reservedSize,1],hi[reservedSize,1],0,1048576);
                        [narrow,lo,requested,hi] narrow(lo[requested,1],hi[requested,1],0,1048576);
                    }
                    [interval,success] v=interval(success,0,2);
                } else { [symbolic,e] v = symbolic(e,0,0); }
                [k] if (k=="return") { [v] return v; }
                [k,lo,v] if (k=="assert" && !lo[v]) { [issue,stLine,i] issue(stLine[i],"assertion","proof required"); }
                [k] if (k=="if") {
                    [proveBlock,lo,v,yes,i,no] var out = proveBlock(lo[v] ? yes[i] : no[i]);
                    [out] if (out) { [out] return out; }
                }
                [k] if (k=="var" || k=="set") { [checkStore,i,v] checkStore(i,v,0,0,0,0); }
            }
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
unverified proc bindBranches(f,i,n,depth,used,resume) uses [loopKind,loanCount,loopPlan,mergeAccess,arity,entryState,accessState,bindFlow,yes,saveAccess,accessRow,no,issue,stLine,local] {
    [arity,f] var first = arity[f];
    [first] var j = first;
    [j,n] while (j<n) {
        [saveAccess,entryState,accessRow,depth,accessState,j,first,n] j =
            saveAccess(entryState[accessRow(depth,j),1],accessState[j,1],0,j,first,n);
    }
    [loanCount] var prior = loanCount[0];
    [bindFlow,f,yes,i,n,depth,used,resume] var left = bindFlow(f,yes[i],n,depth+1,used,resume);
    [loopPlan,loopKind,i,prior,loanCount,left] loopKind[i] = loopPlan(prior,loanCount[0],left);
    [first] j = first;
    [j,n] while (j<n) {
        [saveAccess,entryState,accessRow,depth,accessState,j,first,n] j =
            saveAccess(entryState[accessRow(depth,j),1],accessState[j,1],1,j,first,n);
    }
    [bindFlow,f,no,i,n,depth,used,resume] var right = bindFlow(f,no[i],n,depth+1,used,resume);
    [first] j = first;
    [j,n] while (j<n) {
        [mergeAccess,entryState,accessRow,depth,accessState,left,right,j,first,n,f] j =
            mergeAccess(entryState[accessRow(depth,j)],accessState[j,1],left,right,j,first,n,f);
        [j] if (j<0) {
            [issue,stLine,i,local,j] issue(stLine[i],"state-merge",local[-j]);
        }
    }
    [left,right] return left && right;
}
