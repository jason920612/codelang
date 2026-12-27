// Both integer and binary64 constants use the "num" tag. A nonempty
// decimal spelling identifies binary64 even when its key is 1..1024.
intent MachineIntegerLiteral(kind:string, spelling:0..65535) -> 0..1 {
    uses [];
    ensures result==(kind=="num" && spelling==0 ? 1 : 0);
}
fn mIntegerLiteral implements MachineIntegerLiteral {
    return [kind,spelling] = spelling==0 && kind=="num" ? 1 : 0;
}

// The sign marks the first leaf. Keep the declared type with every
// field so a later copy can check the actual in-scope bindings.
intent LocalRecordId<i64>(schema:1..65535, root:1..65535, first:0..1) -> -4294967295..4294967295 {
    uses [];
    ensures result==(first==1 ? schema*65536+root : -(schema*65536+root));
}
fn mLocalRecordId implements LocalRecordId {
    return [first,schema,root] = first==1 ? schema*65536+root : -(schema*65536+root);
}

// A copy may read an immutable numeric formal, or a local field.
// A scalar without a record descriptor and a borrowed view both fail.
intent RecordCopyType<i64>(mark:-4294967295..4294967295,
        owner:-4294967295..4294967295, formal:0..1048575) -> 0..1 {
    uses [];
    requires mark>=65536 || mark<= -65536;
    ensures result==((mark<0 ? -mark : mark)/65536==
        (formal!=0 ? formal/16 : (owner<0 ? -owner : owner)/65536) ? 1 : 0);
}
fn mRecordCopyType implements RecordCopyType {
    return [mark,formal,owner] = (mark<0 ? -mark : mark)/65536==
        (formal!=0 ? formal/16 : (owner<0 ? -owner : owner)/65536) ? 1 : 0;
}

// An index is read once per leaf. Only a literal or a scalar name
// independent of the destination is stable throughout the copy.
intent RecordCopyForm(kind:string, indexKind:string, decimal:0..1) -> 0..1 {
    uses [];
    ensures result==(kind=="id" || kind=="at" &&
        (indexKind=="id" || indexKind=="num" && decimal==0) ? 1 : 0);
}
fn mRecordCopyForm implements RecordCopyForm {
    return [kind,indexKind,decimal] = kind=="id" || kind=="at" &&
        (indexKind=="id" || indexKind=="num" && decimal==0) ? 1 : 0;
}

// The scalar kernel sees just the selected leaf. Every other value
// comes from the same qualified source without calling the kernel.
intent RecordMapSelect<i64>(mapping:0..4294967295, schema:1..65535,
        countIn:0..8, plain:0..1) -> 0..65535 {
    uses [];
    ensures result==(mapping/65536==schema && countIn>0 && plain==1 ? mapping%65536 : 0);
}
fn mRecordMapSelect implements RecordMapSelect {
    return [mapping,schema,countIn,plain] = plain==1 && countIn!=0 && mapping/65536==schema ? mapping%65536 : 0;
}
intent RecordMapLeaf(member:1..65535, selected:0..65535, whole:1..131071,
        partId:1..131071) -> 1..131071 {
    uses [];
    ensures result==(member==selected ? whole : partId);
}
fn mRecordMapLeaf implements RecordMapLeaf {
    return [member,selected,whole,partId] = member==selected ? whole : partId;
}

// Validate the complete source list before projection. A second
// argument can explicitly read the selected field as well. One local
// graph edge then accounts for both reads of the same binding.
intent RecordMapEdge(member:1..65535, selected:0..65535, declared:1..65535,
        root:1..65535, source:1..65535) -> 0..1 {
    uses [];
    requires root!=source;
    ensures result==(selected==0 || declared==root || member==selected && declared!=source ? 1 : 0);
}
fn mRecordMapEdge implements RecordMapEdge {
    return [member,selected,declared,root,source] =
        selected==0 || declared==root || member==selected && declared!=source ? 1 : 0;
}

intent RecordCopyEdge(name:1..65535, source:1..65535, dest:0..65535,
        readPath:1..65535, writePath:1..65535) -> 1..65535 {
    uses [];
    ensures result==(name==source ? readPath : name==dest ? writePath : name);
}
fn mRecordCopyEdge implements RecordCopyEdge {
    return [name,source,readPath,dest,writePath] =
        name==source ? readPath : name==dest ? writePath : name;
}

// One local binding per terminal field. Fixed record arrays use an
// array per field, preserving the declared element and index units.
intent LocalRecordField<i64>(name[1]:0..65535, extentCell[1]:0..1024,
        indexCell[1]:0..65535, path:1..65535, width:0..1024,
        indexTag:0..65535, owner[1]:-4294967295..4294967295, root:-4294967295..4294967295) -> 0..0 {
    uses [];
    updates name[0]=path;
    updates extentCell[0]=width;
    updates indexCell[0]=indexTag;
    updates owner[0]=root;
    ensures result==0;
}
proc mLocalRecordField implements LocalRecordField {
    [name,path] name[0]=path;
    [extentCell,width] extentCell[0]=width;
    [indexCell,indexTag] indexCell[0]=indexTag;
    [owner,root] owner[0]=root;
    [] return 0;
}

// Initialization mode 0 needs a named source, 1 supplies literal zero,
// and 2 supplies every leaf individually. Arrays still require zero.
intent LocalRecordCheck(root:string, namedLength:0..1, mode:0..2,
        reservedName:0..1, declared:1..65535, copied:0..65535, array:0..1) -> string {
    uses [];
    ensures result==(root=="result" || reservedName==1 || copied>0 && (declared!=copied || array==1) ?
        "record-binding" : namedLength==1 ? "record-length" : mode==2 && array==1 ?
        "record-array-initializer" : copied==0 && mode==0 ? "zero-initializer" : "");
}
proc mLocalRecordCheck implements LocalRecordCheck {
    [root,reservedName] if (root=="result" || reservedName==1) { [] return "record-binding"; }
    [copied,declared,array] if (copied!=0 && (copied!=declared || array==1)) { [] return "record-binding"; }
    [namedLength] if (namedLength==1) { [] return "record-length"; }
    [mode,array] if (mode==2 && array==1) { [] return "record-array-initializer"; }
    [mode,copied] return copied==0 && mode==0 ? "zero-initializer" : "";
}

// The expected path is always the next leaf of the declared type.
// Preserve the source position of the individual expression in reports.
intent RecordInitializer(root:string, key:string, expected:string, line:1..129048577,
        declaration[1]:0..129048577, statement[1]:0..129048577) -> 0..1 {
    uses [RecordKey];
    requires #root>0 && #root<=63 && #key>0 && #key<=63 && #expected>0 && #expected<=63;
    updates declaration[0]=line;
    updates statement[0]=line;
    ensures result==(#root+#key<=62 && root+"."+key==expected ? 1 : 0);
}
proc mRecordInitializer implements RecordInitializer {
    [declaration,line] declaration[0]=line;
    [statement,line] statement[0]=line;
    [mRecordKey,root,key,expected] return mRecordKey(root,key)==expected ? 1 : 0;
}

intent LocalRecordCollision(root:0..65535, name:1..65535, claimed:-65535..65535,
        other:1..65535) -> 0..1 {
    uses [];
    ensures result==(root==0 ? (name==claimed ? 1 : 0) :
        (root==claimed || root==other ? 1 : 0));
}
proc mLocalRecordCollision implements LocalRecordCollision {
    [root] if (root==0) { [name,claimed] return name==claimed ? 1 : 0; }
    [root,claimed,other] return root==claimed || root==other ? 1 : 0;
}

// Projection claims are shared across a function. The actual name
// binding ends at block exit, just like a scalar local.
intent LocalRecordType(claim:-65536..65536, schema:1..65535) -> 0..1 {
    uses [];
    ensures result==(claim==0 || claim== -1-schema ? 1 : 0);
}
fn mLocalRecordType implements LocalRecordType {
    return [claim,schema] = claim==0 || claim== -1-schema ? 1 : 0;
}

// Zero broadcasts a scalar. A malformed subtree cannot be repaired by
// combining it with a scalar or with a slice of any width.
intent MachineLaneCount(left:-1..1024, right:-1..1024) -> -1..1024 {
    uses [];
    ensures result==(left<0 || right<0 || left>0 && right>0 && left!=right ? -1 :
        left==0 ? right : left);
}
fn mLaneCount implements MachineLaneCount {
    return [left,right] = left==0 ? right : right==0 || left==right ? left : -1;
}

// A negative start already fails in lane zero. Check the addition before
// evaluating it, so an invalid index never overflows the compiler itself.
intent MachineLaneIndex<i64>(base:-9223372036854775808..9223372036854775807, lane:0..1023) -> -1..9223372036854775807 {
    uses [];
    ensures result==(base<0 || base>9223372036854775807-lane ? -1 : base+lane);
}
fn mLaneIndex implements MachineLaneIndex {
    return [base,lane] = base<0 || base>9223372036854775807-lane ? -1 : base+lane;
}

// Codelang compiler. Zero is the sentinel for empty lists and empty strings.
// Token kinds: identifier, integer, quoted string, punctuation.
// Reserve a page for each file plus the maximum number of additional
// pages covered by earlier bytes. No two files can claim the same page.
// Pages 0..32 belong to the manifest or the standalone input. Both
// ordinary projects and separate builds tag all selected members.
intent SourcePage(file:1..1024, prior:0..67108864) -> 33..3104 {
    uses [];
    ensures result==32+file+prior/32768 &&
        (result-(32+file))*32768+prior%32768==prior &&
        prior%32768>=0 && prior%32768<32768;
}
fn mSourcePage implements SourcePage {
    return [file,prior] = 32+file+prior/32768;
}

intent SourceTag(cell[1]:0..65568, file:1..1024, offset:0..32) -> 0..65568 {
    uses [];
    updates cell[0] = cell[0]==0 ? file*64+offset : cell[0];
    ensures result==(cell[0]!=0 ? 0 : file*64+offset)
        && (result==0 || result/64==file && result%64==offset);
}
proc mSourceTag implements SourceTag {
    [cell] var old = cell[0];
    [cell,old,file,offset] cell[0] = old!=0 ? old : file*64+offset;
    [old,cell] return old!=0 ? 0 : cell[0];
}

intent SourceOwner(position:0..129048577, tag:0..65568) -> 0..1024 {
    uses [SourceFile];
    ensures result==(tag==0 ? position/2000000 : tag/64);
}
fn mSourceOwner implements SourceOwner {
    return [tag,sourceFile,position] = tag==0 ? sourceFile(position) : tag/64;
}

intent SourceNumber(position:0..129048577, tag:0..65568) -> 0..2097152 {
    uses [SourceLine];
    ensures result==(tag==0 ? position%2000000 : tag%64*32768+position%32768+1);
}
fn mSourceNumber implements SourceNumber {
    return [tag,sourceLine,position] = tag==0 ? sourceLine(position) : tag%64*32768+position%32768+1;
}

// A line inside a page recovers both its page and its one-based
// line number from the packed coordinate and the matching page tag.
intent PageCoordinate(page:33..3104, offset:0..32, within:0..32767) -> 1081344..102793215 {
    uses [];
    ensures result==(page+offset)*32768+within &&
        result/32768==page+offset && result%32768==within;
}
fn mPageCoordinate implements PageCoordinate {
    return [page,offset,within] = (page+offset)*32768+within;
}

intent SourceCoordinate(file:0..1024, page:0..3104, lineIndex:1..1048577) -> 1..129048577 {
    uses [SourcePosition,PageCoordinate];
    requires page>=33 || page==0 && file<=64;
    ensures result==(page==0 ? file*2000000+lineIndex :
        (page+(lineIndex-1)/32768)*32768+(lineIndex-1)%32768);
}
proc mCoordinate implements SourceCoordinate {
    [page] if (page==0) { [sourcePosition,file,lineIndex] return sourcePosition(file,lineIndex); }
    [lineIndex] var offset = (lineIndex-1)/32768;
    [lineIndex] var within = (lineIndex-1)%32768;
    [mPageCoordinate,page,offset,within] return mPageCoordinate(page,offset,within);
}

buffer mSourcePages[4096];

buffer tokens[1048576];
buffer cursor[1];
buffer currentToken[1];
buffer files[1025];
buffer tails[1025];
buffer fileCount[1];

unverified proc issue(at,code,detail) uses [mRecords,mGenericKey,mModuleName,mFileModule,mGenericReport,mFlags,mProofSite,currentFn,reportProcs,diagnostics,diagnosticError,warn,files,mSourcePages,mSourceOwner,mSourceNumber,warnNum,failAt] {
    [mFlags,mProofSite,currentFn] if (mFlags[18] && mProofSite[0] && currentFn[0]) {
        [mProofSite,at] mProofSite[0] = at;
        [mProofSite,code] mProofSite[2] = code;
        [reportProcs,mProofSite] reportProcs(mProofSite[1] ? 7 : 6);
    }
    [diagnostics] if (diagnostics[0]) { [diagnosticError,at,code,detail] diagnosticError(at,code,detail); }
    [warn,files,mSourcePages,mSourceOwner,at] warn(files[mSourceOwner(at,mSourcePages[at/32768])]); [warn] warn(":");
    [warnNum,mSourcePages,mSourceNumber,at] warnNum(mSourceNumber(at,mSourcePages[at/32768])); [warn] warn(": ");
    [mRecords] if (mRecords["@generic"]) {
        [mModuleName,mFileModule,mSourceOwner,at,mSourcePages] var instance=mModuleName[mFileModule[mSourceOwner(at,mSourcePages[at/32768])]];
        [instance,mRecords,mGenericKey] var descriptor=instance ? mRecords[mGenericKey(instance)] : 0;
        [descriptor] if (descriptor) {
            [warn,mGenericReport,instance,descriptor] warn(mGenericReport(instance,descriptor%65536,descriptor/65536,0));
        }
    }
    [failAt,code,detail] return failAt(0,code,detail);
}

unverified proc lex(src,start,file,page) uses [mCoordinate,byte,len,issue,tokens,encodeToken,decode,part,scanKind,documentMode,symbolWidth,literalWidth,nameStep,digit] {
    [] var i = 0;
    [] var lineIndex = 1;
    [mCoordinate,file,page,lineIndex] var lineNo = mCoordinate(file,page,lineIndex);
    [start] var n = start;
    [n] if (n>1048575) { [issue,lineNo] issue(lineNo,"limit","tokens"); }
    [byte,src] if (byte(src,0)==239 && byte(src,1)==187 && byte(src,2)==191) { [] i = 3; }
    [len,src] var end = len(src);
    [] var mode = 0;
    [i,end] while (i < end) {
        [i] var a = i;
        [byte,src,i] var c = byte(src,i);
        [i] i = i + 1;
        [scanKind,c] var category = scanKind(c);
        [category] if (category<=0) {
            [category] if (category<0) {
                [lineIndex] lineIndex = lineIndex+1;
                [mCoordinate,file,page,lineIndex] lineNo = mCoordinate(file,page,lineIndex);
            }
        } else {
            [n,start] if (n==start) {
                [documentMode,mode,c] mode = documentMode(mode,c);
                [mode] if (!mode) { [issue,lineNo] issue(lineNo,"syntax","graph comment"); }
            }
            [category,symbolWidth,c,byte,src,i,mode] var width = category==4 ? symbolWidth(c,byte(src,i),mode) : 1;
            [width] if (width<0) { [issue,lineNo] issue(lineNo,"syntax","graph punctuation"); }
            [width] if (!width) {
                [byte,src,i] while (byte(src,i) && byte(src,i)!=10) { [i] i = i+1; }
            } else {
                [n] if (n >= 1048575) { [issue,lineNo] issue(lineNo,"limit","tokens"); }
                [] var spelling = 0;
                [category] if (category==3) {
                    [] var decoded = 0;
                    [byte,src,i] var ch = byte(src,i);
                    [ch] while (ch!=34) {
                        [literalWidth,ch,byte,src,i,decoded] var step = literalWidth(ch,ch==92 ? byte(src,i+1) : 0,decoded);
                        [step] if (!step) { [issue,lineNo] issue(lineNo,"syntax","string"); }
                        [i,step] i = i+step;
                        [decoded] decoded = decoded+1;
                        [byte,src,i] ch = byte(src,i);
                    }
                    [decode,part,src,a,i] spelling = decode(part(src,a+1,i-a-1));
                    [i] i = i+1;
                } else {
                    [category] if (category==1) {
                        // scanKind has already accepted the first byte.
                        [] var used = 1;
                        [used] while (used>=0) {
                            [a,used] i = a+used;
                            [nameStep,used,byte,src,i] used = nameStep(used,byte(src,i),0);
                        }
                        [used] if (used< -1) { [issue,lineNo] issue(lineNo,"limit","name"); }
                    } else {
                        [category] if (category==2) {
                            [digit,byte,src,i] while (digit(byte(src,i))) { [i] i = i+1; }
                            // A point between digits starts a binary64 fraction, so a
                            // range keeps both of its points. Graphs quote the spelling.
                            [mode,byte,src,i,digit] if (mode==1 && byte(src,i)==46 && digit(byte(src,i+1))) {
                                [i] i = i+1;
                                [digit,byte,src,i] while (digit(byte(src,i))) { [i] i = i+1; }
                                [byte,src,i] if (byte(src,i)==101 || byte(src,i)==69) {
                                    [byte,src,i] var mark = byte(src,i+1)==43 || byte(src,i+1)==45 ? i+2 : i+1;
                                    [digit,byte,src,mark] if (digit(byte(src,mark))) {
                                        [mark] i = mark;
                                        [digit,byte,src,i] while (digit(byte(src,i))) { [i] i = i+1; }
                                    }
                                }
                            }
                        } else { [a,width] i = a+width; }
                    }
                    [part,src,a,i] spelling = part(src,a,i-a);
                }
                [tokens,n,encodeToken,lineNo,category,spelling] tokens[n] = encodeToken(lineNo,category,spelling);
                [n] n = n+1;
            }
        }
    }
    [tokens,n,encodeToken,lineNo] tokens[n] = encodeToken(lineNo,0,0);
    [n] return n;
}
unverified proc error(code) uses [mProofSite,top,issue,row,tokenText,currentToken] {
    [code,mProofSite] if (code=="proof-budget" && mProofSite[0]) {
        [issue,mProofSite,code,top] return issue(mProofSite[0],code,
            mProofSite[1] ? "cached steps" : top[0]==32767 ? "symbolic rows or steps" : "steps");
    }
    [issue,row,code,tokenText,currentToken] return issue(row(currentToken),code,tokenText(currentToken[0]));
}
unverified proc need(s) uses [readWord,issue,row,currentToken] {
    [readWord,s,issue,row,currentToken] return readWord(s) ? 0 : issue(row(currentToken),"expected",s);
}
buffer wire[1];
// A positive spelling probes a delimiter. Zero consumes any token,
// -1 reads quoted text, -2 reads a source or graph identifier.
// Only a quoted identifier requires scanning before advancing.
unverified proc readWord(request) uses [wordMode,wire,tokenKind,currentToken,nameStep,byte,tokenText,pop,cursor,tokens,nextToken,error,wordError] {
    [wordMode,request,wire,tokenKind,currentToken] var used = wordMode(request,wire[0],tokenKind(currentToken[0]));
    [used] while (used>=0) {
        [nameStep,used,byte,tokenText,currentToken] used = nameStep(used,byte(tokenText(currentToken[0]),used),1);
    }
    [pop,cursor,currentToken,tokens,nextToken,request,used] var value =
        pop(cursor,currentToken,tokens[nextToken(cursor,currentToken)],request,used);
    [value,error,wordError] return value<0 ? error(wordError(value)) : value;
}
// Modes 0..3 read only integers. Add 4 for an expression or range that
// also permits a real spelling. The graph quotes all real spellings.
// Defer graph integer canonicality until the whole token is classified.
unverified proc integer(mode) uses [readWord,wire,tokenText,currentToken,integerToken,tokenKind,byte,error,len,decimalStep,realToken,realWord,integerHead,realUnchecked,realEdge,capture,put,finish,realParse,realNone,issue,row,decimalValue] {
    [mode,readWord] var minus = mode%4==2 && readWord("-");
    [mode,wire] var json = mode==3 || wire[0]!=0;
    [tokenText,currentToken] var raw = tokenText(currentToken[0]);
    [integerToken,mode,json,minus,tokenKind,currentToken,byte,raw] var form =
        integerToken(mode%4,json,minus,tokenKind(currentToken[0]),byte(raw,0));
    [form] if (!form) { [error] error("expected-integer"); }
    [form] var neg = form==2 || form==4;
    [form] var first = form==4;
    [first] var i = first;
    [len,raw] var end = len(raw);
    [] var x = 0;
    [] var decision = 0;
    [i,end,decision] while (i<end && !decision) {
        [raw,i,byte] var c = byte(raw,i);
        [x] if (x<=0) { [decimalStep,x,c,neg] x = decimalStep(x,c,neg); }
        [x] if (x>0) {
            [realToken,mode,json,form,i,first,c,byte,raw] decision =
                realToken(mode,json,form,i>first,c,c==46 ? byte(raw,i+1) : 0);
        }
        [i] i = i+1;
    }
    [realWord,decision,x,neg,form,json,integerHead,end,first,byte,raw,realUnchecked] var route =
        realWord(decision,x,neg,form>2,json,integerHead(json,neg,end-first,byte(raw,first)),realUnchecked[0]!=0);
    [route] if (route<0) { [error] error("range"); }
    [route] if (route==3) { [realEdge,raw] realEdge[0]=raw; [] return 0; }
    [route] if (route) {
        [route] if (route==2) {
            [capture] capture(); [put] put("-"); [put,raw] put(raw);
            [finish] raw = finish();
        }
        [realParse,raw] x = realParse(raw);
        [x,realNone] if (x==realNone()) { [issue,row,currentToken,raw] issue(row(currentToken),"f64-literal",raw); }
    } else {
        [mode] if (mode>=4) { [realEdge] realEdge[0]=0; }
        [decimalValue,x,neg] x = decimalValue(x,neg);
    }
    [readWord] readWord(0);
    [x] return x;
}

// Each edge declaration is checked for exact set equality.
buffer edge[65536];
// Seen entries carry the resolved spec on a contract's uses list.
// Pure body reads carry slot + 2. Calls and other lists use marker 1.
buffer seen[65536];
buffer edgeTop[1];
// Binding alternates between a statement and its function's uses.
// Keep both indexes live without changing the original declaration order.
buffer edgeIndex[65536];
buffer edgeWindow[4];
// A positive reference binds a name. Zero checks the entire list for
// unused declarations. Only a context query may pass -1 to read a name.
unverified proc has(list,name,at,reference,owner) uses [edgeWindow,edge,seen,scanEdge,indexEdge,edgeIndex,indexedEdge,recordDependency,edgeFault,issue] {
    [list] var d = list;
    [d] while (d>0) {
        [scanEdge,list,d,edge,name,seen,edgeWindow,owner] d = scanEdge(list,d,edge[d],name,seen[d],edgeWindow[owner]);
    }
    // Slot zero is empty. Only a failed short scan builds the index.
    [d,list] var stop = d==-65535 ? list : 0;
    [edge,stop] while (edge[stop]) {
        [indexEdge,edgeIndex,edge,stop,owner] stop = indexEdge(edgeIndex[edge[stop],1],owner,stop);
    }
    [indexedEdge,edgeIndex,name,owner,list,edgeWindow,d,stop] var k = indexedEdge(edgeIndex[name],owner,list,edgeWindow,d,stop);
    [recordDependency,seen,k,edge,name,reference] var ok = recordDependency(seen[k,1],edge[k],name,reference);
    [ok] if (!ok) {
        [issue,at,edgeFault,name,edge,k] issue(at,edgeFault(name,edge[k]),name?name:edge[k]);
    }
    [k] return k;
}
unverified proc edges() uses [nextIndex,error,need,edgeTop,readWord,declareEdge,edgeIndex,edgeWindow,issue,row,edge,currentToken,finishEdges,seen] {
    [need] need("[");
    [edgeTop,nextIndex] var base = nextIndex(edgeTop[0],65536);
    [base] if (!base) { [error] error("limit"); }
    [base] var i = base;
    [readWord] if (!readWord("]")) {
        // Parsing can resume after the contracted functions were bound.
        // Only the statement half of each name is reused by the parser.
        [edgeWindow] edgeWindow[0] = 0;
        [] var more = 1;
        [more] while (more) {
            [readWord] var name = readWord(-2);
            [declareEdge,edgeIndex,name,edge,i,base] i = declareEdge(edgeIndex[name,1],edge[i,1],base,i,name);
            [i] if (i<0) { [issue,row,name,currentToken] issue(row(currentToken),"duplicate",name); }
            [i] if (!i) { [error] error("limit"); }
            [readWord] more = readWord(",");
        }
        [need] need("]");
    }
    [finishEdges,edgeTop,base,i,edge,seen] return finishEdges(edgeTop,base,i,edge[i],seen[i]);
}
// Shared expression graph. Nodes have up to eight ordered operand edges.
buffer eTop[1];
buffer op[131072];
buffer val[131072];
buffer loc[131072];
buffer count[131072];
buffer child[1048576];
// Magnitude is height. Negative iff the subtree reads result.
buffer height[131072];
buffer slot[131072];
buffer target[131072];
// Children are finished before the parent is allocated. The current
// level's slots cannot be reused by any nested expression. Both input
// formats agree on edge order, unary minus and literal slice widths.
buffer pendingArgs[512];
unverified proc make(k,v,at,n,level) uses [issue,nextIndex,eTop,newExpression,markResult,op,val,loc,height,takeOperand,pendingArgs,pendingSlot,childEdge,attachOperand,count,child] {
    [nextIndex,eTop] var e = nextIndex(eTop[0],131072);
    [e] if (!e) { [issue,at] issue(at,"limit","expressions"); }
    [newExpression,eTop,op,e,val,loc,height,markResult,k,v,at] newExpression(
        eTop,op[e,1],val[e,1],loc[e,1],height[e,1],markResult(k,v,"id","at","span","result"),v,at);
    [] var j = 0;
    [j,n] while (j<n) {
        [takeOperand,pendingArgs,pendingSlot,level,j,e] var a = takeOperand(pendingArgs[pendingSlot(level,j),1],e);
        [childEdge,e,j] var edgeId = childEdge(e,j);
        [attachOperand,count,e,height,child,edgeId,eTop,a] var attached = attachOperand(
            count[e,1],height[e,1],child[edgeId,1],e,eTop[0],a,height[a],edgeId);
        [attached] if (!attached) {
            [issue,at] issue(at,"limit","expression height");
        }
        [j] j = j+1;
    }
    [e] return e;
}
// A negative name supplies the completed first child of a source operator.
// The two unused parser arguments then hold its optional second and third children.
// Otherwise positive forms are graph nodes, and -9 and -8 are source brackets and calls.
unverified proc readOperands(k,nameOrFirst,at,depth,level,form) uses [realCast,realUnchecked,mRecords,tokenKind,tokenText,tokens,nextToken,cursor,row,mVariantMember,target,error,readWord,peek,issue,graphExpr,parseExpr,pendingSlot,saveOperand,pendingArgs,eTop,need,op,val,make,currentToken,readyTag,saveDirect,mIntegerLiteral,realText] {
    [] var n = 0;
    [nameOrFirst] if (nameOrFirst<0) {
        [saveDirect,pendingArgs,pendingSlot,level,nameOrFirst,depth,form,eTop] n =
            saveDirect(pendingArgs[pendingSlot(level,0),3],nameOrFirst,depth,form,eTop[0]);
        [] nameOrFirst = 0;
    } else {
        [form,error] var close = form ? (form==-8 ? ")" : "]") : error("operator");
        [form,readWord,peek,close,currentToken] var more = form>0 ? readWord(",") : peek(currentToken,"$string")!=close;
        [more] while (more) {
            [n] if (n>=8) { [issue,at] issue(at,"arity","too many arguments"); }
            // A variant is created directly at a consuming call site.
            // Parse the value once and retain the label's source position.
            [form,mRecords,tokenKind,currentToken,tokenText,tokens,nextToken,cursor] var construct=form== -8 &&
                mRecords["@variant"] && tokenKind(currentToken[0])==1 && tokenText(tokens[nextToken(cursor,currentToken)])=="{";
            [construct] if (construct) {
                [n] if (n>=7) { [issue,at] issue(at,"arity","too many arguments"); }
                [readWord] var schema=readWord(-2);
                [need] need("{");
                [row,currentToken] var site=row(currentToken);
                [readWord] var label=readWord(-2);
                [mRecords,mVariantMember,schema,label] if (!mRecords[mVariantMember(schema,label)]) {
                    [issue,site,label] issue(site,"variant-case",label);
                }
                [need] need(":");
                [make,label,site] var tagId=make("case",label,site,0,0);
                [target,tagId,schema] target[tagId]=schema;
                [saveOperand,pendingArgs,pendingSlot,level,n,tagId,eTop] n=
                    saveOperand(pendingArgs[pendingSlot(level,n),1],n,tagId,eTop[0]);
            }
            [saveOperand,pendingArgs,pendingSlot,level,n,form,graphExpr,depth,parseExpr,eTop] n =
                saveOperand(pendingArgs[pendingSlot(level,n),1],n,
                    form>0 ? graphExpr(depth+1) : parseExpr(1,depth+1,level+1),eTop[0]);
            [construct] if (construct) { [need] need("}"); }
            [form,n,readWord] if (form==-9 && n==1 && readWord(":")) {
                [] k = "span";
                [] form = -10;
                [] more = 1;
            } else { [readWord] more = readWord(","); }
        }
        [need,close] need(close);
        [pendingArgs,pendingSlot,level] var width = pendingArgs[pendingSlot(level,1)];
        [readyTag,k,form,n,mIntegerLiteral,op,width,realText,val] var tag = readyTag(
            k,form,n,mIntegerLiteral(op[width],realText[width]),val[width],"neg","slice");
        [tag,op,width] if (tag<0 && op[width]=="id") { [] tag = "slice"; }
        [tag,issue,at,nameOrFirst,k] k = tag>0 ? tag : issue(at,tag ? "slice-length" : "arity",tag ? nameOrFirst : k);
    }
    [form,k,realCast,nameOrFirst] if (form== -8 && k=="call" && realCast(nameOrFirst)) {
        [realUnchecked] if (realUnchecked[0]) { [issue,at] issue(at,"type","cast in unverified definition"); }
        [n] if (n!=1) { [issue,at,nameOrFirst] issue(at,"arity",nameOrFirst); }
        [nameOrFirst] k=nameOrFirst;
        [] nameOrFirst=0;
    }
    [make,k,nameOrFirst,at,n,level] return make(k,nameOrFirst,at,n,level);
}
// A negative literal is one node. Its value is the ordered key.
// An unchecked statement has no parameter or operator types for binary64.
// Reject at the literal, without recursively revisiting both expression trees.
buffer realUnchecked[1];
unverified proc realLiteral(mode,at) uses [realUnchecked,issue,integer,make,realText,realEdge] {
    [integer,mode] var value = integer(mode);
    [realUnchecked,realEdge] if (realEdge[0] && realUnchecked[0]) { [issue,at] issue(at,"type","f64 in unverified definition"); }
    [make,value,at] var e = make("num",value,at,0,0);
    [realText,e,realEdge] realText[e] = realEdge[0];
    [e] return e;
}
unverified proc primary(depth,level) uses [mVariantMember,mEnumIndex,mEnumOrdinal,has,mVariantOffset,mRecordKey,realUnchecked,mRecords,op,target,val,issue,realLiteral,readOperands,row,readWord,parseExpr,need,make,tokenKind,currentToken,peek,operatorClass,byte] {
    [row,currentToken] var at = row(currentToken);
    [readWord] if (readWord("(")) {
        [parseExpr,depth,level] var sub = parseExpr(1,depth+1,level);
        [need] need(")");
        [sub] return sub;
    }
    [peek,currentToken] var prefix = peek(currentToken,"$string");
    [operatorClass,byte,prefix] var family = operatorClass(byte(prefix,0),byte(prefix,1));
    [family] if (family>=5) {
        [readWord] readWord(0);
        [family,tokenKind,currentToken] if (family==6 && tokenKind(currentToken[0])==2) {
            [realLiteral,at] return realLiteral(5,at);
        }
        [readOperands,family,prefix,at,parseExpr,depth,level] return readOperands(
            family==6 ? "neg" : prefix,-parseExpr(8,depth+1,level+1),at,0,level,0);
    }
    [tokenKind,currentToken] var category = tokenKind(currentToken[0]);
    [category] if (category==2) { [realLiteral,at] return realLiteral(4,at); }
    [category] if (category==3) { [make,readWord,at] return make("text",readWord(0),at,0,0); }
    [readWord] var name = readWord(-2);
    [mRecords,name,readWord] if (mRecords["@variant"] && mRecords[name]>=16777216 && readWord("{")) {
        [mRecords,mVariantMember,name] var stride=mRecords[mVariantMember(name,":")];
        [stride] if (!stride) { [issue,at,name] issue(at,"variant-output",name); }
        [readWord] var label=readWord(-2);
        [mRecords,mVariantMember,name] var tag=mRecords[mVariantMember(name,"#")];
        [mEnumIndex,tag] var domain=mEnumIndex[tag];
        [mEnumOrdinal,domain,has,label,at] var ordinal=mEnumOrdinal(
            domain%65536,domain/65536,has(domain%65536,label,at,-1,1));
        [ordinal] if (ordinal<0) { [issue,at,label] issue(at,"variant-case",label); }
        [need] need(":");
        [make,mVariantOffset,ordinal,stride,at] var offset=make("num",mVariantOffset(ordinal,stride),at,0,0);
        [parseExpr,depth,level] var payload=parseExpr(1,depth+1,level+1);
        [need] need("}");
        [readOperands,offset,at,payload,level] var packed=readOperands("+",-offset,at,payload,level,0);
        [target,packed,name] target[packed]=name;
        [val,packed,label] val[packed]=label;
        [packed] return packed;
    }
    [readWord] if (readWord("[")) {
        [readOperands,name,at,depth,level] var element=readOperands("at",name,at,depth,level,-9);
        [mRecords,realUnchecked,readWord] if (mRecords[0] && !realUnchecked[0] && readWord(".")) {
            [op,element] if (op[element]!="at") { [issue,at,name] issue(at,"record-index",name); }
            [mRecordKey,name,readWord] var path=mRecordKey(name,readWord(-2));
            [path] if (!path) { [issue,at,name] issue(at,"record-field-limit",name); }
            // Keep the indexed root until the owning declaration is known.
            [target,element,name] target[element]=name;
            [val,element,path] val[element]=path;
        }
        [element] return element;
    }
    [readWord] if (readWord("(")) { [readOperands,name,at,depth,level] return readOperands("call",name,at,depth,level,-8); }
    [make,name,at] return make("id",name,at,0,0);
}
unverified proc parseExpr(p,depth,level) uses [error,issue,primary,operandFloor,prec,byte,peek,row,readWord,parseExpr,readOperands,need,currentToken] {
    [level] if (level>=64) { [issue,row,currentToken] issue(row(currentToken),"limit","expression height"); }
    [depth] if (depth>128) { [error] error("limit"); }
    [primary,depth,level] var x = primary(depth,level);
    [] var right = 1;
    [right] while (right) {
        [peek,currentToken] var look = peek(currentToken,"$string");
        [operandFloor,prec,byte,look,p] right = operandFloor(prec(byte(look,0),byte(look,1)),p,look=="?");
        [right] if (right) {
            [row,currentToken] var at = row(currentToken);
            [readWord] var k = readWord(0);
            [parseExpr,right,depth,level] var y = parseExpr(right,depth+1,level+1);
            [right] if (right==1) {
                [need] need(":");
                [parseExpr,depth,level] var z = parseExpr(1,depth+1,level+1);
                [readOperands,at,x,y,z,level] return readOperands("?:",-x,at,y,level,z);
            }
            [readOperands,k,at,x,y,level] x = readOperands(k,-x,at,y,level,0);
        }
    }
    [x] return x;
}

// Common function index. Parameters and local slots are scoped per function.
// The second cell is enabled only while reading the raw suffix.
buffer nf[2];
buffer fnName[1409];
buffer fnLine[1409];
buffer arity[1409];
buffer uses[1409];
buffer local[90176];
// The three namespaces have independent tables indexed by interned text.
// Zero denotes absence and cannot be registered as a symbol.
buffer fnIndex[65536];
// Read the identifier once, before publishing any part of its row.
// Intent and implementation names are allowed to coincide.
unverified proc readDeclaration(isIntent) uses [realCast,nextIndex,nf,ns,error,row,currentToken,readWord,registerSymbol,intentIndex,intentName,intentLine,fnIndex,fnName,fnLine,issue] {
    [nextIndex,isIntent,ns,nf] var id = nextIndex(isIntent ? ns[0] : nf[0],nf[1] && !isIntent ? nf[1]+1 : 1025);
    [id] if (!id) { [error] error("limit"); }
    [row,currentToken] var at = row(currentToken);
    [readWord] var name = readWord(-2);
    [isIntent,realCast,name] if (!isIntent && realCast(name)) { [issue,at,name] issue(at,"reserved",name); }
    [isIntent] if (isIntent) {
        [registerSymbol,intentIndex,name,intentName,id,ns,intentLine,at] id =
            registerSymbol(intentIndex[name,1],intentName[id,1],ns,intentLine[id,1],name,id,at);
    } else {
        [registerSymbol,fnIndex,name,fnName,id,nf,fnLine,at] id =
            registerSymbol(fnIndex[name,1],fnName[id,1],nf[0,1],fnLine[id,1],name,id,at);
    }
    [id] if (!id) { [issue,at,name] issue(at,"duplicate",name); }
    [id] return id;
}
// Intent parameters use spec indices, raw procedure parameters use the
// disjoint tail of the function table. Keep locations after parsing ends.
buffer argLine[11272];
// Per-name slot hints are shared across functions. A hit must still match
// the name and the active prefix of the current function's local row.
buffer nameSlots[32768];

// Sequential procedures. Each statement has a declared edge set, plus its
// predecessor in the block. Buffer writes declare the target as well.
buffer nb[1];
buffer bufName[513];
buffer bufLine[513];
buffer size[513];
buffer body[1409];
buffer stTop[1];
buffer action[16384];
buffer stLine[16384];
buffer deps[16384];
buffer lhs[16384];
buffer rhs[16384];
buffer yes[16384];
buffer no[16384];
buffer after[16384];
buffer variable[16384];
buffer varLine[16384];

// Both input formats register through the same two-way map.
buffer bufIndex[65536];
// A vector statement names lanes with slices: target[start, W] = value,
// where every slice outside a call argument has the same literal width W.
// It stands for W ordinary statements in ascending lane order. In lane j a
// slice a[s, W] is the element a[s + j], and all other operands are repeated.
// A scalar target folds the lanes in order. The prover, the reports and the
// backends see only the expanded statements.
// Parsing is finished before expansion, so copies reuse pendingArgs.
unverified proc laneWidth(e,inCall) uses [op,val,child,count,laneWidth,mLaneCount] {
    [op,e] var k = op[e];
    [k] if (k=="slice") {
        [laneWidth,child,e] if (laneWidth(child[e*8],0)) { [] return -1; }
        [inCall,op,val,child,e] return inCall ? 0 : op[child[e*8+1]]=="num" ? val[child[e*8+1]] : -1;
    }
    [] var w = 0;
    [] var j = 0;
    [j,count,e] while (j<count[e]) {
        [laneWidth,child,e,j,k] var inner = laneWidth(child[e*8+j],k=="call");
        [mLaneCount,w,inner] w = mLaneCount(w,inner);
        [w] if (w<0) { [w] return w; }
        [j] j = j+1;
    }
    [w] return w;
}
unverified proc laneCopy(e,lane,level,keep) uses [target,op,loc,val,count,child,realText,make,pendingArgs,pendingSlot,mIntegerLiteral,mLaneIndex,laneCopy,issue] {
    [op,e] var k = op[e];
    [loc,e] var at = loc[e];
    [level] if (level>=60) { [issue,at] issue(at,"limit","expression height"); }
    [k,keep] if (k=="slice" && !keep) {
        [child,e] var start = child[e*8];
        [mIntegerLiteral,op,start,realText] if (mIntegerLiteral(op[start],realText[start])) {
            [mLaneIndex,val,start,lane] var index = mLaneIndex(val[start],lane);
            [index] if (index<0) { [issue,at,val,e] issue(at,"index-range",val[e]); }
            [pendingArgs,pendingSlot,level,make,index,at] pendingArgs[pendingSlot(level,0)] = make("num",index,at,0,0);
        } else {
            [laneCopy,start,lane,level] var base = laneCopy(start,lane,level+2,0);
            [lane] if (lane) {
                [pendingArgs,pendingSlot,level,base] pendingArgs[pendingSlot(level+1,0)] = base;
                [pendingArgs,pendingSlot,level,make,lane,at] pendingArgs[pendingSlot(level+1,1)] = make("num",lane,at,0,0);
                [make,at,level] base = make("+",0,at,2,level+1);
            }
            [pendingArgs,pendingSlot,level,base] pendingArgs[pendingSlot(level,0)] = base;
        }
        [make,val,e,at,level] return make("at",val[e],at,1,level);
    }
    [count,e] var n = count[e];
    [] var j = 0;
    [j,n] while (j<n) {
        [laneCopy,child,e,j,lane,level,k] var copy = laneCopy(child[e*8+j],lane,level+1,k=="call");
        [pendingArgs,pendingSlot,level,j,copy] pendingArgs[pendingSlot(level,j)] = copy;
        [j] j = j+1;
    }
    [make,k,val,e,at,n,level] var r = make(k,val[e],at,n,level);
    [realText,r,e] realText[r] = realText[e];
    // Keep the constructor, direct-argument and indexed-root markers.
    [target,r,e] target[r]=target[e];
    [r] return r;
}
// Called once for each parsed statement, before it is linked to the next.
// The result is the last statement of the expansion, or the statement itself.
unverified proc laneExpand(i,safe) uses [mVariantMember,storeBounds,varLo,varHi,mVariantLimit,typed,readOperands,mMatchStatement,mVariantName,mRecordMapEdge,mRecordMapSelect,mRecordMapName,mRecordMapLeaf,count,mRecordInitializer,edges,need,row,graphExpr,mRecordCopyEdge,edge,edgeWindow,edgeTop,edgeIndex,declareEdge,finishEdges,seen,nextIndex,has,tokenText,mRecordCopyForm,child,mLocalRecordId,mLocalRecordCheck,mLocalRecordField,mLocalRecordType,target,mRecordChild,mRecordSymbol,mRecordKey,mRecords,mEnumIndex,currentFn,nf,contract,variable,varUnit,lengthName,indexUnit,extent,op,val,realText,realVar,varLine,setToken,cursor,currentToken,tokens,readWord,readRange,make,peek,len,byte,part,wire,lhs,rhs,laneWidth,mLaneCount,issue,stLine,storeRow,stTop,error,action,deps,after,laneCopy] {
    [mRecords,i] var copying=mRecords[73736+i];
    [] var selected=0;
    [action,i] if (action[i]=="record") {
        [variable,i] var root=variable[i];
        [varUnit,i] var schema=varUnit[i];
        [varUnit,i] varUnit[i]=0;
        [stLine,i] var at=stLine[i];
        [mRecords,mVariantName,schema] if (mRecords["@variant"] && mRecords[mVariantName(schema)]) {
            [mRecords,mVariantMember,schema] var stride=mRecords[mVariantMember(schema,":")];
            [stride,copying,op,rhs,i,extent,lengthName,mEnumIndex,root] if (!stride || copying ||
                    op[rhs[i]]!="call" || extent[i] || lengthName[i] || mEnumIndex[root]) {
                [issue,at,root] issue(at,"variant-match",root);
            }
            [mVariantName,schema] var unitId=mVariantName(schema);
            [storeBounds,varLo,i,varHi,varUnit,mVariantLimit,mRecords,unitId,stride] storeBounds(
                varLo[i,1],varHi[i,1],varUnit[i,1],0,mVariantLimit(mRecords[unitId],stride),unitId,1);
            [typed,i] typed[i]=1;
            [action,i] action[i]="var";
            // Consume exactly this binding in the immediately following
            // return. The producer is evaluated once even if it writes.
            [peek,currentToken] if (peek(currentToken,"$string")!="[") { [issue,at,root] issue(at,"variant-unhandled",root); }
            [row,currentToken] var site=row(currentToken);
            [edges] var links=edges();
            [readWord] if (!readWord("return")) { [issue,site,root] issue(site,"variant-unhandled",root); }
            [readWord] var handler=readWord(-2);
            [readWord,root] if (!readWord("(") || readWord(-2)!=root) { [issue,site,root] issue(site,"variant-unhandled",root); }
            [need] need(")"); [need] need(";");
            [storeRow,stTop] var next=storeRow(stTop,16383);
            [next] if (!next) { [error] error("limit"); }
            [make,root,site] var word=make("id",root,site,0,0);
            [make,stride,site] var widthId=make("num",stride,site,0,0);
            [readOperands,word,site,widthId] var tagId=readOperands("/",-word,site,widthId,0,0);
            [target,tagId,schema] target[tagId]=schema;
            // Subtraction preserves the symbolic identity of the payload
            // for each known quotient, including a zero case offset.
            [make,root,site] word=make("id",root,site,0,0);
            [make,root,site] var dividend=make("id",root,site,0,0);
            [make,stride,site] widthId=make("num",stride,site,0,0);
            [readOperands,dividend,site,widthId] var index=readOperands("/",-dividend,site,widthId,0,0);
            [make,stride,site] widthId=make("num",stride,site,0,0);
            [readOperands,index,site,widthId] var offset=readOperands("*",-index,site,widthId,0,0);
            [readOperands,word,site,offset] var payload=readOperands("-",-word,site,offset,0,0);
            [target,payload,schema] target[payload]=schema;
            [readOperands,tagId,site,payload] var invocation=readOperands("call",-tagId,site,payload,0,0);
            [val,invocation,handler] val[invocation]=handler;
            [mMatchStatement,stLine,next,deps,action,rhs,site,links,invocation] mMatchStatement(
                stLine[next,1],deps[next,1],action[next,1],rhs[next,1],site,links,"return",invocation);
            [after,i,next] after[i]=next;
            [next] return next;
        }
        [rhs,i] var initial=rhs[i];
        [copying,op,initial] if (!copying && op[initial]=="call") {
            [mRecords,mRecordMapName,mEnumIndex,val,initial] var mapping=mEnumIndex[val[initial]]<0 ?
                0 : mRecords[mRecordMapName(val[initial])];
            [mRecordMapSelect,mapping,schema,count,initial,op,child] selected=mRecordMapSelect(
                mapping,schema,count[initial],op[child[initial*8]]=="id");
            [selected] if (!selected) { [issue,at,val,initial] issue(at,"record-map",val[initial]); }
            // Keep extra arguments independent of the result being built.
            [has,deps,i,val,initial,at] has(deps[i],val[initial],at,1,0);
            [] var n=0;
            [n,count,initial] while (n<count[initial]) {
                [child,initial,n] var argId=child[initial*8+n];
                [op,argId] if (op[argId]!="id" && op[argId]!="num") { [issue,at] issue(at,"record-map","expected scalar"); }
                [op,argId] if (op[argId]=="id") {
                    [val,argId] var key=val[argId];
                    [has,deps,i,key,at] has(deps[i],key,at,1,0);
                    [len,key,root,byte,part] if (len(key)>len(root) && byte(key,len(root))==46 && part(key,0,len(root))==root) {
                        [issue,at,key] issue(at,"record-map-result",key);
                    }
                }
                [n] n=n+1;
            }
            [has,deps,i,at] has(deps[i],0,at,0,0);
            [schema] copying=schema;
        }
        [mLocalRecordCheck,root,lengthName,i,op,initial,val,realText,target,mEnumIndex,copying,schema,extent] var fault=mLocalRecordCheck(
            root,lengthName[i]!=0,!initial ? 2 : op[initial]=="num" && !val[initial] && !realText[initial] && !target[initial] ? 1 : 0,
            mEnumIndex[root]!=0,schema,copying,extent[i]!=0);
        [fault] if (fault!="") { [issue,at,fault,root] issue(at,fault,root); }
        [contract,currentFn,nf] var scope=contract[currentFn[0] ? currentFn[0] : nf[0]];
        [mRecordSymbol,scope,root] var ownerKey=mRecordSymbol(scope,root,0);
        [mLocalRecordType,mRecords,ownerKey,schema] if (!mLocalRecordType(mRecords[ownerKey],schema)) {
            [issue,at,root] issue(at,"record-binding",root);
        }

        [extent,i] var width=extent[i];
        [indexUnit,i] var tag=indexUnit[i];
        [cursor] var saved=cursor[0];
        [mRecords,schema] var layout=mRecords[schema];
        [layout] var start=layout/16/1048576;
        [setToken,cursor,currentToken,start,tokens] setToken(cursor,currentToken,start,tokens[start]);
        [i] var r=i;
        [] var more=1;
        [more] while (more) {
            [readWord] var member=readWord(-2);
            [mRecordKey,root,member] var path=mRecordKey(root,member);
            [path] if (!path) { [issue,at,root] issue(at,"record-field-limit",root); }
            // Projections may have been seen before the local declaration.
            // Check each projected parent, including same-shaped siblings.
            [schema] var parent=schema;
            [] var begin=0;
            [] var k=0;
            [byte,member,k] while (byte(member,k)) {
                [byte,member,k] if (byte(member,k)==46) {
                    [part,path,len,root,k] var prefix=part(path,0,len(root)+1+k);
                    [mRecordChild,mRecords,mRecordSymbol,parent,part,member,begin,k,scope,prefix] parent=mRecordChild(
                        mRecords[mRecordSymbol(parent,part(member,begin,k-begin),2)],
                        mRecords[mRecordSymbol(scope,prefix,0)]);
                    [parent] if (!parent) { [issue,at,prefix] issue(at,"record-binding",prefix); }
                    [k] begin=k+1;
                }
                [k] k=k+1;
            }
            [peek,currentToken] if (peek(currentToken,"$string")!=":") { [issue,at,path] issue(at,"record-storage",path); }
            [mLocalRecordField,variable,r,extent,indexUnit,path,width,tag,mRecords,i,root,mLocalRecordId,schema] mLocalRecordField(
                variable[r,1],extent[r,1],indexUnit[r,1],path,width,tag,mRecords[73736+r,1],mLocalRecordId(schema,root,r==i));
            [readRange,r,varUnit] if (readRange(r) || varUnit[r]=="$string") { [issue,at,path] issue(at,"record-storage",path); }
            [action,r,copying] action[r]=copying ? "record-copy" : "var";
            [varLine,r,i] varLine[r]=varLine[i];
            [stLine,r,at] stLine[r]=at;
            [deps,r,i] deps[r]=deps[i];
            [copying,initial] if (!copying && initial) {
                [rhs,r,i,initial,make,at] rhs[r]=r==i ? initial : make("num",0,at,0,0);
                [realVar,r] if (realVar[r]) { [realText,rhs,r] realText[rhs[r]]="0.0"; }
            }
            [readWord] more=readWord(",");
            [more] if (more) {
                [storeRow,stTop] var next=storeRow(stTop,16383);
                [next] if (!next) { [error] error("limit"); }
                [after,r,next] after[r]=next;
                [next] r=next;
            }
        }
        [setToken,cursor,currentToken,saved,tokens] setToken(cursor,currentToken,saved,tokens[saved]);
        [initial] if (!initial) {
            // Each explicit field owns its edges and source position.
            // The template list gives a finite, ordered completeness check.
            [has,deps,i,at] has(deps[i],0,at,0,0);
            [i] var fieldId=i;
            [fieldId] while (fieldId) {
                [row,currentToken] var line=row(currentToken);
                [peek,currentToken] if (peek(currentToken,"$string")!="[") {
                    [issue,line,variable,fieldId] issue(line,"record-field",variable[fieldId]);
                }
                [deps,fieldId,edges] deps[fieldId]=edges();
                [readWord] var key=readWord(-2);
                [mRecordInitializer,root,key,variable,fieldId,line,varLine,stLine] var matches=mRecordInitializer(
                    root,key,variable[fieldId],line,varLine[fieldId,1],stLine[fieldId,1]);
                [matches] if (!matches) {
                    [issue,line,variable,fieldId] issue(line,"record-field",variable[fieldId]);
                }
                [need] need("=");
                [rhs,fieldId,graphExpr] rhs[fieldId]=graphExpr(0);
                [need] need(";");
                [after,fieldId] fieldId=after[fieldId];
            }
            [peek,currentToken] if (peek(currentToken,"$string")=="[") { [issue,row,currentToken,root] issue(row(currentToken),"record-extra",root); }
            [need] need("}");
            [need] need(";");
        }
        [copying] if (!copying) { [r] return r; }
    }
    [copying,action,i,wire,safe] if (!copying && (action[i]!="set" || wire[0] || !safe)) { [i] return i; }
    [lhs,i] var sink = lhs[i];
    [rhs,i] var whole=rhs[i];
    [whole,selected,child] var value=selected ? child[whole*8] : whole;
    [copying] var schema=copying;
    [deps,i] var declared=deps[i];
    [] var pos=0;
    [] var stop=0;
    [] var lanes=0;
    [schema] if (schema) {
        [sink,value] var operand=sink ? sink : value;
        [operand] while (operand) {
            [child,operand] var subscript=child[operand*8];
            [mRecordCopyForm,op,operand,subscript,realText] if (!mRecordCopyForm(
                    op[operand],op[subscript],realText[subscript]!=0)) {
                [issue,stLine,i] issue(stLine[i],"record-copy","expected name or indexed element");
            }
            // A qualified index could coincide with a projected edge
            // on just one leaf. Reject it before projecting the list.
            [op,operand,subscript] if (op[operand]=="at" && op[subscript]=="id") {
                [val,subscript] var key=val[subscript];
                [] var offset=0;
                [byte,key,offset] while (byte(key,offset)) {
                    [byte,key,offset] if (byte(key,offset)==46) { [issue,stLine,i,key] issue(stLine[i],"record-index",key); }
                    [offset] offset=offset+1;
                }
            }
            [operand,value,op] if (operand==value || op[operand]=="at") {
                [has,declared,val,operand,stLine,i] has(declared,val[operand],stLine[i],1,0);
            }
            [operand,sink,value] operand=operand==sink ? value : 0;
        }
        [mRecords,schema] var layout=mRecords[schema];
        [layout] pos=layout/16/1048576;
        [layout] stop=layout/16%1048576;
        [layout] lanes=layout%16;
    } else {
        [mLaneCount,laneWidth,sink,value] lanes=mLaneCount(laneWidth(sink,0),laneWidth(value,0));
    }
    [lanes] if (lanes<0) { [issue,stLine,i] issue(stLine[i],"lane-width","slices differ"); }
    [lanes] if (!lanes) { [i] return i; }
    [i] var r = i;
    [] var j = 0;
    [j,lanes] while (j<lanes) {
        // An initializer already has a declaration row for every field.
        [j,sink] if (j && !sink) { [after,r] r=after[r]; }
        [j,sink] if (j && sink) {
            [storeRow,stTop] var next = storeRow(stTop,16383);
            [next] if (!next) { [error] error("limit"); }
            [stLine,next,i] stLine[next] = stLine[i];
            [action,next] action[next] = "set";
            // Ordinary vector lanes share the same names.
            [deps,next,i] deps[next] = deps[i];
            [after,r,next] after[r] = next;
            [next] r = next;
        }
        [sink] if (sink) { [lhs,r,laneCopy,sink,j] lhs[r] = laneCopy(sink,j,0,0); }
        [schema] if (!schema) { [rhs,r,laneCopy,value,j] rhs[r]=laneCopy(value,j,0,0); }
        [schema] if (schema) {
            // Walk the flattened declaration exactly once, in field order.
            [pos,stop] if (pos>=stop) { [issue,stLine,i,schema] issue(stLine[i],"record-layout",schema); }
            [tokenText,tokens,pos] var member=tokenText(tokens[pos]);
            [pos,stop,tokenText,tokens] while (pos<stop && tokenText(tokens[pos])!=",") { [pos] pos=pos+1; }
            [pos] pos=pos+1;
            [sink,mRecordKey,val,member,variable,r] var dest=sink ? mRecordKey(val[sink],member) : variable[r];
            [mRecordKey,val,value,member] var source=mRecordKey(val[value],member);
            [dest,source] if (!dest || !source) { [issue,stLine,i,schema] issue(stLine[i],"record-field-limit",schema); }
            [sink] if (sink) {
                [val,lhs,r,dest] val[lhs[r]]=dest;
                [mRecords,r,schema] mRecords[73736+r]=schema*65536;
            }
            [member,selected,mRecordMapLeaf,whole,value] var nodeId=mRecordMapLeaf(member,selected,whole,value);
            [rhs,r,laneCopy,nodeId] rhs[r]=laneCopy(nodeId,0,0,0);
            [member,selected,rhs,r,child] var sourceId=member==selected ? child[rhs[r]*8] : rhs[r];
            [val,sourceId,source] val[sourceId]=source;
            [member,selected] if (member==selected) { [target,rhs,r] target[rhs[r]]= -1; }

            // Project only the declared roots. The normal binder still
            // checks the index dependencies and rejects every extra edge.
            [nextIndex,edgeTop] var base=nextIndex(edgeTop[0],65536);
            [base] if (!base) { [error] error("limit"); }
            [edgeWindow] edgeWindow[0]=0;
            [base] var out=base;
            [declared] var linkId=declared;
            [edge,linkId] while (edge[linkId]) {
                [mRecordMapEdge,selected,member,edge,linkId,val,value,source] if (
                        mRecordMapEdge(member,selected,edge[linkId],val[value],source)) {
                    [mRecordCopyEdge,edge,linkId,val,value,op,sink,source,dest] var name=mRecordCopyEdge(
                        edge[linkId],val[value],op[sink]=="at" ? val[sink] : 0,source,dest);
                    [declareEdge,edgeIndex,name,edge,out,base] out=declareEdge(edgeIndex[name,1],edge[out,1],base,out,name);
                    [out] if (out<0) { [issue,stLine,i,name] issue(stLine[i],"duplicate",name); }
                    [out] if (!out) { [error] error("limit"); }
                }
                [linkId] linkId=linkId+1;
            }
            [finishEdges,edgeTop,base,out,edge,seen] var head=finishEdges(edgeTop,base,out,edge[out],seen[out]);
            [deps,r,head] deps[r]=head;
        }
        [j] j = j+1;
    }
    [r] return r;
}
// Decode one row. A source expression statement begins with a name,
// so its first expression is an assignment target or the complete call.
unverified proc procBlock(safe,json) uses [mRecords,varUnit,need,storeRow,stTop,error,stLine,row,currentToken,deps,edges,readWord,tokens,nextToken,cursor,sourceAction,tokenKind,tokenText,graphExpr,action,varLine,variable,readRange,op,lhs,rhs,actionError] {
    [json] if (json) { [need] need("["); }
    [storeRow,stTop] var i = storeRow(stTop,16383);
    [i] if (!i) { [error] error("limit"); }
    [stLine,i,row,currentToken] stLine[i] = row(currentToken);
    [deps,i,edges] deps[i] = edges();
    [] var k = 0;
    [] var first = 0;
    [json] if (json) {
        [need] need(",");
        [readWord] k = readWord(-1);
        [need] need(",");
    } else {
        [tokens,nextToken,cursor,currentToken] var ahead = tokens[nextToken(cursor,currentToken)];
        // Only identifiers are keywords. A malformed numeric spelling
        // can exceed the string limit and must still reach integer().
        [sourceAction,currentToken,safe,tokenKind,ahead,tokenText] if (tokenKind(currentToken[0])==1 && sourceAction(
            tokenText(currentToken[0]),safe,tokenKind(ahead),tokenText(ahead)=="=" || tokenText(ahead)=="[")) {
            [readWord] k = readWord(0);
        } else {
            [graphExpr,json] first = graphExpr(json);
            [readWord] k = readWord("=") ? "set" : "do";
        }
    }
    [action,i,k] action[i] = k;
    [k] if (k=="var") {
        [varLine,i,row,currentToken] varLine[i] = row(currentToken);
        [variable,i,readWord] variable[i] = readWord(-2);
        [json] if (json) { [need] need(","); }
        [safe] if (safe) {
            [readRange,i] var schema=readRange(i);
            [schema] if (schema) {
                // laneExpand consumes the type before ordinary binding.
                [action,i] action[i]="record";
                [varUnit,i,schema] varUnit[i]=schema;
            }
        }
        [json] if (!json) {
            [need] need("=");
            // The record expander consumes the complete field block.
            [action,i,readWord] if (action[i]=="record" && readWord("{")) { [i] return i; }
        }
    }
    [k] if (k=="set") {
        [json] if (json) { [graphExpr,json] first = graphExpr(json); }
        [op,first,json,safe] if (op[first]!="id" && op[first]!="at" && (json || !safe || op[first]!="slice")) { [error] error("assignment"); }
        [lhs,i,first] lhs[i] = first;
        [json] if (json) { [need] need(","); }
    }
    [k,action,i,safe,json,tokenKind,currentToken,mRecords,tokenText,tokens,nextToken,cursor] if (
        (k=="set" || action[i]=="record") && safe && !json &&
        tokenKind(currentToken[0])==1 && mRecords[tokenText(currentToken[0])]>=16777216 &&
        tokenText(tokens[nextToken(cursor,currentToken)])=="{") {
        [mRecords,i,readWord] mRecords[73736+i]=readWord(-2);
        [need] need("{");
    }
    [k] var branch = k=="if" || k=="while";
    [branch,json] if (branch && !json) { [need] need("("); }
    [rhs,i,k,json,first,graphExpr] rhs[i] = !json && k=="do" ? first : graphExpr(json);
    [mRecords,i] if (mRecords[73736+i]) { [need] need("}"); }
    [branch] if (branch) {
        [need,json] need(json ? "," : ")");
    } else {
        [actionError,k,safe,json,op,rhs,i] var fault = actionError(k,safe,json,op[rhs[i]]=="call");
        [fault] if (fault!="") { [error,fault] error(fault); }
        [json] if (!json) { [need] need(";"); }
    }
    [i] return i;
}

// Storage for procedures.cl. Table sizes follow this frontend's declaration limits.
// Eight origins and their signed displacements. Binding all arguments
// precedes planning. No recursive expression walk can intervene.
buffer loanTerms[16];
buffer guardPairs[16384];
buffer lastGuard[1409];
// Count temporary slots in the existing binding walk. Eager calls and
// binary operators save earlier operands. Lazy branches reuse the same slots.
buffer scratch[1409];
buffer literalCount[1409];
// A checked callee needs an ordinary boundary (1), a direct writer (2),
// both (3), or neither (0). Call slots start at zero. Only the producer
// immediately under a stream statement is marked as a direct writer.
buffer boundaryUse[1025];
buffer pureCount[1];
