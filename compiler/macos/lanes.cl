// The two parser cursors move together. Continue exactly when a
// checked statement has remaining lanes. A zero width ends scalar work.
intent ArmReplay<i64>(lanes[6]:0..67658620665855, position[1]:0..1048575,
        current[1]:524288..67658620665855, branch:0..3) -> 0..3 {
    uses [];
    requires lanes[1]<=1024 && lanes[2]<=1024 && lanes[3]<=1048575 &&
        (lanes[1]>=lanes[2] || lanes[4]>=524288);
    updates lanes[1] = lanes[1]<lanes[2] ? lanes[1]+1 : 0;
    updates lanes[2] = lanes[1]<lanes[2] ? lanes[2] : 0;
    updates position[0] = lanes[1]<lanes[2] ? lanes[3] : position[0];
    updates current[0] = lanes[1]<lanes[2] ? lanes[4] : current[0];
    ensures result==branch;
}
proc armReplay implements ArmReplay {
    [lanes] if (lanes[1]<lanes[2]) {
        [position,lanes] position[0]=lanes[3];
        [current,lanes] current[0]=lanes[4];
        [lanes] lanes[1]=lanes[1]+1;
        [lanes] lanes[2]=lanes[2];
    } else {
        [lanes] lanes[1]=0;
        [lanes] lanes[2]=0;
        [position] position[0]=position[0];
        [current] current[0]=current[0];
    }
    [branch] return branch;
}

// Save the beginning of the target after the declaration list.
intent ArmStart<i64>(lanes[6]:0..67658620665855, position[1]:0..1048575, current[1]:524288..67658620665855, safe:0..1, keyword:0..1) -> 0..1 {
    uses [];
    requires lanes[1]<=1024 && (safe==1 && keyword==0 || lanes[1]==0);
    updates lanes[1]=lanes[1]==0 && keyword==0 ? safe : lanes[1];
    updates lanes[3]=position[0];
    updates lanes[4]=current[0];
    ensures result==keyword;
}
proc armStart implements ArmStart {
    [lanes,keyword] if (lanes[1]==0 && keyword==0) { [lanes,safe] lanes[1]=safe; }
    else { [lanes] lanes[1]=lanes[1]; }
    [lanes,position] lanes[3]=position[0];
    [lanes,current] lanes[4]=current[0];
    [keyword] return keyword;
}

intent ArmHead<i64>(k:string, safe:0..1, ahead:524288..67658620665855,
        assign:1..65535, bracket:1..65535) -> 0..1 {
    uses [];
    ensures result==(k=="if" || k=="while" || k=="var" || k=="return" ||
        safe==1 && k=="assert" && ahead%65536!=assign && ahead%65536!=bracket ||
        ahead/65536%8==1 && (safe==1 ? k=="seal" || k=="release" : k=="stream") ? 1 : 0);
}
fn armHead implements ArmHead {
    return [k,safe,ahead,assign,bracket] =
        k=="if" || k=="while" || k=="var" || k=="return" ||
        safe==1 && k=="assert" && ahead%65536!=assign && ahead%65536!=bracket ||
        ahead/65536%8==1 && (safe==1 ? k=="seal" || k=="release" : k=="stream") ? 1 : 0;
}

// A literal start is folded only after the signed range check.
// Negative results distinguish overflow, unequal widths, an unchanged
// dynamic start, and a dynamic start requiring an explicit addition.
intent ArmDisplacement<i64>(values[2]:-9223372036854775808..9223372036854775807, tag:0..65535,
                            numTag:1..65535, lanes[6]:0..67658620665855) -> -4..9223372036854775807 {
    uses [];
    requires lanes[1]>0 && lanes[1]<=1024;
    ensures result==(lanes[2]!=0 && lanes[2]!=values[1] ? -2 :
        tag!=numTag ? (lanes[1]==1 ? -3 : -4) :
        values[0]<0 || values[0]-1>9223372036854775807-lanes[1] ? -1 : values[0]-1+lanes[1]);
}
fn armDisplacement implements ArmDisplacement {
    return [lanes,values,tag,numTag] = lanes[2]!=0 && lanes[2]!=values[1] ? -2 :
        tag!=numTag ? (lanes[1]==1 ? -3 : -4) :
        values[0]<0 || values[0]-1>9223372036854775807-lanes[1] ? -1 : values[0]-1+lanes[1];
}

// A delayed slice still owns both pending operands. Its width is the
// most recent integer literal. Fold a literal start, drop +0, or reuse
// the width row as the explicit displacement in a dynamic subscript.
intent ArmLane<i64>(laneData[6]:0..67658620665855, lastNode[1]:1..131071, arguments[2]:0..131071,
        kinds[2]:0..65535, operands[2]:-9223372036854775808..9223372036854775807,
        dataSite[1]:0..129048577, levelCell[1]:0..1, shift:-4..9223372036854775807) -> -2..2 {
    uses [];
    requires laneData[1]>0 && laneData[1]<=1024 && laneData[5]<131071 &&
        lastNode[0]>=2 && levelCell[0]==1 && arguments[0]==lastNode[0]-1 && arguments[1]==lastNode[0] && kinds[1]>0 &&
        operands[1]>=1 && operands[1]<=1024;
    updates laneData[2] = operands[1];
    updates laneData[5] = laneData[5]+1;
    updates operands[0] = shift<0 ? operands[0] : shift;
    updates operands[1] = shift== -4 ? laneData[1]-1 : 0;
    updates lastNode[0] = shift== -4 ? lastNode[0] : lastNode[0]-1;
    updates arguments[1] = shift== -4 ? arguments[1] : 0;
    updates kinds[1] = shift== -4 ? kinds[1] : 0;
    updates dataSite[0] = shift== -4 ? dataSite[0] : 0;
    updates levelCell[0] = shift== -4 ? 1 : 0;
    ensures result==(shift== -4 ? 2 : shift== -3 || shift>=0 ? 1 : shift);
}
proc armLane implements ArmLane {
    [laneData,operands] laneData[2]=operands[1];
    [laneData] laneData[5]=laneData[5]+1;
    [operands,shift] operands[0]=shift<0 ? operands[0] : shift;
    [shift] if (shift== -4) {
        [operands,laneData] operands[1]=laneData[1]-1;
        [lastNode] lastNode[0]=lastNode[0];
        [arguments] arguments[1]=arguments[1];
        [kinds] kinds[1]=kinds[1];
        [dataSite] dataSite[0]=dataSite[0];
        [levelCell] levelCell[0]=1;
        [] return 2;
    }
    [operands] operands[1]=0;
    [lastNode] lastNode[0]=lastNode[0]-1;
    [arguments] arguments[1]=0;
    [kinds] kinds[1]=0;
    [dataSite] dataSite[0]=0;
    [levelCell] levelCell[0]=0;
    [shift] return shift== -3 || shift>=0 ? 1 : shift;
}

// Parenthesized expressions and a direct call operand have the same
// precedence as an ordinary root. Only the completed root is borrowed.
intent ArmFloor(look:string, floor:-1..8) -> 0..8 {
    uses [];
    ensures result==(look=="?" ? (floor<=1 ? 1 : 0) :
        look=="||" ? (floor<=2 ? 3 : 0) : look=="&&" ? (floor<=3 ? 4 : 0) :
        look=="==" || look=="!=" ? (floor<=4 ? 5 : 0) :
        look=="<" || look=="<=" || look==">" || look==">=" ? (floor<=5 ? 6 : 0) :
        look=="+" || look=="-" ? (floor<=6 ? 7 : 0) :
        (look=="*" || look=="/" || look=="%") && floor<=7 ? 8 : 0);
}
fn armFloor implements ArmFloor {
    return [look,floor] = look=="?" ? (floor<=1 ? 1 : 0) :
        look=="||" ? (floor<=2 ? 3 : 0) : look=="&&" ? (floor<=3 ? 4 : 0) :
        look=="==" || look=="!=" ? (floor<=4 ? 5 : 0) :
        look=="<" || look=="<=" || look==">" || look==">=" ? (floor<=5 ? 6 : 0) :
        look=="+" || look=="-" ? (floor<=6 ? 7 : 0) :
        (look=="*" || look=="/" || look=="%") && floor<=7 ? 8 : 0;
}

// A quoted punctuation mark remains a literal. Names require their own
// validation path, even if followed by a bracket or parenthesis.
intent ArmAtom<i64>(word[1]:524288..67658620665855, following:524288..67658620665855, group:1..65535, minus:1..65535,
                   bang:1..65535, sizeTag:1..65535, negName:1..65535) -> -4..65535 {
    uses [];
    ensures result==(word[0]/65536%8==2 ? -2 : word[0]/65536%8==3 ? -3 :
        word[0]%65536==group ? -1 : word[0]%65536==minus ? (following/65536%8==2 ? -4 : negName) :
        word[0]%65536==bang || word[0]%65536==sizeTag ? word[0]%65536 : 0);
}
fn armAtom implements ArmAtom {
    return [word,following,group,minus,bang,sizeTag,negName] =
        word[0]/65536%8==2 ? -2 : word[0]/65536%8==3 ? -3 :
        word[0]%65536==group ? -1 : word[0]%65536==minus ? (following/65536%8==2 ? -4 : negName) :
        word[0]%65536==bang || word[0]%65536==sizeTag ? word[0]%65536 : 0;
}

intent ArmConsume(sizeCell[1]: 0..8, levelCell[1]: -64..64, edgeCell[1]: 0..131071,
    parentNode: 1..131071, lastNode[1]: 1..131071, saved[1]: 0..131071,
    subHeight: -64..64, position: 0..7) -> -1..8 {
    uses [AttachOperand,ChildEdge,TakeOperand];
    requires levelCell[0] != 0 && subHeight != 0 && parentNode == lastNode[0] && saved[0] > 0 && saved[0] < parentNode && sizeCell[0]==position && edgeCell[0] == 0;
    updates edgeCell[0] = subHeight == -64 || subHeight == 64 ? edgeCell[0] : saved[0];
    updates saved[0]=0;
    updates levelCell[0] = subHeight == -64 || subHeight == 64 ? levelCell[0] : levelCell[0] < 0 ?
        (subHeight < 0 ? (levelCell[0] < subHeight ? levelCell[0] : subHeight - 1) :
                         (levelCell[0] < -subHeight ? levelCell[0] : -subHeight - 1)) :
        (subHeight < 0 ? (-levelCell[0] < subHeight ? -levelCell[0] : subHeight - 1) :
                         (levelCell[0] > subHeight ? levelCell[0] : subHeight + 1));
    updates sizeCell[0] = subHeight == -64 || subHeight == 64 ? sizeCell[0] : sizeCell[0] + 1;
    ensures result==(subHeight== -64 || subHeight==64 ? -1 : position+1);
}
proc armConsume implements ArmConsume {
    [saved,takeOperand,parentNode] var operand=takeOperand(saved,parentNode);
    [attachOperand,sizeCell,levelCell,edgeCell,parentNode,lastNode,operand,subHeight,childEdge,position] var accepted=
        attachOperand(sizeCell,levelCell,edgeCell,parentNode,lastNode[0],operand,subHeight,childEdge(parentNode,position));
    [accepted,position] return accepted==0 ? -1 : position+1;
}

// A prepared access uses its existing one or two stack entries.
// A source infix has finished all its operands before reaching the reader.
intent ArmOperands<i64>(cells[3]:0..131071, first:-131071..67658620665855, second:0..131071,
        third:-11..131071, latest[1]:0..131071) -> 0..3 {
    uses [SaveDirect];
    requires first<0 ? (cells[0]==0 && cells[1]==0 && cells[2]==0 && third>=0 &&
        (second==0 ? third==0 && -first==latest[0] :
         -first<second && (third==0 ? second==latest[0] : second<third && third==latest[0]))) :
        (third> -11 || (second>2 ? second==latest[0] && cells[0]==0 && cells[1]==0 : cells[0]>0 && (second==1 ? cells[0]==latest[0] && cells[1]==0 :
          cells[0]<cells[1] && cells[1]==latest[0])));
    updates cells[0]=first<0 ? -first : third<= -11 && second>2 ? second : cells[0];
    updates cells[1]=first<0 ? second : cells[1];
    updates cells[2]=first<0 ? third : cells[2];
    ensures result==(first<0 ? (third==0 ? (second==0 ? 1 : 2) : 3) : third<= -11 ? (second==1 || second>2 ? 1 : 2) : 0);
}
proc armOperands implements ArmOperands {
    [first] if (first<0) {
        [cells,first,second,third,latest,saveDirect] var width=saveDirect(cells,first,second,third,latest[0]);
        [width] return width;
    }
    [cells,third,second] cells[0]=third<= -11 && second>2 ? second : cells[0];
    [cells] cells[1]=cells[1];
    [cells] cells[2]=cells[2];
    [third,second] return third<= -11 ? (second==1 || second>2 ? 1 : 2) : 0;
}

intent ArmPayload<i64>(value:-131071..67658620665855) -> 0..65535 {
    uses [];
    ensures result==(value<0 ? 0 : value%65536);
}
fn armPayload implements ArmPayload {
    return [value] = value>0 ? value%65536 : 0;
}

intent ArmOperandFloor(form:-10..10) -> -1..1 {
    uses [];
    ensures result==(form== -8 ? -1 : 1);
}
fn armOperandFloor implements ArmOperandFloor {
    return [form] = form== -8 ? -1 : 1;
}

intent ArmSourceRow<i64>(depth:-67658620665855..128, token[1]:524288..67658620665855) -> 1..129048577 {
    uses [];
    requires depth>=0 || depth<= -524288;
    ensures result==(depth<0 ? -depth/65536/8 : token[0]/65536/8);
}
fn armSourceRow implements ArmSourceRow {
    return [depth,token] = depth<0 ? -depth/65536/8 : token[0]/65536/8;
}

intent ArmLiteral<i64>(depth:-4..64, word[1]:524288..67658620665855, first:0..255) -> -2..2 {
    uses [];
    ensures result==(depth== -3 ? -1 : depth== -2 ? 0 :
        depth>0 && word[0]/65536%8==3 && (first==95 || first>=65 && first<=90 || first>=97 && first<=122) ? -2 : 2);
}
fn armLiteral implements ArmLiteral {
    return [depth,word,first] = depth== -3 ? -1 : depth== -2 ? 0 :
        depth>0 && word[0]/65536%8==3 && (first==95 || first>=65 && first<=90 || first>=97 && first<=122) ? -2 : 2;
}

intent ArmLiteralKind(mode:-2..2) -> string {
    uses [];
    ensures result==(mode== -2 ? "id" : mode== -1 ? "text" : "num");
}
fn armLiteralKind implements ArmLiteralKind {
    return [mode] = mode== -2 ? "id" : mode== -1 ? "text" : "num";
}

intent ArmTake(k: -1..65535) -> -2..0 {
    uses [];
    ensures result==(k==0 ? -2 : 0);
}
fn armTake implements ArmTake {
    return [k] = k==0 ? -2 : 0;
}

intent ArmForm(form:-9..-8) -> string {
    uses [];
    ensures result==(form== -9 ? "at" : "call");
}
fn armForm implements ArmForm {
    return [form] = form== -9 ? "at" : "call";
}

intent ArmAccess(n: 0..2) -> string {
    uses [];
    ensures result==(n==0 ? "slice" : "at");
}
fn armAccess implements ArmAccess {
    return [n] = n==0 ? "slice" : "at";
}


intent ArmTarget(k:string) -> 0..1 {
    uses [];
    ensures result==(k=="id" || k=="at" ? 1 : 0);
}
fn armTarget implements ArmTarget {
    return [k] = k=="id" || k=="at" ? 1 : 0;
}

// Only identifiers and punctuation have bounded keyword or operator
// spellings. Do not pass a long decimal token through a string boundary.
intent ArmSymbol<i64>(word[1]:524288..67658620665855) -> 0..65535 {
    uses [];
    ensures result==(word[0]/65536%8==1 || word[0]/65536%8==4 ? word[0]%65536 : 0);
}
fn armSymbol implements ArmSymbol {
    return [word] = word[0]/65536%8==1 || word[0]/65536%8==4 ? word[0]%65536 : 0;
}

// Decimal scanning is synchronous. No calls back into the parser while
// this cursor is active. Fields are remaining, offset, accumulated value,
// and whether JSON spelling rules apply. Form zero is a token error,
// 1..4 match IntegerToken, and 5 rejects a noncanonical leading zero.
intent ArmBegin<i64>(digitsData[4]:-9223372036854775808..9223372036854775807,
        word[1]:524288..67658620665855, mode:0..3, inputMode[6]:0..67658620665855, minus:0..1, digitCount:0..2147483647, first:0..255, second:0..255) -> 0..5 {
    uses [IntegerToken];
    updates digitsData[0]=digitCount-(first==45 && digitCount>0 ? 1 : 0);
    updates digitsData[1]=(first==45 && digitCount>0 ? 1 : 0);
    updates digitsData[2]=0;
    updates digitsData[3]=inputMode[0]!=0 || mode==3 ? 1 : 0;
    ensures result==(word[0]/65536%8==2 ? ((inputMode[0]!=0 || mode==3) && first==48 && (digitCount!=1 || mode==1 || mode==2 && minus==1) ? 5 : mode==1 || mode==2 && minus==1 ? 2 : 1) :
        word[0]/65536%8==3 && inputMode[0]!=0 && mode==2 && minus==0 ? (first==45 ? (second==48 ? 5 : 4) : first==48 ? 5 : 3) : 0);
}
proc armBegin implements ArmBegin {
    [digitsData,digitCount,first] digitsData[0]=digitCount-(first==45 && digitCount>0 ? 1 : 0);
    [digitsData,digitCount,first] digitsData[1]=(first==45 && digitCount>0 ? 1 : 0);
    [digitsData] digitsData[2]=0;
    [digitsData,inputMode,mode] digitsData[3]=inputMode[0]!=0 || mode==3 ? 1 : 0;
    [integerToken,mode,digitsData,minus,word,first] var tag=integerToken(mode,digitsData[3],minus,word[0]/65536%8,first);
    [tag] if (tag==0) { [] return 0; }
    [tag] if (tag==4) { [second] return second==48 ? 5 : 4; }
    [digitsData,first,digitCount,tag] return digitsData[3]==1 && first==48 && (digitCount!=1 || tag!=1) ? 5 : tag;
}

intent ArmDigit<i64>(digitsData[4]:-9223372036854775808..9223372036854775807, c:0..255, form:0..5) -> 0..1 {
    uses [DecimalStep];
    requires digitsData[0]>0 && digitsData[1]>=0 && digitsData[1]<2147483647;
    updates digitsData[0]=digitsData[0]-1;
    updates digitsData[1]=digitsData[1]+1;
    updates digitsData[2]=(digitsData[2]>0 || c<48 || c>57 || digitsData[2]< -922337203685477580 ? 1 :
        digitsData[2]== -922337203685477580 && c>=56 ?
        (c==56 && form%2==0 ? -9223372036854775808 : 1) : digitsData[2]*10-(c-48));
    ensures result==1;
}
proc armDigit implements ArmDigit {
    [digitsData,decimalStep,c,form] digitsData[2]=digitsData[2]>0 ? 1 : decimalStep(digitsData[2],c,form%2==0 ? 1 : 0);
    [digitsData] digitsData[1]=digitsData[1]+1;
    [digitsData] digitsData[0]=digitsData[0]-1;
    [] return 1;
}
intent ArmNumber<i64>(digitsData[4]:-9223372036854775808..9223372036854775807, form:0..5) -> 0..1 {
    uses [];
    ensures result==(form==0 || form==5 || digitsData[2]>0 ? 0 : digitsData[3]==0 ? 1 : form>2 ? (digitsData[2]< -9007199254740991 ? 1 : 0) : (digitsData[2]>= -9007199254740991 ? 1 : 0));
}
proc armNumber implements ArmNumber {
    [digitsData] var acc=digitsData[2];
    [acc,form] if (form==0 || form==5 || acc>0) { [] return 0; }
    [digitsData] if (digitsData[3]==0) { [] return 1; }
    [form] if (form>2) { [acc] return acc< -9007199254740991 ? 1 : 0; }
    [acc] return acc>= -9007199254740991 ? 1 : 0;
}
intent ArmBlockKind(k:string, safe:0..1) -> 0..3 {
    uses [];
    ensures result==(k=="if" ? 1 : k=="while" ? 3-safe : 0);
}
fn armBlockKind implements ArmBlockKind {
    return [k,safe] = k=="if" ? 1 : k=="while" ? 3-safe : 0;
}

intent ArmValue<i64>(digitsData[4]:-9223372036854775808..9223372036854775807, form:1..4) -> -9223372036854775808..9223372036854775807 {
    uses [DecimalValue];
    requires digitsData[2]<=0 && (form%2==0 || digitsData[2]> -9223372036854775808);
    ensures result==(form%2==0 ? digitsData[2] : -digitsData[2]);
}
proc armValue implements ArmValue {
    [decimalValue,digitsData,form] return decimalValue(digitsData[2],form%2==0 ? 1 : 0);
}

intent ArmSpelling<i64>(token[1]:524288..67658620665855) -> 0..65535 {
    uses [];
    ensures result==(token[0]%65536);
}
fn armSpelling implements ArmSpelling {
    return [token] = token[0]%65536;
}

intent ArmSubscript(level:0..63) -> 8..512 {
    uses [];
    ensures result==(8*(level+1));
}
fn armSubscript implements ArmSubscript {
    return [level] = 8*(level+1);
}

intent ArmIndexError(code:-2..-1) -> string {
    uses [];
    ensures result==(code== -2 ? "lane-width" : "index-range");
}
fn armIndexError implements ArmIndexError {
    return [code] = code== -2 ? "lane-width" : "index-range";
}

intent ArmDelay<i64>(tag:-1..65535, lanes[6]:0..67658620665855, serial:0..131071, sliceTag:1..65535,
                     site:1..129048577, name:0..65535) -> -67658620665855..65535 {
    uses [EncodeToken];
    ensures result==(tag!=sliceTag || lanes[1]==0 ? tag :
        serial!=lanes[5] ? -2 : -((site*8+1)*65536+name));
}
proc armDelay implements ArmDelay {
    [tag,sliceTag,lanes] if (tag!=sliceTag || lanes[1]==0) { [tag] return tag; }
    [serial,lanes] if (serial!=lanes[5]) { [] return -2; }
    [encodeToken,site,name] return -encodeToken(site,1,name);
}

intent ArmTagError(code:-2..0) -> string {
    uses [];
    ensures result==(code== -2 ? "lane-width" : code== -1 ? "slice-length" : "arity");
}
fn armTagError implements ArmTagError {
    return [code] = code== -2 ? "lane-width" : code== -1 ? "slice-length" : "arity";
}
