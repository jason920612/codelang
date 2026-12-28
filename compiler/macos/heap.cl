// Look at four tokens without advancing. Zero means an explicit size,
// one means a bare parameter (which may itself be named heap or move).
// A tagged length carries its complete token, doubled for a free low
// bit that distinguishes the extra brackets in a graph. Move negates it.
intent ArmWidthForm<i64>(words[4]:0..67658620665855, mode:0..2, heapId:1..65535,
                         moveId:1..65535, bracket:1..65535, comma:1..65535) -> -135317241331711..135317241331711 {
    uses [];
    ensures result==(mode==2 ? 0 : mode==0 ? (words[0]/65536%8!=1 ? 0 :
        words[1]>=524288 && words[1]/65536%8==1 && (words[0]%65536==heapId || words[0]%65536==moveId) ?
        (words[0]%65536==moveId ? -2 : 2)*words[1] : 1) :
        words[0]/65536%8==3 ? 1 :
        words[0]/65536%8==4 && words[0]%65536==bracket && words[1]/65536%8==3 &&
        (words[1]%65536==heapId || words[1]%65536==moveId) &&
        words[2]/65536%8==4 && words[2]%65536==comma && words[3]>=524288 && words[3]/65536%8==3 ?
        (words[1]%65536==moveId ? -1 : 1)*(2*words[3]+1) : 0)
        && (result==0 || result==1 || result<= -1048576 || result>=1048576);
}
proc armWidthForm implements ArmWidthForm {
    [mode] if (mode==2) { [] return 0; }
    [mode] if (mode==0) {
        [words] if (words[0]/65536%8!=1) { [] return 0; }
        [words] if (words[1]<524288 || words[1]/65536%8!=1) { [] return 1; }
        [words,heapId,moveId] return words[0]%65536==moveId ? -2*words[1] :
            words[0]%65536==heapId ? words[1]*2 : 1;
    }
    [words] if (words[0]/65536%8==3) { [] return 1; }
    [words,bracket,comma] if (words[0]/65536%8!=4 || words[0]%65536!=bracket ||
        words[1]/65536%8!=3 || words[2]/65536%8!=4 || words[2]%65536!=comma ||
        words[3]<524288 || words[3]/65536%8!=3) { [] return 0; }
    [words,heapId,moveId] return words[1]%65536==moveId ? -2*words[3]-1 :
        words[1]%65536==heapId ? words[3]*2+1 : 0;
}

// The parser consumes the identifier with its normal name checks.
// A truncated lookahead never advances or designates a transfer.
intent ArmWidthName<i64>(position[1]:0..1048575, token[1]:524288..67658620665855,
        width[1]:-1048577..0, form:-135317241331711..135317241331711) -> 0..4 {
    uses [];
    requires form==0 || form==1 || form<= -1048576 || form>=1048576;
    updates position[0]=position[0]>1048572 || (form==0 || form==1) ? position[0] :
        position[0]+(form%2==0 ? 1 : 3);
    updates token[0]=position[0]>1048572 || (form==0 || form==1) ? token[0] : (form<0 ? -form : form)/2;
    updates width[0]=position[0]>1048572 || (form==0 || form==1) ? 0 : form<0 ? -1048577 : -1;
    ensures result==(position[0]>1048572 ? 0 : form==0 || form==1 ? form : form%2==0 ? 2 : 4);
}
proc armWidthName implements ArmWidthName {
    [position,form] var countWords:0..4=position[0]>1048572 ? 0 : form==0 || form==1 ? form : form%2==0 ? 2 : 4;
    [position,countWords] position[0]=countWords<=1 ? position[0] : position[0]+(countWords-1);
    [token,countWords,form] token[0]=countWords<=1 ? token[0] : (form<0 ? -form : form)/2;
    [width,countWords,form] width[0]=countWords<=1 ? 0 : form<0 ? -1048577 : -1;
    [countWords] return countWords;
}

intent ArmTextType<i64>(current[1]:524288..67658620665855, mode:0..2, name:1..65535) -> 0..1 {
    uses [];
    ensures result==(current[0]/65536%8==(mode==0 ? 1 : 3) && current[0]%65536==name ? 1 : 0);
}
fn armTextType implements ArmTextType {
    return [current,mode,name] = current[0]/65536%8==(mode==0 ? 1 : 3) && current[0]%65536==name ? 1 : 0;
}

// Publish the element interval and both scalar tags together.
// Zero is a string, one a scalar integer and two an integer array.
intent ArmLocalType<i64>(marked[1]:0..1, unit[1]:0..65535, tag:0..65535, array:0..1,
        minimum[1]:-9223372036854775808..9223372036854775807,
        maximum[1]:-9223372036854775808..9223372036854775807,
        lowBound:-9223372036854775808..9223372036854775807,
        highBound:-9223372036854775808..9223372036854775807) -> -1..2 {
    uses [];
    updates marked[0]=1;
    updates unit[0]=tag;
    updates minimum[0]=lowBound;
    updates maximum[0]=highBound;
    ensures result==(array==1 ? (tag==0 ? 2 : -1) : tag==0 ? 1 : 0);
}
proc armLocalType implements ArmLocalType {
    [marked] marked[0]=1;
    [unit,tag] unit[0]=tag;
    [minimum,lowBound] minimum[0]=lowBound;
    [maximum,highBound] maximum[0]=highBound;
    [tag,array] return array==1 ? (tag==0 ? 2 : -1) : tag==0 ? 1 : 0;
}

// The bootstrap profile only reads and prints integers and text.
intent ArmRealRuntime(section:0..1) -> string {
    uses [];
    ensures result==(section==0 ? "label io_number;b io_integer;label io_cell;b io_decimal;" : "");
}
fn armRealRuntime implements ArmRealRuntime {
    return [section] = section==0 ? "label io_number;b io_integer;label io_cell;b io_decimal;" : "";
}

// The bootstrap subset has no named heap results.
buffer heapResult[1409];
buffer realVar[27656];
buffer realOutLow[1409];
unverified proc bounds(s,p) uses [armTextType,currentToken,readWord,wide,paramUnit,outUnit,dimension,wire,need,integer,error,lower,upper,outLo,outHi,storeBounds] {
    // Quoted integers still take the numeric path. Both spellings
    // publish one checked interval and its unit after the closing token.
    [wire] var json = wire[0];
    [json,s] var bracket=json && s;
    [bracket] if (bracket) { [need] need("["); }
    [] var lowBound = 0;
    [] var highBound = 536870912;
    [] var tag = "$string";
    [armTextType,currentToken,json] if (armTextType(currentToken,json,"string")) {
        [readWord] readWord(0);
    } else {
        [integer] lowBound = integer(2);
        [need,json] need(json ? "," : "..");
        [integer] highBound = integer(2);
        [s,dimension] tag=s ? dimension(1) : 0;
    }
    [bracket] if (bracket) { [need] need("]"); }
    [] var valid = 0;
    [p] if (p) {
        [storeBounds,lower,p,upper,paramUnit,lowBound,highBound,tag,wide,s] valid =
            storeBounds(lower[p,1],upper[p,1],paramUnit[p,1],lowBound,highBound,tag,wide[s]);
    } else {
        [storeBounds,outLo,s,outHi,outUnit,lowBound,highBound,tag,wide] valid =
            storeBounds(outLo[s,1],outHi[s,1],outUnit[s,1],lowBound,highBound,tag,wide[s]);
    }
    [valid,error] return valid || error("range");
}

// A graph local carries its width and type in one bracketed record.
// Formal views carry a separate width, after the type in a graph and
// before it in source. Only a local can name a length parameter.
unverified proc readRange(i) uses [armLocalType,wide,armWidthForm,armWidthName,tokens,cursor,cellOwner,declareWidth,viewCells,outLo,outHi,outUnit,bounds,lengthName,dimension,indexUnit,varUnit,readWord,typed,wire,need,extent,error,varLo,varHi,integer,currentToken] {
    [wire] var json = wire[0]!=0;
    [cellOwner,i] var owner = cellOwner(i);
    [owner,json,readWord] if (json ? !owner || readWord(",") : readWord("[")) {
        [json] if (json) { [need] need("["); }
        // For a truncated four-token window pass an in-bounds slice.
        // armWidthName ignores its result when the original cursor is too late.
        [armWidthForm,armWidthName,cursor,currentToken,extent,i,tokens,owner,json] var form=armWidthName(
            cursor,currentToken,extent[i,1],armWidthForm(tokens[cursor[0]%1048573,4],owner ? 2 : json,"heap","move","[",","));
        [form] if (form) {
            [lengthName,i,readWord] lengthName[i]=readWord(-2);
            [form] if (form==4) { [need] need("]"); }
        } else {
            [declareWidth,extent,i,viewCells,owner,integer,json] var valid =
                declareWidth(extent[i,1],viewCells[owner,1],integer(0),owner,json);
            [valid] if (!valid) { [error] error("array-size"); }
        }
        [json,owner] if (json && !owner) { [need] need(","); }
        else { [indexUnit,i,dimension] indexUnit[i] = dimension(1); [need] need("]"); }
    }
    [owner,json,readWord] if (!owner && (json || readWord(":"))) {
        [wide] wide[0]=1;
        [bounds] bounds(0,0);
        [armLocalType,typed,i,varUnit,outUnit,extent,lengthName,varLo,varHi,outLo,outHi] var kind=armLocalType(
            typed[i,1],varUnit[i,1],outUnit[0],extent[i] || lengthName[i],varLo[i,1],varHi[i,1],outLo[0],outHi[0]);
        [kind] if (kind<0) { [error] error("string-array"); }
        [kind] if (kind) {
            [json,readWord] if (json && readWord(",")) {
                    [varUnit,i,readWord,dimension] varUnit[i] = readWord("null") ? 0 : dimension(0);
                    [indexUnit,i,dimension] indexUnit[i] = dimension(1);
                    [indexUnit,i,kind] if (indexUnit[i] && kind==1) { [error] error("index-unit"); }
            } else { [varUnit,i,json,dimension] varUnit[i] = json ? 0 : dimension(1); }
        }
        [json] if (json) { [need] need("]"); [need] need(","); }
    }
    [] return 0;
}
