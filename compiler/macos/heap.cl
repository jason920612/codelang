// Inspect at most four tokens after the opening width bracket. Only
// graph heap declarations have a second bracket. The name itself is
// consumed through the ordinary checked identifier path.
intent ArmWidthName<i64>(position[1]:0..1048575, token[1]:524288..67658620665855, width[1]:-1..0,
        words[4]:0..67658620665855, mode:0..2, marker:1..65535, bracket:1..65535, comma:1..65535) -> 0..4 {
    uses [];
    updates position[0]=(position[0]>1048572 ? 0 : mode==2 ? 0 : mode==0 ? (words[0]/65536%8!=1 ? 0 :
        words[0]%65536==marker && words[1]>=524288 && words[1]/65536%8==1 ? 2 : 1) :
        words[0]/65536%8==3 ? 1 :
        words[0]/65536%8==4 && words[0]%65536==bracket &&
        words[1]/65536%8==3 && words[1]%65536==marker &&
        words[2]/65536%8==4 && words[2]%65536==comma && words[3]>=524288 && words[3]/65536%8==3 ? 4 : 0)<=1 ? position[0] : position[0]+((position[0]>1048572 ? 0 : mode==2 ? 0 : mode==0 ? (words[0]/65536%8!=1 ? 0 :
        words[0]%65536==marker && words[1]>=524288 && words[1]/65536%8==1 ? 2 : 1) :
        words[0]/65536%8==3 ? 1 :
        words[0]/65536%8==4 && words[0]%65536==bracket &&
        words[1]/65536%8==3 && words[1]%65536==marker &&
        words[2]/65536%8==4 && words[2]%65536==comma && words[3]>=524288 && words[3]/65536%8==3 ? 4 : 0)-1);
    updates token[0]=(position[0]>1048572 ? 0 : mode==2 ? 0 : mode==0 ? (words[0]/65536%8!=1 ? 0 :
        words[0]%65536==marker && words[1]>=524288 && words[1]/65536%8==1 ? 2 : 1) :
        words[0]/65536%8==3 ? 1 :
        words[0]/65536%8==4 && words[0]%65536==bracket &&
        words[1]/65536%8==3 && words[1]%65536==marker &&
        words[2]/65536%8==4 && words[2]%65536==comma && words[3]>=524288 && words[3]/65536%8==3 ? 4 : 0)<=1 ? token[0] : words[(position[0]>1048572 ? 0 : mode==2 ? 0 : mode==0 ? (words[0]/65536%8!=1 ? 0 :
        words[0]%65536==marker && words[1]>=524288 && words[1]/65536%8==1 ? 2 : 1) :
        words[0]/65536%8==3 ? 1 :
        words[0]/65536%8==4 && words[0]%65536==bracket &&
        words[1]/65536%8==3 && words[1]%65536==marker &&
        words[2]/65536%8==4 && words[2]%65536==comma && words[3]>=524288 && words[3]/65536%8==3 ? 4 : 0)-1];
    updates width[0]=(position[0]>1048572 ? 0 : mode==2 ? 0 : mode==0 ? (words[0]/65536%8!=1 ? 0 :
        words[0]%65536==marker && words[1]>=524288 && words[1]/65536%8==1 ? 2 : 1) :
        words[0]/65536%8==3 ? 1 :
        words[0]/65536%8==4 && words[0]%65536==bracket &&
        words[1]/65536%8==3 && words[1]%65536==marker &&
        words[2]/65536%8==4 && words[2]%65536==comma && words[3]>=524288 && words[3]/65536%8==3 ? 4 : 0)<=1 ? 0 : -1;
    ensures result==(position[0]>1048572 ? 0 : mode==2 ? 0 : mode==0 ? (words[0]/65536%8!=1 ? 0 :
        words[0]%65536==marker && words[1]>=524288 && words[1]/65536%8==1 ? 2 : 1) :
        words[0]/65536%8==3 ? 1 :
        words[0]/65536%8==4 && words[0]%65536==bracket &&
        words[1]/65536%8==3 && words[1]%65536==marker &&
        words[2]/65536%8==4 && words[2]%65536==comma && words[3]>=524288 && words[3]/65536%8==3 ? 4 : 0);
}
proc armWidthName implements ArmWidthName {
    [position,words,mode,marker,bracket,comma] var form:0..4=position[0]>1048572 ? 0 : mode==2 ? 0 : mode==0 ? (words[0]/65536%8!=1 ? 0 :
        words[0]%65536==marker && words[1]>=524288 && words[1]/65536%8==1 ? 2 : 1) :
        words[0]/65536%8==3 ? 1 :
        words[0]/65536%8==4 && words[0]%65536==bracket &&
        words[1]/65536%8==3 && words[1]%65536==marker &&
        words[2]/65536%8==4 && words[2]%65536==comma && words[3]>=524288 && words[3]/65536%8==3 ? 4 : 0;
    [position,form] position[0]=form<=1 ? position[0] : position[0]+(form-1);
    [token,form,words] token[0]=form<=1 ? token[0] : words[form-1];
    [width,form] width[0]=form<=1 ? 0 : -1;
    [form] return form;
}

intent ArmTextType<i64>(current[1]:524288..67658620665855, mode:0..2, name:1..65535) -> 0..1 {
    uses [];
    ensures result==(current[0]/65536%8==(mode==0 ? 1 : 3) && current[0]%65536==name ? 1 : 0);
}
fn armTextType implements ArmTextType {
    return [current,mode,name] = current[0]/65536%8==(mode==0 ? 1 : 3) && current[0]%65536==name ? 1 : 0;
}

intent ArmLocalType(marked[1]:0..1, unit[1]:0..65535, tag:0..65535, width:-1..1024, named:0..65535) -> -1..2 {
    uses [];
    updates marked[0]=1;
    updates unit[0]=tag;
    ensures result==(width!=0 || named!=0 ? (tag==0 ? 2 : -1) : tag==0 ? 0 : 1);
}
proc armLocalType implements ArmLocalType {
    [marked] marked[0]=1;
    [unit,tag] unit[0]=tag;
    [tag,width,named] return width!=0 || named!=0 ? (tag==0 ? 2 : -1) : tag==0 ? 0 : 1;
}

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
unverified proc readRange(i) uses [armLocalType,wide,armWidthName,tokens,cursor,cellOwner,declareWidth,viewCells,outLo,outHi,outUnit,bounds,lengthName,dimension,indexUnit,varUnit,readWord,typed,wire,need,extent,error,varLo,varHi,integer,currentToken] {
    [wire] var json = wire[0]!=0;
    [cellOwner,i] var owner = cellOwner(i);
    [owner,json,readWord] if (json ? !owner || readWord(",") : readWord("[")) {
        [json] if (json) { [need] need("["); }
        [armWidthName,cursor,currentToken,extent,i,tokens,owner,json] var form=armWidthName(
            cursor,currentToken,extent[i,1],tokens[cursor[0]>1048572 ? 1048572 : cursor[0],4],owner ? 2 : json,"heap","[",",");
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
        [varLo,i,outLo] varLo[i]=outLo[0];
        [varHi,i,outHi] varHi[i]=outHi[0];
        [armLocalType,typed,i,varUnit,outUnit,extent,lengthName] var kind=armLocalType(
            typed[i,1],varUnit[i,1],outUnit[0],extent[i],lengthName[i]);
        [kind] if (kind<0) { [error] error("string-array"); }
        [kind] if (kind!=1) {
            [json,readWord] if (json && readWord(",")) {
                    [varUnit,i,readWord,dimension] varUnit[i] = readWord("null") ? 0 : dimension(0);
                    [indexUnit,i,dimension] indexUnit[i] = dimension(1);
                    [indexUnit,i,kind] if (indexUnit[i] && !kind) { [error] error("index-unit"); }
            } else { [varUnit,i,json,dimension] varUnit[i] = json ? 0 : dimension(1); }
        }
        [json] if (json) { [need] need("]"); [need] need(","); }
    }
    [] return 0;
}
