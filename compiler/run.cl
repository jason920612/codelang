// Concrete evaluation uses the resolved, acyclic graph. Each expression
// has one parent and can be active at most once. No recursive evaluation.
buffer evalValue[131072];
unverified proc applyValue(e,frame) uses [mathOp,tryArithmetic,failAt,arithmeticError,spanText,joinText,joinedSize,precedes,len,frameSlot,argumentSlot,logicalWidth,lengthSlot,lengthName,sliceLimit,error,evalValue,extent,memOffset,flowMemory,entryMemory,entrySlot,elementAt,op,env,slot,val,child,target,relation,orderSign,comparisonCode,byte] {
    [op,e] var k = op[e];
    [k] if (k=="num" || k=="text") { [val,e] return val[e]; }
    [k] if (k=="span") {
        [evalValue,child,e] var begin = evalValue[child[e*8]];
        [evalValue,child,e] var end = evalValue[child[e*8+1]];
        [spanText,env,frameSlot,frame,slot,e,begin,end] return spanText(env[frameSlot(frame,slot[e])],begin,end);
    }
    [k] if (k=="id" || k=="slice" || k=="at") {
        [target,e] var owner = target[e];
        [k,extent,owner] if (k=="at" && !extent[owner]) {
            [byte,env,frameSlot,frame,slot,e,evalValue,child] return byte(env[frameSlot(frame,slot[e])],evalValue[child[e*8]]);
        }
        [k,extent,owner] if (k=="id" && !extent[owner]) { [env,frameSlot,frame,slot,e] return env[frameSlot(frame,slot[e])]; }
        [logicalWidth,argumentSlot,frame,env,lengthSlot,owner,lengthName,extent] var available =
            logicalWidth(env[argumentSlot(frame,0),8],lengthSlot[owner],lengthName[owner]!=0,extent[owner]);
        [k,evalValue,child,e] var idx = k=="id" ? 0 : evalValue[child[e*8]];
        [k,available,extent,owner] if (k=="id" && available!=extent[owner]) { [error] error("array-length"); }
        [k] if (k=="slice") {
            [evalValue,child,e] var width = evalValue[child[e*8+1]];
            [idx,sliceLimit,available,width] if (idx<0 || idx>sliceLimit(available,width)) { [error] error("slice-range"); }
        }
        [owner,memOffset,env,argumentSlot,frame,slot,e] var base = owner<16384 ? memOffset[owner] : env[argumentSlot(frame,slot[e])];
        [elementAt,owner,frame,base,available,idx] var address = elementAt(owner,frame,base,available,idx);
        [address] if (address<0) { [error] error("index-range"); }
        [k,address,flowMemory,entryMemory,entrySlot] return k=="at" ?
            (address<1048576 ? flowMemory[address] : entryMemory[entrySlot(address)]) : address;
    }
    [evalValue,child,e] var x = evalValue[child[e*8]];
    [k] if (k=="#") { [len,x] return len(x); }
    [k] if (k=="!") { [x] return !x; }
    [k] if (k=="?:") { [evalValue,child,e,x] return evalValue[child[e*8+(x ? 1 : 2)]]; }
    [k,x] if (k=="&&" && !x) { [] return 0; }
    [k,x] if (k=="||" && x) { [] return 1; }
    [k,x,evalValue,child,e] var y = k=="neg" ? x : evalValue[child[e*8+1]];
    [k,slot,e] if (k=="+" && slot[e]==3) {
        [joinedSize,len,x,y] if (joinedSize(len(x),len(y))<0) { [error] error("string-length"); }
        [joinText,x,y] return joinText(x,y);
    }
    [k,mathOp] var code = mathOp(k);
    [code] if (code) {
        [tryArithmetic,evalValue,e,code,k,x,y] var valid = tryArithmetic(evalValue[e,1],code,k=="neg" ? 0 : x,y,1);
        [valid] if (!valid) {
            [failAt,arithmeticError,code] return failAt(0,"runtime:",arithmeticError(code));
        }
        [evalValue,e] return evalValue[e];
    }
    [k] if (k=="&&" || k=="||") { [y] return y!=0; }
    [slot,e] if (slot[e]==2) {
        [relation,comparisonCode,byte,k,x,y,precedes] return relation(comparisonCode(byte(k,0),byte(k,1)),x==y ? 0 : precedes(x,y) ? -1 : 1);
    }
    [relation,comparisonCode,byte,k,orderSign,x,y] return relation(comparisonCode(byte(k,0),byte(k,1)),orderSign(x,y));
}

// Frame starts are multiples of 64 scalar slots. Each of 1024 activations
// owns 1024 array cells. A final 1024-cell region holds entry arguments.
buffer flowMemory[1048576];
buffer entryMemory[1024];
