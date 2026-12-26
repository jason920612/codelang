unverified proc showC(f,concurrent) uses [pureCount,moduleSignature,capacity,scratch,tempDeclaration,literalDeclaration,literalCount,emitBlock,functionHead,bindingText,outUnit,nodeUnit,spec,emitWaves,body,emitFlow,exempt,put,fnName,arity,nodeCount,order,showExpr,nodeExpr,retSlot] {
    [f,pureCount] if (f>pureCount[0]) {
        [moduleSignature,f] moduleSignature(f,0);
        [capacity,scratch,f] capacity[0] = scratch[f];
        [put,tempDeclaration,capacity] stream put(tempDeclaration("0123456789",capacity[0]));
        [put,literalDeclaration,literalCount,f] stream put(literalDeclaration("0123456789",literalCount[f]));
        [emitBlock,body,f] emitBlock(body[f]);
        [put] return put("}\n");
    }
    [outUnit,spec,f] var asText = outUnit[spec[f]]=="$string";
    [arity,f] var args = arity[f];
    [put,functionHead,fnName,f,exempt,asText,args] stream put(functionHead(fnName[f],exempt[f],asText,args));
    [moduleSignature,f] moduleSignature(f,1);
    [body,f] if (body[f]) { [put] put(" "); [emitFlow,body,f,asText] return emitFlow(body[f],asText); }
    [put] put(" {\n");
    // Serial definitions follow dependency order. Parallel declarations
    // keep source order so every slot exists before its wave executes.
    [nodeCount,f] var nodes = nodeCount[f];
    [] var j = 0;
    [j,nodes] while (j<nodes) {
        [concurrent,f,j,order] var n = concurrent ? f*32+j : order[f*32+j];
        [nodeUnit,n] var text = nodeUnit[n]=="$string";
        [args,n] var idx = args+n%32;
        [put,bindingText,idx,text,concurrent] stream put(bindingText("0123456789",idx,text,concurrent));
        [concurrent] if (!concurrent) { [showExpr,nodeExpr,n,text] showExpr(nodeExpr[n],text ? 3 : 2); }
        [put,bindingText,idx,text,j,nodes] stream put(bindingText("0123456789",idx,text,2+(j+1<nodes)));
        [j] j = j+1;
    }
    [concurrent] if (concurrent) { [emitWaves,f] emitWaves(f,1); }
    [put,bindingText,retSlot,args,nodes,asText] stream put(bindingText("0123456789",retSlot(args,nodes),asText,4));
    [] return 0;
}
// The entry boundary has checked the contract. Proof-only loop annotations
// and range constraints generate no runtime instructions.
unverified proc emitFlow(i,asText) uses [bindingText,target,slot,varUnit,executable,statementAfter,put,action,showExpr,rhs,emitFlow,yes,no,num,varSlot,extent,lhs,after] {
    [put] put("{\n");
    [executable,statementAfter,i] i = executable(i,statementAfter[i]);
    [i] while (i) {
        [action,i] var k = action[i];
        [k] if (k=="if" || k=="while") {
            [put,k] put(k); [put] put("("); [showExpr,rhs,i] showExpr(rhs[i],2); [put] put(")");
            [emitFlow,yes,i,asText] emitFlow(yes[i],asText);
            [executable,statementAfter,no,i] if (executable(no[i],statementAfter[no[i]])) { [put] put("else "); [emitFlow,no,i,asText] emitFlow(no[i],asText); }
        } else {
            [k,asText,varUnit,lhs,target,i] var text = k=="return" ? asText :
                k=="var" ? varUnit[i]=="$string" : k=="set" && varUnit[target[lhs[i]]]=="$string";
            [k] if (k=="return") { [put] put("return "); }
            [k] if (k=="var") {
                [put,text] put(text ? "struct cl_string s" : "long long v"); [num,varSlot,i] num(varSlot[i]);
                [extent,i] if (extent[i]) { [put] put("["); [num,extent,i] num(extent[i]); [put] put("]"); }
                [put] put("=");
            }
            [k] if (k=="set") {
                [text] if (text) { [put] put("s"); [num,slot,lhs,i] num(slot[lhs[i]]); }
                else { [showExpr,lhs,i] showExpr(lhs[i],2); }
                [put] put("=");
            }
            [extent,i] if (extent[i]) { [put] put("{0}"); }
            else { [showExpr,rhs,i,text] showExpr(rhs[i],text ? 3 : 2); }
            [k,text] if (k=="var" && text) {
                [put,bindingText,varSlot,i] stream put(bindingText("0123456789",varSlot[i],1,5));
            } else { [put] put(";\n"); }
        }
        [executable,statementAfter,after,i] i = executable(after[i],statementAfter[after[i]]);
    }
    [put] return put("}\n");
}
