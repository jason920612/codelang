// Pass zero collects the summary. Only selected sites get a second,
// postorder walk. Pass one starts a list, pass two appends to a list.
// Both passes use the same binding, operand order and borrowing mode.
// Expression zero is only used on pass zero for a binding with no AST
// node (a definition, dynamic length or split). Then raw is its ID.
unverified proc traceExpr(e,raw,mode,pass) uses [mRecords,mVariantMember,mVariantNote,outUnit,byte,len,part,heapResult,traceVar,op,target,traceRef,traceRefs,traceMode,traceRows,traceGlobal,traceSlots,slot,traceCall,callMask,traceBits,traceCalls,nextIndex,issue,val,spec,updateCount,count,child,traceExpr,traceOperand,traceInputMode,put,num,quote,loc,mSourceNumber,mSourcePages,showExpr,traceParameter,arity,local,traceParameterCell] {
    [op,e] var k = op[e];
    [target,e] var g = target[e];
    [] var binding = 0;
    [e,k] if (!e || k=="id" || k=="at" || k=="slice" || k=="span") {
        [raw,g,traceGlobal,traceSlots,slot,e] binding = e ? (raw && g ? traceGlobal[g] : traceSlots[slot[e]]) : raw;
        [pass] if (!pass) {
            [traceRef,traceRefs,traceMode,traceRows,binding,mode] traceRef(
                traceRefs[0,1],traceRefs[traceRefs[0]+1,1],traceMode[binding,1],binding,mode,traceRows[0]);
        }
    }
    [] var calleeSpec = 0;
    [k] if (k=="call") {
        // Builtins use row zero. Raw procedures have no contract row.
        [spec,g] calleeSpec = spec[g];
        [pass] if (!pass) {
            [val,e] var key = val[e];
            [nextIndex,traceCalls] var rowId = nextIndex(traceCalls[0],1057);
            [rowId] if (!rowId) { [issue] issue(1,"limit","callees"); }
            [traceCall,traceBits,key,callMask,traceCalls,rowId] traceCall(
                traceBits[(key-1)/32,1],callMask((key-1)%32),traceCalls[0,1],traceCalls[rowId,1],key,rowId);
        }
    }
    [count,e] var operands = count[e];
    [] var j = 0;
    [j,operands] while (j<operands) {
        [traceExpr,traceOperand,child,e,j,operands,raw,traceInputMode,calleeSpec,updateCount,pass] traceExpr(
            traceOperand(child[e*8,8],e,j,operands),raw,
            calleeSpec ? traceInputMode(calleeSpec,updateCount[calleeSpec*8,8],j,operands) : 1,pass);
        [pass] if (pass) { [] pass = 2; }
        [j] j = j+1;
    }
    [pass] if (!pass) { [] return 0; }
    [pass] if (pass==2) { [put] put(","); }
    [put] put("{\"id\":"); [num,e] num(e);
    [put] put(",\"op\":"); [quote,k] quote(k);
    [put] put(",\"line\":"); [num,mSourceNumber,loc,e,mSourcePages] num(mSourceNumber(loc[e],mSourcePages[loc[e]/32768]));
    [put] put(",\"inputs\":[");
    [] j = 0;
    [j,operands] while (j<operands) {
        [j] if (j) { [put] put(","); }
        [num,traceOperand,child,e,j,operands] num(traceOperand(child[e*8,8],e,j,operands));
        [j] j = j+1;
    }
    [put] put("]");
    [binding] if (binding) {
        [put] put(",\"binding\":"); [num,binding] num(binding);
        [put] put(",\"access\":"); [quote,mode] quote(mode==1 ? "read" : mode==2 ? "write" : "readwrite");
    }
    [k,g] if (k=="+" && g) {
        [put,mVariantNote,g,val,e,mRecords,mVariantMember] stream put(
            mVariantNote(g,val[e],mRecords[mVariantMember(g,val[e])],1));
    }
    [g,k] if (g && (k=="/" || k=="-")) {
        [put] put(",\"variant\":"); [quote,g] quote(g);
        [put,k] put(k=="/" ? ",\"projection\":\"tag\"" : ",\"projection\":\"value\"");
    }
    [k] if (k=="num") { [put] put(",\"value\":"); [showExpr,e] showExpr(e,1); }
    [k] if (k=="text") { [put] put(",\"value\":"); [quote,val,e] quote(val[e]); }
    [k] if (k=="call") {
        [put] put(",\"callee\":"); [quote,val,e] quote(val[e]);
        [put,g] put(g ? ",\"builtin\":false,\"parameters\":[" : ",\"builtin\":true,\"parameters\":[");
        [] j = 0;
        [g,j,operands] while (g && j<operands) {
            [j] if (j) { [put] put(","); }
            [put] put("{\"binding\":"); [num,traceParameter,j,arity,g] num(traceParameter(j,arity[g]));
            [put] put(",\"name\":"); [quote,local,traceParameterCell,g,j,arity] quote(local[traceParameterCell(g,j,arity[g])]);
            [traceInputMode,calleeSpec,updateCount,j,operands] var inputMode = traceInputMode(calleeSpec,updateCount[calleeSpec*8,8],j,operands);
            [put] put(",\"access\":"); [quote,inputMode] quote(inputMode==3 ? "readwrite" : "read");
            [put] put("}");
            [j] j = j+1;
        }
        [put] put("]");
        [outUnit,calleeSpec] var unitId=outUnit[calleeSpec];
        [unitId,byte] if (unitId && byte(unitId,0)==64) {
            [put] put(",\"returnsVariant\":"); [quote,part,unitId,len] quote(part(unitId,9,len(unitId)-9));
        }
        // A builder's final formal is the binding defined by the
        // surrounding declaration. It is not an evaluated input.
        [g,j,arity] if (g && j<arity[g]) {
            [put] put(",\"output\":{\"binding\":");
            [num,traceParameter,j,arity,g] num(traceParameter(j,arity[g]));
            [put] put(",\"name\":");
            [quote,local,traceParameterCell,g,j,arity] quote(local[traceParameterCell(g,j,arity[g])]);
            [heapResult,calleeSpec] if (heapResult[calleeSpec]) { [put] put(",\"ownership\":\"return\""); }
            [put] put(",\"access\":\"readwrite\",\"destination\":");
            [num,traceVar,target,child,e,j] num(traceVar[target[child[e*8+j]]]);
            [put] put("}");
        }
    }
    [put] return put("}");
}
