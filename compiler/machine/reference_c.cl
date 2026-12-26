// Only the hosted C command can introduce a dependency on calloc/free.
// Every array expression still uses vN, whether its base is a pointer,
// a fixed local array or a caller-owned window.
intent RefCLoan(digits:string, position:0..7, writes:0..16) -> string {
    uses [];
    requires digits=="0123456789";
    ensures result==(position==0 ? "" : ", ")+(writes==0 ? "const " : "")+
        "long long *v"+digits[position:position+1];
}
proc refCLoan implements RefCLoan {
    [position,writes,digits] return (position==0 ? "" : ", ")+
        (writes!=0 ? "" : "const ")+"long long *v"+digits[position:position+1];
}

// Moving and releasing clear the old pointer. At lexical scope exit
// free(NULL) is defined, so branch joins need no extra liveness tests.
intent RefCDrop(digits:string, position:0..63, moving:0..1, leaving:0..1) -> string {
    uses [WidthText];
    requires digits=="0123456789" && moving+leaving<=1;
    ensures result==(moving==1 ? "" : "free(v"+(digits[position/10:position/10+(position+1014)/1024]+digits[position%10:position%10+1])+");\n")+
        (leaving==1 ? "" : "v"+(digits[position/10:position/10+(position+1014)/1024]+digits[position%10:position%10+1])+"=NULL;\n");
}
proc refCDrop implements RefCDrop {
    [widthText,digits,position] var index:string=widthText(digits,position);
    [moving,index,leaving] return (moving==0 ? "free(v"+index+");\n" : "")+
        (leaving==0 ? "v"+index+"=NULL;\n" : "");
}

// A checked move reuses the pointer. A guarded allocation consumes
// the pointer produced by the immediately enclosing reserve guard.
intent RefCOpen(digits:string, dest:0..63, length:0..7, fromSlot:0..63, moving:0..1, guarded:0..1) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="long long *v"+(digits[dest/10:dest/10+(dest+1014)/1024]+digits[dest%10:dest%10+1])+"="+
        (guarded==1 ? "cl_next;\n" : moving==1 ? "v"+(digits[fromSlot/10:fromSlot/10+(fromSlot+1014)/1024]+digits[fromSlot%10:fromSlot%10+1])+";\n" :
        "calloc((size_t)(v"+digits[length:length+1]+"?v"+digits[length:length+1]+
        ":1),sizeof(long long));\nif(!v"+(digits[dest/10:dest/10+(dest+1014)/1024]+digits[dest%10:dest%10+1])+") { fputs(\"runtime: out of memory\\n\",stderr); exit(2); }\n");
}
proc refCOpen implements RefCOpen {
    [widthText,digits,dest] var name:string=widthText(digits,dest);
    [digits,length] var amount:string=digits[length:length+1];
    [name,guarded,moving,widthText,digits,fromSlot,amount] return "long long *v"+name+"="+
        (guarded==1 ? "cl_next;\n" : moving==1 ? "v"+widthText(digits,fromSlot)+";\n" :
        "calloc((size_t)(v"+amount+"?v"+amount+":1),sizeof(long long));\nif(!v"+name+") { fputs(\"runtime: out of memory\\n\",stderr); exit(2); }\n");
}

intent RefCGuard(digits:string, fromSlot:-1..63, previous:0..7, priorRoom:0..7, length:0..7, room:0..7) -> string {
    uses [WidthText];
    requires digits=="0123456789";
    ensures result=="if((cl_next=cl_take("+(fromSlot<0 ? "NULL,0,0" :
        "&v"+(digits[fromSlot/10:fromSlot/10+(fromSlot+1014)/1024]+digits[fromSlot%10:fromSlot%10+1])+",v"+digits[previous:previous+1]+",v"+digits[priorRoom:priorRoom+1])+
        ",v"+digits[length:length+1]+",v"+digits[room:room+1]+"))!=NULL)";
}
proc refCGuard implements RefCGuard {
    [fromSlot,widthText,digits,previous,priorRoom] var original:string=fromSlot<0 ? "NULL,0,0" :
        "&v"+widthText(digits,fromSlot)+",v"+digits[previous:previous+1]+",v"+digits[priorRoom:priorRoom+1];
    [original,digits,length,room] return "if((cl_next=cl_take("+original+",v"+digits[length:length+1]+
        ",v"+digits[room:room+1]+"))!=NULL)";
}

// A branch at binding depth 0..47 gets a distinct pair of cells.
// Pair zero is the function's sentinel and has no outer owner.
intent RefCDepth(level:0..48, entering:0..1) -> 0..48 {
    uses [];
    requires entering==1 ? level<48 : level>0;
    ensures result==level+entering*2-1 && result*2+1<98;
}
fn refCDepth implements RefCDepth {
    return [level,entering] = entering==1 ? level+1 : level-1;
}
intent RefCEnter(block[2]:-16383..16383, branch:1..16383, owner:0..16383, first:0..16383) -> 0..16383 {
    uses [];
    updates block[0]=branch;
    updates block[1]=owner;
    ensures result==first;
}
proc refCEnter implements RefCEnter {
    [block,branch] block[0]=branch;
    [block,owner] block[1]=owner;
    [first] return first;
}

// A true arm can select an else once. Completing an else must always
// pop the frame, even when its own block contains nested branches.
intent RefCFinish(marker[1]:-16383..16383, alternative:0..16383, following:0..16383) -> 0..16383 {
    uses [];
    requires marker[0]!=0;
    updates marker[0]=marker[0]>0 && alternative!=0 ? -marker[0] : 0;
    ensures result==(marker[0]>0 && alternative!=0 ? alternative : following);
}
proc refCFinish implements RefCFinish {
    [marker,alternative] marker[0]=marker[0]>0 && alternative!=0 ? -marker[0] : 0;
    [marker,alternative,following] return marker[0]<0 ? alternative : following;
}

buffer refCBody[1025];
buffer refCBlocks[98];
buffer refCOuter[64];

// The native reference host has no persistent C fragment cache. Leave
// ordinary units on the common printer. Only checked hosted procedures
// with heap storage or dynamic parameters use the ownership walk below.
unverified proc emitUnit(f) uses [refCBody,showC,put,spec,outUnit,functionHead,fnName,arity,parameterRow,lengthName,refCLoan,updateCount,moduleArgument,extent,paramUnit,body,refCBlocks,refCDrop,varSlot,refCOuter,refCFinish,no,after,refCDepth,action,rhs,yes,heapCells,memOffset,op,target,refCGuard,lengthSlot,showExpr,refCEnter,heapResult,num,refCOpen,slot,callHead,count,child,varUnit,lhs,bindingText] {
    [refCBody,f] if (refCBody[f]<=0) {
        [refCBody,f,showC] return refCBody[f]<0 ? 0 : showC(f,0);
    }
    [refCBody,f] if (refCBody[f]==2 && !refCBody[0]) {
        // Allocation failure must leave both source and capacity intact.
        // A move within the same reservation cannot fail. Unused cells
        // are zero because no write beyond the visible length is legal.
        [refCBody] refCBody[0]=1;
        [put] put("static long long *cl_take(long long **old, long long n, long long cap, long long m, long long room) {\n");
        [put] put("    if (n>m || m>room || cap>room || room>1048576) return NULL;\n");
        [put] put("    if (old && cap==room) { long long *p=*old; *old=NULL; return p; }\n");
        [put] put("    long long *p=calloc((size_t)(room?room:1),sizeof *p);\n");
        [put] put("    if (p && old) {\n        for (long long i=0;i<n;i++) p[i]=(*old)[i];\n");
        [put] put("        free(*old);\n        *old=NULL;\n    }\n    return p;\n}\n");
    }
    [spec,f] var s=spec[f];
    [outUnit,s] var asText=outUnit[s]=="$string";
    [put,functionHead,fnName,f,asText,arity] stream put(functionHead(fnName[f],0,asText,arity[f]));
    [] var j=0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p=s*8+j;
        [parameterRow,p] var d=parameterRow(p);
        [lengthName,d] if (lengthName[d]) {
            [put,refCLoan,j,updateCount,p] stream put(refCLoan("0123456789",j,updateCount[p]));
        } else {
            [put,moduleArgument,fnName,f,j,extent,d,paramUnit,p,updateCount] stream put(
                moduleArgument("0123456789",fnName[f],j,extent[d],paramUnit[p]=="$string",updateCount[p],1));
        }
        [j] j=j+1;
    }
    [put] put(") {\n");
    [refCBody,f] if (refCBody[f]==2) { [put] put("long long *cl_next;\n"); }
    // Two cells per open block: positive branch for a true arm, negative
    // for an else, then the owner that must survive this block's exit.
    [body,f] var i=body[f];
    [] var depth=0;
    [] var owner=0;
    [i,depth] while (i || depth) {
        [i] if (!i) {
            [owner,refCBlocks,depth] while (owner!=refCBlocks[depth*2+1]) {
                [put,refCDrop,varSlot,owner] stream put(refCDrop("0123456789",varSlot[owner],0,1));
                [refCOuter,varSlot,owner] owner=refCOuter[varSlot[owner]];
            }
            [put] put("}\n");
            [refCBlocks,depth] var branch=refCBlocks[depth*2];
            [branch] var site=branch>0 ? branch : -branch;
            [refCFinish,refCBlocks,depth,no,site,after] i=refCFinish(refCBlocks[depth*2,1],no[site],after[site]);
            [refCBlocks,depth] if (refCBlocks[depth*2]) { [put] put("else {\n"); }
            else { [refCDepth,depth] depth=refCDepth(depth,0); }
        } else {
            [action,i] var k=action[i];
            [rhs,i] var e=rhs[i];
            [after,i] var next=after[i];
            [k] if (k=="if" || k=="while") {
                [yes,i] next=yes[i];
                [k,heapCells,next,memOffset] if (k=="if" && heapCells[next] && memOffset[next]%2) {
                    [rhs,next] var init=rhs[next];
                    [op,init,target] var source=op[init]=="id" ? target[init] : 0;
                    [put,refCGuard,source,varSlot,lengthSlot,memOffset,next] stream put(
                        refCGuard("0123456789",source ? varSlot[source] : -1,lengthSlot[source],
                            memOffset[source]/2,lengthSlot[next],memOffset[next]/2));
                } else {
                    [put,k] put(k);
                    [put] put("(");
                    [showExpr,e] showExpr(e,2);
                    [put] put("!=0)");
                }
                [put] put(" {\n");
                [refCDepth,depth] depth=refCDepth(depth,1);
                [refCEnter,refCBlocks,depth,i,owner,next] next=refCEnter(refCBlocks[depth*2,2],i,owner,next);
            }
            [k] if (k=="release") {
                [target,e] var decl=target[e];
                [decl,heapCells] if (decl<16384 && heapCells[decl]) {
                    [put,refCDrop,varSlot,decl] stream put(refCDrop("0123456789",varSlot[decl],0,0));
                }
            }
            [k] if (k=="return") {
                // Materialize the result before freeing storage it reads.
                [put,asText] put(asText ? "struct cl_string cl_ret=" : "long long cl_ret=");
                [heapResult,s] if (heapResult[s]) {
                    [put] put("v");
                    [num,lengthSlot,target,e] num(lengthSlot[target[e]]);
                } else { [showExpr,e,asText] showExpr(e,asText ? 3 : 2); }
                [put] put(";\n");
                [owner] var leaving=owner;
                [leaving] while (leaving) {
                    [put,refCDrop,varSlot,leaving] stream put(refCDrop("0123456789",varSlot[leaving],0,1));
                    [refCOuter,varSlot,leaving] leaving=refCOuter[varSlot[leaving]];
                }
                [put] put("return cl_ret;\n");
                // This arm cannot fall through. Restore the lexical
                // parent before visiting its sibling or the loop exit.
                [refCBlocks,depth] owner=refCBlocks[depth*2+1];
            }
            [heapCells,i] if (heapCells[i]) {
                [refCOuter,varSlot,i,owner] refCOuter[varSlot[i]]=owner;
                [i] owner=i;
                [op,e] var moving=op[e]=="id";
                [memOffset,i] var guarded=memOffset[i]%2;
                [varSlot,i] var dest=varSlot[i];
                [put,refCOpen,dest,lengthSlot,i,moving,slot,e,guarded] stream put(
                    refCOpen("0123456789",dest,lengthSlot[i],moving ? slot[e] : 0,moving,guarded));
                [moving,guarded] if (moving && !guarded) {
                    [put,refCDrop,slot,e] stream put(refCDrop("0123456789",slot[e],1,0));
                }
                [op,e] if (op[e]=="call") {
                    // The last argument is private to the generated call.
                    [put,callHead,fnName,target,e] stream put(callHead(fnName[target[e]],1));
                    [] j=0;
                    [j,count,e] while (j<count[e]) {
                        [showExpr,child,e,j] showExpr(child[e*8+j],2);
                        [put] put(", ");
                        [j] j=j+1;
                    }
                    [put] put("v");
                    [num,dest] num(dest);
                    [put] put(");\n");
                }
            }
            [k,heapCells,i] if (k=="set" || k=="var" && !heapCells[i]) {
                [k,varUnit,i,target,lhs] var text=varUnit[k=="var" ? i : target[lhs[i]]]=="$string";
                [k] if (k=="var") {
                    [put,text] put(text ? "struct cl_string s" : "long long v");
                    [num,varSlot,i] num(varSlot[i]);
                    [extent,i] if (extent[i]) { [put] put("["); [num,extent,i] num(extent[i]); [put] put("]"); }
                } else {
                    [text] if (text) { [put] put("s"); [num,slot,lhs,i] num(slot[lhs[i]]); }
                    else { [showExpr,lhs,i] showExpr(lhs[i],2); }
                }
                [put] put("=");
                [extent,i] if (extent[i]) { [put] put("{0}"); }
                else { [showExpr,e,text] showExpr(e,text ? 3 : 2); }
                [k,text] if (k=="var" && text) {
                    [put,bindingText,varSlot,i] stream put(bindingText("0123456789",varSlot[i],1,5));
                } else { [put] put(";\n"); }
            }
            [next] i=next;
        }
    }
    [put] return put("}\n");
}
