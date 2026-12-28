// A heap pointer is an allocation site and an offset in cells. A site
// has only one live activation because the verified call graph is acyclic.
// Stride 2^21 keeps even the empty one-past view of a full allocation
// disjoint from its neighbour and from the 1,049,600 stack/entry cells.
// Statements occupy 1..16383. Positions 1..7 of the command can
// borrow independent sites 16384..16390, including empty arrays.
// Position zero can never be a view as it has no earlier length.
intent RefHeapBase<i64>(site:1..16390) -> 2097152..34372321280 {
    uses [];
    ensures result==site*2097152 && result/2097152==site && result%2097152==0;
}
fn refHeapBase implements RefHeapBase {
    return [site] = site*2097152;
}
intent RefReserve<i64>(wanted:0..9223372036854775807, room:0..9223372036854775807,
        previous:0..1048576, priorRoom:0..1048576) -> 0..1 {
    uses [];
    ensures result==(previous<=wanted && wanted<=room && priorRoom<=room && room<=1048576 ? 1 : 0);
}
proc refReserve implements RefReserve {
    [previous,wanted,room,priorRoom] return previous<=wanted && wanted<=room && priorRoom<=room && room<=1048576 ? 1 : 0;
}

// Only a zero-width loan can start at the end. A closed allocation
// has no valid offset, including zero. Length is encoded as n+1.
intent RefHeapAddress<i64>(base:2097152..34373369856, span:0..1048577, visible:0..1048576,
        start:-9223372036854775808..9223372036854775807, cells:0..1048576) -> -1..34374418431 {
    uses [];
    ensures result==(base%2097152+visible>=span || start<0 || start>visible-cells || base>34374418431-start ? -1 : base+start);
}
proc refHeapAddress implements RefHeapAddress {
    [base,visible,span,start,cells] if (base%2097152+visible>=span || start<0 || start>visible-cells || base>34374418431-start) { [] return -1; }
    [base,start] return base+start;
}

// Live sites count empty arrays too. A transfer changes the visible
// span at the original site and neither allocates nor drops storage.
intent RefLife(span[1]:0..1048577, live[1]:0..16390, length:0..1048576, change:-1..1) -> 0..1048577 {
    uses [];
    requires change==1 ? span[0]==0 && live[0]<16390 :
        span[0]>0 && live[0]>0 && (change<0 || length>=span[0]-1);
    updates span[0]=change<0 ? 0 : length+1;
    updates live[0]=live[0]+change;
    ensures result==(change<0 ? 0 : length+1);
}
proc refLife implements RefLife {
    [live,change] live[0]=live[0]+change;
    [span,change,length] span[0]=change<0 ? 0 : length+1;
    [span] return span[0];
}

// Each bucket chain stores the exact logical address, not just its hash.
// Colliding cells must remain distinct, including after unlinking a linkRow.
intent RefBucket<i64>(address:2097152..34374418431) -> 0..131070 {
    uses [];
    ensures result==(address/2097152*65537+address%2097152)%131071;
}
fn refBucket implements RefBucket {
    return [address] = (address/2097152*65537+address%2097152)%131071;
}
intent RefLink<i64>(address:2097152..34374418431, successor:0..524287) -> 1099511627776..18022095090876415 {
    uses [];
    ensures result==address*524288+successor && result/524288==address && result%524288==successor;
}
fn refLink implements RefLink {
    return [address,successor] = address*524288+successor;
}

// Command inputs can supply cells without an expression visit. Reuse
// a retired row first, then fail without changing a full pool.
intent RefAcquire(pool[3]:0..524287, nextFree:0..524287) -> 0..524287 {
    uses [];
    requires pool[1]<=pool[0] && pool[2]<=pool[0] &&
        (pool[1]==0 || pool[2]<pool[0] && nextFree<=pool[0] && nextFree!=pool[1]);
    updates pool[0]=pool[1]==0 && pool[0]<524287 ? pool[0]+1 : pool[0];
    updates pool[1]=pool[1]==0 ? 0 : nextFree;
    updates pool[2]=pool[1]==0 && pool[0]==524287 ? pool[2] : pool[2]+1;
    ensures result==(pool[1]!=0 ? pool[1] : pool[0]==524287 ? 0 : pool[0]+1);
}
proc refAcquire implements RefAcquire {
    [pool] if (pool[1]==0 && pool[0]==524287) {
        [pool] pool[0]=pool[0];
        [pool] pool[1]=pool[1];
        [pool] pool[2]=pool[2];
        [] return 0;
    }
    [pool] var fresh=pool[1]==0 ? 1 : 0;
    [pool,fresh] var selected=fresh==1 ? pool[0]+1 : pool[1];
    [pool,fresh] pool[0]=fresh==1 ? pool[0]+1 : pool[0];
    [pool,fresh,nextFree] pool[1]=fresh==1 ? 0 : nextFree;
    [pool] pool[2]=pool[2]+1;
    [selected] return selected;
}
intent RefRecycle(pool[3]:0..524287, retired:1..524287) -> 0..524287 {
    uses [];
    requires retired<=pool[0] && pool[1]!=retired && pool[2]>0;
    updates pool[1]=retired;
    updates pool[2]=pool[2]-1;
    ensures result==pool[1];
}
proc refRecycle implements RefRecycle {
    [pool] var prior=pool[1];
    [pool,retired] pool[1]=retired;
    [pool] pool[2]=pool[2]-1;
    [prior] return prior;
}

// Pick the actual next branch, retaining the loop header on an empty
// true arm. A return always unwinds the current function's local owners.
intent RefBranch(kind:string, truth:0..1, here:1..16383, taken:0..16383,
         alternative:0..16383, following:0..16383) -> 0..16383 {
    uses [];
    ensures result==(kind=="return" ? 0 : kind!="if" && kind!="while" ? following :
        truth==0 ? (alternative!=0 ? alternative : following) :
        taken!=0 ? taken : kind=="while" ? here : following);
}
proc refBranch implements RefBranch {
    [kind] if (kind=="return") { [] return 0; }
    [kind] if (kind!="if" && kind!="while") { [following] return following; }
    [truth] if (truth==0) { [alternative,following] return alternative!=0 ? alternative : following; }
    [taken,kind,here,following] return taken!=0 ? taken : kind=="while" ? here : following;
}

// Statement numbers increase from parent to child. Every forward edge
// carries the block's exit and the top of the lexical ownership stack.
intent RefPlan(links[2]:0..16383, here:1..16383, following:0..16383,
        owner:0..1, looping:0..1) -> 0..16383 {
    uses [];
    updates links[0]=following==0 ? links[0] : following;
    updates links[1]=owner==1 ? here : links[1];
    ensures result==(looping==1 ? here : following==0 ? links[0] : following);
}
proc refPlan implements RefPlan {
    [links,following] links[0]=following==0 ? links[0] : following;
    [links,owner,here] links[1]=owner==1 ? here : links[1];
    [looping,here,links] return looping==1 ? here : links[0];
}

buffer stepId[1409];
buffer returnPoint[1409];
buffer callParent[1409];
buffer parentEdge[262144];
buffer refFlow[32768];
buffer refLive[1];
buffer refSpan[16391];
buffer refOwner[16391];
buffer refPool[3];
buffer refBuckets[131071];
buffer refKeys[524288];
buffer refValues[524288];
buffer refRows[524288];

// mode 0 reads a cell or lends a view, 1 stores through an indexed
// lvalue, 2 drops the owner named by a declaration (not an expression).
// For a command loan, port is its argument position and e is the
// cell index. Ordinary expression and declaration accesses use port 0.
unverified proc refArray(e,frame,mode,value,port) uses [env,frameSlot,varSlot,refSpan,refLife,refLive,error,target,op,heapCells,memOffset,slot,lengthName,argumentSlot,lengthSlot,extent,evalValue,child,elementAt,flowMemory,entryMemory,entrySlot,refHeapAddress,refOwner,refKeys,refBucket,refBuckets,refValues,refAcquire,refPool,refRows,refLink,refRecycle] {
    [] var base=0;
    [] var address=0;
    [mode,port] if (mode==2 || port) {
        [port,argumentSlot,frameSlot,frame,varSlot,e] var ownerSlot=port ? argumentSlot(0,port) : frameSlot(frame,varSlot[e]);
        [env,ownerSlot] base=env[ownerSlot];
        [base,port] if (!base && !port) { [] return 0; }
        [base,refSpan,port] if (base<2097152 || base>34372321280 || base%2097152 ||
            port && base/2097152!=16383+port || !refSpan[base/2097152]) { [error] error("heap-owner"); }
        [mode] if (mode==2) {
            [env,ownerSlot] env[ownerSlot]=0;
            [refLife,refSpan,base,refLive] refLife(refSpan[base/2097152,1],refLive,0,-1);
        } else {
            [refSpan,base] var span=refSpan[base/2097152];
            [refHeapAddress,base,span,e] address=refHeapAddress(base,span,span-1,e,1);
            [address] if (address<0) { [error] error("index-range"); }
        }
    } else {
        [target,e] var d=target[e];
        [op,e] var k=op[e];
        [d,heapCells,memOffset,env,frameSlot,frame,slot,e] base=d<16384 && !heapCells[d] ?
            memOffset[d] : env[frameSlot(frame,slot[e])];
        [lengthName,d,env,argumentSlot,frame,lengthSlot,extent] var width=lengthName[d] ?
            env[argumentSlot(frame,lengthSlot[d])] : extent[d];
        [k,evalValue,child,e] var idx=k=="id" ? 0 : evalValue[child[e*8]];
        [k,evalValue,child,e,width] var cells=k=="at" ? 1 : k=="slice" ? evalValue[child[e*8+1]] : width;
        [base] if (base<2097152) {
            [d,heapCells] if (d<16384 && heapCells[d]) { [error] error("heap-owner"); }
            [idx,width,cells] if (idx<0 || cells<0 || idx>width-cells) { [error] error("index-range"); }
            [k] if (k!="at") { [d,frame,base,idx] return (d<16384 ? frame*16 : 0)+base+idx; }
            [elementAt,d,frame,base,width,idx] address=elementAt(d,frame,base,width,idx);
            [address] if (address<0) { [error] error("index-range"); }
            [mode] if (!mode) {
                [address,flowMemory,entryMemory,entrySlot] return address<1048576 ?
                    flowMemory[address] : entryMemory[entrySlot(address)];
            }
            [address] if (address<1048576) { [flowMemory,address,value] flowMemory[address]=value; }
            else { [entryMemory,entrySlot,address,value] entryMemory[entrySlot(address)]=value; }
            [] return 0;
        }
        [refHeapAddress,base,refSpan,width,idx,cells] address=refHeapAddress(base,refSpan[base/2097152],width,idx,cells);
        [address] if (address<0) { [error] error("index-range"); }
        [k] if (k!="at") { [address] return address; }
    }
    // The bucket index locates a cell. A second chain lists only cells
    // of this owner, so release costs nothing for untouched storage.
    [base] var home=base/2097152;
    [mode,refOwner,home] while (mode!=2 || refOwner[home]) {
        [mode] if (mode==2) { [refKeys,refOwner,home] address=refKeys[refOwner[home]]/524288; }
        [refBucket,address] var bucket=refBucket(address);
        [refBuckets,bucket] var linkRow=refBuckets[bucket];
        [] var prior=0;
        [linkRow,refKeys,address] while (linkRow && refKeys[linkRow]/524288!=address) {
            [linkRow] prior=linkRow;
            [refKeys,linkRow] linkRow=refKeys[linkRow]%524288;
        }
        [mode] if (!mode) { [refValues,linkRow] return refValues[linkRow]; }
        [mode] if (mode==1) {
            [linkRow,value] if (!linkRow && value) {
                [refAcquire,refPool,refRows] linkRow=refAcquire(refPool,refRows[refPool[1]]);
                [linkRow] if (!linkRow) { [error] error("runtime-budget"); }
                [refKeys,linkRow,refLink,address,refBuckets,bucket] refKeys[linkRow]=refLink(address,refBuckets[bucket]);
                [refBuckets,bucket,linkRow] refBuckets[bucket]=linkRow;
                [refRows,linkRow,refOwner,home] refRows[linkRow]=refOwner[home];
                [refOwner,home,linkRow] refOwner[home]=linkRow;
            }
            [linkRow] if (linkRow) { [refValues,linkRow,value] refValues[linkRow]=value; }
            [] return 0;
        }
        [linkRow,refOwner,home] if (!linkRow || linkRow!=refOwner[home]) { [error] error("heap-chain"); }
        [refKeys,linkRow] var successor=refKeys[linkRow]%524288;
        [prior] if (prior) { [refKeys,prior,refLink,successor] refKeys[prior]=refLink(refKeys[prior]/524288,successor); }
        else { [refBuckets,bucket,successor] refBuckets[bucket]=successor; }
        [refOwner,home,refRows,linkRow] refOwner[home]=refRows[linkRow];
        [refRecycle,refPool,linkRow] var oldFree=refRecycle(refPool,linkRow);
        [refRows,linkRow,oldFree] refRows[linkRow]=oldFree;
    }
    [] return 0;
}

// Completing an expression may request an lvalue index, enter a nested
// block, or unwind multiple owners. A move transfers the original site.
// The callee of a builder borrows an output already owned by its caller.
unverified proc nextRoot(f,frame,e) uses [pre,spec,body,evalValue,issue,fnLine,contract,initBody,stepId,nodeExpr,order,publishPure,env,dataSlot,arity,nodeCount,lhs,rhs,op,child,action,refBranch,yes,no,refFlow,error,refArray,heapCells,frameSlot,slot,varSlot,refSpan,argumentSlot,lengthSlot,extent,logicalWidth,lengthName,elementAt,memOffset,flowMemory,target,refOwner,refHeapBase,count,refLife,refLive] {
    [pre,spec,f] var guard=pre[spec[f]];
    [body,f] var head=body[f];
    [] var i=0;
    [] var next=0;
    [e,guard] if (!e || e==guard) {
        [e,guard] if (!e && guard) { [guard] return guard; }
        [evalValue,e] if (e && !evalValue[e]) { [issue,fnLine,f,contract] issue(fnLine[f],"precondition",contract[f]); }
        [head] if (!head) {
            [initBody,stepId,f,nodeExpr,order] return initBody(stepId[f,1],0,0,0,nodeExpr[order[f*32]]);
        }
        [head] next=head;
    } else {
        [stepId,f] i=stepId[f];
        [head] if (!head) {
            [order,f,i] var n=order[f*32+i];
            [publishPure,stepId,env,dataSlot,frame,arity,f,n,nodeCount,evalValue,e,order] var rowId=publishPure(
                stepId[f,1],env[dataSlot(frame,arity[f],f,n,nodeCount[f]),1],evalValue[e],nodeCount[f],order[f*32,32],f);
            [rowId,nodeExpr] return rowId ? nodeExpr[rowId] : 0;
        }
        [lhs,i] var l=lhs[i];
        [l,e,rhs,i,op] if (l && e==rhs[i] && op[l]=="at") { [child,l] return child[l*8]; }
        [action,i] var k=action[i];
        [evalValue,rhs,i] var x=evalValue[rhs[i]];
        [refBranch,k,x,i,yes,no,refFlow] next=refBranch(k,x!=0,i,yes[i],no[i],refFlow[i*2]);
        [k,next] if (!next && k!="return") { [error] error("missing-return"); }
        [k] if (k=="var" || k=="set") {
            [l,op] if (l && op[l]=="at") { [refArray,l,frame,x] refArray(l,frame,1,x,0); }
            else {
                [heapCells,i] if (heapCells[i]) {
                    [op,e] if (op[e]=="id") {
                        [env,frameSlot,frame,slot,e] env[frameSlot(frame,slot[e])]=0;
                        [env,frameSlot,frame,varSlot,i,x] env[frameSlot(frame,varSlot[i])]=x;
                        [refLife,refSpan,x,refLive,env,argumentSlot,frame,lengthSlot,i] refLife(
                            refSpan[x/2097152,1],refLive,env[argumentSlot(frame,lengthSlot[i])],0);
                    }
                } else {
                    [l,extent,i] if (!l && extent[i]) {
                        [logicalWidth,env,argumentSlot,frame,lengthSlot,i,lengthName,extent] var width=
                            logicalWidth(env[argumentSlot(frame,0),8],lengthSlot[i],lengthName[i]!=0,extent[i]);
                        [width] var remaining=width;
                        [remaining] while (remaining) {
                            [remaining] remaining=remaining-1;
                            [elementAt,i,frame,memOffset,width,remaining] var address=elementAt(i,frame,memOffset[i],width,remaining);
                            [address] if (address<0) { [error] error("index-range"); }
                            [flowMemory,address] flowMemory[address]=0;
                        }
                    } else { [env,frameSlot,frame,l,slot,varSlot,i,x] env[frameSlot(frame,l ? slot[l] : varSlot[i])]=x; }
                }
            }
        }
    }
    [] var ready=0;
    [ready] while (!ready) {
        [heapCells,i,refFlow] var leaving=heapCells[i] ? i : refFlow[i*2+1];
        [leaving,refFlow,next] while (leaving!=refFlow[next*2+1]) {
            [leaving] if (!leaving) { [error] error("heap-scope"); }
            [refArray,leaving,frame] refArray(leaving,frame,2,0,0);
            [refFlow,leaving] leaving=refFlow[leaving*2+1];
        }
        [next] if (!next) { [] return 0; }
        [action,next] var kind=action[next];
        [kind] if (kind=="release" || kind=="assert" || kind=="seal") {
            [kind] if (kind=="release") {
                [target,rhs,next] var decl=target[rhs[next]];
                [decl,heapCells] if (decl<16384 && heapCells[decl]) { [refArray,decl,frame] refArray(decl,frame,2,0,0); }
            }
            [next] i=next;
            [refFlow,i] next=refFlow[i*2];
        } else { [] ready=1; }
    }
    [stepId,f,next] stepId[f]=next;
    [rhs,next] var root=rhs[next];
    [heapCells,next,op,root] if (heapCells[next] && op[root]!="id") {
        [refSpan,next,refOwner] if (refSpan[next] || refOwner[next]) { [error] error("heap-live"); }
        [refLife,refSpan,next,refLive,env,argumentSlot,frame,lengthSlot] refLife(
            refSpan[next,1],refLive,env[argumentSlot(frame,lengthSlot[next])],1);
        [refHeapBase,next] var handle=refHeapBase(next);
        [env,frameSlot,frame,varSlot,next,handle] env[frameSlot(frame,varSlot[next])]=handle;
        [op,root] if (op[root]=="call") {
            [evalValue,child,root,count,handle] evalValue[child[root*8+count[root]]]=handle;
        }
    }
    [root] return root;
}
