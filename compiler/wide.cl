// Full-width intervals never need a representable (high - low). Only
// small boxes participate in the affine engine. Test every endpoint
// operation before executing it, even in the proof engine itself.
buffer activeWidth[1];
// Accept a range bound only for the exact operand pair used to prove it.
// side=1 seeks a <= limit op b, side=-1 seeks a >= limit op b.
unverified proc hasBound(a,b,opName,limit,side) uses [termCount,termOp,termA,termB,termValue,lo,hi,equalValue,identity,knownOrder] {
    [termCount] var i = termCount[0];
    [i] while (i) {
        [i] i = i-1;
        [termA,i] var t = termA[i];
        [termOp,i,opName,lo,t,limit,hi,equalValue,identity,termB,b] if (termOp[i]==opName && lo[t]==limit && hi[t]==limit && equalValue(identity[termB[i]],identity[b],lo[termB[i]],hi[termB[i]],lo[b],hi[b])) {
            [knownOrder,a,termValue,i] var cmp = knownOrder(a,termValue[i],0);
            [cmp,side] if (cmp==0 || cmp==-side || cmp==-2*side) { [] return 1; }
        }
    }
    [] return 0;
}
unverified proc sumEnd(a,b,k,side,at) uses [lo,hi,additionFits,subtractionFits,sign,hasBound,issue] {
    [side,hi,a,lo] var x = side>0 ? hi[a] : lo[a];
    [k,side,hi,b,lo] var y = k==side ? hi[b] : lo[b];
    [k,additionFits,x,y,subtractionFits] if (k>0 ? additionFits(x,y) : subtractionFits(x,y)) { [k,x,y] return k>0 ? x+y : x-y; }
    // Independent extrema may be incompatible under an established
    // inequality. Use the proved limit only for the corresponding end.
    [side] var limit = side>0 ? 9223372036854775807 : -9223372036854775808;
    [sign,y,k,side] if (sign(y)*k==side) {
        [hasBound,a,b,k,limit,side] if (hasBound(a,b,k>0 ? "-" : "+",limit,side)) { [limit] return limit; }
        [k,hasBound,b,a,limit,side] if (k>0 && hasBound(b,a,"-",limit,side)) { [limit] return limit; }
    }
    [issue,at] return issue(at,"overflow","i64 addition or subtraction");
}
// Truncation toward zero gives the integral threshold. A negative
// multiplier reverses the comparison, and its sign must hold throughout.
unverified proc productEnd(a,b,x,y,at,covered) uses [productFits,sign,productSense,lo,hi,hasBound,issue] {
    [productFits,x,y] if (productFits(x,y)) { [x,y] return x*y; }
    [sign,x,y] var side = sign(x)*sign(y);
    [side] var limit = side>0 ? 9223372036854775807 : -9223372036854775808;
    // This corner is outside the machine range, but all feasible products
    // on this side have a tighter bound. The opposite side still needs proof.
    [side,covered] if (side==covered || covered==2) { [limit] return limit; }
    [productSense,lo,b,hi,side] var sense = productSense(lo[b],hi[b],side);
    [sense,hasBound,a,b,limit] if (sense && hasBound(a,b,"/",limit,sense)) { [limit] return limit; }
    [productSense,lo,a,hi,side] sense = productSense(lo[a],hi[a],side);
    [sense,hasBound,b,a,limit] if (sense && hasBound(b,a,"/",limit,sense)) { [limit] return limit; }
    [issue,at] return issue(at,"overflow","i64 multiplication");
}

// Keep imported non-strict orders separate from the signed affine
// differences. Zero is equality, +/-1 strict, +/-2 inclusive, 3 unknown.
buffer identity[32768];
buffer orderCount[3];
buffer orderDir[97];
buffer orderLeft[97];
buffer orderRight[97];

// Search only the active order premises on this path. The root has sign
// zero. A traversed premise has both endpoints reached, so it can never
// add a new endpoint again. At most 96 distinct premises can enter the
// queue. Never join the two arms of a strict peak or valley.
buffer orderQueue[97];
buffer orderSide[97];
buffer orderSeen[97];
buffer orderForward[97];
unverified proc knownOrder(a,b,equalityOnly) uses [orderForward,meetOrder,orderBound,followRange,enqueue,equalValue,identity,lo,hi,orderCount,orderQueue,orderSide,orderSeen,chargeSteps,steps,error,orderLeft,orderRight,orderDir,composeOrder] {
    [equalValue,identity,lo,hi,a,b] if (equalValue(identity[a],identity[b],lo[a],hi[a],lo[b],hi[b])) { [] return 0; }
    [equalityOnly] if (!equalityOnly) {
        [hi,a,lo,b] if (hi[a]<lo[b]) { [] return -1; }
        [lo,a,hi,b] if (lo[a]>hi[b]) { [] return 1; }
    }
    // A numeric gap can occur anywhere on an order chain. After walking
    // from A, carry its tightest implied bounds into a walk from B. Keep
    // these bounds local to the query and invert the answer on return.
    [lo,a] var leftLo = lo[a];
    [hi,a] var leftHi = hi[a];
    [] var inclusive = 3;
    [] var reverse = 0;
    [reverse,orderCount] while (reverse<2 && orderCount[0]) {
        [reverse,b,a] var root = reverse ? b : a;
        [reverse,a,b] var goal = reverse ? a : b;
        [reverse,leftLo,lo,b] var goalLo = reverse ? leftLo : lo[b];
        [reverse,leftHi,hi,b] var goalHi = reverse ? leftHi : hi[b];
        [] var head = 0;
        [] var tail = 0;
        [] var remaining = 0;
        [head,tail,remaining] while (head<=tail && (!head || remaining)) {
            [head,orderQueue,root] var from = head ? orderQueue[head] : root;
            [head,orderSide] var prefix = head ? orderSide[head] : 0;
            [head,reverse] if (head || reverse) {
                [chargeSteps,steps,orderCount] var charged = chargeSteps(steps,orderCount[0]);
                [charged] if (!charged) { [error] error("proof-budget"); }
            }
            [orderCount] var j = orderCount[0];
            [j] while (j) {
                [equalityOnly,orderDir,j,orderLeft] var x = equalityOnly && orderDir[j] ? 0 : orderLeft[j];
                [head,x] if (!head && x) {
                    [orderSeen,j] orderSeen[j] = 0;
                    [reverse] if (!reverse) { [orderForward,j] orderForward[j] = 0; }
                    [remaining] remaining = remaining+1;
                }
                [x,orderSeen,j] if (x && !orderSeen[j]) {
                    [orderRight,j] var y = orderRight[j];
                    [orderDir,j] var side = orderDir[j];
                    [] var dest = 0;
                    [equalValue,identity,lo,hi,from,x] if (equalValue(identity[from],identity[x],lo[from],hi[from],lo[x],hi[x])) { [y] dest = y; }
                    else {
                        [equalValue,identity,lo,hi,from,y] if (equalValue(identity[from],identity[y],lo[from],hi[from],lo[y],hi[y])) { [x] dest = x; [side] side = -side; }
                    }
                    [dest] if (dest) {
                        [composeOrder,prefix,side] var joined = composeOrder(prefix,side);
                        [joined] if (joined!=3) {
                            // Both prefixes must compose with this very edge.
                            // Save its orientation, not the sign of the prefix.
                            [reverse] if (!reverse) { [orderForward,j,side] orderForward[j] = side; }
                            else {
                                [meetOrder,orderForward,j,side] var across = meetOrder(orderForward[j],side);
                                [across] if (across!=3) { [across] return across; }
                            }
                            [equalValue,identity,lo,hi,dest,goal] if (equalValue(identity[dest],identity[goal],lo[dest],hi[dest],lo[goal],hi[goal])) {
                                [reverse,joined] var answer = reverse ? -joined : joined;
                                [answer] if (answer>=-1 && answer<=1) { [answer] return answer; }
                                // Keep looking for a stronger fact. Opposite
                                // inclusive bounds establish exact equality.
                                [inclusive,answer] if (inclusive==-answer) { [] return 0; }
                                [answer] inclusive = answer;
                            }
                            [followRange,joined,lo,dest,hi,goalLo,goalHi] var inferred = followRange(joined,lo[dest],hi[dest],goalLo,goalHi);
                            [equalityOnly,inferred] if (!equalityOnly && inferred!=3) { [reverse,inferred] return reverse ? -inferred : inferred; }
                            [reverse] if (!reverse) {
                                [orderBound,leftLo,lo,dest,joined] leftLo = orderBound(leftLo,lo[dest],joined,0);
                                [orderBound,leftHi,hi,dest,joined] leftHi = orderBound(leftHi,hi[dest],joined,1);
                            }
                            [enqueue,orderSeen,j,orderQueue,tail,orderSide,dest,joined] tail =
                                enqueue(orderSeen[j,1],orderQueue[tail+1,1],orderSide[tail+1,1],tail,dest,joined);
                            [remaining] remaining = remaining-1;
                        }
                    }
                }
                [j] j = j-1;
            }
            [head] head = head+1;
        }
        [reverse] reverse = reverse+1;
    }
    [inclusive] return inclusive;
}
unverified proc refineOrder(v) uses [orderCount,orderLeft,orderRight,orderDir,identity,applyOrder,lo,hi] {
    [] var j = 1;
    [j,orderCount] while (j<=orderCount[0]) {
        [orderLeft,j] var x = orderLeft[j];
        [orderRight,j] var y = orderRight[j];
        [orderDir,j] var side = orderDir[j];
        [x,identity,v,y] if (x && identity[v]==identity[y]) { [x] y = x; [orderRight,j] x = orderRight[j]; [side] side = -side; }
        [x,identity,v] if (x && identity[v]==identity[x]) {
            [applyOrder,lo,v,hi,y,side] applyOrder(lo[v,1],hi[v,1],lo[y],hi[y],side);
        }
        [j] j = j+1;
    }
    [v] return v;
}
// Preserve both operands for transitive lookup, even if an exact affine
// difference is also available. A weak premise can exclude one sign
// while leaving two possible signs for a comparison against equality.
unverified proc compareValues(a,b,k,at,e) uses [entryOrder,collecting,distinctIndices,choiceSite,activeCall,choiceInfo,choiceKind,orderAnswer,strictlyLess,chargeSteps,steps,error,constVal,orderCount,orderDir,addOrder,min,max,formRow,formKind,formA,formB,byte,sharedOperand,equalValue,identity,lo,hi,operandRow,orderSlope,decideRelation,opaque,add,knownOrder,relation,orderSign,sign,facts,issue,orderLeft,orderRight,recordChoice,direction,corner,copyVal,origin] {
    // Rows are already checked in their original widths. Walk only
    // existing edges. Every rewrite reduces the sum of row indices,
    // follows one pair, and consumes proof budget without expanding a call.
    [a] var originalLeft = a;
    [b] var originalRight = b;
    [] var looking = 1;
    [looking] while (looking) {
        [] looking = 0;
        [formRow,a] var leftForm = formRow[a];
        [formRow,b] var rightForm = formRow[b];
        [formKind,leftForm] var operation = formKind[leftForm];
        [operation,formKind,rightForm] if ((operation=="+" || operation=="-" || operation=="*") && operation==formKind[rightForm]) {
            [chargeSteps,steps] var charged = chargeSteps(steps,1);
            [charged] if (!charged) { [error] error("proof-budget"); }
            [decideRelation,k,orderSign,lo,a,hi,b] var prior = decideRelation(k,orderSign(lo[a],hi[b]),orderSign(hi[a],lo[b]));
            [prior] if (prior!=2) { [prior] return prior; }
            [orderAnswer,k,knownOrder,a,b] var established = orderAnswer(k,knownOrder(a,b,0));
            [established] if (established!=2) { [established] return established; }
            [formA,leftForm] var p = formA[leftForm];
            [formB,leftForm] var q = formB[leftForm];
            [formA,rightForm] var u = formA[rightForm];
            [formB,rightForm] var v = formB[rightForm];
            [byte,operation] var headCode = byte(operation,0);
            [sharedOperand,headCode,equalValue,identity,lo,hi,p,q,u,v] var match =
                sharedOperand(headCode,
                    equalValue(identity[p],identity[u],lo[p],hi[p],lo[u],hi[u]),
                    equalValue(identity[q],identity[v],lo[q],hi[q],lo[v],hi[v]),
                    equalValue(identity[p],identity[v],lo[p],hi[p],lo[v],hi[v]),
                    equalValue(identity[q],identity[u],lo[q],hi[q],lo[u],hi[u]));
            [match,orderCount] if (!match && orderCount[0]) {
                [sharedOperand,headCode,knownOrder,p,q,u,v] match =
                    sharedOperand(headCode,knownOrder(p,u,0)==0,knownOrder(q,v,0)==0,knownOrder(p,v,0)==0,knownOrder(q,u,0)==0);
            }
            [match] if (match) {
                [operandRow,match,p,q,u,v] var common = operandRow(match,0,p,q,u,v);
                [operandRow,match,p,q,u,v] var otherCopy = operandRow(match,3,p,q,u,v);
                [orderSlope,headCode,match,max,min,lo,hi,common,otherCopy] var slope =
                    orderSlope(headCode,match,max(lo[common],lo[otherCopy]),min(hi[common],hi[otherCopy]));
                // A guard may have narrowed a factor after both products.
                [slope,operation,orderCount] if (!slope && operation=="*" && orderCount[0]) {
                    [knownOrder,common,constVal] var certified = knownOrder(common,constVal(0),0);
                    [certified] if (certified==1 || certified== -1) { [certified] slope = certified; }
                }
                [slope] if (slope) {
                    [a,b] var previousRows = a+b;
                    [operandRow,match,slope,p,q,u,v] a = operandRow(match,slope>0 ? 1 : 2,p,q,u,v);
                    [operandRow,match,slope,p,q,u,v] b = operandRow(match,slope>0 ? 2 : 1,p,q,u,v);
                    [a,b,previousRows] if (a+b>=previousRows) { [issue,at] issue(at,"proof-required","nondecreasing operand rows"); }
                    [] looking = 1;
                }
            }
        }
    }
    // Bounds and loop ranks must hold on this path. A zero node asks
    // only for strict order, never permission to introduce a new fact.
    [e] if (!e) {
        [strictlyLess,a,b,at] if (strictlyLess(a,b,at)) { [] return 1; }
        [a,originalLeft,b,originalRight,strictlyLess,at] return (a!=originalLeft || b!=originalRight) && strictlyLess(originalLeft,originalRight,at);
    }
    // Cancellation preserves inequality of the two operands. It does
    // not turn a disequality into a directed order.
    [k,a,originalLeft,b,originalRight,distinctIndices] if ((k==2 || k==5) &&
        (a!=originalLeft || b!=originalRight) && distinctIndices(a,b)) { [k] return k==5; }
    // Preserve the exact coefficients of an existing affine comparison:
    // 2*x < 2*y can directly discharge 2*x+1 <= 2*y. For nonlinear
    // products use the equivalent operand difference when available.
    [] var diff = 0;
    [opaque,originalLeft,originalRight] if (!opaque[originalLeft] && !opaque[originalRight]) {
        [add,originalLeft,originalRight,at] diff = add(originalLeft,originalRight,-1,at);
        [opaque,diff] if (opaque[diff]) { [] diff = 0; }
    } else {
        [opaque,a,b] if (!opaque[a] && !opaque[b]) {
            [add,a,b,at] diff = add(a,b,-1,at);
            [opaque,diff] if (opaque[diff]) { [] diff = 0; }
        }
    }
    [diff,lo,hi] if (diff && lo[diff]>hi[diff]) { [issue,at] issue(at,"proof-required","inconsistent comparison"); }
    [diff,sign,lo,orderSign,a,hi,b] var first = diff ? sign(lo[diff]) : orderSign(lo[a],hi[b]);
    [diff,sign,hi,orderSign,a,lo,b] var last = diff ? sign(hi[diff]) : orderSign(hi[a],lo[b]);
    [first,last] if (first>last) { [issue,at] issue(at,"proof-required","inconsistent comparison"); }
    [decideRelation,k,first,last] var answer = decideRelation(k,first,last);
    [answer] if (answer!=2) { [answer] return answer; }
    [knownOrder,a,b] var side = knownOrder(a,b,0);
    [side] if (side!=3) {
        [orderAnswer,k,side] answer = orderAnswer(k,side);
        [answer] if (answer!=2) { [answer] return answer; }
        [side] if (side==2) { [] first = 0; }
        [side] if (side==-2) { [] last = 0; }
        [decideRelation,k,first,last] answer = decideRelation(k,first,last);
        [answer] if (answer!=2) { [answer] return answer; }
    }
    [entryOrder,k,collecting,diff,first,last] var inclusive = entryOrder(k,collecting[0],diff!=0,first,last);
    [inclusive] if (inclusive==-2) { [] first = 0; }
    [inclusive] if (inclusive==2) { [] last = 0; }
    [facts] var j = facts[0]+1;
    [j] if (j>32) { [issue,at] issue(at,"budget","conditions"); }
    [recordChoice,facts,choiceInfo,j,choiceKind,direction,choiceSite,activeCall,e,first,last,diff] recordChoice(
        facts,choiceInfo[j*3,3],choiceKind[j,1],direction[j,1],choiceSite(activeCall[0],e),first,last,!diff);
    [direction,j,inclusive] var evidence = direction[j] ? direction[j] : inclusive;
    [addOrder,orderCount,orderLeft,orderRight,orderDir,originalLeft,originalRight,evidence]
        addOrder(orderCount,orderLeft,orderRight,orderDir,originalLeft,originalRight,evidence,0);
    [a,originalLeft,b,originalRight] if (a!=originalLeft || b!=originalRight) {
        [addOrder,orderCount,orderLeft,orderRight,orderDir,a,b,evidence]
            addOrder(orderCount,orderLeft,orderRight,orderDir,a,b,evidence,0);
    }
    [diff] if (diff) {
        [copyVal,diff,j] copyVal(diff,j);
        [corner,sign,origin,diff,direction,j] corner[0] = corner[0] && sign(origin[diff])==direction[j];
    } else { [corner] corner[0] = 0; }
    [relation,k,direction,j] return relation(k,direction[j]);
}
unverified proc strictlyLess(a,b,at) uses [opaque,knownOrder,hi,add,termCount,termValue,termOp,equalValue,identity,lo,termA,termB] {
    [opaque,a,b] if (opaque[a] || opaque[b]) {
        [knownOrder,a,b] if (knownOrder(a,b,0)==-1) { [] return 1; }
        // For a loop rank, (previous - positive) is decreasing even when
        // the new interval overlaps almost all of the old interval.
        [termCount] var i = termCount[0];
        [i] while (i) {
            [i] i = i-1;
            [equalValue,identity,lo,hi,a,termValue,i,b,termA] if (equalValue(identity[a],identity[termValue[i]],lo[a],hi[a],lo[termValue[i]],hi[termValue[i]]) && equalValue(identity[b],identity[termA[i]],lo[b],hi[b],lo[termA[i]],hi[termA[i]])) {
                [termOp,i,lo,termB] if (termOp[i]=="-" && lo[termB[i]]>0) { [] return 1; }
                [termOp,i,hi,termB] if (termOp[i]=="+" && hi[termB[i]]<0) { [] return 1; }
            }
        }
        [] return 0;
    }
    // The local difference may not eliminate every intermediate name.
    [hi,add,a,b,at,knownOrder] return hi[add(a,b,-1,at)]<0 || knownOrder(a,b,0)==-1;
}

// Repeated arithmetic on the very same symbolic operands denotes the
// same value. Keep up to 96 opaque terms per path. Missing entries lose
// precision safely. No table access, call or fresh loop value is interned.
// The first cell counts stored terms, the second limits optional
// equality work on this path. Neither survives path replay.
buffer termCount[2];
buffer termOp[96];
buffer termA[96];
buffer termB[96];
buffer termValue[96];

// Keep direct value equality independent of the order search. It is also the
// equivalence test used *inside* that search. Only completed arithmetic
// may consult equalities established earlier on the current path.
unverified proc sameTermOperand(a,b) uses [equalValue,identity,lo,hi,opaque,origin,sameIndex,delta,probeLimit,termCount,steps,orderCount,knownOrder,chargeProbe,facts,top,add,classifyOffset] {
    [equalValue,identity,lo,hi,a,b] if (equalValue(identity[a],identity[b],lo[a],hi[a],lo[b],hi[b])) { [] return 1; }
    [hi,a,lo,b] if (hi[a]<lo[b] || hi[b]<lo[a]) { [] return 0; }
    [opaque,a,b] var linear = !opaque[a] && !opaque[b];
    // When every coefficient agrees the difference is constant.
    [linear,a,b,sameIndex,opaque,delta] if (linear && sameIndex(
        0,opaque[a],opaque[b],0,0,delta[a*16,16],delta[b*16,16])) { [origin,a,b] return origin[a]==origin[b]; }
    [probeLimit,termCount,orderCount] if (!probeLimit(termCount[1],orderCount[2])) { [] return 0; }
    [steps] var before = steps[0];
    [knownOrder,a,b] var side = knownOrder(a,b,1);
    [chargeProbe,termCount,steps,before,facts] chargeProbe(termCount[1,1],steps[0]-before,facts[0]);
    [side] if (side==0) { [] return 1; }
    // Under x == y the difference (x+1)-(y+1) can also be forced to
    // zero. Both rows are exact and bounded. The single scratch row
    // never enters the term table or the premise graph.
    [linear,facts,top] if (!linear || !facts[0] || top[0]>=32767) { [] return 0; }
    [top] var saved = top[0];
    [add,a,b] var diff = add(a,b,-1,1);
    [classifyOffset,lo,diff,hi] var equal = classifyOffset(lo[diff],hi[diff])==1;
    [top,saved] top[0] = saved;
    [equal] return equal;
}
unverified proc arithmeticTerm(v,k,a,b) uses [recordOperands,formRow,formA,formB,formKind,opaque,lo,hi,termCount,termOp,termA,termB,termValue,sameTermOperand,identity,refineOrder,doubleOperand,shareTerm,storeTerm,nextIndex,exchangeable,byte,probeLimit,orderCount,equalValue] {
    // Simplification may return an existing operand or a clone. Do not
    // change its identity or overwrite a relation on a previous row.
    [v,a,b] if (v<=a || v<=b) { [v] return v; }
    [recordOperands,formA,v,formB,a,b] recordOperands(formA[v,1],formB[v,1],v,a,b);
    [formKind,v,k] formKind[v] = k;
    [formRow,v] formRow[v] = v;
    [identity,v,opaque,k,lo,hi] if (identity[v]!=v || (!opaque[v] && k!="whole" && k!="%") || lo[v]==hi[v]) { [v] return v; }
    // The original operation has already passed the signed endpoint
    // checks. Canonicalize its identity only, never its evaluation.
    [doubleOperand,k,lo,a,hi,b] var twice = doubleOperand(k=="*",lo[a],hi[a],lo[b],hi[b]);
    [twice] if (twice) {
        [] k = "+";
        [twice] if (twice==1) { [a] b = a; } else { [b] a = b; }
    }
    [byte,k] var head = byte(k,0);
    [exchangeable,head] var commute = exchangeable(head);
    [termCount] var i = termCount[0];
    // Look for identical operands before paying for equality searches
    // on unrelated rows. Skip this pass when no searches are available.
    [probeLimit,termCount,orderCount] var direct = probeLimit(termCount[1],orderCount[2]);
    [i] while (i) {
        [i] i = i-1;
        [termOp,i,k] if (termOp[i]==k) {
            [direct,equalValue,identity,lo,hi,sameTermOperand,termA,i,a,termB,b] var aligned = direct ?
                equalValue(identity[termA[i]],identity[a],lo[termA[i]],hi[termA[i]],lo[a],hi[a]) &&
                equalValue(identity[termB[i]],identity[b],lo[termB[i]],hi[termB[i]],lo[b],hi[b]) :
                sameTermOperand(termA[i],a) && sameTermOperand(termB[i],b);
            [aligned,commute,direct,equalValue,identity,lo,hi,sameTermOperand,termA,i,b,termB,a] var crossed =
                !aligned && commute && (direct ?
                equalValue(identity[termA[i]],identity[b],lo[termA[i]],hi[termA[i]],lo[b],hi[b]) &&
                equalValue(identity[termB[i]],identity[a],lo[termB[i]],hi[termB[i]],lo[a],hi[a]) :
                sameTermOperand(termA[i],b) && sameTermOperand(termB[i],a));
            [shareTerm,identity,v,termValue,i,termOp,k,head,aligned,crossed] var found =
                shareTerm(identity[v,1],termValue[i],termOp[i],k,head,aligned,crossed);
            [found] if (found) { [refineOrder,v] return refineOrder(v); }
        }
        [i,direct] if (!i && direct) {
            [] direct = 0;
            [termCount] i = termCount[0];
        }
    }
    [termCount] i = termCount[0];
    [i] if (i<96) {
        [storeTerm,termOp,i,termA,termB,termValue,k,a,b,v] storeTerm(termOp[i,1],termA[i,1],termB[i,1],termValue[i,1],k,a,b,v);
        [termCount,nextIndex,i] termCount[0] = nextIndex(i,97);
    }
    [v] return v;
}

// All operands of a completed guard remain live for this path. Each clone
// names its original row. Intersect their bounds once, before replaying
// the order edges. Keep the initial affine coordinates untouched: a guard
// can narrow a parameter but cannot change its origin or coefficients.
unverified proc propagateEntry(n,at) uses [orderCount,chargeSteps,steps,error,orderLeft,orderRight,identity,narrow,refine,lo,hi,orderDir,applyOrder] {
    [n] if (!n) { [] return 0; }
    [] var i = 1;
    [] var edgesLeft = 0;
    [i,orderCount] while (i<=orderCount[0]) {
        [orderLeft,i] var a = orderLeft[i];
        [a] if (a) {
            [orderRight,i] var b = orderRight[i];
            [identity,a] var leftId = identity[a];
            [identity,b] var rightId = identity[b];
            [narrow,lo,hi,leftId,a] narrow(lo[leftId,1],hi[leftId,1],lo[a],hi[a]);
            [narrow,lo,hi,rightId,b] narrow(lo[rightId,1],hi[rightId,1],lo[b],hi[b]);
            [orderLeft,i,leftId] orderLeft[i] = leftId;
            [orderRight,i,rightId] orderRight[i] = rightId;
            [edgesLeft] edgesLeft = edgesLeft+1;
        }
        [i] i = i+1;
    }
    // The affine residuals depend on coefficients, never on mutable bounds.
    // Project them once. Only the order constraints can change afterwards.
    [chargeSteps,steps,edgesLeft,orderCount] var charged = chargeSteps(steps,2*edgesLeft*orderCount[0]);
    [charged] if (!charged) { [error] error("proof-budget"); }
    [] i = 1;
    [i,orderCount] while (i<=orderCount[0]) {
        [orderLeft,i] if (orderLeft[i]) {
            [refine,orderRight,i,at] refine(orderRight[i],at);
            [refine,orderLeft,i,at] refine(orderLeft[i],at);
        }
        [i] i = i+1;
    }
    // A simple path uses each edge at most once. Alternate the sweep
    // direction so a chain in either source order can settle quickly.
    [] var changed = 1;
    [] var backwards = 1;
    [edgesLeft,changed] while (edgesLeft && changed) {
        [edgesLeft] edgesLeft = edgesLeft-1;
        [chargeSteps,steps,orderCount] var sweepCharged = chargeSteps(steps,2*orderCount[0]);
        [sweepCharged] if (!sweepCharged) { [error] error("proof-budget"); }
        [] changed = 0;
        [orderCount] i = orderCount[0];
        [i] while (i) {
            [backwards,i,orderCount] var edgeId = backwards ? i : orderCount[0]+1-i;
            [orderLeft,edgeId] if (orderLeft[edgeId]) {
                [] var reverse = 0;
                [reverse] while (reverse<2) {
                    [reverse,orderLeft,edgeId,orderRight] var x = reverse ? orderRight[edgeId] : orderLeft[edgeId];
                    [reverse,orderLeft,edgeId,orderRight] var y = reverse ? orderLeft[edgeId] : orderRight[edgeId];
                    [reverse,orderDir,edgeId] var side = reverse ? -orderDir[edgeId] : orderDir[edgeId];
                    [applyOrder,lo,x,hi,y,side] var tightened = applyOrder(lo[x,1],hi[x,1],lo[y],hi[y],side);
                    [tightened] if (tightened) { [] changed = 1; }
                    [reverse] reverse = reverse+1;
                }
            }
            [i] i = i-1;
        }
        [backwards] backwards = !backwards;
    }
    [] return 0;
}
