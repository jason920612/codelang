// Full-width intervals never need a representable (high - low). Only
// small boxes participate in the affine engine. Test every endpoint
// operation before executing it, even in the proof engine itself.
buffer activeWidth[1];
// Each sum or difference starts with fresh bounds and an intact
// success flag. Order lookup cannot recurse into arithmetic.
buffer sumLimits[5];
// One multiplication at a time. The bound scan only reads previously
// completed terms and order premises. It cannot reenter multiplication.
buffer productLimits[5];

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
unverified proc knownOrder(a,b,equalityOnly) uses [sameTerms,matchBases,opaque,origin,delta,followAffine,stepOrder,formRow,formKind,formA,formB,initialOrder,orderEndpoint,nextWalk,orderRoute,mergeRange,mergeOrder,orderBound,followRange,enqueue,equalValue,identity,lo,hi,orderCount,orderQueue,orderSide,orderSeen,chargeSteps,steps,error,orderLeft,orderRight,orderDir,composeOrder] {
    [initialOrder,identity,a,b,lo,hi,equalityOnly] var inclusive =
        initialOrder(identity[a],identity[b],lo[a],hi[a],lo[b],hi[b],equalityOnly);
    [inclusive] if (inclusive!=3) { [inclusive] return inclusive; }
    // Compare constants only after both rows have the same exact linear
    // part on this path. The origin can differ, even for equal ranges.
    [sameTerms,matchBases,opaque,a,b,delta] if (matchBases(opaque[a],opaque[b],0,0) && sameTerms(delta[a*16,16],delta[b*16,16])) {
        [followAffine,origin,a,b,equalityOnly] return followAffine(0,origin[a],origin[b],equalityOnly);
    }
    // Inspect the saved form of each value, then its canonical owner
    // only if different. Do not search the bounded term cache for a rank.
    [] var probe = 0;
    [equalityOnly,probe] while (!equalityOnly && probe<4) {
        [probe] var flip = probe%2;
        [flip,b,a] var value = flip ? b : a;
        [probe,formRow,value,identity] var source = probe<2 ? formRow[value] : identity[value];
        [probe,source,formRow,value,formKind] if ((probe<2 || source!=formRow[value]) &&
            (formKind[source]=="+" || formKind[source]=="-")) {
            [flip,a,b] var base = flip ? a : b;
            [formA,source] var stepLeft = formA[source];
            [formB,source] var stepRight = formB[source];
            [stepOrder,formKind,source,equalValue,identity,stepLeft,base,lo,hi,stepRight,flip,sameTerms,matchBases,opaque,origin,delta] var step =
                stepOrder(formKind[source]=="-",
                    equalValue(identity[stepLeft],identity[base],lo[stepLeft],hi[stepLeft],lo[base],hi[base]) ||
                        matchBases(opaque[stepLeft],opaque[base],origin[stepLeft],origin[base]) && sameTerms(delta[stepLeft*16,16],delta[base*16,16]),
                    equalValue(identity[stepRight],identity[base],lo[stepRight],hi[stepRight],lo[base],hi[base]) ||
                        matchBases(opaque[stepRight],opaque[base],origin[stepRight],origin[base]) && sameTerms(delta[stepRight*16,16],delta[base*16,16]),
                    flip,lo[stepLeft],hi[stepLeft],lo[stepRight],hi[stepRight]);
            [step] if (step!=3) { [step] return step; }
        }
        [probe] probe = probe+1;
    }
    // For a comparison of two exact rows preserve the difference as
    // a projection premise. Suppressing that comparison transitively
    // would lose its coefficients before checking a later scaled use.
    [opaque,a,b,equalityOnly] var linkForms = opaque[a] || opaque[b] || equalityOnly;
    // A numeric gap can occur anywhere on an order chain. After walking
    // from A, carry its tightest implied bounds into a walk from B. Keep
    // these bounds local to the query and invert the answer on return.
    [lo,a] var leftLo = lo[a];
    [hi,a] var leftHi = hi[a];
    // Singletons may coincide despite differing identities. Otherwise
    // check the identity and exact form of each reverse starting point.
    [lo,b,hi] var fromB = lo[b]==hi[b];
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
                    [reverse] if (!reverse) { [orderSeen,j] orderSeen[j] = 0; }
                    [remaining] remaining = remaining+1;
                }
                [x,reverse,orderSeen,j] if (x && (reverse ? orderSeen[j]!=-2 : !orderSeen[j])) {
                    [orderRight,j] var y = orderRight[j];
                    [head,reverse,fromB] if (!head && !reverse && !fromB) {
                        [orderRoute,identity,b,x,y,sameTerms,matchBases,opaque,origin,delta,linkForms] fromB =
                            orderRoute(identity[b],identity[x],identity[y])!=0 ||
                            linkForms && !opaque[b] && (matchBases(opaque[b],opaque[x],origin[b],origin[x]) && sameTerms(delta[b*16,16],delta[x*16,16]) ||
                            matchBases(opaque[b],opaque[y],origin[b],origin[y]) && sameTerms(delta[b*16,16],delta[y*16,16]));
                    }
                    // The queue occupies slots 1..96. Slot zero holds only the current edge.
                    [orderEndpoint,orderSide,x,y,orderDir,j,equalValue,identity,from,lo,hi,sameTerms,matchBases,opaque,origin,delta,linkForms] var dest =
                        orderEndpoint(orderSide[0,1],x,y,orderDir[j],
                            equalValue(identity[from],identity[x],lo[from],hi[from],lo[x],hi[x]) ||
                                linkForms && matchBases(opaque[from],opaque[x],origin[from],origin[x]) && sameTerms(delta[from*16,16],delta[x*16,16]),
                            equalValue(identity[from],identity[y],lo[from],hi[from],lo[y],hi[y]) ||
                                linkForms && matchBases(opaque[from],opaque[y],origin[from],origin[y]) && sameTerms(delta[from*16,16],delta[y*16,16]));
                    [dest] if (dest) {
                        [orderSide] var side = orderSide[0];
                        [composeOrder,prefix,side] var joined = composeOrder(prefix,side);
                        [joined] if (joined!=3) {
                            [equalValue,identity,lo,hi,dest,goal] var atGoal =
                                equalValue(identity[dest],identity[goal],lo[dest],hi[dest],lo[goal],hi[goal]);
                            [mergeOrder,inclusive,orderSeen,j,side,joined,reverse,atGoal] inclusive =
                                mergeOrder(inclusive,orderSeen[j],side,joined,reverse,atGoal);
                            // A repeated linear expression may have a different
                            // row, operand order, grouping or constant term.
                            [linkForms,atGoal,sameTerms,matchBases,opaque,dest,goal,delta] if (linkForms && !atGoal &&
                                matchBases(opaque[dest],opaque[goal],0,0) && sameTerms(delta[dest*16,16],delta[goal*16,16])) {
                                [mergeRange,inclusive,followAffine,joined,origin,dest,goal,equalityOnly,reverse] inclusive =
                                    mergeRange(inclusive,followAffine(joined,origin[dest],origin[goal],equalityOnly),reverse);
                            }
                            [equalityOnly] if (!equalityOnly) {
                                [mergeRange,inclusive,followRange,joined,lo,dest,hi,goalLo,goalHi,reverse] inclusive =
                                    mergeRange(inclusive,followRange(joined,lo[dest],hi[dest],goalLo,goalHi),reverse);
                            }
                            [inclusive] if (inclusive>=-1 && inclusive<=1) { [inclusive] return inclusive; }
                            [equalityOnly,reverse] if (!equalityOnly && !reverse) {
                                [orderBound,leftLo,lo,dest,joined] leftLo = orderBound(leftLo,lo[dest],joined,0);
                                [orderBound,leftHi,hi,dest,joined] leftHi = orderBound(leftHi,hi[dest],joined,1);
                            }
                            [enqueue,orderSeen,j,orderQueue,tail,orderSide,dest,joined,side,reverse] tail =
                                enqueue(orderSeen[j,1],orderQueue[tail+1,1],orderSide[tail+1,1],tail,dest,joined,side,reverse);
                            [remaining] remaining = remaining-1;
                        }
                    }
                }
                [j] j = j-1;
            }
            [head] head = head+1;
        }
        [nextWalk,reverse,fromB,equalityOnly,tail] reverse = nextWalk(reverse,fromB,equalityOnly,tail);
    }
    [inclusive] return inclusive;
}
unverified proc refineOrder(v) uses [formRow,formKind,formA,textPresence,disjointCount,disjointLeft,disjointRight,chargeSteps,steps,error,samePair,excludePoint,orderCount,orderLeft,orderRight,orderDir,identity,orderRoute,applyOrder,fixedEnd,lo,hi] {
    [] var j = 1;
    [j,orderCount] while (j<=orderCount[0]) {
        [orderLeft,j] var x = orderLeft[j];
        [orderRight,j] var y = orderRight[j];
        [orderDir,j] var side = orderDir[j];
        // Only a matching identity needs a peer lookup. No writes
        // to the order search queue are needed during refinement.
        [x,orderRoute,identity,v,y] var route = x ? orderRoute(identity[v],identity[x],identity[y]) : 0;
        [route] if (route) {
            [route,x,y] var other = route<0 ? x : y;
            [applyOrder,lo,v,hi,other,route,side] applyOrder(lo[v,1],hi[v,1],lo[other],hi[other],route*side);
        }
        // The position and the byte count of the same string have a
        // common zero. Keep both operands tied to their original value,
        // including a length saved before the branch. Never infer a
        // nonzero length difference from a lexicographic comparison.
        [x,formKind,formRow,y] if (x && formKind[formRow[x]]=="lex" && formKind[formRow[y]]=="lex") {
            [formRow,v] var source = formRow[v];
            [identity,formKind,source,formA,v] var subject = identity[formKind[source]=="#" ? formA[source] : v];
            [orderRoute,subject,identity,formA,formRow,x,y] var textRoute =
                orderRoute(subject,identity[formA[formRow[x]]],identity[formA[formRow[y]]]);
            [textRoute] if (textRoute) {
                [textRoute,x,y] var opposite = textRoute<0 ? x : y;
                [textPresence,textRoute,side,lo,hi,opposite] var bound =
                    textPresence(textRoute*side,lo[opposite]>0,hi[opposite]==0);
                [bound] if (bound!=2) {
                    [applyOrder,lo,v,hi,bound] applyOrder(lo[v,1],hi[v,1],0,0,bound);
                }
            }
        }
        // Do not reenter the symbolic evaluator from interval refinement.
        // Match only the original identities of a saved unequal pair.
        [x,side,disjointCount,fixedEnd,y,lo,hi,v] var fixed = x && !side && disjointCount[0] ?
            fixedEnd(x,y,lo[x],hi[x],lo[y],hi[y],lo[v],hi[v]) : 0;
        [fixed] if (fixed) {
            [fixed,x,y] var peer = fixed==x ? y : x;
            [disjointCount] var pos = disjointCount[0];
            [chargeSteps,steps,pos] var charged = chargeSteps(steps,pos);
            [charged] if (!charged) { [error] error("proof-budget"); }
            [pos] while (pos) {
                [pos] pos = pos-1;
                [samePair,identity,v,peer,disjointLeft,pos,disjointRight] if (samePair(
                    identity[v],identity[peer],identity[disjointLeft[pos]],identity[disjointRight[pos]])) {
                    [excludePoint,lo,v,hi,fixed] excludePoint(lo[v,1],hi[v,1],lo[fixed]);
                    [] pos = 0;
                }
            }
        }
        [j] j = j+1;
    }
    [v] return v;
}
// Preserve both operands for transitive lookup, even if an exact affine
// difference is also available. A weak premise can exclude one sign
// while leaving two possible signs for a comparison against equality.
unverified proc compareValues(a,b,k,at,e,demand) uses [sameTermOperand,strictSide,demandEnd,mergeSigns,orderedUse,currentFn,recordDistinct,disjointCount,disjointLeft,disjointRight,offsetEvidence,mergeRange,entryOrder,collecting,distinctIndices,choiceSite,activeCall,choiceInfo,choiceKind,orderAnswer,chargeSteps,steps,error,interval,orderCount,orderDir,addOrder,min,max,formRow,formKind,formA,formB,byte,sharedOperand,equalValue,identity,lo,hi,operandRow,orderSlope,decideRelation,opaque,add,knownOrder,relation,orderSign,sign,facts,issue,orderLeft,orderRight,recordChoice,direction,corner,copyVal,origin] {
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
                    [knownOrder,common,interval] var certified = knownOrder(common,interval(0,0,2),0);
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
        [opaque,a,b,hi,add,at,knownOrder] if ((!opaque[a] && !opaque[b] && hi[add(a,b,-1,at)]<0) ||
            knownOrder(a,b,0)==-1) { [] return 1; }
        [a,originalLeft,b,originalRight,opaque,hi,add,at,knownOrder] return (a!=originalLeft || b!=originalRight) &&
            ((!opaque[originalLeft] && !opaque[originalRight] && hi[add(originalLeft,originalRight,-1,at)]<0) ||
            knownOrder(originalLeft,originalRight,0)==-1);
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
    // A numeric range alone cannot establish that a sum stays below
    // this exact capacity. Reuse the comparison with its remaining space.
    // A weak bound can still leave the requested predicate open.
    [orderCount,opaque,a,b,orderAnswer,k,side] if (orderCount[0] && (opaque[a] || opaque[b]) && orderAnswer(k,side)==2) {
        [formRow,a] var firstRoot = formRow[a];
        [formRow,b] var lastRoot = formRow[b];
        [formKind,firstRoot] if (formKind[firstRoot]=="+" || formKind[firstRoot]=="-") {
            [mergeRange,side,offsetEvidence,formA,firstRoot,formB,formKind,b] side =
                mergeRange(side,offsetEvidence(formA[firstRoot],formB[firstRoot],formKind[firstRoot]=="+" ? 1 : -1,b),0);
        }
        [formKind,lastRoot,orderAnswer,k,side] if ((formKind[lastRoot]=="+" || formKind[lastRoot]=="-") && orderAnswer(k,side)==2) {
            [mergeRange,side,offsetEvidence,formA,lastRoot,formB,formKind,a] side =
                mergeRange(side,offsetEvidence(formA[lastRoot],formB[lastRoot],formKind[lastRoot]=="+" ? 1 : -1,a),1);
        }
    }
    // Compare the signed displacement once. Only an equality proof
    // for the residual bases can publish the saved sign. A miss leaves
    // all original order evidence intact.
    [opaque,a,b,orderAnswer,k,side,formKind,formRow] if ((opaque[a] || opaque[b]) && orderAnswer(k,side)==2 &&
        (formKind[formRow[a]]=="+" || formKind[formRow[a]]=="-" ||
         formKind[formRow[b]]=="+" || formKind[formRow[b]]=="-")) {
        [sameTermOperand,a,b] var shifted = sameTermOperand(a,b,2);
        [shifted] if (shifted) { [shifted] side = shifted-2; }
    }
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
    // Both endpoints refer to the original interval. The encoded
    // inclusive edge at zero already stands for both accepted signs.
    [demand] if (demand) {
        [first] var priorFirst = first;
        [relation,k,first] var leftTruth = relation(k,first);
        [relation,k,last] var rightTruth = relation(k,last);
        [relation,k] var atZero = relation(k,0);
        [demandEnd,first,last,demand,leftTruth,atZero,rightTruth] first =
            demandEnd(first,last,demand>0,leftTruth,atZero,rightTruth);
        [demandEnd,last,priorFirst,demand,rightTruth,atZero,leftTruth] last =
            demandEnd(last,priorFirst,demand>0,rightTruth,atZero,leftTruth);
    }
    [facts] var j = facts[0]+1;
    [j] if (j>32) { [issue,at] issue(at,"budget","conditions"); }
    // A two-way choice has its own replay kind. Its nonzero arm
    // includes both orders, so it cannot constrain an affine difference.
    [mergeSigns,k,orderedUse,currentFn,collecting,first,last,lo,a,hi,b,disjointCount] var merged =
        mergeSigns(k,orderedUse[currentFn[0]],collecting[0],first,last,lo[a]<hi[a] && lo[b]<hi[b],disjointCount[0]);
    [merged] if (merged) { [] first = 0; [] diff = 0; }
    [recordChoice,facts,choiceInfo,j,choiceKind,direction,choiceSite,activeCall,e,first,last,merged,diff] recordChoice(
        facts,choiceInfo[j*3,3],choiceKind[j,1],direction[j,1],choiceSite(activeCall[0],e),first,last,merged ? 3 : !diff);
    [merged,direction,j] if (merged && direction[j]) {
        [recordDistinct,disjointCount,disjointLeft,disjointRight,originalLeft,originalRight] recordDistinct(
            disjointCount,disjointLeft,disjointRight,originalLeft,originalRight);
        [corner] corner[0] = 0;
        [relation,k] return relation(k,1);
    }
    [direction,j,inclusive] var evidence = direction[j] ? direction[j] : inclusive;
    // Equality of two lexicographic positions means equality of text.
    // A proven difference of text ranks excludes equality only. Derive
    // the direction from this predicate's outcome, never from the ranks.
    [direction,j,k,formKind,formRow,a,b] if (!direction[j] && k!=2 && k!=5 &&
        formKind[formRow[a]]=="lex" && formKind[formRow[b]]=="lex") {
        [formA,formRow,a] var leftText = formA[formRow[a]];
        [formA,formRow,b] var rightText = formA[formRow[b]];
        [knownOrder,leftText,rightText] var ranks = knownOrder(leftText,rightText,0);
        [ranks,distinctIndices,leftText,rightText] if (ranks==-1 || ranks==1 || distinctIndices(leftText,rightText)) {
            [strictSide,k] evidence = strictSide(k);
        }
    }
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
// These two fields have the same owner and lifetime as termValue.
// Only slots below termCount[0] are live on this proof path.
buffer termBase[96];
buffer termOffset[96];

// Keep direct value equality independent of the order search. It is also the
// equivalence test used *inside* that search. Only completed arithmetic
// may consult equalities established earlier on the current path.
// Request 0 asks for equality. Request 1 requires a negative shift.
// Request 2 saves its direction (1/2/3 for less/equal/greater).
// All later reductions prove only equality of the remaining bases.
unverified proc sameTermOperand(a,b,request) uses [equalValue,identity,lo,hi,opaque,origin,sameTerms,delta,probeLimit,termCount,steps,orderCount,knownOrder,chargeProbe,facts,top,add,classifyOffset,formRow,formA,formB,formKind,byte,sharedOperand,earlierOperand,subtractionFits,shiftRow,shiftTotal,shiftPair,subtractShift,abs] {
    [] var proof = 1;
    [a,b] while (a && b) {
        [] var pair = 0;
        [request] if (!request) {
            [equalValue,identity,lo,hi,a,b] if (equalValue(identity[a],identity[b],lo[a],hi[a],lo[b],hi[b])) { [proof] return proof; }
            [hi,a,lo,b] if (hi[a]<lo[b] || hi[b]<lo[a]) { [] return 0; }
            [opaque,a,b] var linear = !opaque[a] && !opaque[b];
            [linear,a,b,sameTerms,delta] if (linear && sameTerms(delta[a*16,16],delta[b*16,16])) { [origin,a,b,proof] return origin[a]==origin[b] ? proof : 0; }
            [probeLimit,termCount,orderCount,linear] if (!probeLimit(termCount[1],orderCount[2] || !linear)) { [] return 0; }
            [steps] var before = steps[0];
            [orderCount,knownOrder,a,b] var side = orderCount[2] ? knownOrder(a,b,1) : 3;
            [chargeProbe,termCount,steps,before,facts] chargeProbe(termCount[1,1],steps[0]-before,facts[0]);
            [side] if (side==0) { [proof] return proof; }
            // A difference for an optional probe may overflow even when both
            // actual operands are valid. Use a scratch row only if it fits.
            [orderCount,linear,facts,top,subtractionFits,lo,a,hi,b] if (orderCount[2] && linear && facts[0] && top[0]<32767 &&
                subtractionFits(lo[a],hi[b]) && subtractionFits(hi[a],lo[b])) {
                [top] var saved = top[0];
                [add,a,b] var diff = add(a,b,-1,1);
                [classifyOffset,lo,diff,hi] var equal = classifyOffset(lo[diff],hi[diff])==1;
                [top,saved] top[0] = saved;
                [equal] if (equal) { [proof] return proof; }
            }
            // For matching checked operations one identical argument leaves
            // just one pair to prove equal. Never expand both subexpressions.
            [formRow,a] var x = formRow[a];
            [formRow,b] var y = formRow[b];
            [formKind,x] var kind = formKind[x];
            [kind,formKind,y] if (kind==formKind[y] && (kind=="+" || kind=="-" || kind=="*")) {
                [formA,x] var p = formA[x];
                [formB,x] var q = formB[x];
                [formA,y] var u = formA[y];
                [formB,y] var v = formB[y];
                [sharedOperand,byte,kind,equalValue,identity,lo,hi,p,q,u,v] pair =
                    sharedOperand(byte(kind,0),
                        equalValue(identity[p],identity[u],lo[p],hi[p],lo[u],hi[u]),
                        equalValue(identity[q],identity[v],lo[q],hi[q],lo[v],hi[v]),
                        equalValue(identity[p],identity[v],lo[p],hi[p],lo[v],hi[v]),
                        equalValue(identity[q],identity[u],lo[q],hi[q],lo[u],hi[u]));
                [pair] if (pair) {
                    [earlierOperand,pair,a,p,q,u,v] a = earlierOperand(pair,1,a,p,q,u,v);
                    [earlierOperand,pair,b,p,q,u,v] b = earlierOperand(pair,2,b,p,q,u,v);
                }
            }
        }
        [pair] if (!pair) {
            // Accumulate the constants of a-b. The signed row records
            // the direction of its remaining term. No tree is copied.
            [a] var signedRow = a;
            [] var first = 0;
            [] var total = 0;
            [] var pass = 0;
            [pass] while (pass<2) {
                [formRow,abs,signedRow] var root = formRow[abs(signedRow)];
                [formKind,root] var tag = formKind[root];
                [] var next = 0;
                [tag] if (tag=="+" || tag=="-" || tag=="neg") {
                    [formA,root] var lhsRow = formA[root];
                    [formB,root] var rhsRow = formB[root];
                    [lo,hi,rhsRow] var fixed = lo[rhsRow]==hi[rhsRow];
                    [shiftRow,signedRow,tag,lhsRow,rhsRow,lo,hi,fixed] next =
                        shiftRow(signedRow,tag!="+",lhsRow,rhsRow,lo[lhsRow]==hi[lhsRow],fixed);
                    [next] if (next) {
                        [probeLimit,termCount] if (!probeLimit(termCount[1],1)) { [] return 0; }
                        [chargeProbe,termCount] chargeProbe(termCount[1,1],0,0);
                        [shiftTotal,total,lo,fixed,lhsRow,rhsRow,subtractShift,signedRow,tag] total =
                            shiftTotal(total,lo[fixed ? rhsRow : lhsRow],subtractShift(signedRow,tag!="+",fixed));
                        [total] if (total== -9223372036854775808) { [] return 0; }
                    }
                }
                [next] if (next) { [next] signedRow = next; }
                else {
                    [pass] if (!pass) { [signedRow] first = signedRow; [b] signedRow = -b; }
                    [pass] pass = pass+1;
                }
            }
            [shiftPair,a,b,first,signedRow,request,total] var candidate = shiftPair(a,b,first,signedRow,request,total);
            [candidate] if (!candidate) { [] return 0; }
            [request] if (request==2) { [candidate] proof = candidate; }
            [] request = 0;
            [abs,first] a = abs(first);
            [abs,signedRow] b = abs(signedRow);
        }
    }
    [] return 0;
}
// Only rows tagged "join" or "span" read this field. Their width
// is computed once, before the row is published. Copies retain formRow.
buffer joinSize[32768];
unverified proc arithmeticTerm(v,k,a,b) uses [shiftBase,differentShifts,termBase,termOffset,shiftRow,shiftTotal,subtractShift,abs,joinSize,narrow,copyVal,recordOperands,formRow,formA,formB,formKind,opaque,lo,hi,termCount,termOp,termA,termB,termValue,sameTermOperand,identity,refineOrder,doubleOperand,shareTerm,storeTerm,nextIndex,exchangeable,byte,probeLimit,orderCount,equalValue] {
    [k,formKind,formRow,a] if (k=="#" && (formKind[formRow[a]]=="join" || formKind[formRow[a]]=="span")) {
        [copyVal,joinSize,formRow,a] var width = copyVal(joinSize[formRow[a]],0);
        [narrow,lo,width,hi,v] narrow(lo[width,1],hi[width,1],lo[v],hi[v]);
        [refineOrder,width] return refineOrder(width);
    }
    // Simplification may return an existing operand or a clone. Do not
    // change its identity or overwrite a relation on a previous row.
    [v,a,b] if (v<=a || v<=b) { [v] return v; }
    [recordOperands,formA,v,formB,a,b,formRow,formKind,k] recordOperands(
        formA[v,1],formB[v,1],v,a,b,formRow[v,1],formKind[v,1],k);
    [identity,v,opaque,k] if (identity[v]!=v || (!opaque[v] && k!="whole" && k!="%")) { [v] return v; }
    // The original operation has already passed the signed endpoint
    // checks. Canonicalize its identity only, never its evaluation.
    [doubleOperand,k,lo,a,hi,b] var twice = doubleOperand(k=="*",lo[a],hi[a],lo[b],hi[b]);
    [twice] if (twice) {
        [] k = "+";
        [twice] if (twice==1) { [a] b = a; } else { [b] a = b; }
    }
    // Summarize the translation once. The existing cache can supply
    // a parent's base, including for copies of that parent. No key
    // can establish equality or change the evaluation of an operand.
    [] var base = 0;
    [] var offset = 0;
    [k] if (k=="+" || k=="-" || k=="neg") {
        [lo,hi,b] var fixed = lo[b]==hi[b];
        [shiftRow,v,k,a,b,lo,hi,fixed] var source = shiftRow(v,k!="+",a,b,lo[a]==hi[a],fixed);
        [source] if (source) {
            [identity,abs,source] var owner = identity[abs(source)];
            [shiftTotal,lo,fixed,b,a,subtractShift,v,k] offset =
                shiftTotal(0,lo[fixed ? b : a],subtractShift(v,k!="+",fixed));
            [termCount] var prev = termCount[0];
            [prev,termValue,owner] while (prev && termValue[prev-1]!=owner) { [prev] prev = prev-1; }
            [prev,termBase,offset] if (prev && termBase[prev-1] && offset!= -9223372036854775808) {
                [shiftTotal,offset,termOffset,prev,source] offset = shiftTotal(offset,termOffset[prev-1],source<0);
                [termBase,prev] owner = termBase[prev-1];
            }
            [shiftBase,source,owner,offset] base = shiftBase(source,owner,offset);
        }
    }
    [byte,k] var head = byte(k,0);
    [exchangeable,head] var commute = exchangeable(head);
    [termCount] var i = termCount[0];
    // Look for identical operands before paying for equality searches
    // on unrelated rows. Skip this pass when no searches are available.
    [probeLimit,termCount,orderCount] var direct = probeLimit(termCount[1],orderCount[2]);
    [i] while (i) {
        [i] i = i-1;
        [termOp,i,k,base,differentShifts,termBase,offset,termOffset] if (termOp[i]==k &&
            (!base || !differentShifts(base,termBase[i],offset,termOffset[i]))) {
            [direct,equalValue,identity,lo,hi,sameTermOperand,termA,i,a,termB,b] var aligned = direct ?
                equalValue(identity[termA[i]],identity[a],lo[termA[i]],hi[termA[i]],lo[a],hi[a]) &&
                equalValue(identity[termB[i]],identity[b],lo[termB[i]],hi[termB[i]],lo[b],hi[b]) :
                sameTermOperand(termA[i],a,0) && sameTermOperand(termB[i],b,0);
            [aligned,commute,direct,equalValue,identity,lo,hi,sameTermOperand,termA,i,b,termB,a] var crossed =
                !aligned && commute && (direct ?
                equalValue(identity[termA[i]],identity[b],lo[termA[i]],hi[termA[i]],lo[b],hi[b]) &&
                equalValue(identity[termB[i]],identity[a],lo[termB[i]],hi[termB[i]],lo[a],hi[a]) :
                sameTermOperand(termA[i],b,0) && sameTermOperand(termB[i],a,0));
            [shareTerm,identity,v,termValue,i,termOp,k,head,aligned,crossed] var found =
                shareTerm(identity[v,1],termValue[i],termOp[i],k,head,aligned,crossed);
            [found] if (found) {
                // The entry sum may also have tightened its operands.
                [k,formKind,formRow,a,b] if (k=="#" || (k=="+" && formKind[formRow[a]]=="#" && formKind[formRow[b]]=="#")) {
                    [narrow,lo,v,hi,identity] narrow(lo[v,1],hi[v,1],lo[identity[v]],hi[identity[v]]);
                }
                [refineOrder,v] return refineOrder(v);
            }
        }
        [i,direct] if (!i && direct) {
            [] direct = 0;
            [termCount] i = termCount[0];
        }
    }
    [termCount] i = termCount[0];
    // A newly singleton interval can still be the very same expression
    // seen earlier on this path. Look it up before skipping insertion.
    [i,lo,v,hi] if (i<96 && lo[v]!=hi[v]) {
        [storeTerm,termOp,i,termA,termB,termValue,k,a,b,v] storeTerm(termOp[i,1],termA[i,1],termB[i,1],termValue[i,1],k,a,b,v);
        [termBase,i,base] termBase[i] = base;
        [termOffset,i,offset] termOffset[i] = offset;
        [termCount,nextIndex,i] termCount[0] = nextIndex(i,97);
    }
    [v] return v;
}

// All operands of a completed guard remain live for this path. Each clone
// names its original row. Intersect their bounds once, before replaying
// the order edges. Keep the initial affine coordinates untouched: a guard
// can narrow a parameter but cannot change its origin or coefficients.
unverified proc propagateEntry(n,at) uses [textEndpoint,projectionState,inverseEnd,formRow,formKind,formA,formB,orderCount,chargeSteps,steps,error,orderLeft,orderRight,identity,narrow,refine,lo,hi,orderDir,applyOrder] {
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
    // At most one pass per live edge, even when inverse arithmetic links
    // several orders. Unfinished propagation retains wider bounds. Only a
    // proved empty interval permits the caller to discard this path.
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
                    // Invert only recorded, already checked operations. Both operands
                    // refer to live original rows. Neither inversion creates a term.
                    [formRow,x] var root = formRow[x];
                    [formKind,root] if (formKind[root]=="#") {
                        [lo,x,hi] if (lo[x]>hi[x]) { [] return 1; }
                        [identity,formA,root] var subject = identity[formA[root]];
                        [applyOrder,lo,hi,subject,textEndpoint,x] var moved = applyOrder(lo[subject,1],hi[subject,1],
                            textEndpoint(lo[x],0),textEndpoint(hi[x],1),0);
                        [moved] if (moved) { [] changed = 1; }
                        [lo,hi,subject] if (lo[subject]>hi[subject]) { [] return 1; }
                    }
                    [] var descend = 1;
                    [root,formKind] while (root && (formKind[root]=="+" || formKind[root]=="-")) {
                        [chargeSteps,steps] var inverseCharged = chargeSteps(steps,4);
                        [inverseCharged] if (!inverseCharged) { [error] error("proof-budget"); }
                        [identity,formA,root] var left = identity[formA[root]];
                        [identity,formB,root] var right = identity[formB[root]];
                        [formKind,root] var diff = formKind[root]=="-";
                        [applyOrder,inverseEnd,lo,hi,x,left,right,diff] var firstMove = applyOrder(lo[left,1],hi[left,1],
                            inverseEnd(lo[x],hi[x],lo[right],hi[right],diff,0),
                            inverseEnd(lo[x],hi[x],lo[right],hi[right],diff,1),0);
                        [applyOrder,inverseEnd,lo,hi,x,left,right,diff] var secondMove = applyOrder(lo[right,1],hi[right,1],
                            inverseEnd(lo[x],hi[x],lo[left],hi[left],-diff,0),
                            inverseEnd(lo[x],hi[x],lo[left],hi[left],-diff,1),0);
                        [projectionState,lo,hi,x,left,right,firstMove,secondMove] var status =
                            projectionState(lo[x],hi[x],lo[left],hi[left],lo[right],hi[right],firstMove,secondMove);
                        [status] if (status<0) { [] return 1; }
                        [status] if (status) { [] changed = 1; }
                        // One more inverse step for a sum of two lengths
                        // beneath a fixed offset. A zero root stops the walk.
                        [descend,diff,lo,hi,left,right] x = !descend || diff ? 0 :
                            lo[right]==hi[right] ? left : lo[left]==hi[left] ? right : 0;
                        [] descend = 0;
                        [formRow,x] root = x ? formRow[x] : 0;
                        [root,formKind,formRow,formA,formB] if (!root || formKind[root]!="+" ||
                            formKind[formRow[formA[root]]]!="#" || formKind[formRow[formB[root]]]!="#") {
                            [] root = 0;
                        }
                    }
                    [reverse] reverse = reverse+1;
                }
            }
            [i] i = i-1;
        }
        [backwards] backwards = !backwards;
    }
    [] return 0;
}
