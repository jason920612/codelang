// Symbolic checker. A value is an interval plus an optional exact affine
// form. Each axis runs from zero to one over its parameter's full range.
// Rows 1..32 are reserved for the path facts. Scratch rows reset per path.
buffer lo[32768];
buffer hi[32768];
buffer origin[32768];
buffer opaque[32768];
buffer delta[524288];
// Row 0 is reserved. The other rows store expression, first and last.
buffer choiceInfo[99];
// Nonzero only during evaluation of an imported contract.
buffer activeCall[1];
buffer choiceKind[33];
// Scratch is private to a non-recursive scan. Each path owns up to 32
// extended choices. Two-way choices need no table space.
buffer pendingArms[8];
buffer choiceGroups[1];
buffer choiceRows[256];
buffer top[1];
// Live fact count, required replay length, rightmost unfinished slot.
buffer facts[3];
buffer direction[33];
buffer steps[1];
// The opening balance is used only to compute the cost of a cached proof.
// Optional reasoning must be independent of work spent on previous paths.
buffer proofStart[1];
buffer env[65536];
buffer nextFrame[1];
buffer paths[1025];
buffer corner[1];
buffer witness[1];
buffer low[8];
buffer high[8];

// Each call evaluates its bounds once. Mode 2 takes the single value
// in a, mode 1 requests an independent input, and 0 keeps both bounds.
unverified proc interval(a,b,mode) uses [arbitrary,axes,storeRow,startForm,formRow,formKind,formA,formB,clearTerms,initInterval,identity,top,error,lo,hi,origin,opaque,delta] {
    [storeRow,top] var v = storeRow(top,32767);
    [v] if (!v) { [error] error("proof-budget"); }
    [startForm,formRow,v,formKind,formA,formB,identity] startForm(
        formRow[v,1],formKind[v,1],formA[v,1],formB[v,1],identity[v,1],v);
    [clearTerms,delta,v] clearTerms(delta[v*16,16]);
    [initInterval,lo,v,hi,origin,opaque,a,b,mode] var fresh = initInterval(
        lo[v,1],hi[v,1],origin[v,1],opaque[v,1],a,b,mode);
    [fresh] if (fresh) {
        [arbitrary,axes,opaque,v,delta,a,b] arbitrary(axes,opaque[v,1],delta[v*16+axes[0]%16,1],a,b);
    }
    [v] return v;
}
// A zero destination requests a fresh row. A fact goes into its reserved
// slot. Both write all fields directly without constructing a zero value.
unverified proc copyVal(a,requested) uses [reserveCopy,top,error,resetForm,formRow,formKind,formA,formB,copyTag,copyRange,copyTerms,lo,hi,origin,opaque,delta,identity] {
    [reserveCopy,top,a,requested] var b = reserveCopy(top,a,requested);
    [b] if (!b) { [error] error("proof-budget"); }
    [resetForm,formRow,formKind,formA,formB,b,a] resetForm(formRow[b,1],formKind[b,1],formA[b,1],formB[b,1],formRow[a]);
    [copyTag,identity,b,a,opaque] copyTag(identity[b,1],identity[a,1],opaque[b,1],opaque[a,1]);
    [copyRange,lo,b,a,hi,origin] copyRange(lo[b,1],lo[a,1],hi[b,1],hi[a,1],origin[b,1],origin[a,1]);
    [copyTerms,delta,b,a] copyTerms(delta[b*16,16],delta[a*16,16]);
    [b] return b;
}
// Nonrecursive scratch. PivotScale publishes the orientation and two
// row numbers here. ProjectionPair publishes two weights. Consume either
// plan before ResidualTerms overwrites all 16 entries for ProjectFact.
// ProjectEquations reuses this scratch between scans, never during one.
buffer residualRow[16];
unverified proc refine(v,at) uses [affineFact,lo,hi,choiceKind,refineOrder,opaque,rowExcess,origin,delta,issue,facts,residualTerms,residualRow,projectFact,residualTerm,direction] {
    [opaque,v] if (opaque[v]) { [refineOrder,v] return refineOrder(v); }
    [rowExcess,origin,v,delta] if (rowExcess(origin[v],delta[v*16,16])) {
        [issue,at] issue(at,"proof-required","coefficient limit");
    }
    // With both multipliers zero this projects the row itself.
    [projectFact,lo,v,hi,delta,origin] projectFact(lo[v,1],hi[v,1],delta[v*16,16],origin[v],0,0,0,0);
    [] var j = 1;
    [j,facts] while (j<=facts[0]) {
        // An affine fact contributes once with each sign. Use the same
        // weight for the entire row, its constant and the premise.
        [affineFact,choiceKind,j] var weight = affineFact(choiceKind[j]);
        [weight] while (weight) {
            [residualTerms,residualRow,delta,v,j,weight] residualTerms(
                residualRow,delta[v*16,16],delta[j*16,16],delta[j*16,16],weight,0);
            [projectFact,lo,v,hi,residualRow,residualTerm,origin,j,weight,direction] projectFact(
                lo[v,1],hi[v,1],residualRow,residualTerm(origin[v],origin[j],origin[j],weight,0),
                weight,0,direction[j],direction[j]);
            [weight] weight = weight==1 ? -1 : 0;
        }
        [j] j = j+1;
    }
    [refineOrder,v] return refineOrder(v);
}
// With no requested row, accumulate numeric bounds for a+k*b. With a requested row,
// only a comparison against that exact value may answer the query.
// No new order edges are published and no arithmetic gets replayed.
unverified proc offsetEvidence(a,b,k,wanted) uses [unitStep,adjacentRow,adjacentOrder,abs,opaque,orderCount,termCount,beginSum,sumLimits,knownOrder,boundRow,termValue,orderLeft,orderRight,formRow,formKind,formA,formB,hasBound,byte,equalValue,identity,lo,hi,offsetRow,guardDirection,sign,mergeRange,mergeLower,mergeUpper] {
    // Affine operands already carry exact coefficients. For opaque
    // operands use recorded order endpoints and completed terms only.
    [wanted,opaque,a,b,orderCount,termCount] var i =
        (wanted || opaque[a] || opaque[b]) && orderCount[0] ? termCount[0]+2*orderCount[0] : 0;
    [] var best = 3;
    [wanted] if (!wanted) { [beginSum,sumLimits,k,i,knownOrder,a,b] beginSum(sumLimits,k<0 && i ? knownOrder(a,b,0) : 3); } else {
        [adjacentRow,k,a,b,unitStep,lo,hi] var shifted =
            adjacentRow(k,a,b,unitStep(lo[a],hi[a]),unitStep(lo[b],hi[b]));
        [shifted] if (shifted) {
            [adjacentOrder,sign,shifted,knownOrder,abs,wanted] best =
                adjacentOrder(sign(shifted),knownOrder(abs(shifted),wanted,0));
        }
    }
    [i] while (i) {
        [i] i = i-1;
        [boundRow,termValue,orderLeft,orderRight,termCount,orderCount,i] var term =
            boundRow(termValue,orderLeft,orderRight,termCount[0],orderCount[0],i);
        [formRow,term] var root = formRow[term];
        [formKind,root] if (formKind[root]=="+" || formKind[root]=="-") {
            [formA,root] var u = formA[root];
            [formB,root] var w = formB[root];
            [hasBound,k,byte,formKind,root,equalValue,identity,w,b,lo,hi,a,u] var rule = hasBound(k,byte(formKind[root],0),
                equalValue(identity[w],identity[b],lo[w],hi[w],lo[b],hi[b]),
                equalValue(identity[w],identity[a],lo[w],hi[w],lo[a],hi[a]),
                equalValue(identity[u],identity[b],lo[u],hi[u],lo[b],hi[b]),
                equalValue(identity[u],identity[a],lo[u],hi[u],lo[a],hi[a]));
            [rule] if (rule) {
                [offsetRow,rule,a,b,u,w] var n = offsetRow(rule,1,a,b,u,w);
                [wanted,equalValue,identity,n,lo,hi] if (!wanted || equalValue(identity[n],identity[wanted],lo[n],hi[n],lo[wanted],hi[wanted])) {
                    [offsetRow,rule,a,b,u,w] var x = offsetRow(rule,0,a,b,u,w);
                    [guardDirection,sign,rule,knownOrder,x,term] var way = guardDirection(sign(rule),knownOrder(x,term,0));
                    [wanted] if (wanted) {
                        [mergeRange,best,way] best = mergeRange(best,way,0);
                        [best] if (best>=-1 && best<=1) { [best] return best; }
                    } else {
                        [mergeLower,sumLimits,lo,n,way] mergeLower(sumLimits,lo[n],0,way);
                        [mergeUpper,sumLimits,hi,n,way] mergeUpper(sumLimits,hi[n],0,way);
                    }
                }
            }
        }
    }
    [best] return best;
}
// Mode -1 subtracts, 1 adds, and 0 adds a view or string offset
// and records its operands. A missing view offset leaves b unchanged.
unverified proc add(a,b,mode,at) uses [sumShape,arithmeticTerm,residualTerm,differenceTerms,fitsCoefficient,equalValue,identity,lo,hi,sumEnd,interval,opaque,origin,delta,refine,offsetEvidence,sumLimits,issue,narrow] {
    [mode] var k = mode ? mode : 1;
    [k,equalValue,identity,lo,hi,a,b] if (k<0 && equalValue(identity[a],identity[b],lo[a],hi[a],lo[b],hi[b])) { [interval] return interval(0,0,2); }
    [sumShape,mode,a,opaque,b,lo,hi] var shape =
        sumShape(mode,a,opaque[a],opaque[b],lo[a],hi[a],lo[b],hi[b]);
    [shape] if (shape>1) { [shape,a,b] return shape==2 ? a : b; }
    [offsetEvidence,a,b,k] offsetEvidence(a,b,k,0);
    [sumEnd,sumLimits,lo,a,k,b,hi] var left = sumEnd(sumLimits[2,1],lo[a],k>0 ? lo[b] : hi[b],k,-1,sumLimits[3]);
    [sumEnd,sumLimits,hi,a,k,b,lo] var right = sumEnd(sumLimits[2,1],hi[a],k>0 ? hi[b] : lo[b],k,1,sumLimits[4]);
    [sumLimits] if (!sumLimits[2]) { [issue,at] issue(at,"overflow","i64 addition or subtraction"); }
    [interval,left,right] var v = interval(left,right,0);
    [narrow,lo,v,hi,sumLimits] narrow(lo[v,1],hi[v,1],sumLimits[0],sumLimits[1]);
    // Coefficients may grow too large even when the interval fits.
    [shape] if (shape) {
        [origin,v,residualTerm,a,k,b] origin[v] = residualTerm(origin[a],origin[b],0,-k,0);
        [fitsCoefficient,origin,v] if (fitsCoefficient(origin[v])) {
            [differenceTerms,delta,v,a,b,k] var dropped =
                differenceTerms(delta[v*16,16],delta[a*16,16],delta[b*16,16],-k);
            [opaque,v,dropped] opaque[v] = dropped;
            [dropped] if (!dropped) { [refine,v,at] v = refine(v,at); }
        } else { [opaque,v] opaque[v] = 1; }
    }
    [mode,v,arithmeticTerm,a,b] return mode ? v : arithmeticTerm(v,"+",a,b);
}
// Products and reconstructed division results share these two cells.
// Publish both bounds after any nested product and consume them before reuse.
buffer cornerRange[2];
unverified proc multiply(a,b,at,partial) uses [beginProduct,productLimits,termCount,termOp,termA,termB,termValue,knownOrder,productSense,mergeLower,mergeUpper,guardDirection,productRadius,narrow,issue,cornerRange,lo,hi,opaque,sameTerms,zeroMultiple,productPeak,productSpan,interval,hull,productEnd,productFloor,equalValue,identity,origin,scaleLimit,scaleCoordinate,clearTerms,delta,refine] {
    [lo,a,hi] if (lo[a]==hi[a]) { [a] var swap = a; [b] a = b; [swap] b = swap; }
    [lo,b] var k = lo[b];
    [hi,b,k] if (k==1 && hi[b]==1) { [a] return a; }
    // Only exact rows share affine coordinates. Compare all sixteen axes
    // before treating either the difference (-1) or sum (+1) as fixed.
    // +/-1 covers one extremum of a fixed sum or difference.
    // A proved partial multiple covers both overflowing corners.
    [partial] var covered = partial ? 2 : 0;
    [] var bound = -1;
    [partial,k,hi,b,lo,a,opaque] if (!partial && k!=hi[b] && lo[a]!=hi[a] && !opaque[a] && !opaque[b]) {
        [sameTerms,a,b,delta] if (sameTerms(delta[a*16,16],delta[b*16,16])) {
            [] covered = -1;
        } else {
            [zeroMultiple,delta,a,b] if (zeroMultiple(-1,delta[a*16,16],delta[b*16,16])) { [] covered = 1; }
        }
        [covered] if (covered) {
            [productPeak,productSpan,origin,a,b,covered] bound = productPeak(productSpan(origin[a],origin[b],covered));
        }
    }
    // A prior comparison with n/d can constrain x*d. Only a division
    // by this very factor counts. Query the other factor against that
    // quotient, never against the numerator or another division.
    [partial,a] var source = partial ? partial : a;
    [beginProduct,productLimits,covered,bound,lo,source,hi] beginProduct(productLimits,covered,bound,lo[source],hi[source]);
    [termCount] var i = termCount[0];
    [i] while (i) {
        [i] i = i-1;
        [termOp,i] if (termOp[i]=="/") {
            [termB,i] var d = termB[i];
            [equalValue,identity,d,b,lo,hi,a] var x =
                equalValue(identity[d],identity[b],lo[d],hi[d],lo[b],hi[b]) ? a :
                equalValue(identity[d],identity[a],lo[d],hi[d],lo[a],hi[a]) ? b : 0;
            [x] if (x) {
                [termA,i] var n = termA[i];
                [guardDirection,productSense,lo,d,hi,knownOrder,x,termValue,i] var way =
                    guardDirection(productSense(lo[d],hi[d],1),knownOrder(x,termValue[i],0));
                [productRadius,lo,d,hi] var radius = productRadius(lo[d],hi[d]);
                [mergeLower,productLimits,lo,n,radius,way] mergeLower(productLimits,lo[n],radius,way);
                [mergeUpper,productLimits,hi,n,radius,way] mergeUpper(productLimits,hi[n],radius,way);
            }
        }
    }
    [productEnd,productLimits,lo,a,b] var ll = productEnd(productLimits[2,1],productLimits[3],productLimits[4],lo[a],lo[b]);
    [productEnd,productLimits,lo,a,hi,b] var lh = productEnd(productLimits[2,1],productLimits[3],productLimits[4],lo[a],hi[b]);
    [productEnd,productLimits,hi,a,lo,b] var hl = productEnd(productLimits[2,1],productLimits[3],productLimits[4],hi[a],lo[b]);
    [productEnd,productLimits,hi,a,b] var hh = productEnd(productLimits[2,1],productLimits[3],productLimits[4],hi[a],hi[b]);
    [productLimits] if (!productLimits[2]) { [issue,at] issue(at,"overflow","i64 multiplication"); }
    [hull,cornerRange,ll,lh,hl,hh] hull(cornerRange,ll,lh,hl,hh);
    [interval,cornerRange] var v = interval(cornerRange[0],cornerRange[1],0);
    [narrow,lo,v,hi,productLimits] narrow(lo[v,1],hi[v,1],productLimits[0],productLimits[1]);
    [lo,v,productFloor,equalValue,identity,hi,a,b] lo[v] = productFloor(lo[v],equalValue(identity[a],identity[b],lo[a],hi[a],lo[b],hi[b]));
    [k,hi,b,opaque,a] if (k!=hi[b] || opaque[a] || opaque[b]) { [v] return v; }
    [scaleLimit,k,origin,a] var cap = scaleLimit(k,origin[a]);
    [cap] if (cap<0) { [v] return v; }
    // Only publish an affine row once every coordinate fits. If a
    // later axis fails, restore the zero vector of the original interval.
    [] var j = 0;
    [] var scaled = 1;
    [scaled,j] while (scaled && j<16) {
        [scaleCoordinate,delta,v,j,a,k,cap] scaled =
            scaleCoordinate(delta[v*16+j,1],delta[a*16+j],k,-cap,cap);
        [j] j = j+1;
    }
    [scaled] if (scaled) {
        [scaleCoordinate,origin,v,a,k,cap] scaled =
            scaleCoordinate(origin[v,1],origin[a],k,-cap,cap);
    }
    [scaled] if (!scaled) {
        [clearTerms,delta,v] clearTerms(delta[v*16,16]);
        [v] return v;
    }
    [opaque,v] opaque[v] = 0;
    [refine,v,at] return refine(v,at);
}
// Stop only at an empty interval or at a nonempty contained interval.
// A single affine fact may bound a scaled copy of its linear part.
// The first nonzero fact axis proposes the orientation and the ratio. A
// match requires all 16 axes, with the constants handled separately.
unverified proc inRange(v,left,right) uses [rangeState,lo,hi,opaque,facts,affineFact,choiceKind,chargeSteps,steps,error,firstAxis,delta,pivotScale,zeroMultiple,dividedBound,origin,direction,scaledBound,applyBound,projectionPair,residualTerms,residualRow,projectFact,residualTerm] {
    [rangeState,lo,v,hi,left,right] var verdict = rangeState(lo[v],hi[v],left,right);
    [] var a = 1;
    [verdict,opaque,v,a,facts] while (!verdict && !opaque[v] && a<=facts[0]) {
        [affineFact,choiceKind,a] if (affineFact(choiceKind[a])) {
            [chargeSteps,steps] var charged = chargeSteps(steps,17);
            [charged] if (!charged) { [error] error("proof-budget"); }
            [firstAxis,delta,a] var j = firstAxis(delta[a*16,16]);
            [j] if (j<16) {
                // Entries 0..2 hold the inverse flag, dividend and divisor.
                [pivotScale,residualRow,a,v,delta,j] var scale =
                    pivotScale(residualRow,a,v,delta[a*16+j],delta[v*16+j]);
                [scale,zeroMultiple,delta,residualRow] if (scale &&
                    zeroMultiple(scale,delta[residualRow[1]*16,16],delta[residualRow[2]*16,16])) {
                    [residualRow,dividedBound,origin,v,a,scale,direction,scaledBound] var endpoint =
                        residualRow[0] ? dividedBound(origin[v],origin[a],scale,direction[a]) :
                                  scaledBound(origin[v],origin[a],scale,direction[a]);
                    [applyBound,lo,v,hi,endpoint,scale,direction,a] applyBound(lo[v,1],hi[v,1],endpoint,scale,direction[a]);
                    [rangeState,lo,v,hi,left,right] verdict = rangeState(lo[v],hi[v],left,right);
                }
            }
            // A pair can bound an endpoint only when the effective
            // signs agree or one premise is an equality. Preserve all
            // four combinations in the latter case.
            [a] var b = a+1;
            [verdict,b,facts] while (!verdict && b<=facts[0]) {
                [affineFact,choiceKind,b] if (affineFact(choiceKind[b])) {
                    [projectionPair,residualRow,direction,a,b] var remaining =
                        projectionPair(residualRow,0,direction[a],direction[b]);
                    [chargeSteps,steps,remaining] var paid = chargeSteps(steps,remaining);
                    [paid] if (!paid) { [error] error("proof-budget"); }
                    [remaining] while (remaining) {
                        // Snapshot both weights before computing the residual.
                        [residualRow] var ka = residualRow[1];
                        [residualRow] var kb = residualRow[2];
                        [residualTerms,residualRow,delta,v,a,b,ka,kb] residualTerms(
                            residualRow,delta[v*16,16],delta[a*16,16],delta[b*16,16],ka,kb);
                        [projectFact,lo,v,hi,residualRow,residualTerm,origin,a,b,ka,kb,direction] projectFact(
                            lo[v,1],hi[v,1],residualRow,residualTerm(origin[v],origin[a],origin[b],ka,kb),
                            ka,kb,direction[a],direction[b]);
                        [projectionPair,residualRow,direction,a,b,remaining] remaining =
                            projectionPair(residualRow,remaining,direction[a],direction[b]);
                    }
                    [rangeState,lo,v,hi,left,right] verdict = rangeState(lo[v],hi[v],left,right);
                }
                [b] b = b+1;
            }
        }
        [a] a = a+1;
    }
    [verdict] return verdict==1;
}
unverified proc checked(v,at) uses [activeWidth,lo,hi,issue,inRange] {
    [lo,v,hi] if (lo[v]>hi[v]) { [issue,at] issue(at,"proof-required","path"); }
    [activeWidth,inRange,v] if (!activeWidth[0] && !inRange(v,-2147483648,2147483647)) { [issue,at] issue(at,"overflow","cannot prove i32 intermediate"); }
    [v] return v;
}
// Scan the two postorder ranges together. Compare all fields and each
// ordered edge, so even a gap or a shared subtree cannot hide a mismatch.
// An equal call site is not evidence for equality of two calls.
unverified proc identical(a,b) uses [op,sameNode,val,slot,count,extendMatch,matchOperands,child,childEdge] {
    // Count the current row plus all rows down to the furthest child.
    // A positive next count fits both sides after decrementing a and b.
    [] var remaining = 1;
    [remaining] while (remaining>0) {
        [extendMatch,a,b,child,childEdge,count,matchOperands,remaining,sameNode,op,val,slot] remaining =
            extendMatch(a,b,child[childEdge(a,2)],child[childEdge(b,2)],count[a],2,
                extendMatch(a,b,child[childEdge(a,1)],child[childEdge(b,1)],count[a],1,
                    extendMatch(a,b,child[childEdge(a,0)],child[childEdge(b,0)],count[a],0,
                        matchOperands(a,b,remaining,
                            sameNode(op[a],op[b],val[a],val[b],slot[a],slot[b],count[a],count[b])))));
        [a] a = a-1;
        [b] b = b-1;
    }
    [remaining] return remaining==0;
}
// Keep pending expressions separate from bound input identities. Even
// after a failed scan the full row slice must fit the symbolic domain.
// Accept only a disjunction of scalar identifier equalities.
// Imports have a known result slot. A query starts with both symbolic
// endpoints of its first equality, then eliminates any endpoint absent
// from a later arm. Slot numbers carry no information about value order.
// A negative frame collects parameter positions before verification.
// This walk never evaluates an expression or reads an array cell.
buffer choiceTarget[1];
buffer pendingNodes[8];
unverified proc collectChoices(x,y,frame,resultSlot) uses [pendingNodes,pendingArms,child,op,choiceInput,choicePeer,slot,identity,env,choiceTarget,expandChoice,selectPeers] {
    [expandChoice,pendingNodes,x,y] var amount = expandChoice(pendingNodes,0,1,x,y);
    [] var pos = 0;
    [] var first = 0;
    [] var second = 0;
    [pos,amount] while (pos<amount) {
        [pendingNodes,pos] var arm = pendingNodes[pos];
        [child,arm] var l = child[arm*8];
        [child,arm] var r = child[arm*8+1];
        [op,arm] if (op[arm]=="||") {
            [amount] if (amount>=8) { [] return 0; }
            [expandChoice,pendingNodes,pos,amount,l,r] amount = expandChoice(pendingNodes,pos,amount,l,r);
        } else {
            [op,arm,l,r] if (op[arm]!="==" || op[l]!="id" || op[r]!="id") { [] return 0; }
            [resultSlot] if (resultSlot<0) {
                [frame,slot,l,r] if (frame<0 || slot[l]>63 || slot[r]>63) { [] return 0; }
                [identity,env,frame,slot,l] var a = identity[env[frame+slot[l]]];
                [identity,env,frame,slot,r] var b = identity[env[frame+slot[r]]];
                // The second column reuses the consumed node position.
                [choicePeer,a,b,first,pos,pendingArms] first = choicePeer(a,b,first,pos,pendingArms[pos,1]);
                [choicePeer,b,a,second,pos,pendingNodes] second = choicePeer(b,a,second,pos,pendingNodes[pos,1]);
                [first,second] if (!first && !second) { [] return 0; }
            } else {
                [slot,l,r] if (slot[l]>39 || slot[r]>39) { [] return 0; }
                [choiceInput,slot,l,r,resultSlot] var parameterId = choiceInput(slot[l],slot[r],resultSlot);
                [parameterId] if (parameterId<0) { [] return 0; }
                [parameterId] var inputId = parameterId;
                [frame] if (frame>=0) {
                    [identity,env,frame,parameterId] inputId = identity[env[frame+parameterId]];
                    [inputId] if (inputId<33) { [] return 0; }
                }
                [pendingArms,pos,inputId] pendingArms[pos] = inputId;
            }
            [pos] pos = pos+1;
        }
    }
    [resultSlot] if (resultSlot<0) {
        [selectPeers,first,second,choiceTarget,pendingArms,pendingNodes,amount]
            return selectPeers(first,second,choiceTarget,pendingArms,pendingNodes,amount);
    }
    [amount] return amount;
}

// Only import unconditional conjuncts. Facts about the public result of a
// verified child are unconditional premises. Keep the original order
// even if signed endpoints cannot be subtracted. Shift only the affine
// copy, so <= never becomes a strict edge between the original values.
unverified proc importBounds(e,frame,resultSlot) uses [checked,arithmeticTerm,lo,hi,formRow,choiceSite,activeCall,choiceInfo,choiceKind,direction,pendingArms,choiceGroups,choiceRows,groupOffset,storeChoices,collectChoices,formKind,formA,formB,recordOperands,env,contractOrder,comparisonCode,byte,orderCount,orderLeft,orderRight,orderDir,addOrder,recordChoice,op,child,importBounds,slot,mentions,height,symbolic,loc,add,opaque,interval,facts,copyVal,sign] {
    [op,e] var k = op[e];
    [child,e] var x = child[e*8];
    [child,e] var y = child[e*8+1];
    [k] if (k=="&&") {
        [importBounds,x,frame,resultSlot] importBounds(x,frame,resultSlot);
        [importBounds,y,frame,resultSlot] return importBounds(y,frame,resultSlot);
    }
    [k] if (k=="||") {
        [env,frame,resultSlot] var output = env[frame+resultSlot];
        [formKind,output] if (formKind[output]) { [] return 0; }
        [collectChoices,x,y,frame,resultSlot] var amount = collectChoices(x,y,frame,resultSlot);
        [amount] if (!amount) { [] return 0; }
        [amount] if (amount==2) {
            [recordOperands,formA,output,formB,pendingArms,formRow,formKind] recordOperands(
                formA[output,1],formB[output,1],output,pendingArms[0],pendingArms[1],
                formRow[output,1],formKind[output,1],"choice");
        } else {
            [choiceGroups] if (choiceGroups[0]>=32) { [] return 0; }
            [choiceGroups] var groupId = choiceGroups[0]+1;
            [storeChoices,pendingArms,choiceRows,groupOffset,groupId,formA,output,formB,amount,formKind]
                var published = storeChoices(pendingArms,choiceRows[groupOffset(groupId),8],
                    formA[output,1],formB[output,1],groupId,amount,formKind[output,1],"choice");
            [choiceGroups,published] choiceGroups[0] = published;
        }
        [] return 0;
    }
    [k] if (k!="<" && k!="<=" && k!=">" && k!=">=" && k!="==") { [] return 0; }
    [op,x,slot,resultSlot,mentions,height,y] var left = op[x]=="id" && slot[x]==resultSlot && !mentions(height[y]);
    [op,y,slot,resultSlot,mentions,height,x] var right = op[y]=="id" && slot[y]==resultSlot && !mentions(height[x]);
    [left,right,facts,orderCount] if ((!left && !right) || (facts[0]>=32 && orderCount[1]>=32)) { [] return 0; }
    [contractOrder,comparisonCode,byte,k] var bound = contractOrder(comparisonCode(byte(k,0),byte(k,1)));
    [bound] if (bound==3) { [] return 0; }
    [symbolic,x,frame] var a = symbolic(x,frame,0);
    [symbolic,y,frame] var b = symbolic(y,frame,0);
    [loc,e] var at = loc[e];
    [orderCount] if (orderCount[1]<32) {
        // Only lexicographic positions carry ordered text bounds.
        // Never pass their relation to the affine length encoding.
        [slot,e] if (slot[e]==2) {
            [a,checked,arithmeticTerm,interval,lo,hi,at] a =
                checked(arithmeticTerm(interval(lo[a]>0,hi[a]>0 ? 2147483647 : 0,0),"lex",a,a),at);
            [b,checked,arithmeticTerm,interval,lo,hi,at] b =
                checked(arithmeticTerm(interval(lo[b]>0,hi[b]>0 ? 2147483647 : 0,0),"lex",b,b),at);
        }
        [addOrder,orderCount,orderLeft,orderRight,orderDir,a,b,bound]
            addOrder(orderCount,orderLeft,orderRight,orderDir,a,b,bound,1);
    }
    [slot,e,opaque,a,b,facts] if (slot[e]==2 || opaque[a] || opaque[b] || facts[0]>=32) { [] return 0; }
    [add,a,b,at] var v = add(a,b,-1,at);
    [opaque,v,facts] if (opaque[v] || facts[0]>=32) { [] return 0; }
    [sign,bound] var side = sign(bound);
    [bound] if (bound==-2 || bound==2) { [add,v,interval,side,at] v = add(v,interval(side,0,2),1,at); }
    [opaque,v] if (opaque[v]) { [] return 0; }
    [facts] var j = facts[0]+1;
    [recordChoice,facts,choiceInfo,j,choiceKind,direction,choiceSite,activeCall,e,side] recordChoice(
        facts,choiceInfo[j*3,3],choiceKind[j,1],direction[j,1],choiceSite(activeCall[0],e),side,side,2);
    [copyVal,v,j] copyVal(v,j);

    [] return 0;
}
// Classify the precondition under the hypothesis multiplier == 0.
// Only inspect the existing tree. A match includes the entire subscript
// and cannot contain a call. Never evaluate a candidate expression here.
unverified proc guardedFactor(e,multiplier) uses [op,child,count,guardedFactor,guardKind,guardChild,guardBranch,traceOperand,identical,val,byte,comparisonCode,guardExcludesZero,zeroPredicate] {
    [e] if (!e) { [] return 0; }
    [op,e] var k = op[e];
    [guardKind,byte,k,count,e] var kind = guardKind(byte(k,0),byte(k,1),count[e]);
    [kind] if (!kind) { [] return 0; }
    [guardChild,child,e,kind] var a = guardChild(child[e*8,3],e,kind,0,0);
    [kind,guardedFactor,a,multiplier] var test = kind<5 ? guardedFactor(a,multiplier) : 0;
    [guardChild,child,e,kind,test] var b = guardChild(child[e*8,3],e,kind,1,test);
    [kind] if (kind<5) {
        [guardBranch,kind,test,b,guardedFactor,multiplier,guardChild,child,e] return guardBranch(kind,test,
            b ? guardedFactor(b,multiplier) : 0,
            kind==4 ? guardedFactor(guardChild(child[e*8,3],e,kind,2,test),multiplier) : 0);
    }
    [comparisonCode,byte,k] var predicate = comparisonCode(byte(k,0),byte(k,1));
    [op,a] var literalFirst = op[a]=="num";
    [literalFirst,a,b] var literal = literalFirst ? a : b;
    [literalFirst,b,a] var subject = literalFirst ? b : a;
    [op,subject] while (op[subject]=="neg") { [subject,traceOperand,child,count] subject = traceOperand(child[subject*8,8],subject,0,count[subject]); }
    [op,literal,identical,subject,multiplier] var matched = op[literal]=="num" && identical(subject,multiplier);
    [op,multiplier,traceOperand,child,count] var left = op[multiplier]=="-" ?
        traceOperand(child[multiplier*8,8],multiplier,0,count[multiplier]) : 0;
    [left,traceOperand,child,multiplier,count] var right = left ?
        traceOperand(child[multiplier*8,8],multiplier,1,count[multiplier]) : 0;
    [left,identical,a,b,right] var paired = left &&
        ((identical(a,left) && identical(b,right)) || (identical(a,right) && identical(b,left)));
    [zeroPredicate,predicate,paired,matched,guardExcludesZero,literalFirst,val,literal] return
        zeroPredicate(predicate,paired,matched,guardExcludesZero(predicate,literalFirst,val[literal]));
}

// The left expression contains result. The right side is independent
// of result, or zero (no explicit solution left). Strip only injective
// operations. Reaching result proves uniqueness even without a term
// suitable for substitution. Keep the original nodes for safety checks.
unverified proc isolate(a,b,s,r) uses [op,slot,child,isolate,mentions,height,identical,val,inputs,lower,upper,guardInput,guardedFactor,pre,count,traceOperand,cancellation,byte,squareSide,outLo,outHi,signedCoefficient,wide] {
    [op,a] var k = op[a];
    [k] if (k=="id") { [slot,a,r,b] return slot[a]==r ? (b ? b : -1) : 0; }
    [k] if (k=="neg") {
        [isolate,child,a,b,op,s,r] return isolate(child[a*8],b && op[b]=="neg" ? child[b*8] : 0,s,r);
    }
    // Addition permits swapping operands. Concatenation does not.
    [k,slot,a] if (k=="+" && slot[a]==3) { [] return 0; }
    [k] if (k!="+" && k!="-" && k!="*") { [] return 0; }
    [mentions,height,child,a] var j = !mentions(height[child[a*8]]);
    [child,a,j] var next = child[a*8+j];
    [child,a,j] var common = child[a*8+1-j];
    [] var term = 0;
    [] var coefficient = 0;
    [mentions,height,common] if (mentions(height[common])) {
        [identical,next,common] if (!identical(next,common)) { [] return 0; }
        // Use the declared result range only for a square of result
        // itself. A shifted or nested square can cross zero elsewhere.
        [k,op,next,slot,r] if (k=="*" && op[next]=="id" && slot[next]==r) {
            [] var rootLo = -1;
            [] var rootHi = 1;
            [b,op,identical,child] if (b && op[b]=="*" && identical(child[b*8],child[b*8+1])) {
                [child,b] var rootExpr = child[b*8];
                [op,rootExpr,slot,inputs,s] if ((op[rootExpr]=="id" || op[rootExpr]=="at") && slot[rootExpr]<inputs[s]) {
                    [rootExpr] term = rootExpr;
                    [lower,s,slot,rootExpr] rootLo = lower[s*8+slot[rootExpr]];
                    [upper,s,slot,rootExpr] rootHi = upper[s*8+slot[rootExpr]];
                }
            }
            [squareSide,outLo,s,outHi,rootLo,rootHi] var side = squareSide(outLo[s],outHi[s],rootLo,rootHi);
            [side,term] return side==1 ? term : side;
        }
        // Adding two copies is multiplication by two.
        [k] if (k!="+") { [] return 0; }
        [b,op,identical,child] if (b && op[b]=="+" && identical(child[b*8],child[b*8+1])) {
            [child,b] term = child[b*8];
        }
        [] coefficient = 2;
    }
    // Compare literal factors without rewriting nodes. Position zero
    // reads the common factor unless doubling already supplied it.
    // Positions one and two inspect the opposite product's operands.
    [coefficient,k,op,common] if (coefficient || (k=="*" && (op[common]=="num" || op[common]=="neg"))) {
        [coefficient] var pos = coefficient ? 1 : 0;
        [b,op] var last = b && op[b]=="*" ? 2 : 0;
        [pos,last,term] while (pos<=last && !term) {
            [pos,child,b,common] var atom = pos ? child[b*8+pos-1] : common;
            [] var signs = 0;
            [op,atom] while (op[atom]=="neg") {
                [child,atom] atom = child[atom*8];
                [signs] signs = signs+1;
            }
            [op,atom] if (op[atom]=="num") {
                [signedCoefficient,val,atom,signs,wide,s] var m = signedCoefficient(val[atom],signs,wide[s]);
                [pos] if (!pos) { [m] coefficient = m; }
                else {
                    [coefficient,m] if (coefficient && m==coefficient) { [child,b,pos] term = child[b*8+2-pos]; }
                }
            }
            [pos] pos = pos+1;
        }
        [k] if (k=="+") { [isolate,next,term,s,r] return isolate(next,term,s,r); }
    }
    [coefficient] var nz = coefficient!=0;
    [k,coefficient] if (k=="*" && !coefficient) {
        // A defined negation has the same zero set as its operand.
        [common] var basis = common;
        [op,basis] while (op[basis]=="neg") { [basis,traceOperand,child,count] basis = traceOperand(child[basis*8,8],basis,0,count[basis]); }
        [guardInput,op,basis,slot,inputs,s,lower,upper,guardedFactor,pre] nz =
            guardInput(op[basis]=="id" || op[basis]=="at",slot[basis],inputs[s],lower[s*8,8],upper[s*8,8]) ||
            guardedFactor(pre[s],basis)<0;
    }
    [cancellation,byte,k,nz] var how = cancellation(byte(k,0),nz);
    [how] if (!how) { [] return 0; }
    [coefficient,b,op,k] if (!coefficient && b && op[b]==k) {
        [identical,common,child,b,j] if (identical(common,child[b*8+1-j])) { [child,b,j] term = child[b*8+j]; }
        else {
            [how,identical,common,child,b,j] if (how==2 && identical(common,child[b*8+j])) { [child,b,j] term = child[b*8+1-j]; }
        }
    }
    // N*x equals a left-associated sum of exactly N copies. Walk
    // existing nodes only. A large numeric literal never drives expansion.
    [b,op,coefficient] if (b && op[b]=="+" && coefficient>=2) {
        [coefficient] var remaining = coefficient-1;
        [child,b] var repeated = child[b*8+1];
        [b] var rest = b;
        [remaining,op,rest,identical,child,repeated] while (remaining && op[rest]=="+" && identical(child[rest*8+1],repeated)) {
            [child,rest] rest = child[rest*8];
            [remaining] remaining = remaining-1;
        }
        [remaining,identical,rest,repeated] if (!remaining && identical(rest,repeated)) { [repeated] term = repeated; }
    }
    [isolate,next,term,s,r] return isolate(next,term,s,r);
}

// Solve public contracts once in dependency order. A solution is used
// only after proving the original postcondition on the implementation.
// 0: no structural proof. -1: injective, but no substitution. Positive:
// an expression in the original contract, evaluated on the entry state.
buffer solution[1025];
// Only the top-level conjunction is visited below. A conditional
// comparison must never supply a bound for an entire contract.
buffer resultSides[8];
buffer extremeCount[1];
unverified proc reducedFormula(e,s,r) uses [resultSides,resultBound,choiceInput,extremeCount,collectChoices,slot,op,child,identical,conjoined,reducedFormula,mentions,height,isolate] {
    [child,e] var a = child[e*8];
    [child,e] var b = child[e*8+1];
    [op,e] if (op[e]=="&&") {
        [op,a] var p = op[a];
        [op,b] var q = op[b];
        [p,q] var flip = p==q;
        [p,q,identical,child,a,b,flip] if ((p=="<=" || p==">=") && (q=="<=" || q==">=") &&
            identical(child[a*8],child[b*8+flip]) && identical(child[a*8+1],child[b*8+1-flip])) {
            [child,a] b = child[a*8+1];
            [child,a] a = child[a*8];
        } else {
            [reducedFormula,a,s,r] var left = reducedFormula(a,s,r);
            [left] if (left>0) { [left] return left; }
            [conjoined,left,reducedFormula,b,s,r] return conjoined(left,reducedFormula(b,s,r));
        }
    } else {
        [op,e,extremeCount] if (op[e]=="||" && !extremeCount[0]) {
            [extremeCount,collectChoices,a,b,r] extremeCount[0] = collectChoices(a,b,-1,r);
        }
        [op,e,a,b] if ((op[e]=="<=" || op[e]==">=") && op[a]=="id" && op[b]=="id") {
            [choiceInput,slot,a,b,r] var position = choiceInput(slot[a],slot[b],r);
            [position] if (position>=0) {
                [resultBound,slot,a,b,r,op,e,resultSides,position]
                    resultBound(slot[a],slot[b],r,op[e]==">=",resultSides,position);
            }
        }
        [op,e] if (op[e]!="==") { [] return 0; }
    }
    [mentions,height,a] var l = mentions(height[a]);
    [mentions,height,b] if (mentions(height[b])) {
        [l,isolate,b,a,s,r] return l ? 0 : isolate(b,a,s,r);
    }
    [l,isolate,a,b,s,r] return l ? isolate(a,b,s,r) : 0;
}
// Calls consume a public contract. An exempt postcondition is never assumed.
unverified proc symbolicCall(e,frame) uses [parameterRow,activeCall,callEvidence,hi,proveLoans,proveWindow,solution,applyUpdate,activeWidth,wide,extent,symbolicView,target,spec,nextFrame,arity,symbolic,child,lo,lower,inRange,upper,issue,loc,fnName,env,pre,contract,interval,outLo,outHi,exempt,narrow,checked,corner,post,retSlot,nodeCount,importBounds,refine] {
    [target,e] var f = target[e];
    [spec,f] var s = spec[f];
    [nextFrame] var base = nextFrame[0];
    [nextFrame,base] nextFrame[0] = base+8;
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [parameterRow,extent,s,j] if (extent[parameterRow(s*8+j)]) {
            // Calls occur in the body. An imported contract cannot forward
            // another view whose existing offset would have to be composed.
            [frame] if (frame) { [issue,loc,e,fnName,f] issue(loc[e],"contract",fnName[f]); }
            [env,base,j,symbolicView,target,child,e,proveWindow,frame] env[base+j] =
                symbolicView(target[child[e*8+j]],proveWindow(child[e*8+j],frame));
        } else {
            [symbolic,child,e,j,frame] var v = symbolic(child[e*8+j],frame,0);
            [inRange,v,lower,s,j,upper] if (!inRange(v,lower[s*8+j],upper[s*8+j])) { [issue,loc,e,fnName,f] issue(loc[e],"argument-range",fnName[f]); }
            [env,base,j,v] env[base+j] = v;
        }
        [j] j = j+1;
    }
    [proveLoans,e,s,base] proveLoans(e,s,base);
    [activeCall] var priorSite = activeCall[0];
    [activeCall,e] activeCall[0] = e;
    [activeWidth] var callerWidth = activeWidth[0];
    [activeWidth,wide,s] activeWidth[0] = wide[s];
    [pre,s,lo,symbolic,base] if (pre[s] && !lo[symbolic(pre[s],base,0)]) { [issue,loc,e,contract,f] issue(loc[e],"precondition",contract[f]); }
    [] var out = 0;
    [callEvidence,exempt,f,solution] var eq = callEvidence(exempt[f],solution[f]);
    [eq] if (eq>0) {
        [symbolic,eq,base] out = symbolic(eq,base,0);
        [narrow,lo,hi,out,outLo,s,outHi] narrow(lo[out,1],hi[out,1],outLo[s],outHi[s]);
    }
    else {
        [corner] corner[0] = 0;
        [interval,outLo,s,outHi] out = interval(outLo[s],outHi[s],1);
        [eq] if (eq==0) {
            [retSlot,arity,f,nodeCount] var resultSlot = retSlot(arity[f],nodeCount[f]);
            [env,base,resultSlot,out] env[base+resultSlot] = out;
            [importBounds,post,s,base,resultSlot] importBounds(post[s],base,resultSlot);
            [refine,out,loc,e] refine(out,loc[e]);
        }
    }
    [applyUpdate,e,s,base] applyUpdate(e,s,base);
    [activeCall,priorSite] activeCall[0] = priorSite;
    [activeWidth,callerWidth] activeWidth[0] = callerWidth;
    [nextFrame,base] nextFrame[0] = base;
    [checked,out,loc,e] return checked(out,loc[e]);
}
// Keep the direct operands, never an expanded expression. A fresh row
// has no history. A copy follows the saved operation independently of
// its value identity. A simplified expression can still denote a read.
buffer formRow[32768];
buffer formKind[32768];
buffer formA[32768];
buffer formB[32768];

// Recover a factor or residual from a checked product. A successful
// division can return a copy of an earlier operand. Its original form
// remains available by identity for the next digit, independently of the
// direct quotient or remainder relation needed for recomposition.
unverified proc unpackDigit(x,y,modulo,at) uses [digitForm,formRow,formKind,formA,formB,identity,lo,hi,min,remainderBound,residualFits,interval,refine,copyVal,add,sameTermOperand,doubleDivision,remainingFactor] {
    [formRow,x] var direct = formRow[x];
    [identity,x] var owner = identity[x];
    [digitForm,direct,owner,identity,formKind] var root = digitForm(direct,owner,identity[direct],identity[owner],
        formKind[direct]=="/" || formKind[direct]=="%");
    [formKind,root] var k = formKind[root];
    [k] if (k!="*" && k!="+" && k!="-") { [] return 0; }
    [k,x,formA,root] var product = k=="*" ? x : formA[root];
    [k,formB,root] var digitRow = k=="*" ? 0 : formB[root];
    // The original sum has already been checked in its declared width.
    // Equal signed addends give an even sum, including the minimum i64.
    [k,lo,y,hi] if (k=="+" && lo[y]==2 && hi[y]==2) {
        [doubleDivision,lo,y,hi,sameTermOperand,product,digitRow,modulo] var partId =
            doubleDivision(lo[y],hi[y],sameTermOperand(product,digitRow,0),modulo,product);
        [partId] if (partId<0) { [interval] return interval(0,0,2); }
        [partId] if (partId) { [refine,copyVal,partId,at] return refine(copyVal(partId,0),at); }
    }
    [k] var attempts = k=="+" ? 2 : 1;
    [attempts] while (attempts) {
        [formRow,product] var savedForm = formRow[product];
        [identity,product] var valueId = identity[product];
        [digitForm,savedForm,valueId,identity,formKind] var pair = digitForm(savedForm,valueId,identity[savedForm],identity[valueId],
            formKind[savedForm]=="/" || formKind[savedForm]=="%");
        [formKind,pair] if (formKind[pair]=="*") {
            [formA,pair] var a = formA[pair];
            [formB,pair] var b = formB[pair];
            [sameTermOperand,b,y] var rightMatches = sameTermOperand(b,y,0);
            [remainingFactor,a,b,rightMatches,sameTermOperand,y] var otherFactor =
                remainingFactor(a,b,rightMatches,!rightMatches && sameTermOperand(a,y,0));
            [otherFactor] if (otherFactor) {
                [min,remainderBound,lo,y,hi] var limit = min(remainderBound(lo[y]),remainderBound(hi[y]));
                [digitRow,residualFits,lo,product,hi,limit,k] if (!digitRow ||
                        residualFits(lo[product],hi[product],lo[digitRow],hi[digitRow],limit,k=="-")) {
                    [modulo] if (!modulo) { [refine,copyVal,otherFactor,at] return refine(copyVal(otherFactor,0),at); }
                    [digitRow] if (!digitRow) { [interval] return interval(0,0,2); }
                    [refine,copyVal,digitRow,at] var r = refine(copyVal(digitRow,0),at);
                    [k,add,interval,r,at] return k=="-" ? add(interval(0,0,2),r,-1,at) : r;
                }
            }
        }
        [attempts] attempts = attempts-1;
        [digitRow] product = digitRow;
        [formA,root] digitRow = formA[root];
    }
    [] return 0;
}

// Restore a known operand first. A nonzero pair is a checked quotient
// matched to its divisor by the caller, so skip additive cancellation.
unverified proc rejoinParts(k,a,b,at,pair) uses [formRow,formKind,formA,formB,sameTermOperand,refine,copyVal,multipleRange,reverseSum,reversePlan,lo,hi,max,remainderBound,productFits,subtractionFits,multiply,add,narrow,interval,arithmeticTerm,cornerRange] {
    [formRow,a] var left = formRow[a];
    [formRow,b] var right = formRow[b];
    [pair] var side = pair ? 2 : 0;
    [side] while (side<2) {
        [side,right,left] var inner = side ? right : left;
        [side,a,b] var outside = side ? a : b;
        [reversePlan,formKind,inner,k,side] var plan = reversePlan(formKind[inner]=="+",
            formKind[inner]=="-" || formKind[inner]=="neg",k=="+",side);
        [plan,sameTermOperand,formB,inner,outside] var hitB = plan>=2 && sameTermOperand(formB[inner],outside,0);
        [plan,reverseSum,formA,inner,formB,formKind,k,side,hitB,sameTermOperand,outside] var recovered =
            !plan ? 0 : reverseSum(formA[inner],formB[inner],formKind[inner]=="+",k=="+",side,
                !hitB && plan%2 && sameTermOperand(formA[inner],outside,0),hitB);
        [recovered] if (recovered) { [refine,copyVal,recovered,at] return refine(copyVal(recovered,0),at); }
        [side] side = side+1;
    }
    [k] if (k=="+") {
        [formKind,left,right] var whole = formKind[left]=="%" ? right : left;
        [whole,left,right] var rest = whole==left ? right : left;
        [formKind,whole,rest,sameTermOperand,formA,formB,refine,copyVal,at] return
            formKind[whole]=="whole" && formKind[rest]=="%" &&
            sameTermOperand(formA[whole],formA[rest],0) && sameTermOperand(formB[whole],formB[rest],0) ?
            refine(copyVal(formA[whole],0),at) : 0;
    }
    [pair,formKind,right,sameTermOperand,a,formA] if (!pair &&
        !((formKind[right]=="%" || formKind[right]=="whole") && sameTermOperand(a,formA[right],0))) { [] return 0; }
    [pair,right] pair = pair ? pair : right;
    [formA,pair] var n = formA[pair];
    [formB,pair] var d = formB[pair];
    // Use an affine result only if the independent extrema are safe.
    [k,productFits,lo,a,b,hi,multiply,at,subtractionFits,add] var v = k=="*" ?
        (productFits(lo[a],lo[b]) && productFits(lo[a],hi[b]) && productFits(hi[a],lo[b]) && productFits(hi[a],hi[b]) ?
            multiply(a,b,at,0) : 0) :
        (subtractionFits(lo[a],hi[b]) && subtractionFits(hi[a],lo[b]) ? add(a,b,-1,at) : 0);
    [multipleRange,cornerRange,lo,n,hi,max,remainderBound,d,formKind,pair] multipleRange(
        cornerRange,lo[n],hi[n],max(remainderBound(lo[d]),remainderBound(hi[d])),formKind[pair]=="whole");
    [v,interval,cornerRange,a,b,copyVal] v = !v ? interval(cornerRange[0],cornerRange[1],0) :
        v==a || v==b ? copyVal(v,0) : v;
    [narrow,lo,v,hi,cornerRange] narrow(lo[v,1],hi[v,1],cornerRange[0],cornerRange[1]);
    [arithmeticTerm,v,formKind,pair,n,d] return arithmeticTerm(v,formKind[pair]=="whole" ? "%" : "whole",n,d);
}

unverified proc divide(e,x,y) uses [divisionSafety,divisionMode,unpackDigit,remainderRange,interval,activeWidth,lo,hi,excludesZero,issue,loc,knownOrder,op,child,identical,divisionEnd] {
    [excludesZero,lo,y,hi,knownOrder,x] var same = excludesZero(lo[y],hi[y]) && knownOrder(x,y,0)==0;
    [divisionSafety,lo,x,hi,y,same,activeWidth] var safety = divisionSafety(lo[x],hi[x],lo[y],hi[y],same,activeWidth[0]);
    [safety] if (safety== -1) { [issue,loc,e] issue(loc[e],"division-by-zero","divisor may be zero"); }
    [safety] if (safety== -2) { [issue,loc,e] issue(loc[e],"overflow","division"); }
    [op,e] var modulo = op[e]=="%";
    [safety] if (safety==1) { [interval,modulo] return interval(!modulo,0,2); }
    [safety] if (safety==2) { [interval,divisionEnd,lo,x,hi,y,modulo] return interval(divisionEnd(lo[x],hi[x],lo[y],hi[y],modulo),0,2); }
    [unpackDigit,x,y,modulo,loc,e] var exactRow = unpackDigit(x,y,modulo,loc[e]);
    [exactRow] if (exactRow) { [exactRow] return exactRow; }
    [child,e] var a = child[e*8];
    [child,e] var b = child[e*8+1];
    [op,a,b,identical,child] var square = op[a]=="*" && op[b]=="id" && identical(child[a*8],b) && identical(child[a*8+1],b);
    [divisionMode,lo,x,hi,y,modulo,square] var mode = divisionMode(lo[x],hi[x],lo[y],hi[y],modulo,square);
    [mode] if (mode==3) { [modulo,x,interval] return modulo ? x : interval(0,0,2); }
    [mode] if (mode==4) { [interval,remainderRange,lo,x,y,hi] return interval(
        remainderRange(lo[x],lo[y],hi[y],0),remainderRange(hi[x],lo[y],hi[y],1),0); }
    [mode] if (mode==5) { [x] return x; }
    [mode] if (mode==1) { [y] return y; }
    [interval,divisionEnd,lo,x,hi,y] return interval(
        divisionEnd(lo[x],hi[x],lo[y],hi[y],0),divisionEnd(lo[x],hi[x],lo[y],hi[y],2),0);
}
// Only proveLoop requests the entry probe (2). Its result is a bit,
// never a symbolic row. A positive predicate admits only two leaf
// operands, both evaluated with no assumption about the outcome.
unverified proc symbolic(e,frame,demand) uses [loopPredicate,loopOperands,orderSign,decideRelation,widthBase,mergeRange,abs,prefixOrder,orderAnswer,joinSize,literalId,compareValues,narrow,textEndpoint,issue,joinText,max,textConsequence,termOp,addOrder,orderLeft,orderRight,orderDir,precedes,comparisonCode,relation,strings,orderCount,termCount,textRank,textBytes,len,demandLeft,guardKind,byte,count,partialProduct,knownOrder,collectChoices,choiceTarget,containsRow,pendingArms,formKind,formA,formB,choiceCount,choiceRow,groupRow,choiceRows,groupOffset,formRow,sameTermOperand,divisionSource,quotientPair,rejoinParts,lo,hi,resolveRead,arithmeticTerm,readCell,chargeSteps,steps,error,loc,op,interval,val,checked,refine,copyVal,env,slot,symbolicCall,symbolic,child,add,multiply,divide,compareReads] {
    [op,e] var k = op[e];
    [slot,e] var ordered = slot[e]==2;
    [] var probe = 0;
    [demand] if (demand==2) {
        [loopPredicate,k,ordered] probe = loopPredicate(k,ordered);
        [probe] if (probe<=0) { [probe,lo,symbolic,e] return probe<0 && !lo[symbolic(e,0,0)]; }
        [loopOperands,op,child,e] if (!loopOperands(op[child[e*8]],op[child[e*8+1]])) { [] return 0; }
    } else {
        [chargeSteps,steps] var charged = chargeSteps(steps,1);
        [charged] if (!charged) { [error] error("proof-budget"); }
    }
    [loc,e] var at = loc[e];
    [k] if (k=="num" || k=="text") {
        [interval,k,textRank,len,val,e] return interval(k=="text" ? textRank(len(val[e]),val[e]) : val[e],0,2);
    }
    [k] if (k=="id") { [resolveRead,checked,refine,copyVal,env,frame,slot,e,at] return resolveRead(checked(refine(copyVal(env[frame+slot[e]],0),at),at),at,1); }
    [k] if (k=="call") { [symbolicCall,e,frame] return symbolicCall(e,frame); }
    // Prove membership by containment before replaying alternatives.
    // Each row must be covered by a direct equality in this very query.
    [k] if (k=="||") {
        [collectChoices,child,e,frame] var amount = collectChoices(child[e*8],child[e*8+1],frame,-1);
        [amount,choiceTarget] if (amount && choiceTarget[0]>=33) {
            [choiceTarget] var targetRow = choiceTarget[0];
            [containsRow,pendingArms,amount,targetRow] if (containsRow(pendingArms[0,4],amount,targetRow) ||
                containsRow(pendingArms[4,4],amount-4,targetRow)) { [interval] return interval(1,0,2); }
            [formKind,targetRow] if (formKind[targetRow]=="choice") {
                [formA,targetRow] var tag = formA[targetRow];
                [formB,targetRow] var payload = formB[targetRow];
                [choiceCount,tag,payload] var options = choiceCount(tag,payload);
                [] var covered = 0;
                [] var matched = 1;
                [covered,options,matched] while (covered<options && matched) {
                    [options,choiceRow,targetRow,tag,payload,covered,groupRow,choiceRows,groupOffset] var candidate =
                        options==2 ? choiceRow(targetRow,tag,payload,covered) :
                        groupRow(choiceRows[groupOffset(tag),8],targetRow,options,covered);
                    [containsRow,pendingArms,amount,candidate] matched =
                        containsRow(pendingArms[0,4],amount,candidate) || containsRow(pendingArms[4,4],amount-4,candidate);
                    [covered] covered = covered+1;
                }
                [matched] if (matched) { [interval] return interval(1,0,2); }
            }
        }
    }
    [k] if (k=="at" || k=="span") { [readCell,e,frame] return readCell(e,frame,0,0); }
    // Only a terminal rejection of the entry guard can discard a sign.
    // Evaluate both sides of arithmetic and the test of ?: without a demand.
    [symbolic,child,e,frame,demand,probe,demandLeft,guardKind,byte,k,count] var x = symbolic(child[e*8],frame,
        demand && !probe ? demandLeft(guardKind(byte(k,0),byte(k,1),count[e]),demand) : 0);
    [k] if (k=="?:") { [symbolic,child,e,lo,x,frame,demand] return symbolic(child[e*8+(lo[x] ? 1 : 2)],frame,demand); }
    [k] if (k=="&&" || k=="||") {
        [k,lo,x] if ((k=="&&")!=lo[x]) { [x] return x; }
        [symbolic,child,e,frame,demand] return symbolic(child[e*8+1],frame,demand);
    }
    [k] if (k=="!") { [interval,lo,x] return interval(!lo[x],0,2); }
    [k] if (k=="#") {
        // Length is monotone on ranks. Preserve the value identity on
        // repeated uses, but never infer equal contents from equal widths.
        [checked,arithmeticTerm,k,x,at] return checked(arithmeticTerm(0,k,x,x),at);
    }
    [k] if (k=="neg") {
        [formRow,x] var inner = formRow[x];
        [formKind,inner] if (formKind[inner]=="neg") {
            [checked,refine,copyVal,formB,inner,at] return checked(refine(copyVal(formB[inner],0),at),at);
        }
        [interval] var zero = interval(0,0,2);
        [checked,arithmeticTerm,add,zero,x,at,k] return checked(arithmeticTerm(add(zero,x,-1,at),k,zero,x),at);
    }
    [symbolic,child,e,frame] var y = symbolic(child[e*8+1],frame,0);
    [probe] if (probe) {
        [decideRelation,probe,orderSign,lo,x,hi,y] var truth = decideRelation(probe,orderSign(lo[x],hi[y]),orderSign(hi[x],lo[y]));
        [truth,orderAnswer,probe,knownOrder,x,y] return (truth==2 ? orderAnswer(probe,knownOrder(x,y,0)) : truth)==0;
    }
    // Preserve the original operands for contents, error order and slices.
    [x] var leftWidth = x;
    [y] var rightWidth = y;
    [k,slot,e] var concat = k=="+" && slot[e]==3;
    [concat] if (concat) {
        [hi,x] if (!hi[x]) { [y] return y; }
        [hi,y] if (!hi[y]) { [x] return x; }
        // Both children have been checked. Equal lengths or a common
        // endpoint alone cannot establish a contiguous sequence of bytes.
        [formRow,x] var first = formRow[x];
        [formRow,y] var last = formRow[y];
        [formKind,first,last,sameTermOperand,formA,formB] if (
            formKind[first]=="span" && formKind[last]=="span" &&
            sameTermOperand(formA[first],formA[last],0) &&
            sameTermOperand(formB[formB[first]],formA[formB[last]],0)) {
            [readCell,e,frame,first,last] return readCell(e,frame,first,last);
        }
        [checked,arithmeticTerm,x,at] leftWidth = checked(arithmeticTerm(0,"#",x,x),at);
        [checked,arithmeticTerm,y,at] rightWidth = checked(arithmeticTerm(0,"#",y,y),at);
    }
    // Group two byte lengths before a fixed offset. The original inner
    // expression has already been checked. Each new partial sum is at
    // most 12288, including on a path where the requested join cannot fit.
    [] var grouped = 0;
    [k,hi,leftWidth,lo,rightWidth] if (k=="+" && hi[leftWidth]!=lo[leftWidth] && hi[rightWidth]!=lo[rightWidth]) {
        [formRow,leftWidth] var front = formRow[leftWidth];
        [formRow,rightWidth] var back = formRow[rightWidth];
        [formKind,front,back] var group = formKind[front]=="+" && formKind[back]=="#" ? front :
            formKind[back]=="+" && formKind[front]=="#" ? back : 0;
        [group] if (group) {
            [formA,group] var p = formA[group];
            [formB,group] var q = formB[group];
            [widthBase,formKind,formRow,p,q,lo,hi] var keep = widthBase(
                formKind[formRow[p]]=="#",formKind[formRow[q]]=="#",lo[p],hi[p],lo[q],hi[q]);
            [keep] if (keep) {
                [keep,p,q] var unit = keep==1 ? p : q;
                [group,front,rightWidth,leftWidth] var peer = group==front ? rightWidth : leftWidth;
                [checked,add,leftWidth,rightWidth,at] var priorSum =
                    checked(add(leftWidth,rightWidth,0,at),at);
                [checked,add,unit,peer,at] var lengths =
                    checked(add(unit,peer,0,at),at);
                [keep,p,q] var extra = keep==1 ? q : p;
                [checked,add,lengths,extra,at] grouped =
                    checked(add(lengths,extra,0,at),at);
                // A remaining-capacity guard can mention the original pair.
                [narrow,lo,hi,grouped,priorSum] narrow(lo[grouped,1],hi[grouped,1],lo[priorSum],hi[priorSum]);
                [checked,grouped,at] checked(grouped,at);
            }
        }
    }
    [concat] if (concat) {
        [grouped,checked,add,leftWidth,rightWidth,at] var total = grouped ? grouped :
            checked(add(leftWidth,rightWidth,0,at),at);
        [hi,total,compareValues,interval,at,e] if (hi[total]>4096 && !compareValues(total,interval(4096,0,2),3,at,e,0)) {
            [issue,at] issue(at,"string-length","cannot prove concatenation fits");
        }
        [narrow,lo,total,hi] narrow(lo[total,1],hi[total,1],0,4096);
        [checked,total,at] checked(total,at);
        // Evaluate constants by their bytes, never by adding handles.
        [literalId,lo,x,hi,strings] var firstId = literalId(lo[x],hi[x],strings[1]);
        [literalId,lo,y,hi,strings] var lastId = literalId(lo[y],hi[y],strings[1]);
        [firstId,lastId,len,textBytes,lo,x,y] if (firstId && lastId &&
            len(firstId)==textBytes(lo[x]) && len(lastId)==textBytes(lo[y])) {
            [joinText,firstId,lastId] var literal = joinText(firstId,lastId);
            [strings,max,literal] strings[1] = max(strings[1],literal);
            [interval,textRank,len,literal] return interval(textRank(len(literal),literal),0,2);
        }
        // Store the exact width independently from the ordered pair.
        // Repeated doubling must never expand an expression tree.
        [interval,textEndpoint,lo,total,hi] var resultRow =
            interval(textEndpoint(lo[total],0),textEndpoint(hi[total],1),0);
        [joinSize,resultRow,total] joinSize[resultRow] = total;
        [checked,arithmeticTerm,resultRow,x,y,at] return checked(arithmeticTerm(resultRow,"join",x,y),at);
    }
    [k] if (k=="+" || k=="-") {
        [k,sameTermOperand,lo,hi,x,y] if (k=="+" || (!sameTermOperand(x,y,-1) && (lo[y]!=0 || hi[y]!=0))) {
            [rejoinParts,k,x,y,at] var joined = rejoinParts(k,x,y,at,0);
            [joined] if (joined) { [checked,joined,at] return checked(joined,at); }
        }
        [grouped] if (grouped) { [grouped] return grouped; }
        [checked,arithmeticTerm,add,x,y,k,at] return checked(arithmeticTerm(add(x,y,k=="+" ? 1 : -1,at),k,x,y),at);
    }
    [k] if (k=="*") {
        [formRow,x] var leftForm = formRow[x];
        [formRow,y] var rightForm = formRow[y];
        [formKind,leftForm] var leftQuotient = formKind[leftForm]=="/";
        [formKind,rightForm] var rightQuotient = formKind[rightForm]=="/";
        [leftQuotient,sameTermOperand,formB,leftForm,y] var matchedLeft = leftQuotient && sameTermOperand(formB[leftForm],y,0);
        [quotientPair,leftForm,rightForm,leftQuotient,rightQuotient,matchedLeft,sameTermOperand,formB,x] var pair =
            quotientPair(leftForm,rightForm,leftQuotient,rightQuotient,matchedLeft,
                !matchedLeft && rightQuotient && sameTermOperand(formB[rightForm],x,0));
        [pair] if (pair) { [checked,rejoinParts,k,x,y,at,pair] return checked(rejoinParts(k,x,y,at,pair),at); }
        [] var partial = 0;
        [leftQuotient] if (leftQuotient) {
            [formB,leftForm] var d = formB[leftForm];
            [partialProduct,formA,leftForm,lo,d,hi,y,knownOrder] partial =
                partialProduct(formA[leftForm],lo[d],hi[d],lo[y],hi[y],knownOrder(y,d,0));
        }
        [partial,rightQuotient] if (!partial && rightQuotient) {
            [formB,rightForm] var d = formB[rightForm];
            [partialProduct,formA,rightForm,lo,d,hi,x,knownOrder] partial =
                partialProduct(formA[rightForm],lo[d],hi[d],lo[x],hi[x],knownOrder(x,d,0));
        }
        [checked,arithmeticTerm,multiply,x,y,at,partial,k] return checked(arithmeticTerm(multiply(x,y,at,partial),k,x,y),at);
    }
    [k] if (k=="/" || k=="%") {
        // Check the operation as written before using any whole-part law.
        [divide,e,x,y] var value = divide(e,x,y);
        [formRow,x] var source = formRow[x];
        [formKind,source] var whole = formKind[source]=="whole";
        [divisionSource,x,formA,source,whole,sameTermOperand,formB,y,k] var original =
            divisionSource(x,formA[source],whole,whole && sameTermOperand(formB[source],y,0),k=="%");
        [original] if (!original) { [interval] return interval(0,0,2); }
        [value,x,y] if (value<=x || value<=y) { [checked,value,at] return checked(value,at); }
        [checked,arithmeticTerm,value,k,original,y,at] return checked(arithmeticTerm(value,k,original,y),at);
    }
    [slot,e,ordered] if (slot[e]==1 || ordered) {
        [comparisonCode,byte,k] var predicate = comparisonCode(byte(k,0),byte(k,1));
        [formRow,x] var a = formRow[x];
        [formRow,y] var b = formRow[y];
        [formB,a] var endsA = formB[a];
        [formB,b] var endsB = formB[b];
        // Appending bytes cannot move a prefix backwards.
        [formKind,a,b,sameTermOperand,formA,y,x,endsA,endsB] var extension =
            formKind[a]=="join" && sameTermOperand(formA[a],y,-1) ? endsA :
            formKind[b]=="join" && sameTermOperand(formA[b],x,-1) ? -endsB : 0;
        [extension] if (extension) {
            [abs,extension] var suffix = abs(extension);
            [checked,arithmeticTerm,suffix,at] var suffixSize = checked(arithmeticTerm(0,"#",suffix,suffix),at);
            [prefixOrder,extension,lo,suffixSize,hi] var prefixSide = prefixOrder(extension<0,lo[suffixSize],hi[suffixSize]);
            [orderAnswer,predicate,prefixSide] var verdict = orderAnswer(predicate,prefixSide);
            [verdict] if (verdict!=2) { [interval,verdict] return interval(verdict,0,2); }
        }
        // Slices sharing an owner and start are ordered by their ends.
        [formKind,a] var sliceA = formKind[a]=="span";
        [formKind,b] var sliceB = formKind[b]=="span";
        // Without a shared prefix, orderAnswer leaves the result unknown.
        [] var sliceSide = 3;
        [sliceA,sliceB,sameTermOperand,formA,a,b,endsA,endsB] if (sliceA && sliceB &&
            sameTermOperand(formA[a],formA[b],0) && sameTermOperand(formA[endsA],formA[endsB],0)) {
            [knownOrder,formB,endsA,endsB] sliceSide = knownOrder(formB[endsA],formB[endsB],0);
        } else {
            [sliceA,hi,formA,endsA,sameTermOperand,a,y] var leftPrefix =
                sliceA && !hi[formA[endsA]] && sameTermOperand(formA[a],y,0);
            [leftPrefix,sliceB,hi,formA,endsB,sameTermOperand,b,x] if (leftPrefix ||
                sliceB && !hi[formA[endsB]] && sameTermOperand(formA[b],x,0)) {
                [leftPrefix,y,x] var whole = leftPrefix ? y : x;
                [leftPrefix,formB,endsA,endsB] var stop = leftPrefix ? formB[endsA] : formB[endsB];
                [checked,arithmeticTerm,whole,at] var limit = checked(arithmeticTerm(0,"#",whole,whole),at);
                [mergeRange,leftPrefix,knownOrder,stop,limit] sliceSide =
                    mergeRange(leftPrefix ? -2 : 2,knownOrder(stop,limit,0),!leftPrefix);
            }
        }
        [orderAnswer,predicate,sliceSide] var sliceAnswer = orderAnswer(predicate,sliceSide);
        [sliceAnswer] if (sliceAnswer!=2) { [interval,sliceAnswer] return interval(sliceAnswer,0,2); }
        // Byte length encodings have no lexicographic meaning. Give each
        // string a separate position in the finite order of this proof path.
        // Zero belongs only to the empty string. Equal strings share a row.
        // A length or byte term alone cannot provide ordering evidence.
        [ordered,orderCount,termCount] var prior = !ordered && orderCount[0] ? termCount[0] : 0;
        [prior,termOp] while (prior && termOp[prior-1]!="lex") { [prior] prior = prior-1; }
        [ordered,prior] if (ordered || prior) {
            [ordered] if (ordered) {
                [knownOrder,x,y] if (knownOrder(x,y,1)==0) {
                    [interval,relation,predicate] return interval(relation(predicate,0),0,2);
                }
                [literalId,lo,x,hi,strings] var leftId = literalId(lo[x],hi[x],strings[1]);
                [literalId,lo,y,hi,strings] var rightId = literalId(lo[y],hi[y],strings[1]);
                [leftId,rightId,len,textBytes,lo,x,y] if (leftId && rightId &&
                    len(leftId)==textBytes(lo[x]) && len(rightId)==textBytes(lo[y])) {
                    [interval,relation,predicate,precedes,leftId,rightId] return interval(relation(predicate,precedes(leftId,rightId) ? -1 : 1),0,2);
                }
            }
            [checked,arithmeticTerm,interval,lo,x,hi,at] var lx =
                checked(arithmeticTerm(interval(lo[x]>0,hi[x]>0 ? 2147483647 : 0,0),"lex",x,x),at);
            [checked,arithmeticTerm,interval,lo,y,hi,at] var ly =
                checked(arithmeticTerm(interval(lo[y]>0,hi[y]>0 ? 2147483647 : 0,0),"lex",y,y),at);
            [ordered] if (ordered) {
                [lx] x = lx;
                [ly] y = ly;
            } else {
                [knownOrder,lx,ly] var side = knownOrder(lx,ly,0);
                [side] if (side>=-1 && side<=1) {
                    [interval,relation,predicate,side] return interval(relation(predicate,side),0,2);
                }
                // A rank equality must also connect both cached positions.
                // A disequality can strengthen an existing weak order.
                // Neither consequence creates a new path choice.
                [compareReads,x,y,k,at,e,demand] var answer = compareReads(x,y,k,at,e,demand);
                [textConsequence,side,answer,k] var derived = textConsequence(side,answer==(k=="=="));
                [derived,orderCount] if (derived!=3 && orderCount[1]<32) {
                    [addOrder,orderCount,orderLeft,orderRight,orderDir,lx,ly,derived]
                        addOrder(orderCount,orderLeft,orderRight,orderDir,lx,ly,derived,1);
                }
                [interval,answer] return interval(answer,0,2);
            }
        }
    }
    [interval,compareReads,x,y,k,at,e,demand] return interval(compareReads(x,y,k,at,e,demand),0,2);
}
// The implementation has produced a legal result on this path. Substitute
// an independent arbitrary result, keeping the very same inputs and path
// facts. Every path satisfying the postcondition must force equality.
// A definition independent of result or a singleton range already does.
unverified proc proveUnique(f,s,actual) uses [formKind,formB,choiceCount,choiceRow,groupRow,choiceRows,groupOffset,opposingBound,formA,readCount,resolveRead,readSlot,identity,snapshotCell,readOwner,readIndex,readHead,opaque,knownOrder,hi,multiResult,outLo,outHi,solution,retSlot,arity,nodeCount,interval,env,lo,symbolic,post,loc,add,inRange,issue,intentName] {
    [multiResult,s,outLo,outHi,solution,f] if (multiResult[s] || outLo[s]==outHi[s] || solution[f]) { [] return 0; }
    [retSlot,arity,f,nodeCount] var idx = retSlot(arity[f],nodeCount[f]);
    [interval,outLo,s,outHi] var other = interval(outLo[s],outHi[s],1);
    [env,idx,other] env[idx] = other;
    [lo,symbolic,post,s] var accepts = lo[symbolic(post[s],0,0)];
    [env,idx,actual] env[idx] = actual;
    [accepts] if (accepts) {
        [loc,post,s] var at = loc[post[s]];
        // Align a saved read with the earliest equal cell now known to the
        // postcondition. Never substitute a newer version of that cell.
        [resolveRead,actual,at] actual = resolveRead(actual,at,0);
        [readSlot,formA,identity,actual,readCount] var readId = readSlot(formA[identity[actual]],readCount[0]);
        [readId] if (readId>0) {
            [snapshotCell,readOwner,readId,readIndex,readHead,at] actual = snapshotCell(readOwner[readId],readIndex[readId],readHead[readId],at);
        }
        // A chain of equalities can identify the candidate even when its
        // difference from the implementation has several independent axes.
        // A shorter strict path can coexist with a longer equality on
        // an infeasible branch. Check equality alone before rejecting.
        [knownOrder,other,actual] var prior = knownOrder(other,actual,0);
        [prior,knownOrder,other,actual] if (prior==0 || knownOrder(other,actual,1)==0) { [] return 0; }
        [identity,actual] var targetRow = identity[actual];
        [formKind,targetRow] if (formKind[targetRow]=="choice") {
            [formA,targetRow] var tag = formA[targetRow];
            [formB,targetRow] var payload = formB[targetRow];
            [choiceCount,tag,payload] var options = choiceCount(tag,payload);
            [] var covered = 0;
            [] var matched = 1;
            [covered,options,matched] while (covered<options && matched) {
                [options,choiceRow,targetRow,tag,payload,covered,groupRow,choiceRows,groupOffset] var candidate =
                    options==2 ? choiceRow(targetRow,tag,payload,covered) :
                    groupRow(choiceRows[groupOffset(tag),8],targetRow,options,covered);
                [opposingBound,prior,knownOrder,other,candidate] matched =
                    opposingBound(prior,knownOrder(other,candidate,0));
                [covered] covered = covered+1;
            }
            [matched] if (matched) { [] return 0; }
        }
        [opaque,other,actual] if (opaque[other] || opaque[actual]) {
            [issue,at,intentName,s] return issue(at,"intent-uniqueness-unproved",intentName[s]);
        }
        [add,other,actual,at] var diff = add(other,actual,-1,at);
        // A contradictory combination of signs has no candidate value.
        [inRange,diff,lo,hi] if (inRange(diff,0,0) || lo[diff]>hi[diff]) { [] return 0; }
        [issue,at,intentName,s] issue(at,"intent-uniqueness-unproved",intentName[s]);
    }
    [] return 0;
}
// Mode 2 proves a fixed input on this path. The trial modes +1 and -1
// combine rows, mode 0 solves both. Only trials may substitute fixed axes.
unverified proc projectEquations(a,b,k,n) uses [chargeSteps,steps,error,opaque,origin,delta,equationColumn,axisRow,basisWidth,top,identity,axisMin,axisMax,axisOffset,witnessProduct,witnessDifference,witnessOffset,pinCoordinate,forcedInput,lo,hi,narrow,residualRow] {
    [k] var proof = k==2;
    [proof,opaque,a,b] if (proof && (opaque[a] || opaque[b])) { [] return 0; }
    [chargeSteps,steps,proof,n] var charged = chargeSteps(steps,proof ? 33 : n+1);
    [charged] if (!charged) { [error] error("proof-budget"); }
    [proof,k] var blend = proof ? 0 : k;
    [origin,b] var v = origin[b];
    [origin,a,blend,v] var u = origin[a]+blend*v;
    [] var used = 0;
    [] var j = 0;
    [j,proof,n] while (j<(proof ? 16 : n)) {
        [delta,a,j,blend,b] var left = delta[a*16+j]+blend*delta[b*16+j];
        [blend,delta,b,j] var right = blend ? 0 : delta[b*16+j];
        [left,right] if (left || right) {
            [axisRow,j] var rowId = axisRow[j];
            [proof,delta,rowId,j,n,basisWidth,top,opaque,identity,origin] var width = !proof ? delta[rowId*16+j] : j>=n ? 0 :
                basisWidth(rowId,top[0],opaque[rowId],identity[rowId],origin[rowId],delta[rowId*16,16],delta[rowId*16+j]);
            [width,left,right] if (width<=0 || left%width || right%width) { [] return 0; }
            [proof,axisMin,j,axisMax] if (!proof && axisMin[j]==axisMax[j]) {
                [u,left,width,axisMin,j] u = u+left/width*axisMin[j];
                [v,right,width,axisMin,j] v = v+right/width*axisMin[j];
            } else {
                [blend,used] if (blend && used) { [] return -1; }
                [equationColumn,residualRow,used,j,n,left,width,right] used =
                    equationColumn(residualRow[used*3,3],used,j,n,left/width,right/width);
                [used] if (used==3) { [] return 0; }
            }
        }
        [j] j = j+1;
    }
    [used,blend,a,b] if (used!=(blend || a==b ? 1 : 2)) { [] return 0; }
    // Columns occupy disjoint triples (axis, first slope, second slope).
    // The single-column divisor is ax. For a pair form both numerators
    // before replacing ax with the determinant.
    [residualRow] var divisor = residualRow[1];
    [u] var first = -u;
    [] var second = 0;
    [used] if (used==2) {
        [residualRow] var bx = residualRow[2];
        [residualRow] var ay = residualRow[4];
        [residualRow] var by = residualRow[5];
        [witnessDifference,witnessProduct,ay,v,by,u] first =
            witnessDifference(witnessProduct(ay,v),witnessProduct(by,u));
        [witnessDifference,witnessProduct,bx,u,divisor,v] second =
            witnessDifference(witnessProduct(bx,u),witnessProduct(divisor,v));
        [witnessDifference,witnessProduct,divisor,by,ay,bx] divisor =
            witnessDifference(witnessProduct(divisor,by),witnessProduct(ay,bx));
    }
    // Validate both answers before committing either one. The two rows
    // are distinct since each basis vector has just one nonzero column.
    [used] var commit = used==1;
    [commit] while (commit<2) {
        [] j = 0;
        [j,used] while (j<used) {
            [residualRow,j] var axis = residualRow[j*3];
            [witnessOffset,j,second,first,divisor] var value = witnessOffset(j ? second : first,divisor);
            [proof] if (proof) {
                [axisRow,axis] var axisId = axisRow[axis];
                [forcedInput,origin,axisId,delta,axis,value,lo,hi] value = forcedInput(origin[axisId],delta[axisId*16+axis],value,lo[axisId],hi[axisId]);
                [value] if (value== -9223372036854775808) { [] return 0; }
                [commit] if (commit) { [narrow,lo,axisId,hi,value] narrow(lo[axisId,1],hi[axisId,1],value,value); }
            } else {
                [value,axisMin,axis,axisMax] if (value<axisMin[axis] || value>axisMax[axis]) { [] return 0; }
                [commit] if (commit) { [pinCoordinate,axisMin,axis,axisMax,axisOffset,value] pinCoordinate(axisMin[axis,1],axisMax[axis,1],axisOffset[axis,1],value); }
            }
            [j] j = j+1;
        }
        [commit] commit = commit+1;
    }
    [] return 1;
}

unverified proc checkPath(f,s,byDefinition) uses [parameterRow,paramUnit,storeRow,equationFact,projectEquations,choiceKind,direction,choiceGroups,dataSlot,orderCount,regionCount,disjointCount,lastStore,beginWrites,remainingWrites,updateCount,proveUpdate,propagateEntry,intentLine,termCount,interval,entryAxis,axisRow,axisSource,axisKey,collecting,entryWitness,proveUnique,extent,viewCells,readCount,paths,issue,fnLine,top,nextFrame,corner,facts,resetPath,axes,body,proveBlock,arity,low,high,env,pre,lo,symbolic,witness,nodeCount,order,nodeExpr,retSlot,inRange,outLo,outHi,fnName,exempt,post,warn,parameter,warnNum,loc,intentName] {
    [storeRow,paths,f] var pathId = storeRow(paths[f,1],1024);
    [pathId] if (!pathId) { [issue,fnLine,f] issue(fnLine[f],"budget","paths"); }
    [resetPath,top,termCount,orderCount,choiceGroups,readCount,regionCount,disjointCount,axes]
        resetPath(top,termCount,orderCount,choiceGroups,readCount,regionCount,disjointCount,axes);
    [nextFrame] nextFrame[0] = 64;
    [corner] corner[0] = 1;
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [parameterRow,s,j] var descriptor = parameterRow(s*8+j);
        [extent,descriptor] if (extent[descriptor]) {
            [beginWrites,lastStore,descriptor,remainingWrites,j,updateCount,s] beginWrites(
                lastStore[descriptor,1],remainingWrites[j,1],updateCount[s*8+j]);
            [env,j,descriptor] env[j] = descriptor;
        }
        else {
            [axes] var axis = axes[0];
            [interval,low,j,high] var v = interval(low[j],high[j],1);
            [entryAxis,axisRow,axisSource,axisKey,axis,v,j] var nextAxis = entryAxis(axisRow,axisSource,axisKey,axis,v,-1-j,0);
            [axes,nextAxis] axes[0] = nextAxis;
            [env,j,v] env[j] = v;
        }
        [j] j = j+1;
    }
    [pre,s] if (pre[s]) {
        [collecting] collecting[0] = 1;
        [lo,symbolic,pre,s] var accepts = lo[symbolic(pre[s],0,1)];
        [collecting] collecting[0] = 0;
        [accepts] if (!accepts) { [] return 0; }
        [propagateEntry,axes,intentLine,s] if (propagateEntry(axes[0],intentLine[s])) { [] return 0; }
    }
    [witness] if (witness[0]!=1) {
        [top] var scratchStart = top[0];
        [witness,pre,s,entryWitness,axes] witness[0] = (!pre[s] || entryWitness(axes[0],s)) ? 1 : -1;
        [top,scratchStart] top[0] = scratchStart;
    }
    // Existence may have been established on an earlier path. A proof
    // about every input has to be reconstructed on each accepted path.
    [] var factId = 1;
    [factId,facts,axes] while (factId<=facts[0] && axes[0]) {
        [equationFact,choiceKind,direction,factId] if (equationFact(choiceKind[factId],direction[factId])) {
            [factId] var otherId = factId;
            [otherId,facts] while (otherId<=facts[0]) {
                [equationFact,choiceKind,direction,otherId] if (equationFact(choiceKind[otherId],direction[otherId])) {
                    [projectEquations,factId,otherId,axes] projectEquations(factId,otherId,2,axes[0]);
                }
                [otherId] otherId = otherId+1;
            }
        }
        [factId] factId = factId+1;
    }
    [viewCells,s] if (viewCells[s]) { [corner] corner[0] = 0; }
    [body,f] if (body[f]) {
        [proveBlock,body,f] var flowOut = proveBlock(body[f]);
        [flowOut] if (flowOut<0) { [] return 0; }
        [flowOut] if (!flowOut) { [issue,fnLine,f,fnName] issue(fnLine[f],"missing-return",fnName[f]); }
        [env,arity,f,flowOut] env[arity[f]] = flowOut;
    }
    [body,f,nodeCount] j = body[f] ? nodeCount[f] : 0;
    [j,nodeCount,f] while (j<nodeCount[f]) {
        [order,f,j] var n = order[f*32+j];
        [env,dataSlot,arity,f,n,nodeCount,symbolic,nodeExpr] env[dataSlot(0,arity[f],f,n,nodeCount[f])] = symbolic(nodeExpr[n],0,0);
        [j] j = j+1;
    }
    [proveUpdate,s] proveUpdate(s);
    [env,retSlot,arity,f,nodeCount] var out = env[retSlot(arity[f],nodeCount[f])];
    [inRange,out,outLo,s,outHi] if (!inRange(out,outLo[s],outHi[s])) { [issue,fnLine,f,fnName] issue(fnLine[f],"output-range",fnName[f]); }
    [exempt,f,byDefinition] var needsProof = !exempt[f] && !byDefinition;
    [needsProof,lo,symbolic,post,s] if (needsProof && !lo[symbolic(post[s],0,0)]) {
        [corner] if (corner[0]) {
            [warn] warn("counterexample: "); [warn,fnName,f] warn(fnName[f]); [warn] warn("(");
            [] j = 0;
            [j,arity,f] while (j<arity[f]) {
                [j] if (j) { [warn] warn(", "); }
                [warn,parameter,s,j] warn(parameter[s*8+j]); [warn] warn("=");
                // Strings cannot be split. Their lower corner is the empty string.
                [paramUnit,s,j] if (paramUnit[s*8+j]=="$string") { [warn] warn("\"\""); }
                else { [warnNum,low,j] warnNum(low[j]); }
                [j] j = j+1;
            }
            [warn] warn(")\n");
        }
        [issue,loc,post,s,corner,intentName] issue(loc[post[s]],corner[0] ? "postcondition" : "proof-required",intentName[s]);
    }
    [needsProof] if (needsProof) { [proveUnique,f,s,out] proveUnique(f,s,out); }
    [] return 0;
}
unverified proc checkBox(f) uses [returnExpression,action,after,rhs,writeCount,facts,direction,choiceInfo,choiceKind,issue,fnLine,body,solution,post,op,child,slot,directPost,retSlot,arity,identical,nodeExpr,nodeCount,checkPath,spec,advance] {
    [] var byDefinition = 0;
    [solution,f] var eq = solution[f];
    [post,spec,f] var e = post[spec[f]];
    [body,f] var head = body[f];
    [returnExpression,head,action,after,rhs,nodeExpr,f,nodeCount,writeCount,spec,op,e,eq] var returned =
        returnExpression(head,action[head]=="return",after[head],rhs[head],
            nodeExpr[f*32+nodeCount[f]-1],writeCount[spec[f]],op[e],eq);
    [returned] if (returned) {
        [child,e] var a = child[e*8];
        [child,e] var b = child[e*8+1];
        [directPost,a,b,op,slot,retSlot,arity,f,nodeCount,eq,identical,returned] byDefinition =
            directPost(a,b,op[a],op[b],slot[a],slot[b],retSlot(arity[f],nodeCount[f]),eq) && identical(eq,returned);
    }
    [] var more = 1;
    [more] while (more) {
        [checkPath,f,spec,byDefinition] checkPath(f,spec[f],byDefinition);
        [facts] var pivot = facts[2];
        [advance,facts,direction,pivot,choiceInfo,choiceKind] more =
            advance(facts,direction[pivot,1],choiceInfo[pivot*3,3],choiceKind[pivot]);
        [more] if (more<0) { [issue,fnLine,f] issue(fnLine[f],"proof-required","incomplete proof replay"); }
    }
    [] return 0;
}
unverified proc verify() uses [resetExtreme,projectSides,resultSides,extremeCount,pendingArms,commonExtreme,solution,reducedFormula,post,retSlot,arity,nodeCount,currentFn,nf,schedule,spec,exempt,warn,fnName,incremental,verifyOne,reuseProof] {
    [] var i = 0;
    [i,nf] while (i<nf[0]) {
        [schedule,i] var f = schedule[i];
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        [exempt,f] if (exempt[f]) { [warn] warn("warning: unverified "); [warn,fnName,f] warn(fnName[f]); [warn] warn("\n"); }
        else {
            [extremeCount] extremeCount[0] = 0;
            [resetExtreme,resultSides,pendingArms] resetExtreme(resultSides,pendingArms);
            [solution,f,reducedFormula,post,s,retSlot,arity,nodeCount] solution[f] =
                reducedFormula(post[s],s,retSlot(arity[f],nodeCount[f]));
            [solution,f,extremeCount] if (!solution[f] && extremeCount[0]) {
                [projectSides,resultSides,pendingArms] projectSides(resultSides,pendingArms);
                [solution,f,commonExtreme,pendingArms,extremeCount] solution[f] = commonExtreme(pendingArms,extremeCount[0]);
            }
        }
        [incremental] if (incremental[0]) { [reuseProof,f,s] reuseProof(f,s); }
        else { [verifyOne,f,s] verifyOne(f,s); }
        [i] i = i+1;
    }
    [currentFn] currentFn[0] = 0;
    [] return 0;
}
unverified proc verifyOne(f,s) uses [parameterRow,beginProof,proofStart,steps,activeWidth,wide,witness,arity,split,splitSlot,issue,fnLine,loadDomain,low,lower,high,upper,firstBox,cut,extent,checkBox,secondBox,intentLine,intentName] {
    [beginProof,proofStart,activeWidth,witness,steps,wide,s,split,f,splitSlot,arity] var idx =
        beginProof(proofStart,activeWidth,witness,steps[0],wide[s],split[f],splitSlot[f],arity[f]);
    [idx] if (idx == -2) { [issue,fnLine,f,split] issue(fnLine[f],"invalid-proof",split[f]); }
    [loadDomain,low,high,lower,upper,s] loadDomain(low,high,lower[s*8,8],upper[s*8,8]);
    [idx] if (idx>=0) {
        [s,idx] var p = s*8+idx;
        [parameterRow,firstBox,high,idx,low,cut,f,extent,p] var valid = firstBox(high[idx,1],low[idx],cut[f],extent[parameterRow(p)]);
        [valid] if (!valid) {
            [issue,fnLine,f,split] issue(fnLine[f],"invalid-proof",split[f]);
        }
        [checkBox,f] checkBox(f);
        [secondBox,low,idx,high,cut,f,upper,p] secondBox(low[idx,1],high[idx,1],cut[f],upper[p]);
    }
    [checkBox,f] checkBox(f);
    [witness] if (witness[0]!=1) { [issue,intentLine,s,intentName,witness] issue(intentLine[s],witness[0] ? "domain-unproved" : "empty-domain",intentName[s]); }
    [] return 0;
}
