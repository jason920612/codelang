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
buffer paths[1409];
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
    [initInterval,lo,v,hi,origin,opaque,a,b,mode] var width = initInterval(
        lo[v,1],hi[v,1],origin[v,1],opaque[v,1],a,b,mode);
    [arbitrary,axes,opaque,v,delta,width] arbitrary(axes,opaque[v,1],delta[v*16+axes[0]%16,1],width);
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
// row offsets here. ProjectionPair publishes two weights. Consume either
// plan before ResidualTerms overwrites all 16 entries for ProjectFact.
// ProjectEquations reuses this scratch between scans, never during one.
buffer residualRow[16];
unverified proc refine(v,at) uses [affineFact,lo,hi,choiceKind,refineOrder,opaque,rowExcess,origin,delta,issue,facts,residualTerms,residualRow,projectFact,residualTerm,direction,lowerEnvelope] {
    [opaque,v] if (!opaque[v]) {
        [rowExcess,origin,v,delta] if (rowExcess(origin[v],delta[v*16,16])) {
            [issue,at] issue(at,"proof-required","coefficient limit");
        }
        // The subtotal must be computed on the exact row being projected.
        [projectFact,lo,v,hi,delta,origin,lowerEnvelope] projectFact(
            lo[v,1],hi[v,1],delta[v*16,16],origin[v],lowerEnvelope(delta[v*16,16]),0,0);
        [] var j = 1;
        [j,facts] while (j<=facts[0]) {
            // A non-affine fact starts at zero. The other sequence is
            // 1, -1, 0. Row zero supplies the unused second premise.
            [affineFact,choiceKind,j] var weight = affineFact(choiceKind[j]);
            [weight] while (weight) {
                [residualTerms,residualRow,delta,v,j,weight] residualTerms(
                    residualRow,delta[v*16,16],delta[j*16,16],delta[0,16],weight,0);
                [projectFact,lo,v,hi,residualRow,residualTerm,origin,j,weight,direction,lowerEnvelope] projectFact(
                    lo[v,1],hi[v,1],residualRow,residualTerm(origin[v],origin[j],0,weight,0),
                    lowerEnvelope(residualRow),weight*direction[j],0);
                [weight] weight = (weight+1)/-2;
            }
            [j] j = j+1;
        }
    }
    [refineOrder,v] return refineOrder(v);
}
// With no requested row, accumulate numeric bounds for a+k*b. With a requested row,
// only a comparison against that exact value may answer the query.
// No new order edges are published and no arithmetic gets replayed.
unverified proc offsetEvidence(a,b,k,wanted) uses [unitStep,adjacentRow,adjacentOrder,abs,opaque,orderCount,termCount,beginSum,sumLimits,knownOrder,boundRow,termValue,orderLeft,orderRight,formRow,formKind,formA,formB,hasBound,byte,sameTermOperand,lo,hi,offsetRow,guardDirection,sign,mergeRange,mergeLower,mergeUpper] {
    // An earlier order edge can predate recovery of a scalar basis.
    // Keep its sign for differences even when both rows are now exact.
    [wanted,opaque,a,b,orderCount,termCount] var i =
        (wanted || opaque[a] || opaque[b]) && orderCount[0] ? termCount[0]+2*orderCount[0] : 0;
    [] var best = 3;
    [wanted] if (!wanted) { [beginSum,sumLimits,k,i,orderCount,knownOrder,a,b] beginSum(sumLimits,k<0 && (i || orderCount[3]) ? knownOrder(a,b,0) : 3); } else {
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
            [hasBound,k,byte,formKind,root,sameTermOperand,w,b,a,u] var rule = hasBound(k,byte(formKind[root],0),
                sameTermOperand(w,b,-1),sameTermOperand(w,a,-1),
                sameTermOperand(u,b,-1),sameTermOperand(u,a,-1));
            [rule] if (rule) {
                [offsetRow,rule,a,b,u,w] var n = offsetRow(rule,1,a,b,u,w);
                [wanted,sameTermOperand,n] if (!wanted || sameTermOperand(n,wanted,-1)) {
                    // The other operand is the subject of the recorded comparison.
                    [guardDirection,sign,rule,knownOrder,offsetRow,a,b,u,w,term] var way =
                        guardDirection(sign(rule),knownOrder(offsetRow(rule,0,a,b,u,w),term,0));
                    [wanted] if (wanted) {
                        [mergeRange,best,way] best = mergeRange(best,way,0);
                        [abs,best] if (abs(best)<=1) { [best] return best; }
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
unverified proc add(a,b,mode,at) uses [sumShape,arithmeticTerm,residualTerm,residualTerms,rowExcess,sameTermOperand,lo,hi,sumEnd,interval,opaque,origin,delta,refine,offsetEvidence,sumLimits,issue,narrow] {
    [mode] var k = mode ? mode : 1;
    [k,sameTermOperand,a,b] if (k<0 && sameTermOperand(a,b,-1)) { [interval] return interval(0,0,2); }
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
        [residualTerms,delta,v,a,b,k] residualTerms(delta[v*16,16],delta[a*16,16],delta[b*16,16],delta[b*16,16],-k,0);
        [rowExcess,origin,v,delta] if (rowExcess(origin[v],delta[v*16,16])) { [opaque,v] opaque[v] = 1; }
        else { [opaque,v] opaque[v] = 0; [refine,v,at] v = refine(v,at); }
    }
    [mode,v,arithmeticTerm,a,b] return mode ? v : arithmeticTerm(v,"+",a,b);
}
// Products and reconstructed division results share these two cells.
// Publish both bounds after any nested product and consume them before reuse.
buffer cornerRange[2];
unverified proc multiply(a,b,at,partial) uses [formKind,formRow,productMode,beginProduct,productLimits,termCount,termOp,termA,termB,termValue,knownOrder,productSense,mergeLower,mergeUpper,guardDirection,productRadius,narrow,issue,cornerRange,lo,hi,opaque,sameTerms,zeroMultiple,productPeak,productSpan,interval,hull,productEnd,productFloor,sameTermOperand,origin,scaleLimit,scaleCoordinate,scaleExcess,scaleTerms,delta,refine] {
    // A branch can fix a variable without erasing its linear part.
    // Keep a computed left operand when the multiplier is also fixed.
    [lo,a,hi,b,formKind,formRow] if (lo[a]==hi[a] &&
        (lo[b]!=hi[b] || !formKind[formRow[a]])) {
        [a] var swap = a;
        [b] a = b;
        [swap] b = swap;
    }
    [lo,b] var k = lo[b];
    [hi,b,k] if (k==1 && hi[b]==1) { [a] return a; }
    // Only exact rows share affine coordinates. Compare all sixteen axes
    // before treating either the difference (-1) or sum (+1) as fixed.
    // +/-1 covers one extremum of a fixed sum or difference.
    // A proved partial multiple covers both overflowing corners.
    [partial] var covered = partial ? 2 : 0;
    [] var bound = -1;
    [productMode,partial,lo,a,hi,k,b,opaque] var mode = productMode(partial,lo[a],hi[a],k,hi[b],opaque[a],opaque[b]);
    [mode] if (mode<0) {
        [sameTerms,zeroMultiple,delta,a,b] covered =
            sameTerms(delta[a*16,16],delta[b*16,16]) ? -1 :
            zeroMultiple(-1,delta[a*16,16],delta[b*16,16]);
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
            [sameTermOperand,d,b,a] var x = sameTermOperand(d,b,-1) ? a : sameTermOperand(d,a,-1) ? b : 0;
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
    [productEnd,productLimits,lo,a,b] var ll = productEnd(productLimits[2,3],lo[a],lo[b]);
    [productEnd,productLimits,lo,a,hi,b] var lh = productEnd(productLimits[2,3],lo[a],hi[b]);
    [productEnd,productLimits,hi,a,lo,b] var hl = productEnd(productLimits[2,3],hi[a],lo[b]);
    [productEnd,productLimits,hi,a,b] var hh = productEnd(productLimits[2,3],hi[a],hi[b]);
    [productLimits] if (!productLimits[2]) { [issue,at] issue(at,"overflow","i64 multiplication"); }
    [hull,cornerRange,ll,lh,hl,hh] hull(cornerRange,ll,lh,hl,hh);
    [interval,cornerRange] var v = interval(cornerRange[0],cornerRange[1],0);
    [narrow,lo,v,hi,productLimits] narrow(lo[v,1],hi[v,1],productLimits[0],productLimits[1]);
    [lo,v,productFloor,sameTermOperand,a,b] lo[v] = productFloor(lo[v],sameTermOperand(a,b,-1));
    [mode] if (mode!=1) { [v] return v; }
    [scaleLimit,k,origin,a] var cap = scaleLimit(k,origin[a]);
    // Reject the entire row before writing any coefficient.
    [cap,scaleExcess,delta,a] if (cap<0 || scaleExcess(delta[a*16,8],cap) || scaleExcess(delta[a*16+8,8],cap)) { [v] return v; }
    [scaleCoordinate,origin,v,a,k,cap] var scaled = scaleCoordinate(origin[v,1],origin[a],k,-cap,cap);
    [scaled] if (!scaled) { [v] return v; }
    [] var j = 0;
    [j] while (j<16) {
        [scaleTerms,delta,v,j,a,k,cap] scaleTerms(delta[v*16+j,4],delta[a*16+j,4],k,-cap,cap);
        [j] j = j+4;
    }
    [opaque,v] opaque[v] = 0;
    [refine,v,at] return refine(v,at);
}
// Stop only at an empty interval or at a nonempty contained interval.
// A single affine fact may bound a scaled copy of its linear part.
// The first nonzero fact axis proposes the orientation and the ratio. A
// match requires all 16 axes, with the constants handled separately.
unverified proc inRange(v,left,right) uses [rangeState,knownOrder,orderCount,lo,hi,opaque,facts,affineFact,choiceKind,chargeSteps,steps,error,firstAxis,delta,pivotScale,zeroMultiple,origin,direction,scaledBound,applyBound,beginProjection,projectionPair,residualTerms,residualRow,projectFact,residualTerm,lowerEnvelope,premiseSign] {
    [rangeState,lo,v,hi,left,right] var verdict = rangeState(lo[v],hi[v],left,right);
    [] var a = 1;
    [verdict,opaque,v,a,facts] while (!verdict && !opaque[v] && a<=facts[0]) {
        [affineFact,choiceKind,a] if (affineFact(choiceKind[a])) {
            // Start with the single premise. Then try pairs whose
            // effective signs agree, including both sides of equality.
            [a] var b = a;
            [verdict,b,facts] while (!verdict && b<=facts[0]) {
                [affineFact,choiceKind,b] if (affineFact(choiceKind[b])) {
                    [beginProjection,residualRow,a,b,direction] var remaining =
                        beginProjection(residualRow,b==a,direction[a],direction[b]);
                    [chargeSteps,steps,remaining] var paid = chargeSteps(steps,remaining);
                    [paid] if (!paid) { [error] error("proof-budget"); }
                    [remaining] if (remaining==17) {
                        [firstAxis,delta,a] var j = firstAxis(delta[a*16,16]);
                        [j] if (j<16) {
                            // Entries 0..2 hold the inverse flag and both coefficient offsets.
                            [pivotScale,residualRow,a,v,delta,j] var scale =
                                pivotScale(residualRow,a,v,delta[a*16+j],delta[v*16+j]);
                            [scale,zeroMultiple,delta,residualRow] if (scale &&
                                zeroMultiple(scale,delta[residualRow[1],16],delta[residualRow[2],16])) {
                                [applyBound,lo,v,hi,residualRow,origin,a,scale,direction,scaledBound] applyBound(
                                    lo[v,1],hi[v,1],
                                    scaledBound(origin[v],origin[a],scale,direction[a],residualRow[0]),
                                    scale,direction[a]);
                            }
                        }
                    } else {
                        [remaining] while (remaining) {
                            // Snapshot both weights before computing the residual.
                            [residualRow] var ka = residualRow[1];
                            [residualRow] var kb = residualRow[2];
                            [residualTerms,residualRow,delta,v,a,b,ka,kb] residualTerms(
                                residualRow,delta[v*16,16],delta[a*16,16],delta[b*16,16],ka,kb);
                            [projectFact,lo,v,hi,residualRow,residualTerm,origin,a,b,ka,kb,direction,lowerEnvelope,premiseSign] projectFact(
                                lo[v,1],hi[v,1],residualRow,residualTerm(origin[v],origin[a],origin[b],ka,kb),
                                lowerEnvelope(residualRow),premiseSign(ka,direction[a]),premiseSign(kb,direction[b]));
                            [projectionPair,residualRow,direction,a,b,remaining] remaining =
                                projectionPair(residualRow,remaining,direction[a],direction[b]);
                        }
                    }
                    [rangeState,lo,v,hi,left,right] verdict = rangeState(lo[v],hi[v],left,right);
                }
                [b] b = b+1;
            }
        }
        [a] a = a+1;
    }
    // Spend order-search steps only after direct bounds and affine
    // projections fail. No additional row is allocated for a bound.
    [verdict,orderCount] if (!verdict && orderCount[0]>1) { [knownOrder,v] knownOrder(v,0,0); }
    [rangeState,lo,v,hi,left,right] return rangeState(lo[v],hi[v],left,right)==1;
}
unverified proc checked(v,at) uses [activeWidth,lo,hi,issue,inRange] {
    [lo,v,hi] if (lo[v]>hi[v]) { [issue,at] issue(at,"proof-required","path"); }
    [activeWidth,inRange,v] if (!activeWidth[0] && !inRange(v,-2147483648,2147483647)) { [issue,at] issue(at,"overflow","cannot prove i32 intermediate"); }
    [v] return v;
}
// Scan the two postorder ranges together. Compare all fields and each
// ordered edge, so even a gap or a shared subtree cannot hide a mismatch.
// An equal call site is not evidence for equality of two calls.
unverified proc identical(a,b) uses [op,sameNode,val,slot,count,extendMatch,matchOperands,child,target] {
    [] var remaining = 1;
    [remaining] while (remaining>0) {
        [matchOperands,a,b,remaining,sameNode,op,val,slot,count,extendMatch,child,target] remaining =
            matchOperands(a,b,remaining,
                sameNode(op[a],op[b],val[a],val[b],target[a],target[b],val[a]=="each"),
                extendMatch(a,b,count[a],count[b],slot[a],slot[b],child[a*8,3],child[b*8,3]));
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
            // Zero is its own square. Every other candidate needs two
            // identical factors on the independent side of the equation.
            [b,op,val,identical,child] term = b && op[b]=="num" && !val[b] ? b :
                b && op[b]=="*" && identical(child[b*8],child[b*8+1]) ? child[b*8] : 0;
            [squareSide,outLo,s,outHi,term,op,val,slot,inputs,lower,upper] var side =
                squareSide(outLo[s],outHi[s],term ? op[term] : "",val[term],slot[term],inputs[s],
                    lower[s*8,8],upper[s*8,8]);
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
buffer solution[1409];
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
unverified proc unpackDigit(x,y,modulo,at) uses [digitForm,formRow,formKind,formA,formB,identity,lo,hi,min,remainderBound,residualFits,interval,refine,copyVal,add,sameTermOperand,doubleDivision,remainingFactor,digitShift,signedShift] {
    [x] var product = x;
    [] var digitRow = 0;
    [] var retry = 0;
    [] var minus = 0;
    // Inspect the dividend, then at most two immediate product candidates.
    // A second candidate is legal only for a sum. Never descend further.
    [product] while (product) {
        [formRow,product] var direct = formRow[product];
        [identity,product] var owner = identity[product];
        [digitForm,direct,owner,identity,formKind] var root =
            digitForm(direct,owner,identity[direct],identity[owner],formKind[direct]);
        [formKind,root] var k = formKind[root];
        [formA,root] var a = formA[root];
        [formB,root] var b = formB[root];
        [digitRow,k] if (!digitRow && (k=="+" || k=="-")) {
            [k] minus = k=="-";
            [minus,lo,y,hi] if (!minus && lo[y]==2 && hi[y]==2) {
                [doubleDivision,lo,y,hi,sameTermOperand,a,b,modulo] var partId =
                    doubleDivision(lo[y],hi[y],sameTermOperand(a,b,0),modulo,a);
                [partId] if (partId<0) { [interval] return interval(0,0,2); }
                [partId] if (partId) { [refine,copyVal,partId,at] return refine(copyVal(partId,0),at); }
            }
            [minus,a] retry = minus ? 0 : a;
            [a] product = a;
            [b] digitRow = b;
        } else {
            [k] if (k=="*") {
                [sameTermOperand,b,y] var rightMatches = sameTermOperand(b,y,0);
                [remainingFactor,a,b,rightMatches,sameTermOperand,y] var otherFactor =
                    remainingFactor(a,b,rightMatches,!rightMatches && sameTermOperand(a,y,0));
                [otherFactor] if (otherFactor) {
                    [digitRow,signedShift,digitShift,lo,y,hi,sameTermOperand,minus,otherFactor] var shift = digitRow ?
                        signedShift(digitShift(lo[y],hi[y],lo[digitRow],hi[digitRow],sameTermOperand(digitRow,y,-1)),minus,lo[otherFactor],hi[otherFactor]) : 0;
                    [digitRow,shift,residualFits,lo,product,hi,min,remainderBound,y,minus] if (!digitRow || shift ||
                            residualFits(lo[product],hi[product],lo[digitRow],hi[digitRow],
                                min(remainderBound(lo[y]),remainderBound(hi[y])),minus)) {
                        [modulo,digitRow,shift] if (modulo && (!digitRow || shift)) { [interval] return interval(0,0,2); }
                        [refine,copyVal,modulo,digitRow,otherFactor,at] var r = refine(copyVal(modulo ? digitRow : otherFactor,0),at);
                        // Retain the sum for comparisons beyond the affine box.
                        // Its copy may then record the actual division independently.
                        [shift,copyVal,add,r,interval,at,modulo,minus] return shift ? copyVal(add(r,interval(shift,0,2),0,at),0) :
                            modulo && minus ? add(interval(0,0,2),r,-1,at) : r;
                    }
                }
            }
            [retry,digitRow] product = retry ? digitRow : 0;
            [retry] digitRow = retry;
            [] retry = 0;
        }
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

unverified proc divide(e,x,y) uses [divisionSafety,divisionMode,unpackDigit,remainderRange,interval,activeWidth,lo,hi,excludesZero,issue,loc,knownOrder,op,child,identical,divisionEnd,narrow] {
    [lo,x] var xl = lo[x];
    [hi,x] var xh = hi[x];
    [lo,y] var yl = lo[y];
    [hi,y] var yh = hi[y];
    [divisionSafety,xl,xh,yl,yh,excludesZero,knownOrder,x,y,activeWidth] var safety =
        divisionSafety(xl,xh,yl,yh,excludesZero(yl,yh) && !knownOrder(x,y,0),activeWidth[0]);
    [safety] if (safety<0) {
        [issue,loc,e,safety] issue(loc[e],safety== -1 ? "division-by-zero" : "overflow",
            safety== -1 ? "divisor may be zero" : "division");
    }
    [op,e] var modulo = op[e]=="%";
    [safety] if (safety) {
        [interval,safety,modulo,divisionEnd,xl,xh,yl,yh] return interval(
            safety==1 ? !modulo : divisionEnd(xl,xh,yl,yh,modulo),0,2);
    }
    [unpackDigit,x,y,modulo,loc,e] var exactRow = unpackDigit(x,y,modulo,loc[e]);
    // The saved factor can be wider than the guarded dividend. Keep
    // the ordinary quotient bounds on the fresh result as well.
    [exactRow] if (exactRow) {
        [modulo] if (!modulo) {
            [narrow,lo,exactRow,hi,divisionEnd,xl,xh,yl,yh] narrow(lo[exactRow,1],hi[exactRow,1],
                divisionEnd(xl,xh,yl,yh,0),divisionEnd(xl,xh,yl,yh,2));
        }
        [exactRow] return exactRow;
    }
    [child,e] var a = child[e*8];
    [child,e] var b = child[e*8+1];
    [op,a,b,identical,child] var square = op[a]=="*" && op[b]=="id" && identical(child[a*8],b) && identical(child[a*8+1],b);
    [divisionMode,xl,xh,yl,yh,modulo,square] var mode = divisionMode(xl,xh,yl,yh,modulo,square);
    [mode] if (mode==3) { [modulo,x,interval] return modulo ? x : interval(0,0,2); }
    [mode,interval,remainderRange,xl,yl,yh,xh,x,y,divisionEnd] return
        mode==4 ? interval(remainderRange(xl,yl,yh,0),remainderRange(xh,yl,yh,1),0) :
        mode==5 ? x : mode==1 ? y :
        interval(divisionEnd(xl,xh,yl,yh,0),divisionEnd(xl,xh,yl,yh,2),0);
}
