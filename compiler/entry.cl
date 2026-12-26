unverified proc confirmEntry(n,s,useUpper) uses [parameterRow,spanPosition,formKind,formA,formB,spanText,choosePrefix,max,termCount,termOp,knownOrder,termA,axisRow,termB,termValue,lo,hi,byte,printableOffset,paramUnit,strings,literalId,textBytes,part,len,joinText,assembleText,min,argumentSlot,reserveCells,inputs,extent,env,chosenCell,axisSample,axisBase,axisCeil,axisOffset,axisSource,low,high,evaluateGuard,pre,evalValue] {
    [] var j = 0;
    [] var base = 0;
    [j,inputs,s] while (j<inputs[s]) {
        [parameterRow,extent,s,j] var width = extent[parameterRow(s*8+j)];
        [width] if (width) {
            [env,argumentSlot,j,base] env[argumentSlot(64,j)] = base;
            [base,reserveCells,width] base = reserveCells(base,width);
            [base] if (base<0) { [] return 0; }
        } else { [env,argumentSlot,j,low] env[argumentSlot(64,j)] = low[j]; }
        [j] j = j+1;
    }
    [base] while (base) {
        [base] base = base-1;
        [chosenCell,base] chosenCell[base] = 0;
    }
    [] j = 0;
    [j,n] while (j<n) {
        [axisSample,j,useUpper,axisCeil,axisBase,axisOffset] axisSample[j] = (useUpper ? axisCeil[j] : axisBase[j])+axisOffset[j];
        [axisSource,j] var param = -1-axisSource[j];
        [param] if (param>=0) {
            [axisSample,j,low,param,high] if (axisSample[j]<low[param] || axisSample[j]>high[param]) { [] return 0; }
            [axisSample,j] var sample = axisSample[j];
            // A chain of strict inequalities has increasing lower
            // endpoints. Use them to choose trial bytes for free
            // parameters. Only concrete replay can accept this input.
            [] var position = -1;
            [] var orderRow = 0;
            [paramUnit,s,param,lo,axisRow,j,hi] if (paramUnit[s*8+param]=="$string" && lo[axisRow[j]]!=hi[axisRow[j]]) {
                [] var p = 0;
                [p,termCount] while (p<termCount[0]) {
                    [termOp,p,knownOrder,termA,axisRow,j] if (termOp[p]=="lex" && knownOrder(termA[p],axisRow[j],1)==0) {
                        [termValue,p] orderRow = termValue[p];
                        [lo,orderRow] position = lo[orderRow];
                    }
                    [p] p = p+1;
                }
            }
            // Only the symbolic domain contains ranks. Replay the guard
            // with real strings. A rank without a literal is a proposal,
            // never a reason to accept an impossible combination of tests.
            [paramUnit,s,param,sample] if (paramUnit[s*8+param]=="$string" && sample) {
                [textBytes,sample] var width = textBytes(sample);
                [literalId,sample,strings] var candidate = literalId(sample,sample,strings[1]);
                [position,candidate,len,width] if (position<0 && candidate && len(candidate)==width) {
                    [candidate] sample = candidate;
                } else {
                    [part,sample,position,min] sample = position<0 ? part("ABCDEFGH",(sample-1)%8,1) : part(" !{|}~",min(position,5),1);
                    [] var copied = 1;
                    // Search the bounded table once for an actual lower
                    // endpoint. A strict endpoint needs one further byte.
                    [] var best = 0;
                    [] var strict = 0;
                    [orderRow,termCount] var q = orderRow ? termCount[0] : 0;
                    [q] while (q) {
                        [q] q = q-1;
                        [termOp,q] if (termOp[q]=="lex") {
                            [termA,q] var operand = termA[q];
                            [literalId,lo,operand,hi,strings] var id = literalId(lo[operand],hi[operand],strings[1]);
                            [id,len,textBytes,lo,operand] if (id && len(id)==textBytes(lo[operand])) {
                                [choosePrefix,best,id,strict,knownOrder,orderRow,termValue,q] var pick =
                                    choosePrefix(best,id,strict,knownOrder(orderRow,termValue[q],0));
                                [pick] if (pick) {
                                    [id] best = id;
                                    [pick] strict = pick==2;
                                }
                            }
                        }
                    }
                    [best,len,strict,textBytes,hi,axisRow,j] if (best && len(best)+strict<=textBytes(hi[axisRow[j]])) {
                        [best] sample = best;
                        [strict] if (strict) {
                            [joinText,best] sample = joinText(best,"\t");
                        }
                        [len,sample] copied = len(sample);
                        [max,width,copied] width = max(width,copied);
                    }
                    [copied,width] while (copied<width) {
                        [min,width,copied] var chunk = min(copied,width-copied);
                        [joinText,sample,spanText,chunk] sample = joinText(sample,spanText(sample,0,chunk));
                        [copied,chunk] copied = copied+chunk;
                    }
                }
                // Apply exact spans and printable byte constraints to the
                // same candidate, then replay every condition on that input.
                [] var t = 0;
                [t,termCount] while (t<termCount[0]) {
                    [termOp,t] var kind = termOp[t];
                    [kind,knownOrder,termA,t,axisRow,j] if ((kind=="byte" || kind=="span") && knownOrder(termA[t],axisRow[j],1)==0) {
                        [termB,t] var indexRow = termB[t];
                        [termValue,t] var cell = termValue[t];
                        [] var patch = 0;
                        [lo,indexRow] var index = lo[indexRow];
                        [kind] if (kind=="byte") {
                            [index,hi,indexRow] if (index==hi[indexRow]) {
                                [printableOffset,index,width,lo,hi,cell] var offset = printableOffset(index,width,lo[cell],hi[cell]);
                                [offset,byte,sample,index,lo,cell,hi] if (offset>=0 && (byte(sample,index)<lo[cell] || byte(sample,index)>hi[cell])) {
                                    [part,offset] patch = part(" !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~",offset,1);
                                }
                            }
                        } else {
                            [literalId,lo,cell,hi,strings] var id = literalId(lo[cell],hi[cell],strings[1]);
                            [id,formKind,indexRow,len,textBytes,lo,cell] if (
                                id && formKind[indexRow]=="ends" && len(id)==textBytes(lo[cell])) {
                                [formA,indexRow] var beginRow = formA[indexRow];
                                [formB,indexRow] var endRow = formB[indexRow];
                                [spanPosition,lo,hi,beginRow,endRow,width,len,id] index =
                                    spanPosition(lo[beginRow],hi[beginRow],lo[endRow],hi[endRow],width,len(id));
                                [index] if (index>=0) { [id] patch = id; }
                            }
                        }
                        [patch] if (patch) {
                            [assembleText,spanText,sample,index,patch,len,width] sample = assembleText(
                                spanText(sample,0,index),patch,spanText(sample,index+len(patch),width));
                        }
                    }
                    [t] t = t+1;
                }
            }
            [sample,position] if (!sample && position>0) {
                [part,min,position] sample = part("~~~~~~~~",0,min(position,8));
            }
            [env,argumentSlot,param,sample] env[argumentSlot(64,param)] = sample;
        }
        [j] j = j+1;
    }
    [evaluateGuard,pre,s,evalValue] return evaluateGuard(pre[s]) && evalValue[pre[s]];
}

// Solve affine entry conditions for one integer witness. Start at the
// lower corner and move only far enough along each axis to satisfy a
// required sign. A second pass checks every premise simultaneously.
// A failed construction proves nothing about emptiness.
buffer axisOffset[16];
buffer axisMin[16];
buffer axisMax[16];
// Only entryValue uses normalized widths. Rebuild every slot on each
// trial, including any unused tail left by a larger input domain.
buffer axisWidth[16];
// A proposed value and a signed predecessor for each live expression.
buffer termTrial[96];
buffer termChain[96];
// Distinct candidate values of one array cannot occupy the same cell.
// Along one free affine coordinate, two different index slopes coincide
// at most once. With 16 coordinates there are at most 120 excluded points.
// Project these points once per coordinate. Never enumerate the input range.
// This only proposes another witness, never a premise for the body.
buffer excluded[121];
buffer projected[16];
unverified proc separateIndices(n) uses [excludeOffset,axisWidth,origin,equationFact,facts,choiceKind,direction,axisRow,axisMin,axisMax,axisOffset,chargeSteps,steps,error,axisKey,opaque,projected,entryValue,excluded,axisSample,target,axisSource,delta] {
    [] var changed = 0;
    [] var j = 0;
    [j,n] while (j<n) {
        [delta,axisRow,j] var width = delta[axisRow[j]*16+j];
        // Changing a coordinate in an established equality on its own
        // would break that equality. Prefer an independent index.
        [facts] var linked = facts[0];
        [linked] while (linked) {
            [equationFact,choiceKind,linked,direction,delta,j] if (equationFact(choiceKind[linked],direction[linked]) && delta[linked*16+j]) { [] width = 0; }
            [linked] linked = linked-1;
        }
        [width,axisMin,j,axisMax] if (width && axisMin[j]<axisMax[j]) {
            [chargeSteps,steps,n] var charged = chargeSteps(steps,n*(n+n+1)+121);
            [charged] if (!charged) { [error] error("proof-budget"); }
            [] var a = 0;
            [a,n] while (a<n) {
                [axisKey,a] var indexRow = axisKey[a];
                [indexRow,opaque] if (indexRow && !opaque[indexRow]) {
                    [projected,a,entryValue,origin,indexRow,delta,axisWidth,axisOffset] projected[a] =
                        entryValue(origin[indexRow],delta[indexRow*16,16],axisWidth,axisOffset);
                }
                [a] a = a+1;
            }
            [] a = 0;
            [a] while (a<=120) { [excluded,a] excluded[a] = 0; [a] a = a+1; }
            [] var collision = 0;
            [] a = 0;
            [a,n] while (a<n) {
                [axisKey,a] var x = axisKey[a];
                [a] var b = a+1;
                [x,opaque,b,n] while (x && !opaque[x] && b<n) {
                    [axisKey,b] var y = axisKey[b];
                    [y,opaque,axisSample,a,b,target,axisSource] if (y && !opaque[y] && axisSample[a]!=axisSample[b] &&
                        target[axisSource[a]]==target[axisSource[b]]) {
                        [delta,x,j,y] var span = delta[x*16+j]-delta[y*16+j];
                        [projected,a,b] var gap = projected[a]-projected[b];
                        [span,width,gap] if (span && span%width==0 && !gap) { [] collision = 1; }
                        [excludeOffset,span,width,gap,axisOffset,j,axisMin] var forbidden =
                            excludeOffset(span,width,gap,axisOffset[j],axisMin[j]);
                        [forbidden] if (forbidden>=0) { [excluded,forbidden] excluded[forbidden] = 1; }
                    }
                    [b] b = b+1;
                }
                [a] a = a+1;
            }
            [collision] if (collision) {
                [] var skip = 0;
                [skip,excluded] while (skip<=120 && excluded[skip]) { [skip] skip = skip+1; }
                [axisMin,j,skip,axisMax] if (axisMin[j]+skip<=axisMax[j]) {
                    [axisOffset,j,axisMin,skip] axisOffset[j] = axisMin[j]+skip;
                    [] changed = 1;
                }
            }
        }
        [j] j = j+1;
    }
    [changed] return changed;
}
unverified proc entryWitness(n,s) uses [trialLink,raiseTrial,exactSlope,dividedBound,orderDir,setTrial,termTrial,termCount,termOp,termA,termB,remainderBound,termChain,carryDigit,min,orientTrial,trialProduct,trialDigit,advanceDigit,trialPart,beginDigit,quotientStart,residueDistance,shiftTotal,max,alignTrial,inverseEnd,boundRow,termValue,orderLeft,orderRight,orderCount,formRow,formKind,formA,formB,identity,trialAxis,axisWidth,affineFact,equationFact,separateIndices,readCount,axisCeil,projectEquations,axisMin,axisMax,axisRow,refine,copyVal,origin,intentLine,lo,hi,axisOffset,facts,chargeSteps,steps,error,entryValue,direction,sign,delta,trialMove,moveCoordinate,trialResidual,choiceKind,axisBase,confirmEntry] {
    [] var j = 0;
    [] var hasWideAxis = 0;
    // Hold tight bounds fixed while satisfying later equalities.
    [j,n] while (j<n) {
        [axisRow,j] var original = axisRow[j];
        [refine,copyVal,original,intentLine,s] var bound = refine(copyVal(original,0),intentLine[s]);
        [lo,bound,hi] if (lo[bound]>hi[bound]) { [] return 0; }
        [delta,original,j] var width = delta[original*16+j];
        [trialAxis,axisBase,j,axisCeil,axisMin,axisMax,origin,original,width,lo,bound,hi] var unit =
            trialAxis(axisBase[j,1],axisCeil[j,1],axisMin[j,1],axisMax[j,1],
                      origin[original],width,lo[bound],hi[bound]);
        [axisWidth,j,unit] axisWidth[j] = unit;
        [width,lo,bound,hi] if (!width && lo[bound]!=hi[bound]) { [] hasWideAxis = 1; }
        [axisOffset,j,axisMin] axisOffset[j] = axisMin[j];
        [j] j = j+1;
    }
    [j] while (j<16) {
        [axisWidth,j] axisWidth[j] = 1;
        [axisOffset,j] axisOffset[j] = 0;
        [j] j = j+1;
    }
    [] var a = 1;
    [a,facts] while (a<=facts[0]) {
        [equationFact,choiceKind,a,direction] if (equationFact(choiceKind[a],direction[a])) {
            [a] var b = a+1;
            [b,facts] while (b<=facts[0]) {
                [equationFact,choiceKind,b,direction] if (equationFact(choiceKind[b],direction[b])) {
                    [projectEquations,a,b,n] var plus = projectEquations(a,b,1,n);
                    [projectEquations,a,b,n] var minus = projectEquations(a,b,-1,n);
                    [plus,minus] if (plus<0 && minus<0) {
                        [projectEquations,a,b,n] projectEquations(a,b,0,n);
                    }
                }
                [b] b = b+1;
            }
        }
        [a] a = a+1;
    }
    [chargeSteps,steps,facts,n] var charged = chargeSteps(steps,facts[0]*(4*n+1));
    [charged] if (!charged) { [error] error("proof-budget"); }
    [] var i = 1;
    [i,facts] while (i<=facts[0]) {
        [affineFact,choiceKind,i] if (affineFact(choiceKind[i])) {
            [] j = 0;
            [] var single = -1;
            [j,n] while (j<n) {
                [delta,axisRow,j] var rangeSize = delta[axisRow[j]*16+j];
                [rangeSize,delta,i,j] if (rangeSize && delta[i*16+j]) {
                    [delta,i,j,rangeSize] if (delta[i*16+j]%rangeSize) { [] return 0; }
                    [single,j] single = single<0 ? j : 16;
                }
                [j] j = j+1;
            }
            // Project the exact integral slope, including coefficients
            // larger than one. A multi-axis move is only a proposal.
            [single,n] if (single>=0 && single<n) {
                [exactSlope,delta,i,single,axisRow] var multiplier =
                    exactSlope(delta[i*16+single],delta[axisRow[single]*16+single]);
                [dividedBound,origin,i,multiplier,direction] var lowerLimit =
                    dividedBound(0,origin[i],multiplier,direction[i]);
                [raiseTrial,axisMin,single,axisOffset,axisMax,lowerLimit,multiplier,direction,i] raiseTrial(
                    axisMin[single,1],axisOffset[single,1],axisMax[single],lowerLimit,multiplier,direction[i]);
            }
            [entryValue,origin,i,delta,axisWidth,axisOffset] var v = entryValue(origin[i],delta[i*16,16],axisWidth,axisOffset);
            [direction,i] var side = direction[i];
            [] j = 0;
            [j,n,sign,v,side] while (j<n && sign(v)!=side) {
                [delta,axisRow,j] var width = delta[axisRow[j]*16+j];
                [delta,i,j] var span = delta[i*16+j];
                [width,span] if (width && span) {
                    [axisOffset,j] var prior = axisOffset[j];
                    [moveCoordinate,axisOffset,j,axisMin,axisMax,trialMove,v,side,span,width] var moved =
                        moveCoordinate(axisOffset,j,axisMin[j],axisMax[j],trialMove(v,side,span,width));
                    [trialResidual,v,prior,moved,span,width] v = trialResidual(v,prior,moved,span,width);
                }
                [j] j = j+1;
            }
        }
        [i] i = i+1;
    }
    // A decreasing threshold such as MAX/b can bind at the opposite
    // corner. Keep all solved affine coordinates fixed in both checks.
    [confirmEntry,n,s,hasWideAxis] if (confirmEntry(n,s,0) || (hasWideAxis && confirmEntry(n,s,1))) { [] return 1; }
    [readCount,separateIndices,n] if (readCount[0]>=2 && separateIndices(n)) {
        [confirmEntry,n,s,hasWideAxis] if (confirmEntry(n,s,0) || (hasWideAxis && confirmEntry(n,s,1))) { [] return 1; }
    }
    // A pair of lower endpoints need not attain the lower end of a
    // sum or difference. Solve for one free wide operand per recorded
    // relation. Do not feed the proposed input back to symbolic rows.
    [hasWideAxis,orderCount] var pos = hasWideAxis ? 2*orderCount[0] : 0;
    [chargeSteps,steps,pos,n] var trialCharged = chargeSteps(steps,pos*(n+1));
    [trialCharged] if (!trialCharged) { [error] error("proof-budget"); }
    [] var adjusted = 0;
    [pos] while (pos) {
        [pos] pos = pos-1;
        [boundRow,termValue,orderLeft,orderRight,orderCount,pos] var total =
            boundRow(termValue,orderLeft,orderRight,0,orderCount[0],pos);
        [formRow,total] var root = formRow[total];
        [formKind,root] if (formKind[root]=="+" || formKind[root]=="-") {
            [identity,formA,root] var left = identity[formA[root]];
            [identity,formB,root] var right = identity[formB[root]];
            [] j = 0;
            [j,n,axisRow,axisBase,axisCeil,left,right] while (j<n &&
                (axisBase[j]>=axisCeil[j] || (axisRow[j]!=left && axisRow[j]!=right))) { [j] j = j+1; }
            [j,n] if (j<n) {
                [axisRow,j,left] var first = axisRow[j]==left;
                [formKind,root,first] var mode = formKind[root]=="+" ? 0 : first ? 1 : -1;
                [lo,first,left,right] var peer = lo[first ? right : left];
                [inverseEnd,lo,total,peer,mode] var point = inverseEnd(lo[total],lo[total],peer,peer,mode,0);
                [alignTrial,axisBase,axisCeil,j,point,adjusted] adjusted = alignTrial(axisBase[j,1],axisCeil[j],point,adjusted);
            }
        }
    }
    [adjusted,confirmEntry,n,s] if (adjusted && confirmEntry(n,s,0)) { [] return 1; }

    // First carry low digits into later quotients, then reconstruct
    // dividends in reverse. Both passes use only live terms. No trial
    // value becomes a symbolic bound, even if replay succeeds.
    [termCount] var terms = termCount[0];
    [terms,termOp] while (terms && termOp[terms-1]!="/" && termOp[terms-1]!="%") { [terms] terms = terms-1; }
    [terms] if (!terms) { [] return 0; }
    [terms,n] var spanRows = terms+n;
    [chargeSteps,steps,spanRows,terms,orderCount] var paid = chargeSteps(steps,(spanRows+1)*(2*terms+3+orderCount[0]));
    [paid] if (!paid) { [error] error("proof-budget"); }
    [] var changed = 0;
    [] i = 0;
    [i,terms] while (i<terms) {
        [termTrial,i,lo,termValue] termTrial[i] = lo[termValue[i]];
        [termChain,i] termChain[i] = 0;
        [i] i = i+1;
    }
    [spanRows] var visits = 2*spanRows;
    [visits] while (visits) {
        [visits,spanRows] var carry = visits>spanRows;
        [carry,spanRows,visits] var trialPos = carry ? 2*spanRows-visits : visits-1;
        [visits] visits = visits-1;
        [trialPos,n,axisRow,termValue] var trialRow = trialPos<n ? axisRow[trialPos] : termValue[trialPos-n];
        [trialPos,n,termChain] var reverse = trialPos>=n && termChain[trialPos-n]<0;
        [trialPos,n,max,lo,trialRow,shiftTotal,axisBase,axisMin,orientTrial,termTrial,reverse] var floorValue = trialPos<n ?
            max(lo[trialRow],shiftTotal(axisBase[trialPos],axisMin[trialPos],0)) : orientTrial(termTrial[trialPos-n],reverse);
        [] var divisor = 0;
        [] var digitHead = -1;
        [] var firstDigit = -9223372036854775808;
        [] var lastDigit = 9223372036854775807;
        [trialPos,n] var childPos = trialPos<n ? 0 : trialPos-n+1;
        [childPos,terms] while (childPos<terms) {
            [termOp,childPos] var trialOp = termOp[childPos];
            [trialOp,identity,termA,childPos,trialRow] if ((trialOp=="/" || trialOp=="%") && identity[termA[childPos]]==trialRow) {
                [termB,childPos] var operand = termB[childPos];
                [trialLink,divisor,lo,operand,hi] var d = trialLink(divisor,lo[operand],hi[operand]);
                [d] if (d) {
                    [d] divisor = d;
                    [termValue,childPos] var partRow = termValue[childPos];
                    [beginDigit,termChain,childPos,termTrial,lo,partRow,hi,reverse,trialOp,d,digitHead,carry] beginDigit(
                        termChain[childPos,1],termTrial[childPos,1],lo[partRow],hi[partRow],reverse,trialOp=="/" && d<0,digitHead,carry);
                    [childPos] digitHead = childPos;
                    [orientTrial,termTrial,childPos,reverse] var endpoint = orientTrial(termTrial[childPos],reverse);
                    [trialOp] if (trialOp=="/") {
                        [max,floorValue,quotientStart,trialProduct,endpoint,d,remainderBound] floorValue =
                            max(floorValue,quotientStart(trialProduct(endpoint,d),remainderBound(d)));
                    } else {
                        [max,firstDigit,endpoint] firstDigit = max(firstDigit,endpoint);
                        [min,lastDigit,orientTrial,reverse,lo,partRow,hi] lastDigit =
                            min(lastDigit,orientTrial(reverse ? lo[partRow] : hi[partRow],reverse));
                    }
                }
            }
            [childPos] childPos = childPos+1;
        }
        [divisor] if (divisor) {
            // Intersect all remainder intervals before advancing once.
            [trialPart,floorValue,divisor] var currentDigit = trialPart(floorValue,divisor,1);
            [trialDigit,floorValue,currentDigit,firstDigit,lastDigit] var wanted =
                trialDigit(floorValue,currentDigit,firstDigit,lastDigit);
            [residueDistance,shiftTotal,wanted,currentDigit,remainderBound,divisor] var distance =
                residueDistance(shiftTotal(wanted,currentDigit,1),remainderBound(divisor));
            [orientTrial,advanceDigit,floorValue,wanted,distance,reverse] floorValue =
                orientTrial(advanceDigit(floorValue,wanted,distance),reverse);
            [digitHead] while (digitHead>=0) {
                [carryDigit,termTrial,digitHead,floorValue,lo,termB,termOp,carry,termChain,trialPos,n] digitHead =
                    carryDigit(termTrial[digitHead,1],floorValue,lo[termB[digitHead]],termOp[digitHead]=="%",carry,digitHead,
                               termChain[digitHead,1],trialPos<n ? 0 : trialPos-n+1);
            }
            [carry] if (!carry) {
                [trialPos,n] if (trialPos>=n) { [termTrial,trialPos,n,floorValue] termTrial[trialPos-n] = floorValue; }
                else {
                    [setTrial,axisBase,trialPos,axisOffset,lo,trialRow,hi,floorValue,changed] changed =
                        setTrial(axisBase[trialPos,1],axisOffset[trialPos,1],lo[trialRow],hi[trialRow],floorValue,changed);
                }
            }
        }
    }
    // A parameter equated to a digit needs the selected value, which
    // can differ from the low end of its interval after a carry.
    [orderCount] var peerEdge = orderCount[0];
    // A sibling may have raised the common dividend after reconstruction.
    // Refresh descendants once in parent order before copying to parameters.
    [] i = 0;
    [peerEdge,i,terms] while (peerEdge && i<terms) {
        [termChain,i] var parent = termChain[i];
        [parent] if (parent>0) {
            [termTrial,i,trialPart,parent,lo,termB,termOp] termTrial[i] =
                trialPart(termTrial[parent-1],lo[termB[i]],termOp[i]=="%");
        }
        [i] i = i+1;
    }
    [peerEdge] while (peerEdge) {
        [orderLeft,peerEdge] var leftPeer = orderLeft[peerEdge];
        [leftPeer,orderDir,peerEdge] if (leftPeer && !orderDir[peerEdge]) {
            [orderRight,peerEdge] var rightPeer = orderRight[peerEdge];
            [terms] var t = terms;
            [t,termValue,leftPeer,rightPeer] while (t && termValue[t-1]!=leftPeer && termValue[t-1]!=rightPeer) { [t] t = t-1; }
            [t,termOp] if (t && (termOp[t-1]=="/" || termOp[t-1]=="%")) {
                [termValue,t,leftPeer,rightPeer] var otherRow = termValue[t-1]==leftPeer ? rightPeer : leftPeer;
                [] j = 0;
                [j,n,axisRow,otherRow] while (j<n && axisRow[j]!=otherRow) { [j] j = j+1; }
                [j,n] if (j<n) {
                    [setTrial,axisBase,j,axisOffset,lo,otherRow,hi,termTrial,t,changed] changed =
                        setTrial(axisBase[j,1],axisOffset[j,1],lo[otherRow],hi[otherRow],termTrial[t-1],changed);
                }
            }
        }
        [peerEdge] peerEdge = peerEdge-1;
    }
    [changed,confirmEntry,n,s] return changed && confirmEntry(n,s,0);
}
