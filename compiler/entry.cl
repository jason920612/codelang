// Before a proof can certify an implementation, its entry domain must
// contain at least one actual input. A reference to an array consumes no
// coordinate. Each fresh cell read by the guard may introduce one.
// Negative sources encode scalar parameters. Positive sources are reads.
buffer collecting[1];
buffer axisRow[16];
buffer axisSource[16];
buffer axisKey[16];
buffer axisBase[16];
buffer axisCeil[16];
buffer axisSample[16];
buffer chosenCell[1024];

// Evaluate just the guard with concrete arguments, using the interpreter's
// operand order and integer semantics. No path facts or symbolic reads are
// consulted. All reads of the same concrete address use the first value,
// including when two symbolic indices turn out to coincide.
// A trial can follow a short-circuit arm not yet checked symbolically.
// Return success separately from the computed value. Discard an invalid
// trial and let the symbolic pass diagnose the offending source expression.
unverified proc evaluateGuard(e) uses [byte,spanFits,env,argumentSlot,slot,joinedSize,len,chargeSteps,steps,error,op,nextOperand,count,evaluateGuard,child,evalValue,sampleCell,sampleAddress,firstSample,sampleAxis,target,extent,chosenCell,axes,axisSource,axisSample,varLo,varHi,applyValue,activeWidth,additionFits,subtractionFits,productFits,divisionSafety] {
    [chargeSteps,steps] var charged = chargeSteps(steps,1);
    [charged] if (!charged) { [error] error("proof-budget"); }
    [op,e] var k = op[e];
    [k] if (k=="call") { [error] error("contract"); }
    [] var resumeAt = 0;
    [] var more = 1;
    [more] while (more) {
        [resumeAt,evalValue,child,e] var firstTrue = resumeAt && evalValue[child[e*8]]!=0;
        [k,firstTrue] var stop = (k=="&&" && !firstTrue) || (k=="||" && firstTrue);
        [nextOperand,count,e,resumeAt,k,firstTrue,stop] var pos = nextOperand(count[e],resumeAt,k=="?:",firstTrue,stop);
        [pos] if (pos<0) { [] more = 0; }
        else {
            [evaluateGuard,child,e,pos] if (!evaluateGuard(child[e*8+pos])) { [] return 0; }
            [pos] resumeAt = pos+1;
        }
    }
    [k,spanFits,evalValue,child,e,len,env,argumentSlot,slot] if (k=="span" &&
        !spanFits(evalValue[child[e*8]],evalValue[child[e*8+1]],len(env[argumentSlot(64,slot[e])]))) { [] return 0; }
    [k] if (k=="at") {
        [target,e] var d = target[e];
        [evalValue,child,e] var index = evalValue[child[e*8]];
        [env,argumentSlot,slot,e] var base = env[argumentSlot(64,slot[e])];
        [sampleAddress,base,extent,d,index] var address = sampleAddress(base,extent[d],index);
        [address] if (address== -2) {
            [evalValue,e,byte,base,index] evalValue[e] = byte(base,index);
            [evalValue,e] return evalValue[e]!=0;
        }
        [address] if (address<0) { [] return 0; }
        [chosenCell,address] var earlier = chosenCell[address];
        [sampleAxis,firstSample,axisSource,e,axes] var axis = sampleAxis(firstSample(axisSource,e),axes[0]);
        [sampleCell,chosenCell,address,evalValue,e,axisSample,axis,varLo,d,varHi,earlier] return
            sampleCell(chosenCell[address,1],evalValue[e,1],axisSample,axis,varLo[d],varHi[d],e,earlier ? evalValue[earlier] : 0);
    }
    [k,subtractionFits,evalValue,child,e] if (k=="neg" && !subtractionFits(0,evalValue[child[e*8]])) { [] return 0; }
    [k] if (k=="+" || k=="-" || k=="*" || k=="/" || k=="%") {
        [evalValue,child,e] var x = evalValue[child[e*8]];
        [evalValue,child,e] var y = evalValue[child[e*8+1]];
        [k,slot,e,joinedSize,len,x,y] if (k=="+" && slot[e]==3 && joinedSize(len(x),len(y))<0) { [] return 0; }
        [k,additionFits,subtractionFits,productFits,divisionSafety,x,y,activeWidth] if (
            k=="+" && !additionFits(x,y) || k=="-" && !subtractionFits(x,y) ||
            k=="*" && !productFits(x,y) || (k=="/" || k=="%") && divisionSafety(x,x,y,y,0,activeWidth[0])<0) {
            [] return 0;
        }
    }
    [applyValue,e] var value = applyValue(e,64);
    [activeWidth,value] if (!activeWidth[0] && (value< -2147483648 || value>2147483647)) { [] return 0; }
    [evalValue,e,value] evalValue[e] = value;
    [] return 1;
}
unverified proc confirmEntry(n,s,useUpper) uses [parameterRow,spanPosition,formKind,formA,formB,spanText,choosePrefix,max,termCount,termOp,knownOrder,termA,axisRow,termB,termValue,lo,hi,byte,printableOffset,paramUnit,strings,textBytes,part,len,joinText,assembleText,min,argumentSlot,reserveCells,inputs,extent,env,chosenCell,axisSample,axisBase,axisCeil,axisOffset,axisSource,low,high,evaluateGuard,pre,evalValue] {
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
                [sample] var candidate = (sample-1)%131072+1;
                [position,candidate,strings,len,width] if (position<0 && candidate<=strings[1] && len(candidate)==width) {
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
                            [lo,operand,hi] if (lo[operand]>0 && lo[operand]==hi[operand]) {
                                [lo,operand] var id = (lo[operand]-1)%131072+1;
                                [id,strings,len,textBytes,lo,operand] if (id<=strings[1] && len(id)==textBytes(lo[operand])) {
                                    [choosePrefix,best,id,strict,knownOrder,orderRow,termValue,q] var pick =
                                        choosePrefix(best,id,strict,knownOrder(orderRow,termValue[q],0));
                                    [pick] if (pick) {
                                        [id] best = id;
                                        [pick] strict = pick==2;
                                    }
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
                            [lo,cell,hi,formKind,indexRow] if (lo[cell]>0 && lo[cell]==hi[cell] && formKind[indexRow]=="ends") {
                                [lo,cell] var id = (lo[cell]-1)%131072+1;
                                [id,strings,len,textBytes,lo,cell] if (id<=strings[1] && len(id)==textBytes(lo[cell])) {
                                    [formA,indexRow] var beginRow = formA[indexRow];
                                    [formB,indexRow] var endRow = formB[indexRow];
                                    [spanPosition,lo,hi,beginRow,endRow,width,len,id] index =
                                        spanPosition(lo[beginRow],hi[beginRow],lo[endRow],hi[endRow],width,len(id));
                                    [index] if (index>=0) { [id] patch = id; }
                                }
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
// A proposed value and a traversal direction for each live expression.
buffer termTrial[96];
buffer termFlip[96];
// k = +1 or -1 keeps the single-coordinate sum/difference shortcut.
// If neither eliminates enough terms, k = 0 keeps both original rows.
// All offsets refer to the same lower corner, even for negative inputs.
unverified proc pinEquations(a,b,k,n) uses [chargeSteps,steps,error,origin,delta,axisMin,axisMax,axisRow,axisOffset,witnessProduct,witnessDifference,witnessOffset,pinCoordinate] {
    [chargeSteps,steps,n] var charged = chargeSteps(steps,n+1);
    [charged] if (!charged) { [error] error("proof-budget"); }
    [origin,a,k,b] var u = origin[a]+k*origin[b];
    [origin,b] var v = origin[b];
    [] var x = -1;
    [] var y = -1;
    [] var ax = 0;
    [] var ay = 0;
    [] var bx = 0;
    [] var by = 0;
    [] var j = 0;
    [j,n] while (j<n) {
        [delta,a,j,k,b] var left = delta[a*16+j]+k*delta[b*16+j];
        [k,delta,b,j] var right = k ? 0 : delta[b*16+j];
        [left,right] if (left || right) {
            [delta,axisRow,j] var width = delta[axisRow[j]*16+j];
            [width,left,right] if (width<=0 || left%width || right%width) { [] return 0; }
            [left,width] left = left/width;
            [right,width] right = right/width;
            [axisMin,j,axisMax] if (axisMin[j]==axisMax[j]) {
                [u,left,axisMin,j] u = u+left*axisMin[j];
                [v,right,axisMin,j] v = v+right*axisMin[j];
            } else {
                [x] if (x<0) {
                    [j] x = j;
                    [left] ax = left;
                    [right] bx = right;
                } else {
                    // A negative result requests simultaneous elimination.
                    [k] if (k) { [] return -1; }
                    [y] if (y>=0) { [] return 0; }
                    [j] y = j;
                    [left] ay = left;
                    [right] by = right;
                }
            }
        }
        [j] j = j+1;
    }
    [x] if (x<0) { [] return 0; }
    [ax] var divisor = ax;
    [u] var xNumerator = -u;
    [] var yNumerator = 0;
    [k] if (!k) {
        [y] if (y<0) { [] return 0; }
        // ax*X + ay*Y + u = 0, bx*X + by*Y + v = 0.
        [witnessDifference,witnessProduct,ax,by,ay,bx] divisor =
            witnessDifference(witnessProduct(ax,by),witnessProduct(ay,bx));
        [witnessDifference,witnessProduct,ay,v,by,u] xNumerator =
            witnessDifference(witnessProduct(ay,v),witnessProduct(by,u));
        [witnessDifference,witnessProduct,bx,u,ax,v] yNumerator =
            witnessDifference(witnessProduct(bx,u),witnessProduct(ax,v));
    }
    [witnessOffset,xNumerator,divisor] var first = witnessOffset(xNumerator,divisor);
    [first,axisMin,x,axisMax] if (first<axisMin[x] || first>axisMax[x]) { [] return 0; }
    [y] if (y>=0) {
        [witnessOffset,yNumerator,divisor] var second = witnessOffset(yNumerator,divisor);
        [second,axisMin,y,axisMax] if (second<axisMin[y] || second>axisMax[y]) { [] return 0; }
        [pinCoordinate,axisMin,y,axisMax,axisOffset,second] pinCoordinate(axisMin[y,1],axisMax[y,1],axisOffset[y,1],second);
    }
    [pinCoordinate,axisMin,x,axisMax,axisOffset,first] pinCoordinate(axisMin[x,1],axisMax[x,1],axisOffset[x,1],first);
    [] return 1;
}
// Distinct candidate values of one array cannot occupy the same cell.
// Along one free affine coordinate, two different index slopes coincide
// at most once. With 16 coordinates there are at most 120 excluded points.
// Project these points once per coordinate. Never enumerate the input range.
// This only proposes another witness, never a premise for the body.
buffer excluded[121];
buffer projected[16];
unverified proc separateIndices(n) uses [excludeOffset,axisWidth,origin,affineFact,facts,choiceKind,direction,axisRow,axisMin,axisMax,axisOffset,chargeSteps,steps,error,axisKey,opaque,projected,entryValue,excluded,axisSample,target,axisSource,delta] {
    [] var changed = 0;
    [] var j = 0;
    [j,n] while (j<n) {
        [delta,axisRow,j] var width = delta[axisRow[j]*16+j];
        // Changing a coordinate in an established equality on its own
        // would break that equality. Prefer an independent index.
        [facts] var linked = facts[0];
        [linked] while (linked) {
            [affineFact,choiceKind,linked,direction,delta,j] if (affineFact(choiceKind[linked]) && !direction[linked] && delta[linked*16+j]) { [] width = 0; }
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
unverified proc entryWitness(n,s) uses [trialLink,raiseTrial,exactSlope,dividedBound,orderDir,setTrial,termTrial,termCount,termOp,termA,termB,remainderBound,termFlip,orientTrial,trialProduct,trialDigit,advanceDigit,trialPart,beginDigit,quotientStart,residueDistance,shiftTotal,max,alignTrial,inverseEnd,boundRow,termValue,orderLeft,orderRight,orderCount,formRow,formKind,formA,formB,identity,trialAxis,axisWidth,affineFact,separateIndices,readCount,axisCeil,pinEquations,axisMin,axisMax,axisRow,refine,copyVal,origin,intentLine,lo,hi,axisOffset,facts,chargeSteps,steps,error,entryValue,direction,sign,delta,abs,moveCoordinate,choiceKind,axisBase,confirmEntry] {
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
        [affineFact,choiceKind,a,direction] if (affineFact(choiceKind[a]) && !direction[a]) {
            [a] var b = a+1;
            [b,facts] while (b<=facts[0]) {
                [affineFact,choiceKind,b,direction] if (affineFact(choiceKind[b]) && !direction[b]) {
                    [pinEquations,a,b,n] var plus = pinEquations(a,b,1,n);
                    [pinEquations,a,b,n] var minus = pinEquations(a,b,-1,n);
                    [plus,minus] if (plus<0 && minus<0) {
                        [pinEquations,a,b,n] pinEquations(a,b,0,n);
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
                    [span,width] var slope = span/width;
                    [axisOffset,j] var prior = axisOffset[j];
                    // Leave an integral residual for the next axis on equality.
                    [abs,side,v,slope] var move = (abs(side-v)+(side ? abs(slope)-1 : 0))/abs(slope);
                    [sign,side,v,slope] if (sign(side-v)!=sign(slope)) { [move] move = -move; }
                    [moveCoordinate,axisOffset,j,axisMin,axisMax,move] var moved = moveCoordinate(axisOffset,j,axisMin[j],axisMax[j],move);
                    [v,moved,prior,slope] v = v+(moved-prior)*slope;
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
                [alignTrial,axisBase,axisCeil,j,point,adjusted] var moved = alignTrial(axisBase[j,1],axisCeil[j],point,adjusted);
                [moved] adjusted = moved;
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
        [termFlip,i] termFlip[i] = 0;
        [i] i = i+1;
    }
    [spanRows] var visits = 2*spanRows;
    [visits] while (visits) {
        [visits,spanRows] var carry = visits>spanRows;
        [carry,spanRows,visits] var trialPos = carry ? 2*spanRows-visits : visits-1;
        [visits] visits = visits-1;
        [trialPos,n,axisRow,termValue] var trialRow = trialPos<n ? axisRow[trialPos] : termValue[trialPos-n];
        [trialPos,n,termFlip] var reverse = trialPos>=n && termFlip[trialPos-n];
        [trialPos,n,max,lo,trialRow,shiftTotal,axisBase,axisMin,orientTrial,termTrial,reverse] var floorValue = trialPos<n ?
            max(lo[trialRow],shiftTotal(axisBase[trialPos],axisMin[trialPos],0)) : orientTrial(termTrial[trialPos-n],reverse);
        [] var divisor = 0;
        [] var quotientPos = -1;
        [] var residue = -1;
        [trialPos,n] var childPos = trialPos<n ? 0 : trialPos-n+1;
        [childPos,terms] while (childPos<terms) {
            [termOp,childPos] var trialOp = termOp[childPos];
            [trialOp,identity,termA,childPos,trialRow] if ((trialOp=="/" || trialOp=="%") && identity[termA[childPos]]==trialRow) {
                [termB,childPos] var operand = termB[childPos];
                [trialOp] var isQuotient = trialOp=="/";
                [trialLink,divisor,isQuotient,quotientPos,residue,lo,operand,hi] if (trialLink(
                        divisor,isQuotient ? quotientPos : residue,lo[operand],hi[operand])) {
                    [divisor] if (!divisor) { [lo,operand] divisor = lo[operand]; }
                    [isQuotient] if (isQuotient) { [childPos] quotientPos = childPos; }
                    else { [childPos] residue = childPos; }
                }
            }
            [childPos] childPos = childPos+1;
        }
        [divisor] if (divisor) {
            [remainderBound,divisor] var maxDigit = remainderBound(divisor);
            [quotientPos] if (quotientPos>=0) {
                [lo,termB,quotientPos] divisor = lo[termB[quotientPos]];
                [carry] if (carry) {
                    [termValue,quotientPos] var qRow = termValue[quotientPos];
                    [beginDigit,termFlip,quotientPos,termTrial,lo,qRow,hi,reverse,divisor] beginDigit(
                        termFlip[quotientPos,1],termTrial[quotientPos,1],lo[qRow],hi[qRow],reverse,divisor<0);
                }
                [orientTrial,termTrial,quotientPos,reverse] var q = orientTrial(termTrial[quotientPos],reverse);
                [max,floorValue,quotientStart,trialProduct,q,divisor,maxDigit] floorValue =
                    max(floorValue,quotientStart(trialProduct(q,divisor),maxDigit));
            }
            [residue] if (residue>=0) {
                [termValue,residue] var rRow = termValue[residue];
                [carry] if (carry) {
                    [beginDigit,termFlip,residue,termTrial,lo,rRow,hi,reverse] beginDigit(
                        termFlip[residue,1],termTrial[residue,1],lo[rRow],hi[rRow],reverse,0);
                }
                [orientTrial,termTrial,residue,reverse] var firstDigit = orientTrial(termTrial[residue],reverse);
                [orientTrial,reverse,lo,rRow,hi] var lastDigit = orientTrial(reverse ? lo[rRow] : hi[rRow],reverse);
                [trialPart,floorValue,divisor] var currentDigit = trialPart(floorValue,divisor,1);
                [trialDigit,floorValue,currentDigit,firstDigit,lastDigit] var wanted =
                    trialDigit(floorValue,currentDigit,firstDigit,lastDigit);
                [residueDistance,shiftTotal,wanted,currentDigit,maxDigit] var distance =
                    residueDistance(shiftTotal(wanted,currentDigit,1),maxDigit);
                [advanceDigit,floorValue,wanted,distance] floorValue = advanceDigit(floorValue,wanted,distance);
            }
            [orientTrial,floorValue,reverse] floorValue = orientTrial(floorValue,reverse);
            [carry,residue] if (!carry && residue>=0) {
                [termTrial,residue,trialPart,floorValue,divisor] termTrial[residue] = trialPart(floorValue,divisor,1);
            }
            [quotientPos] if (quotientPos>=0) {
                [termTrial,quotientPos,trialPart,floorValue,divisor] termTrial[quotientPos] = trialPart(floorValue,divisor,0);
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
