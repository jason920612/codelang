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
            [containsRow,pendingArms,amount,targetRow] if (containsRow(pendingArms,amount,targetRow)) { [interval] return interval(1,0,2); }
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
                    [containsRow,pendingArms,amount,candidate] matched = containsRow(pendingArms,amount,candidate);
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
