unverified proc resolve() uses [parameterRow,ownedText,stTop,statementAfter,markStatement,after,action,splitSlot,split,localIndex,local,nameSlots,indexLocal,declSlot,viewSlot,extent,bindUpdate,currentFn,checkUnits,body,bindFlow,arity,fnLine,fnName,link,nf,spec,pre,bindName,issue,intentLine,mentions,height,post,visit,nodeCount,wave,nodeLine,nodeName,has,uses,sortFn] {
    [link] link();
    // Later statements already know the first live sibling in their block.
    [stTop] var point = stTop[0];
    [point] while (point) {
        [markStatement,statementAfter,point,after,action] markStatement(
            statementAfter[point,1],point,after[point],statementAfter[after[point]],action[point],"assert","seal","release");
        [point] point = point-1;
    }
    [] var f = 1;
    [f,nf] while (f<=nf[0]) {
        [currentFn,f] currentFn[0] = f;
        [spec,f] var s = spec[f];
        // Install every let before binding forward references. No prior
        // function's array descriptor may survive a scalar parameter.
        [] var j = 0;
        [j,arity,f,nodeCount] while (j<arity[f]+nodeCount[f]-1) {
            [local,f,j] var key = local[f*64+j];
            [indexLocal,nameSlots,key,j] indexLocal(nameSlots[key/2,1],key,j);
            [j,arity,f] if (j<arity[f]) {
                [parameterRow,declSlot,j,viewSlot,s,extent] declSlot[j] = viewSlot(s,j,extent[parameterRow(s*8+j)]);
            }
            [j] j = j+1;
        }
        // The proof and its dependency report refer to the same parameter.
        [split,f] if (split[f]) {
            [splitSlot,f,localIndex,local,arity,split,nameSlots] splitSlot[f] = localIndex(local[f*64,64],arity[f],split[f],nameSlots[split[f]/2]);
        }
        [pre,s,bindName,f] if (pre[s] && !bindName(pre[s],f,0,0)) { [issue,intentLine,s] issue(intentLine[s],"type","requires"); }
        [bindUpdate,f,s] bindUpdate(f,s);
        [bindName,post,s,f,mentions,height] if (!bindName(post[s],f,-1,0) || !mentions(height[post[s]])) { [issue,intentLine,s] issue(intentLine[s],"contract","ensures"); }
        [body,f] if (body[f]) {
            [bindFlow,f,body,arity] if (!bindFlow(f,body[f],arity[f],0,0,0)) { [issue,fnLine,f,fnName] issue(fnLine[f],"missing-return",fnName[f]); }
        } else {
            [visit,f,nodeCount] visit(f,f*32+nodeCount[f]-1,0);
            [] var i = 0;
            [i,nodeCount,f] while (i<nodeCount[f]) {
                [f,i] var n = f*32+i;
                [wave,n] if (!wave[n]) { [issue,nodeLine,n,nodeName] issue(nodeLine[n],"dead-node",nodeName[n]); }
                [i] i = i+1;
            }
        }
        [has,uses,s,intentLine] has(uses[s],0,intentLine[s],0,1);
        [checkUnits,f,s] checkUnits(f,s);
        [ownedText,f] if (ownedText[f]) { [ownedText] ownedText[0] = 1; }
        [f] f = f+1;
    }
    [currentFn] currentFn[0] = 0;
    [] f = 1;
    [f,nf] while (f<=nf[0]) { [sortFn,f] sortFn(f); [f] f = f+1; }
    [] return 0;
}
