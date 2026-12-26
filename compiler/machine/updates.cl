// Check distinctness before matching. Look for an already known match
// first to avoid unnecessary path splits for writes in reverse order.
buffer updateHead[8];
unverified proc proveUpdate(s) uses [mEventGuard,mEventId,currentFn,pre,lo,symbolic,intentName,parameterRow,matchCell,updateSize,updateCount,updateHead,lastStore,finishWrites,remainingWrites,issue,intentLine,parameter,applyUpdate,updateParam,updateIndex,updateValue,compareReads,plannedKey,loc,updatePosition,storeIndex,storeStep,historyFirst,stores,plannedValue] {
    [updateSize,s] if (!updateSize[s]) { [] return 0; }
    // Return expressions, including calls with writes, have completed.
    // Re-evaluate the invariant on this path's live stores, before
    // restoring the entry snapshot for updates and ensures.
    [mEventGuard,currentFn,mEventId,pre,s] var guard = mEventGuard(currentFn[0],mEventId[0],pre[s],2);
    [guard,lo,symbolic] if (guard && !lo[symbolic(guard,0,0)]) {
        [issue,intentLine,s,intentName] issue(intentLine[s],"event-invariant",intentName[s]);
    }
    // Restore every parameter before evaluating any entry expression.
    [s] var start = s*8;
    [finishWrites,lastStore,parameterRow,start,updateHead,remainingWrites,updateCount] var missing =
        finishWrites(lastStore[parameterRow(start),8],updateHead,remainingWrites[0,8],updateCount[start,8],start);
    [missing] if (missing) {
        [issue,intentLine,s,parameter,missing] issue(intentLine[s],"update-required",parameter[missing]);
    }
    [applyUpdate,s] applyUpdate(0,s,0);
    // Check all pairs before matching any store. Distinct keys and
    // exact write counts make the final matching a bijection.
    [] var pass = 1;
    [pass,updateSize,s] while (pass<2*updateSize[s]) {
        [updatePosition,pass,updateSize,s] var k = updatePosition(pass,updateSize[s]);
        [s,k] var u = s*16+k;
        [updateParam,u] var p = updateParam[u];
        [updateIndex,u] var a = updateIndex[u];
        [loc,a] var at = loc[a];
        [pass,updateSize,s] if (pass<updateSize[s]) {
            [] var h = 0;
            [h,k] while (h<k) {
                [updateParam,s,h,p,matchCell,plannedKey,k,at,a,compareReads] if (updateParam[s*16+h]==p &&
                    matchCell(plannedKey[k],plannedKey[h],at) &&
                    !compareReads(plannedKey[k],plannedKey[h],"!=",at,a,0)) {
                    [issue,at,parameter,p] issue(at,"update-overlap",parameter[p]);
                }
                [h] h = h+1;
            }
        } else {
            [updateValue,u] var b = updateValue[u];
            // Prefer an established equality. Only restart with branch
            // splitting after every row in the saved history missed.
            [updateHead,p,start] var id = updateHead[p-start];
            [id] while (id>0) {
                [stores,storeIndex,id] var entry = stores[storeIndex(id)];
                [storeStep,id,updateHead,p,start,entry,matchCell,historyFirst,plannedKey,k,at,a,compareReads]
                    id = storeStep(id,updateHead[p-start],entry,
                        id>32768 ? matchCell(historyFirst(entry),plannedKey[k],at) :
                        compareReads(historyFirst(entry),plannedKey[k],"==",at,a,0));
            }
            [id] if (!id) { [issue,at,parameter,p] issue(at,"update-index",parameter[p]); }
            [compareReads,id,plannedValue,k,loc,b] if (!compareReads(-id,plannedValue[k],"==",loc[b],b,0)) {
                [issue,loc,b,parameter,p] issue(loc[b],"update-value",parameter[p]);
            }
        }
        [pass] pass = pass+1;
    }
    [] return 0;
}
