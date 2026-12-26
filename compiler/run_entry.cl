unverified proc runPure(f,argc) uses [parameterRow,paramUnit,outUnit,len,entryCell,entryEnd,argumentSlot,spec,entryOffset,arity,extent,env,number,arg,lower,upper,issue,fnLine,parameter,entryMemory,entrySlot,steps,num,invoke,put,updateCount] {
    [spec,f] var s = spec[f];
    [parameterRow,argc,entryOffset,arity,f,extent,s] if (argc!=entryOffset(4,arity[f],extent[parameterRow(s*8),8])) { [] return 2; }
    [] var j = 0;
    // Entry arrays occupy the region after all 1024 local frames.
    [] var base = 1048576;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [parameterRow,extent,p] var width = extent[parameterRow(p)];
        [parameterRow,entryOffset,j,extent,s] var offset = entryOffset(4,j,extent[parameterRow(s*8),8]);
        [width] if (width) {
            [env,argumentSlot,j,base] env[argumentSlot(0,j)] = base;
            [] var idx = 0;
            [idx,width] while (idx<width) {
                [number,arg,offset,idx] var x = number(arg(offset+idx));
                [x,lower,p,upper] if (x<lower[p] || x>upper[p]) { [issue,fnLine,f,parameter,p] issue(fnLine[f],"argument-range",parameter[p]); }
                [entryCell,base,width,idx] var address = entryCell(base,width,idx);
                [entryMemory,entrySlot,address,x] entryMemory[entrySlot(address)] = x;
                [idx] idx = idx+1;
            }
            [entryEnd,base,width] base = entryEnd(base,width);
        } else {
            [paramUnit,p] if (paramUnit[p]=="$string") {
                [arg,offset] var inputText = arg(offset);
                [len,inputText] if (len(inputText)>4096) { [issue,fnLine,f,parameter,p] issue(fnLine[f],"string-length",parameter[p]); }
                [env,argumentSlot,j,inputText] env[argumentSlot(0,j)] = inputText;
            } else { [env,argumentSlot,j,number,arg,offset] env[argumentSlot(0,j)] = number(arg(offset)); }
        }
        [j] j = j+1;
    }
    [steps] steps[0] = 0;
    [invoke,f] var answer = invoke(f);
    [outUnit,s] if (outUnit[s]=="$string") { [put,answer] put(answer); }
    else { [num,answer] num(answer); }
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [updateCount,p] if (updateCount[p]) {
            [env,argumentSlot,j] base = env[argumentSlot(0,j)];
            [parameterRow,extent,p] var width = extent[parameterRow(p)];
            [] var idx = 0;
            [idx,width] while (idx<width) {
                [entryCell,base,width,idx] var current = entryCell(base,width,idx);
                [put] put(" "); [num,entryMemory,entrySlot,current] num(entryMemory[entrySlot(current)]);
                [idx] idx = idx+1;
            }
        }
        [j] j = j+1;
    }
    [put] return put("\n");
}
