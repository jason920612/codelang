// The context graph and C sections visit the same nodes in source order.
// The dependency checker places the final result in the last wave.
unverified proc emitWaves(f,cOutput) uses [nodeUnit,nodeCount,put,num,arity,wave,showExpr,nodeExpr,nodeName,quote] {
    [f] var first = f*32;
    [first,nodeCount,f] var limit = first+nodeCount[f];
    [cOutput] if (!cOutput) { [put] put(",\"waves\":["); }
    [] var level = 1;
    [level,wave,limit] while (level<=wave[limit-1]) {
        [] var width = 0;
        [first] var i = first;
        [cOutput] if (cOutput) {
            [i,limit] while (i<limit) {
                [wave,i,level] if (wave[i]==level) { [width] width = width+1; }
                [i] i = i+1;
            }
            [width] if (width>1) {
                [put] put("#ifdef _OPENMP\n#pragma omp parallel sections num_threads("); [num,width] num(width);
                [put] put(")\n#endif\n    {\n");
            }
            [first] i = first;
        } else { [put,level] put(level>1 ? "],[" : "["); }
        [] var found = 0;
        [i,limit] while (i<limit) {
            [wave,i,level] if (wave[i]==level) {
                [cOutput] if (cOutput) {
                    [width] if (width>1) { [put] put("#ifdef _OPENMP\n#pragma omp section\n#endif\n"); }
                    [nodeUnit,i] var owned = nodeUnit[i]=="$string";
                    [put,owned] put(owned ? "    { s" : "    { v"); [num,arity,f,i,first] num(arity[f]+i-first); [put] put(" = ");
                    [showExpr,nodeExpr,i,owned] showExpr(nodeExpr[i],owned ? 3 : 2); [put] put("; }\n");
                } else {
                    [found] if (found) { [put] put(","); }
                    [quote,nodeName,i] quote(nodeName[i]);
                    [] found = 1;
                }
            }
            [i] i = i+1;
        }
        [width] if (width>1) { [put] put("    }\n"); }
        [level] level = level+1;
    }
    [cOutput,put] return cOutput ? 0 : put("]]");
}
