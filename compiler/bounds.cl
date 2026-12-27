// Intent contracts and pure dataflow nodes. Intent and implementation
// names resolve after parsing, so either order is legal.
buffer ns[1];
buffer wide[1025];
buffer intentName[1025];
buffer intentLine[1025];
buffer impl[1025];
buffer spec[1025];
buffer contract[1025];
buffer exempt[1025];
buffer inputs[1025];
buffer parameter[8200];
buffer lower[8200];
buffer upper[8200];
buffer outLo[1025];
buffer outHi[1025];
buffer pre[1025];
buffer post[1025];
buffer multiResult[1025];
buffer nodeCount[1025];
buffer nodeName[32800];
buffer nodeLine[32800];
buffer nodeExpr[32800];
buffer nodeDeps[32800];
buffer split[1025];
buffer splitSlot[1025];
buffer cut[1025];
buffer splitLine[1025];
buffer preLine[1025];
buffer postLine[1025];
buffer nodeIdLine[32800];

// The caller supplies an opening brace, a comma or zero when the
// separator has already been consumed to inspect an optional key.
unverified proc field(key,lead) uses [readWord,issue,row,need,currentToken] {
    [lead] if (lead) { [need,lead] need(lead); }
    [readWord,key,need,issue,row,currentToken] return readWord(-1)==key ?
        need(":") : issue(row(currentToken),"expected-field",key);
}
buffer intentIndex[65536];
