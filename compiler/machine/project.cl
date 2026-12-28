// 0 rejects all record forms, 1 allows only field references,
// 2 also admits parameter groups and whole-record projections.
intent RecordPlace(phase:0..3, previous:string) -> 0..2 {
    uses [];
    ensures result==(phase==3 ? (previous=="(" || previous=="," ? 2 : 1) :
        phase==2 && (previous=="(" || previous=="," || previous=="[") ? 1 : 0);
}
fn mRecordPlace implements RecordPlace {
    return [phase,previous] = phase==3 ? (previous=="(" || previous=="," ? 2 : 1) :
        phase==2 && (previous=="(" || previous=="," || previous=="[") ? 1 : 0;
}

// Scope 1 starts the intent's input list. Scope 2 selects the same
// intent for an implementation, including an implementation with 'on'.
intent RecordHeader(phase:0..3, first:0..1, previous:string, kind:0..7,
                    spelling:string, following:string) -> 0..2 {
    uses [];
    ensures result==(phase!=3 || kind!=1 ? 0 :
        (first==1 || previous=="}") && spelling=="intent" ? 1 :
        previous=="implements" && (following=="{" || following=="on") ? 2 : 0);
}
fn mRecordHeader implements RecordHeader {
    return [phase,kind,first,previous,spelling,following] = phase!=3 || kind!=1 ? 0 :
        (first==1 || previous=="}") && spelling=="intent" ? 1 :
        previous=="implements" && (following=="{" || following=="on") ? 2 : 0;
}

intent RecordInputs(active:0..1, header:0..2, spelling:string) -> 0..1 {
    uses [];
    ensures result==(spelling==")" ? 0 : header==1 ? 1 : active);
}
fn mRecordInputs implements RecordInputs {
    return [spelling,header,active] = spelling==")" ? 0 : header==1 ? 1 : active;
}

// Reserve a scalar formal even if a later record has the same name.
intent RecordFormal(form:0..3, active:0..1, permit:0..2, kind:0..7) -> 0..4 {
    uses [];
    ensures result==(form==0 && active==1 && kind==1 && permit==2 ? 4 : form);
}
fn mRecordFormal implements RecordFormal {
    return [form,active,kind,permit] = form==0 && active==1 && kind==1 && permit==2 ? 4 : form;
}

intent RecordClause(active:0..1, previous:string, kind:0..7, spelling:string) -> 0..1 {
    uses [];
    ensures result==(kind==4 && spelling==";" ? 0 :
        previous==";" && kind==1 && (spelling=="ensures" || spelling=="allows") ? 1 : active);
}
fn mRecordClause implements RecordClause {
    return [kind,spelling,previous,active] = kind==4 && spelling==";" ? 0 :
        previous==";" && kind==1 && (spelling=="ensures" || spelling=="allows") ? 1 : active;
}

// Checked declarations never use the raw suffix. After the pure
// prefix has been verified, extra procedure labels may occupy the gap
// below the first boundary stub (67001). Buffer IDs start at 71001.
intent ProcedureLimit(checkedCount:0..1408) -> 1024..1408 {
    uses [];
    ensures result==(checkedCount<384 ? checkedCount+1024 : 1408) &&
        result-checkedCount<=1024 && 65536+result<67001 &&
        result*64+63<90176 && result*8+7<11272;
}
fn mProcedureLimit implements ProcedureLimit {
    return [checkedCount] = checkedCount>=384 ? 1408 : checkedCount+1024;
}

// Recognize a closing brace (1) or an `effects` clause header after `;` (2).
intent EffectToken<i64>(word:524288..67658620665855, prev:524288..67658620665855,
        semi:1..65535, kw:1..65535, close:1..65535) -> 0..2 {
    uses [TokenKind,TokenText];
    ensures result==((word/65536)%8==4 && word%65536==close ? 1 :
        (word/65536)%8==1 && word%65536==kw && (prev/65536)%8==4 && prev%65536==semi ? 2 : 0);
}
proc mEffectToken implements EffectToken {
    [tokenKind,word,tokenText,close] if (tokenKind(word)==4 && tokenText(word)==close) { [] return 1; }
    [tokenKind,word,tokenText,kw,prev,semi] return tokenKind(word)==1 && tokenText(word)==kw &&
        tokenKind(prev)==4 && tokenText(prev)==semi ? 2 : 0;
}

// Zero one fixed 16-cell slice in a single statement.
intent ClearRow16<i64>(cells[16]:-9223372036854775808..9223372036854775807) -> 0..0 {
    uses [];
    updates cells[0]=0; updates cells[1]=0; updates cells[2]=0; updates cells[3]=0;
    updates cells[4]=0; updates cells[5]=0; updates cells[6]=0; updates cells[7]=0;
    updates cells[8]=0; updates cells[9]=0; updates cells[10]=0; updates cells[11]=0;
    updates cells[12]=0; updates cells[13]=0; updates cells[14]=0; updates cells[15]=0;
    ensures result==0;
}
proc mClear16 implements ClearRow16 {
    [cells] cells[0]=0; [cells] cells[1]=0; [cells] cells[2]=0; [cells] cells[3]=0;
    [cells] cells[4]=0; [cells] cells[5]=0; [cells] cells[6]=0; [cells] cells[7]=0;
    [cells] cells[8]=0; [cells] cells[9]=0; [cells] cells[10]=0; [cells] cells[11]=0;
    [cells] cells[12]=0; [cells] cells[13]=0; [cells] cells[14]=0; [cells] cells[15]=0;
    [] return 0;
}

// Match a two-keyword leading header such as `project packages`.
intent PackageStart<i64>(words[2]:524288..67658620665855, first:1..65535, second:1..65535) -> 0..1 {
    uses [TokenKind,TokenText];
    ensures result==((words[0]/65536)%8==1 && words[0]%65536==first &&
        (words[1]/65536)%8==1 && words[1]%65536==second ? 1 : 0);
}
fn mPackageStart implements PackageStart {
    return [tokenKind,words,tokenText,first,second] = tokenKind(words[0])==1 && tokenText(words[0])==first &&
        tokenKind(words[1])==1 && tokenText(words[1])==second ? 1 : 0;
}

// Map an event binding failure code to its diagnostic key.
intent EventError(bound:-3..-1) -> string {
    uses [];
    ensures result==(bound== -1 ? "event-entry" : bound== -2 ? "module-entry" : "event-parameter");
}
fn mEventError implements EventError {
    return [bound] = bound== -1 ? "event-entry" : bound== -2 ? "module-entry" : "event-parameter";
}

// Source permits buffers between procedures. A version 2 graph puts
// buffers first, then requires at least one explicit unverified procedure.
// Each path enters readProcs just before the procedure name.
unverified proc graphProcs(json,one) uses [bufferSize,nb,nextIndex,error,bufLine,row,readWord,builtin,len,builtinNames,registerSymbol,bufIndex,bufName,issue,need,size,integer,currentToken,readProcs,peek,field] {
    [json,field,need] if (json && (field("buffers",0) || need("["))) {}
    [json,readWord] var more = json && !readWord("]");
    [more,json,peek,currentToken] while (json ? more : peek(currentToken,"$string")) {
        [json,readWord] if (json || readWord("buffer")) {
            [json] if (json) { [need] need("["); }
            [nb,nextIndex] var b = nextIndex(nb[0],513);
            [b,error] if (!b && error("limit")) {}
            [row,currentToken] var at = row(currentToken);
            [readWord] var name = readWord(-2);
            [] var inserted = 0;
            [builtin,len,builtinNames,name] if (builtin(name,len(name),builtinNames)<0) {
                [registerSymbol,bufIndex,name,bufName,b,nb,bufLine,at] inserted =
                    registerSymbol(bufIndex[name,1],bufName[b,1],nb,bufLine[b,1],name,b,at);
            }
            [inserted,issue,at,name] if (!inserted && issue(at,"duplicate",name)) {}
            [need,json] need(json ? "," : "[");
            [size,b,bufferSize,integer] size[b] = bufferSize(integer(0));
            [size,b,error] if (!size[b] && error("buffer-size")) {}
            [need] need("]");
            [one] if (one) { [b] return b; }
            [json] if (json) {
                [readWord] more = readWord(",");
                [more] if (!more) { [need] need("]"); }
            } else { [need] need(";"); }
        } else {
            [need] if (need("unverified") || need("proc")) {}
            [readProcs] readProcs(0);
        }
    }
    [json] if (json) {
        [field] field("procedures",","); [need] need("[");
        [] more = 1;
        [more] while (more) {
            [field] field("unverified","{"); [need] need("true"); [field] field("proc",",");
            [readProcs] readProcs(1);
            [need] need("}");
            [readWord] more = readWord(",");
        }
        [need] need("]");
    }
    [] return 0;
}

unverified proc manifest(root,limitId) uses [quote,wordLimit,mGenericSource,mGenericKey,mGenericPath,mVariantStride,mVariantEntry,capture,put,finish,mVariantField,mVariantClaim,mVariantName,mVariantMember,edge,mRecordMapKind,mRecordMapField,lengthName,realVar,nextIndex,mRecordVisit,mRecordRegister,mRecordPublish,mRecordClaim,mRecordAppend,mRecordEnd,mRecordKey,mRecordSymbol,encodeToken,setToken,tokenKind,tokenText,tokenPosition,tokens,mEnumRange,mRecords,cursor,wide,mRecordMembers,readRange,bounds,nextToken,inputs,mRecordLayout,parameterRow,parameter,argLine,mRecordRetire,paramUnit,indexUnit,extent,lower,upper,mRecordReset,viewCells,strings,mEnums,mEnumIndex,mEnumDeclare,edgeTop,has,mProjectField,mEventPolicy,edges,projectPolicy,need,len,byte,part,fileCount,error,memberPath,readWord,files,issue,row,peek,currentToken,mFlags,mModuleIndex,mModulePathOwner,mModuleName,mModulePath,mModuleLine,mModuleClaim,mModuleRow,mModuleImport,mModuleImports,mModuleLast,mModulePublic,mModuleLeft,mModuleSlots,mModuleSelect,mModuleSlot,mFileModule,mModuleUse,mModuleFile,mProjectLocks] {
    [readWord,mProjectLocks] var modular = readWord(mProjectLocks[2] ? "packages" : "modules");
    [modular,mFlags] if (!modular && (mFlags[10] || mFlags[11])) { [issue,root] issue(1,"expected-modules",root); }
    [need] need("[");
    [len,root] var prefix = len(root);
    [prefix,byte,root] while (prefix && byte(root,prefix-1)!=47 && byte(root,prefix-1)!=92) { [prefix] prefix = prefix-1; }
    [part,root,prefix] var directory = part(root,0,prefix);
    [] var more = 1;
    [] var i = 0;
    [more] while (more) {
        [i] i = i+1;
        [i] if (i>1024) { [error] error("limit"); }
        [row,currentToken] var at = row(currentToken);
        [modular] if (modular) {
            [readWord] var id = readWord(-2);
            [mModuleClaim,mModuleIndex,id,i] var uniqueName = mModuleClaim(mModuleIndex[id,1],i);
            [uniqueName] if (!uniqueName) {
                [issue,at,id] issue(at,"duplicate-module",id);
            }
            [mModuleName,i,id] mModuleName[i] = id;
            [mModuleLine,i,at] mModuleLine[i] = at;
        }
        [readWord] var relative = readWord(-1);
        [memberPath,directory,relative] var path = memberPath(directory,relative,0);
        [mModuleFile,i,relative] mModuleFile[i] = relative;
        [] var argument=0;
        [modular,readWord] if (modular && readWord("for")) {
            [readWord] argument=readWord(-2);
            [mRecords,mGenericKey,mModuleName,i,argument] mRecords[mGenericKey(mModuleName[i])]=argument;
            [mRecords] mRecords["@generic"]=1;
        }
        [mModulePathOwner,path] var firstOwner=mModulePathOwner[path];
        [mModuleClaim,mModulePathOwner,path,i] var uniquePath = mModuleClaim(mModulePathOwner[path,1],i);
        [uniquePath,mGenericPath,firstOwner,modular,mRecords,mGenericKey,mModuleName,argument] if (!uniquePath &&
                !mGenericPath(firstOwner,modular ? mRecords[mGenericKey(mModuleName[firstOwner])] : 0,argument)) {
            [issue,at,path] issue(at,"duplicate-source",path);
        }
        [uniquePath] if (!uniquePath) {
            [mRecords,mGenericSource,mModuleName,firstOwner] mRecords[mGenericSource(mModuleName[firstOwner])]= -1;
        }
        [mModulePath,i,path] mModulePath[i] = path;
        [modular] if (modular) {
            [need] need("uses"); [need] need("[");
            [] var n = 0;
            [readWord] var next = !readWord("]");
            [next] while (next) {
                [n] if (n>=63) { [error] error("limit"); }
                [readWord] var dep = readWord(-2);
                [mModuleIndex,dep] var provider = mModuleIndex[dep];
                [mModuleImport,mModuleLast,provider,mModuleImports,mModuleRow,i,n] var ok = mModuleImport(
                    mModuleLast[provider,1],mModuleImports[mModuleRow(i,n),1],i,provider);
                [ok] if (ok!=1) { [issue,at,ok,dep] issue(at,ok ? "unknown-or-late-module" : "duplicate-import",dep); }
                [n] n = n+1;
                [readWord] next = readWord(",");
                [next] if (!next) { [need] need("]"); }
            }
            [need] need("exports"); [need] need("[");
            [] next = 1;
            [next] while (next) {
                [readWord] var key = readWord(-2);
                [mModuleClaim,mModulePublic,key,i] var uniqueExport = mModuleClaim(mModulePublic[key,1],i);
                [uniqueExport] if (!uniqueExport) {
                    [issue,at,key] issue(at,"duplicate-export",key);
                }
                [mModuleLeft,i] if (mModuleLeft[i]>=1024) { [error] error("limit"); }
                [mModuleLeft,i] mModuleLeft[i] = mModuleLeft[i]+1;
                [readWord] next = readWord(",");
            }
            [need] need("]");
        }
        [readWord] more = readWord(",");
    }
    [need] need("]"); [need] need(";");
    // Record declarations include preserved map fields whose ranges and
    // units do not appear in any projected scalar argument. Snapshot the
    // policy tokens before the layout pass reuses record header slots.
    [mProjectLocks] if (mProjectLocks[2]) {
        [capture] capture();
        [put] put("[");
        [cursor] var pos=cursor[0];
        [pos,limitId] while (pos<limitId) {
            [cursor,pos] if (pos!=cursor[0]) { [put] put(","); }
            [put] put("[");
            [pos] var start=pos;
            [pos,limitId,tokenText,tokens,tokenKind] while (pos<limitId &&
                    (tokenKind(tokens[pos])==3 || tokenText(tokens[pos])!=";")) {
                [pos,start] if (pos!=start) { [put] put(","); }
                [quote,tokenText,tokens,pos] quote(tokenText(tokens[pos]));
                [pos] pos=pos+1;
            }
            [put] put("]");
            [pos] pos=pos+1;
        }
        [put] put("]");
        [mProjectLocks,finish] mProjectLocks[3]=finish();
    }
    [peek,currentToken] while (peek(currentToken,"$string")) {
        [peek,currentToken] var fieldName = peek(currentToken,"$string");
        [mProjectField,fieldName,len,modular] var fieldIndex = mProjectField(len(fieldName)>4096 ? "" : fieldName,modular);
        [fieldIndex] if (fieldIndex<0) { [error] error("trailing-data"); }
        [need,fieldName] need(fieldName);
        [fieldIndex] if (fieldIndex==7 || fieldIndex==8) {
            [row,currentToken] var schemaLine = row(currentToken);
            [readWord] var schema = readWord(-2);
            [schema,mRecords,mEnumIndex,wordLimit] if (wordLimit(schema) || schema=="string" || schema=="f32" || schema=="f64" || mRecords[schema] || mEnumIndex[schema]) {
                [issue,schemaLine,schema] issue(schemaLine,"record-name",schema);
            }
            // Index complete top-level names first, including unused
            // declarations. The ordinary parameter reader checks all
            // leaf syntax and ranges after the type graph is available.
            [cursor] var opening = cursor[0];
            [need] need("(");
            [] var nested = 0;
            [] var another = 1;
            [peek,currentToken] if (peek(currentToken,"$string")==")") { [issue,schemaLine,schema] issue(schemaLine,"empty-record",schema); }
            // The layout encodes at most fifteen terminal fields.
            // Bound the number of child visits before expansion starts.
            [] var members = 0;
            [another] while (another) {
                [members,nextIndex] members = nextIndex(members,16);
                [members] if (!members) { [error] error("arity"); }
                [readWord] var fieldKey = readWord(-2);
                [] var childType = 0;
                [readWord,tokenKind,currentToken,tokenText,wordLimit] if (readWord(":") && tokenKind(currentToken[0])==1 &&
                        !wordLimit(tokenText(currentToken[0])) &&
                        tokenText(currentToken[0])!="string" && tokenText(currentToken[0])!="f32" && tokenText(currentToken[0])!="f64") {
                    [readWord] childType = readWord(-2);
                    [] nested = 1;
                } else {
                    [peek,currentToken] var partWord = peek(currentToken,"$string");
                    [partWord] while (partWord && partWord!="," && partWord!=")" && partWord!=";") {
                        [tokenKind,currentToken] if (tokenKind(currentToken[0])==3) { [error] error("record-syntax"); }
                        [readWord] readWord(0);
                        [peek,currentToken] partWord = peek(currentToken,"$string");
                    }
                }
                [mRecordClaim,mRecords,mRecordSymbol,schema,fieldKey,childType] var accepted = mRecordClaim(
                        mRecords[mRecordSymbol(schema,fieldKey,2),1],childType,0);
                [accepted] if (!accepted) {
                    [issue,schemaLine,fieldKey] issue(schemaLine,"duplicate-field",fieldKey);
                }
                [readWord] another = readWord(",");
            }
            [need] need(")");
            [fieldIndex] if (fieldIndex==8) {
                [nested,members] if (nested || members!=2) { [issue,schemaLine,schema] issue(schemaLine,"variant-layout",schema); }
                [need] need("[");
                [] var cases=0;
                [] var again=1;
                [again] while (again) {
                    [readWord] var label=readWord(-2);
                    [need] need("(");
                    [readWord] var name=readWord(-2);
                    [need] need(")");
                    [mVariantClaim,mRecords,mVariantMember,schema,label,name,cases] cases=
                        mVariantClaim(mRecords[mVariantMember(schema,label),1],name,cases);
                    [cases] if (!cases) { [issue,schemaLine,label] issue(schemaLine,"variant-duplicate",label); }
                    [readWord] again=readWord(",");
                }
                [need] need("]");
                [mRecords,mVariantName,schema,cases] mRecords[mVariantName(schema)]=cases;
                [mRecords] mRecords["@variant"]=1;
            }
            [mRecordRegister,mRecords,schema,tokens,opening,nested] mRecordRegister(
                mRecords[0,1],mRecords[schema,1],tokens[opening-2,1],opening,nested);
        } else {
            [fieldIndex] if (fieldIndex==5) {
                [row,currentToken] var enumLine = row(currentToken);
                [readWord] var tag = readWord(-2);
                [mRecords,tag] if (mRecords[tag]) { [issue,enumLine,tag] issue(enumLine,"record-name",tag); }
                [edges] var first = edges();
                [mEnums] var ordinal = mEnums[0]+1;
                [ordinal] if (ordinal>1024) { [error] error("limit"); }
                [mEnumDeclare,mEnums,mEnumIndex,tag,ordinal,first,edgeTop] var added = mEnumDeclare(
                    mEnums[0,1],mEnumIndex[tag,1],mEnums[ordinal,1],tag,first,edgeTop[0]);
                [added] if (added!=1) { [issue,enumLine,added,tag] issue(enumLine,added ? "duplicate-enum" : "empty-enum",tag); }
                [has,first,enumLine] if (has(first,"proof",enumLine,-1,1)) { [issue,enumLine] issue(enumLine,"reserved","proof"); }
            } else {
                [fieldIndex] if (fieldIndex==4) {
                    [mEventPolicy] if (mEventPolicy[1]) { [error] error("duplicate-policy"); }
                    [mEventPolicy,row,currentToken] mEventPolicy[0] = row(currentToken);
                    [mEventPolicy,readWord] mEventPolicy[1] = readWord(-2);
                    [need] need("(");
                    [mEventPolicy,readWord] mEventPolicy[2] = readWord(-2);
                    [readWord] if (readWord(",")) {
                        [mEventPolicy,readWord] mEventPolicy[4] = readWord(-2);
                    }
                    [need] need(")");
                    [need] need("reads"); [need] need("[");
                    [readWord] if (readWord("foreign")) {
                        [need] need("("); [mEventPolicy,readWord] mEventPolicy[13]=readWord(-2); [need] need(")");
                        [mEventPolicy,len] if (mEventPolicy[4] || len(mEventPolicy[13])>63) { [error] error("event-import"); }
                    } else {
                        [mEventPolicy,readWord] mEventPolicy[10]=readWord("file");
                        [mEventPolicy] if (!mEventPolicy[10]) { [need] need("stdin"); }
                    }
                    [need] need("]");
                    [need] need("writes"); [need] need("[");
                    [readWord] if (readWord("newfile")) {
                        [mEventPolicy] if (!mEventPolicy[10]) { [error] error("event-output"); }
                        [need] need("("); [mEventPolicy,readWord] mEventPolicy[12]=readWord(-2);
                        [need] need(")"); [need] need(",");
                    }
                    [need,mEventPolicy] need(mEventPolicy[13] ? "result" : "stdout"); [need] need("]");
                    [need] need("invariant");
                    [mEventPolicy,edges] mEventPolicy[3] = edges();
                    [readWord] if (readWord("reserve")) {
                        [mEventPolicy] if (mEventPolicy[10] || mEventPolicy[13]) { [error] error("event-reserve"); }
                        [mEventPolicy,readWord] mEventPolicy[6]=readWord(-2);
                        [need] need("(");
                        [mEventPolicy,readWord] mEventPolicy[7]=readWord(-2);
                        [need] need(",");
                        [mEventPolicy,readWord] mEventPolicy[8]=readWord(-2);
                        [need] need(")");
                    }
                    [mFlags] mFlags[9] = 1;
                } else {
                    [fieldIndex] if (fieldIndex==3 || fieldIndex==6) {
                        [fieldIndex] var lockId = fieldIndex==6;
                        [mProjectLocks,lockId] if (mProjectLocks[lockId]) { [error] error("duplicate-policy"); }
                        [mProjectLocks,lockId,memberPath,directory,readWord] mProjectLocks[lockId] = memberPath(directory,readWord(-1),1);
                    } else {
                        [projectPolicy,fieldIndex] if (projectPolicy[fieldIndex]) { [error] error("duplicate-policy"); }
                        [projectPolicy,fieldIndex,memberPath,directory,readWord] projectPolicy[fieldIndex] = fieldIndex ? memberPath(directory,readWord(-1),1) : 1;
                    }
                }
            }
        }
        [need] need(";");
    }

    // Resolve child layouts before publishing the enclosing layout.
    // The active entries themselves carry the return addresses. Retry
    // only this definition when a child finishes. Incomplete copies
    // at the tail are disposable and never visible to any signature.
    [limitId] var tail = limitId+1;
    [mRecords] var head = mRecords[0];
    [head] while (head) {
        [mRecordVisit,mRecords,tokenText,tokens,head] var opening = mRecordVisit(mRecords[tokenText(tokens[head-1]),1],0);
        [opening] while (opening>0) {
            [tokenText,tokens,opening] var schema = tokenText(tokens[opening-1]);
            [opening] var begin = opening;
            [] var wait = 0;
            [tokens,opening] if (tokens[opening-2]%2) {
                [tail] if (tail>1048575) { [issue,schema] issue(1,"limit",schema); }
                [tail] begin = tail;
                [tail] var dest = tail;
                [opening] var pos = opening;
                [] var copying = 1;
                [copying,wait] while (copying && !wait) {
                    [tokens,pos] var word = tokens[pos];
                    [tokenText,word] var name = tokenText(word);
                    [tokenKind,word,name] copying = tokenKind(word)!=4 || name!=")";
                    [pos] var first = pos;
                    [pos] var stop = pos+1;
                    [] var childType = 0;
                    [pos,opening,peek,tokens] if (pos==opening+1 || peek(tokens[pos-1,1],"$string")==",") {
                        [mRecords,mRecordSymbol,schema,name] childType = mRecords[mRecordSymbol(schema,name,2)]-1;
                    }
                    [childType] if (childType) {
                        [mRecords,mVariantName,childType] if (mRecords["@variant"] && mRecords[mVariantName(childType)]) {
                            [issue,tokenPosition,word,childType] issue(tokenPosition(word),"variant-nesting",childType);
                        }
                        [mRecordVisit,mRecords,childType,opening] wait = mRecordVisit(mRecords[childType,1],opening);
                        [wait] if (wait<0) {
                            [issue,tokenPosition,word,wait,childType] issue(tokenPosition(word),wait== -1 ? "record-cycle" : "record-type",childType);
                        }
                        [wait] if (!wait) {
                            [mRecords,childType] first = mRecords[childType]/16/1048576;
                            [mRecords,childType] stop = mRecords[childType]/16%1048576;
                        }
                    }
                    [wait] if (!wait) {
                        [mRecordEnd,dest,stop,first] var bound = mRecordEnd(dest,stop-first);
                        [bound] if (bound<0) { [issue,tokenPosition,word,schema] issue(tokenPosition(word),"limit",schema); }
                        [first] var src = first;
                        [src,stop] while (src<stop) {
                            [tokens,src] var copied = tokens[src];
                            [childType,src,first,peek,tokens] if (childType && (src==first || peek(tokens[src-1,1],"$string")==",")) {
                                [mRecordKey,name,tokenText,copied] var path = mRecordKey(name,tokenText(copied));
                                [path] if (!path) { [issue,tokenPosition,word,name] issue(tokenPosition(word),"record-field-limit",name); }
                                [encodeToken,tokenPosition,word,path] copied = encodeToken(tokenPosition(word),1,path);
                            }
                            [mRecordAppend,tokens,dest,limitId,bound,copied] dest = mRecordAppend(tokens[dest,1],limitId,dest,bound,copied);
                            [src] src = src+1;
                        }
                        [pos,childType] pos = pos+(childType ? 3 : 1);
                    }
                }
                [wait] if (!wait) {
                    [tokens,dest,limitId] tokens[dest] = tokens[limitId];
                    [dest] tail = dest;
                }
            }
            [wait] if (wait) { [wait] opening = wait; }
            else {
                [setToken,cursor,currentToken,begin,tokens] setToken(cursor,currentToken,begin,tokens[begin]);
                [wide] wide[1] = 1;
                // Validate one field at a time in a scratch row. A template
                // can be wider than an actual function's parameter list.
                [need] need("(");
                [mRecords,mVariantName,schema] var variant=mRecords["@variant"] ? mRecords[mVariantName(schema)] : 0;
                [] var fieldCount=0;
                [] var indirect=0;
                [] var moreFields=1;
                [moreFields] while (moreFields) {
                    [] var p=8;
                    [parameterRow,p] var d = parameterRow(p);
                    [argLine,p,row,currentToken] argLine[p]=row(currentToken);
                    [parameter,p,readWord] parameter[p]=readWord(-2);
                    [peek,currentToken,tokens,nextToken,cursor,tokenKind] if (peek(currentToken,"$string")=="[" &&
                        tokenKind(tokens[nextToken(cursor,currentToken)])==1) { [issue,argLine,p,parameter] issue(argLine[p],"record-length",parameter[p]); }
                    [readRange,d] readRange(d);
                    [need] need(":");
                    [bounds,p] bounds(1,p);
                    [paramUnit,p,extent,d] if (paramUnit[p]=="$string" && extent[d]) { [error] error("string-array"); }
                    [paramUnit,p,extent,d] if (paramUnit[p]=="$string" || extent[d]) { [] indirect=1; }
                    [mRecords,mRecordMapField,schema,parameter,p,mRecordMapKind,paramUnit,realVar,d,indirect] mRecords[mRecordMapField(schema,parameter[p])]=
                        mRecordMapKind(paramUnit[p],realVar[d],indirect);
                    [fieldCount,mRecordMembers,indirect] fieldCount=mRecordMembers(fieldCount,indirect);
                    [fieldCount] if (!fieldCount) { [error] error("arity"); }
                    [variant] if (variant) {
                        [paramUnit,p,mEnumIndex] var domain=mEnumIndex[paramUnit[p]];
                        [fieldCount,domain] if (fieldCount==1 && domain>0) {
                            [mRecords,mVariantMember,schema,paramUnit,p] mRecords[mVariantMember(schema,"#")]=paramUnit[p];
                            [capture] capture();
                            [domain] var entry=domain%65536;
                            [edge,entry] while (edge[entry]) {
                                [mRecords,mVariantMember,schema,edge,entry] if (!mRecords[mVariantMember(schema,edge[entry])]) {
                                    [issue,argLine,p,edge,entry] issue(argLine[p],"variant-case",edge[entry]);
                                }
                                [entry,domain] if (entry!=domain%65536) { [put] put(","); }
                                [put,mVariantEntry,edge,entry,mRecords,mVariantMember,schema] stream put(mVariantEntry(
                                    edge[entry],mRecords[mVariantMember(schema,edge[entry])]));
                                [entry] entry=entry+1;
                            }
                            [put] put("]}");
                            [mRecords,mVariantMember,schema,finish] mRecords[mVariantMember(schema,"@")]=finish();
                        }
                        [mVariantField,fieldCount,parameter,p,indirect,realVar,d,variant,domain] if (!mVariantField(
                                fieldCount,parameter[p],!indirect && !realVar[d],variant,domain/65536)) {
                            [issue,argLine,p,parameter] issue(argLine[p],"variant-field",parameter[p]);
                        }
                        [fieldCount] if (fieldCount==2) {
                            [mRecords,mVariantMember,schema,mVariantStride,lower,p,upper,paramUnit,variant]
                                mRecords[mVariantMember(schema,":")]=mVariantStride(lower[p],upper[p],paramUnit[p],variant);
                        }
                    }
                    [readWord] moreFields=readWord(",");
                    [lengthName,d] if (lengthName[d]) { [issue,argLine,p,parameter] issue(argLine[p],"record-length",parameter[p]); }
                    [mEnumRange,mEnumIndex,paramUnit,p,realVar,d,lower,upper] if (!mEnumRange(
                        mEnumIndex[paramUnit[p]]/65536,realVar[d]!=0,lower[p],upper[p])) {
                        [issue,argLine,p,paramUnit] issue(argLine[p],"enum-range",paramUnit[p]);
                    }
                    [mRecordRetire,parameter,p,paramUnit,indexUnit,d,extent,lower,upper,argLine,realVar] mRecordRetire(
                        parameter[p,1],paramUnit[p,1],indexUnit[d,1],extent[d,1],lower[p,1],upper[p,1],argLine[p,1],realVar[d,1]);
                }
                [need] need(")");
                [indirect,variant] if (indirect || variant) { [mRecords,mRecordMapField,schema] mRecords[mRecordMapField(schema,"@")]=1; }
                [mRecordPublish,mRecords,schema,mRecordLayout,begin,cursor,fieldCount] opening = mRecordPublish(
                    mRecords[schema,1],mRecordLayout(begin+1,cursor[0]-1,fieldCount));
                [mRecordReset,inputs,viewCells,strings,wide] mRecordReset(inputs[1,1],viewCells[1,1],strings[0,1],wide[1,1]);
            }
        }
        [tokens,head] head = tokens[head-2]/2;
    }
    [setToken,cursor,currentToken,limitId,tokens] setToken(cursor,currentToken,limitId,tokens[limitId]);
    [modular,mEventPolicy,mEnums,mRecords] if (modular || mEventPolicy[1] || mEnums[0] || mRecords[0]) { [projectPolicy] projectPolicy[0] = 1; }
    [mFlags] var focus = mFlags[10];
    [focus] if (focus) {
        [mModuleIndex,focus] var chosen = mModuleIndex[focus];
        [chosen] if (!chosen) { [issue,focus] issue(1,"unknown-module",focus); }
        [mModuleSlots,chosen] mModuleSlots[chosen] = 1;
        [chosen] var j = chosen;
        [j] while (j) {
            [mModuleSlots,j] if (mModuleSlots[j]) {
                [mModuleRow,j] var d = mModuleRow(j,0);
                [mModuleImports,d] while (mModuleImports[d]) {
                    [mModuleImports,d] var targetId = mModuleImports[d];
                    [mModuleSelect,mModuleSlots,targetId,j] mModuleSelect(mModuleSlots[targetId,1],j,targetId,mModuleSlots[j]);
                    [d] d = d+1;
                }
            }
            [j] j = j-1;
        }
    }
    [] var member = 1;
    [member,i] while (member<=i) {
        [mModuleLast,member] mModuleLast[member]=0;
        [mModuleSlot,fileCount,mModuleSlots,member,focus] var fileId = mModuleSlot(fileCount,mModuleSlots[member,1],!focus);
        [fileId] if (fileId<0) { [issue,mModuleLine,member] issue(mModuleLine[member],"limit","selected modules"); }
        [fileId] if (fileId) {
            [files,fileId,mModulePath,member] files[fileId] = mModulePath[member];
            [modular] if (modular) {
                [mFileModule,fileId,member] mFileModule[fileId] = member;
                [mModuleRow,member] var pos = mModuleRow(member,0);
                [mModuleImports,pos] while (mModuleImports[pos]) {
                    [mModuleLast,mModuleImports,pos,member] mModuleLast[mModuleImports[pos]]=member;
                    [mModuleUse,pos] mModuleUse[pos] = 1;
                    [pos] pos = pos+1;
                }
            }
        }
        [member] member = member+1;
    }
    // Contracts, effects and module reports shrink under selection. The
    // enum report always covers every declaration in the manifest.
    [fileCount,i,projectPolicy,mProjectLocks] if (fileCount[0]!=i && (projectPolicy[1] || projectPolicy[2] || mProjectLocks[0])) {
        [issue,focus] issue(1,"module-requires-full-project",focus);
    }
    [tail] return tail;
}

// Keep a distinct EOF per file. All pure definitions precede the procedure
// index, even when the first file contains only an entry point or buffers.
unverified proc loadProgram(root,entryName,separate,preview) uses [size,mProcedureLimit,mEventError,mGenericBefore,mGenericAfter,mEffectToken,mClear16,mPackageStart,edges,effectList,mFileEventOutput,mFileEventInputs,put,mProjectLocks,mModuleRow,mModuleImports,mModuleLast,mModuleLine,mPackageRow,mPackageStep,mPackageNeed,mPackageConflict,quote,mGenericSpan,mSourceNumber,mGenericSource,mModulePathOwner,row,mGenericKey,mGenericField,mGenericToken,mGenericName,mModuleName,mRecordMapName,mRecordMapKey,mRecordMapField,mRecordMapSignature,boundaryUse,mSavedField,mCatalogIntent,mCatalogDefinition,mCatalogReach,mCatalog,mProvider,mCatalogName,mSignature,mHeaderAt,mIntentAt,mUseAt,mIntentEnd,mObject,mNeeded,mQueue,mAssignSlot,mLinkSlot,mClearFields,mPopStatement,mPopEdge,stTop,edgeTop,edgeWindow,edgeIndex,seen,action,stLine,deps,lhs,rhs,yes,no,after,variable,varLine,varLo,varHi,extent,lengthName,lengthSlot,heapCells,typed,varSlot,memOffset,invDeps,invExpr,rankDeps,rankExpr,scopeAt,invLine,rankLine,statementAfter,lastStore,localTag,loopKind,realTyped,realLow,realHigh,varUnit,indexUnit,realVar,realOutLow,realText,realExpr,mRecordProjection,mRecordChild,mRecordTrail,part,mRecordSection,mRecords,mRecordShape,mRecordToken,intentName,mRecordClaim,mRecordReference,mRecordSymbol,mRecordField,mRecordPlace,mRecordHeader,mRecordInputs,mRecordFormal,mRecordClause,mRecordForm,mRecordKey,encodeToken,mRecordMarker,mRecordWidth,mRecordEnd,tokenKind,tokenText,tokenPosition,mEnumExpression,mEnumOrdinal,has,mEnumTokens,mEnumCode,mEnumName,mEnums,mEnumRange,mEnumIndex,mEnumInput,intentLine,inputs,outUnit,outLo,outHi,sourceSection,nextToken,mModuleForm,mSourceAdvance,mSourceWindow,byte,mEventPolicy,mEventId,arity,mStartup,parameterRow,parameter,mModuleEntry,mModulePublic,mModuleIndex,mFlags,mSourcePages,mSourceOwner,fnLine,mEventBinding,mEventInputs,paramUnit,lower,upper,files,lex,read,setToken,cursor,currentToken,tokens,readWord,manifest,mFileModule,issue,field,wire,integer,error,need,fileCount,mModuleBytes,len,mCoordinate,mSourcePage,mSourceTag,peek,graphFn,readDeclaration,contract,mModuleHeader,mBodyForm,mBodyStart,mBodyEnd,nodeCount,mMatchOpening,mModuleBrace,tails,nf,readPure,ns,pureCount,link,fnIndex,reached,spec,edge,mRip,eTop,resolve,mFunction,mModuleClear,child,slot,target,evalValue,mModuleRetire,op,val,loc,height,count,writeSite,mProofRange,scheduled,mProofProgress,graphProcs,checkProcs,mStaged,mLive,mStamp,mCatalogStage,mCatalogPublish,mCatalogImport,mCatalogEdge,mReportOrder,mReportPaths,mReportSplit,mSavedContract,mSavedEffect,proofHits,fnName,interfaceMatch,mProofRank,state,schedule,peakCells,argLine,multiResult,paths,split,arg,projectPolicy,capture,showSource,effectRecord,finish,mMark,mApplication,updateCount,local,updateSize,updateParam,updateIndex,updateValue,updateLine,nodeName,nodeLine,nodeExpr,nodeDeps,nodeIdLine,order,wave,declaredUnit,nodeUnit,realNode,intentIndex,impl,wide,pre,post,realOutHigh,realUse,preLine,postLine,body,splitSlot,cut,splitLine,visitParent,orderedUse,solution,cellsUsed,viewCells,writeCount,ownedText,exempt,mImportPeak,uses] {
    [files,root] files[0] = root;
    [] var seq = 0;
    [] var remaining = 0;
    [] var deferred = 0;
    [] var next = 0;
    [] var total = 0;
    [] var i = 0;
    // File zero is a single input or the project itself. Its token
    // range can be reused unless it holds active record templates.
    [i,fileCount] while (i<=fileCount[0]) {
        // The first selected instance reads the template once. Later
        // instances share that exact input, even under --module selection.
        [files,i] var fi=files[i];
        [i,mModulePathOwner,fi] var own=i ? mModulePathOwner[fi] : 0;
        [] var sourceKey=0;
        [i,mRecords,mGenericKey,mModuleName,mFileModule] if (i && mRecords["@generic"] &&
                mRecords[mGenericKey(mModuleName[mFileModule[i]])]) {
            [mGenericSource,mModuleName,own] sourceKey=mGenericSource(mModuleName[own]);
        }
        [sourceKey,mRecords] var saved=sourceKey ? mRecords[sourceKey] : 0;
        [saved,read,fi] var src=saved>0 ? 0 : read(fi);
        [saved,len,src] var bytes=saved>0 ? saved%4194304 : len(src);
        [] var page = 0;
        [i] if (i) {
            // All project members use the same page map. Only the total
            // byte budget and the lifetime of each body depend on the mode.
            [mSourcePage,i,total] page = mSourcePage(i,total);
            [] var offset = 0;
            [offset,bytes] while (offset<=32 && offset<=bytes/32768) {
                [mSourceTag,mSourcePages,page,offset,i] var tag = mSourceTag(mSourcePages[page+offset,1],i,offset);
                [tag,issue,root] if (!tag && issue(1,"source-overlap",root)) {}
                [offset] offset = offset+1;
            }
            [mModuleBytes,total,bytes,separate] total = mModuleBytes(total,bytes,separate);
            [total,issue,mCoordinate,i,page] if (total<0 && issue(mCoordinate(i,page,1),"limit","project bytes")) {}
        }
        [] var end=0;
        [saved] if (saved<=0) {
            [mSourceAdvance,mSourceWindow,bytes] var scan = mSourceAdvance(mSourceWindow,bytes,-1);
            [scan] while (scan>0) {
                [mSourceAdvance,mSourceWindow,bytes,byte,src,scan] scan = mSourceAdvance(mSourceWindow,bytes,byte(src,scan-1));
            }
            [scan,issue,mCoordinate,i,page] if (scan<0 && issue(mCoordinate(i,page,1),"limit","source lines")) {}
            [lex,src,next,i,page] end = lex(src,next,i,page);
            // The next read or capture retires src. Hash the exact bytes
            // used by the lexer, without reopening any source.
            [i,next,end,mPackageStart,tokens] if (!i && next+1<end && mPackageStart(tokens[next,2],"project","packages")) {
                [mProjectLocks] mProjectLocks[2]=1;
            }
            [mProjectLocks] if (mProjectLocks[2]) {
                [mPackageRow,own] var recordId=mPackageRow(own);
                [] var stateKey=0;
                [] var atByte=0;
                [atByte,bytes] while (atByte<bytes) {
                    [mPackageStep,stateKey,byte,src,atByte] stateKey=mPackageStep(stateKey,byte(src,atByte));
                    [atByte] atByte=atByte+1;
                }
                [mProjectLocks,recordId,stateKey] mProjectLocks[recordId+1]=stateKey;
                [mProjectLocks,recordId,bytes] mProjectLocks[recordId+2]=bytes;
            }
            [saved] if (saved<0) {
                [end,next,issue,mCoordinate,i,page] if ((end==next || end==1048575) && issue(mCoordinate(i,page,1),"generic-template","empty or too large")) {}
                [mGenericSpan,next,end,bytes] saved=mGenericSpan(next,end,bytes);
                [mRecords,sourceKey,saved] mRecords[sourceKey]=saved;
                [end] next=end+1;
            }
        }
        [saved] if (saved>0) {
            [saved] var first=saved/4194304%1048576;
            [saved] var stop=saved/4194304/1048576;
            [mRecordEnd,next,stop,first] end=mRecordEnd(next,stop-first);
            [end,issue,mCoordinate,i,page] if (end<0 && issue(mCoordinate(i,page,1),"limit","generic tokens")) {}
            [next] var dest=next;
            [first,stop] while (first<=stop) {
                [tokens,first] var word=tokens[first];
                [tokenPosition,word] var tokenAt=tokenPosition(word);
                [mSourceNumber,tokenAt,mSourcePages] var lineId=mSourceNumber(tokenAt,mSourcePages[tokenAt/32768]);
                [tokens,dest,encodeToken,mCoordinate,i,page,lineId,tokenKind,word,tokenText] tokens[dest]=
                    encodeToken(mCoordinate(i,page,lineId),tokenKind(word),tokenText(word));
                [first] first=first+1;
                [dest] dest=dest+1;
            }
        }
        [i,mProjectLocks] if (i && mProjectLocks[2]) {
            [mFileModule,i] var unit=mFileModule[i];
            [mModulePathOwner,files,i] var packageOwner=mModulePathOwner[files[i]];
            [mPackageRow,unit] var recordId=mPackageRow(unit);
            [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
            [need] need("package");
            [mModuleName,packageOwner,readWord,issue,row,currentToken] if (readWord(-2)!=mModuleName[packageOwner] && issue(row(currentToken),"package-name",mModuleName[packageOwner])) {}
            [readWord] var release=readWord(-1);
            [len,release,error] if (!len(release) && error("package-version")) {}
            [mProjectLocks,recordId,release] mProjectLocks[recordId]=release;
            [mPackageRow,packageOwner] var ownerRow=mPackageRow(packageOwner);
            [mProjectLocks,recordId,ownerRow] mProjectLocks[recordId+1]=mProjectLocks[ownerRow+1];
            [mProjectLocks,recordId,ownerRow] mProjectLocks[recordId+2]=mProjectLocks[ownerRow+2];
            [need] if (need("uses") || need("[")) {}
            [mModuleRow,unit] var depAt=mModuleRow(unit,0);
            [depAt,mModuleImports] while (mModuleImports[depAt]) {
                [mModuleImports,depAt] var provider=mModuleImports[depAt];
                [mModuleName,provider,readWord,issue,row,currentToken] if (readWord(-2)!=mModuleName[provider] && issue(row(currentToken),"package-edge",mModuleName[provider])) {}
                [readWord] var requested=readWord(-1);
                [len,requested,error] if (!len(requested) && error("package-version")) {}
                [mPackageNeed,mProjectLocks,mPackageRow,provider,unit,requested] mPackageNeed(
                    mProjectLocks[mPackageRow(provider)+3,2],unit,requested);
                [depAt] depAt=depAt+1;
                [mModuleImports,depAt,need] if (mModuleImports[depAt] && need(",")) {}
            }
            [need] if (need("]") || need(";")) {}
            [cursor] next=cursor[0];
        }
        // Expand only the explicitly selected instance, in the same
        // token bank as the source. No generated file or implicit import.
        [i,mRecords] if (i && mRecords["@generic"]) {
            [mModuleName,mFileModule,i] var instance=mModuleName[mFileModule[i]];
            [mRecords,mGenericKey,instance] var schema=mRecords[mGenericKey(instance)];
            [schema] if (schema) {
                [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
                [row,currentToken] var site=row(currentToken);
                [need] need("generic");
                [readWord] var element=readWord(-2);
                [need] need("(");
                [readWord] var member=readWord(-2);
                [need] need(":");
                [readWord] var scalar=readWord(-2);
                [need] if (need(")") || need(";")) {}
                [mRecords,mGenericKey,instance,mRecordMapKey,member,schema] mRecords[mGenericKey(instance)]=mRecordMapKey(member,schema);
                [mRecords,schema] var layout=mRecords[schema];
                [mGenericField,schema,mRecords,mRecordMapField,member,byte,element,scalar,layout,issue,site] if (!mGenericField(
                        schema,mRecords[mRecordMapField(schema,member)],mRecords[mRecordMapField(schema,"@")],
                        byte(element,0),byte(scalar,0),element!=scalar,layout) && issue(site,"generic-field",member)) {}
                [layout] var stop=layout/16%1048576;
                [layout] var first=layout/16/1048576;
                [first,stop,tokenText,tokens,member] while (first<stop && tokenText(tokens[first])!=member) {
                    [first,stop,tokenText,tokens] while (first<stop && tokenText(tokens[first])!=",") { [first] first=first+1; }
                    [first] first=first+1;
                }
                [first,stop,tokenText,tokens,issue,site,member] if ((first+2>=stop || tokenText(tokens[first+1])!=":") && issue(site,"generic-field",member)) {}
                [first] first=first+2;
                [first] var last=first;
                [last,stop,tokenText,tokens] while (last<stop && tokenText(tokens[last])!=",") { [last] last=last+1; }
                [cursor] next=cursor[0];
                [next] var pos=next;
                [end] var expanded=end;
                [pos,end] while (pos<end) {
                    [tokens,pos] var word=tokens[pos];
                    [tokenPosition,word] var wp=tokenPosition(word);
                    [tokenText,word] var name=tokenText(word);
                    [tokens,pos] var aft=tokens[pos+1];
                    [mGenericToken,word,element,scalar,tokenKind,byte,name,mGenericBefore,tokenText,tokens,pos,next,mGenericAfter,aft] var form=mGenericToken(
                        word,element,scalar,tokenKind(word)==1 ? byte(name,0) : 0,
                        mGenericBefore(tokenText(tokens[pos-1]),pos>=next+3 && tokenText(tokens[pos-3])=="on"),
                        mGenericAfter(tokenText(aft),tokenKind(aft)));
                    [form,wp,name,issue] if (form<0 && issue(wp,"generic-type",name)) {}
                    [form] if (form==2) {
                        [tokens,pos,encodeToken,wp] tokens[pos]=encodeToken(wp,2,"@generic");
                        [mRecordEnd,expanded,last,first] expanded=mRecordEnd(expanded,last-first-1);
                        [expanded,error] if (expanded<0 && error("limit")) {}
                    }
                    [form] if (form==1 || form==3) {
                        [form,schema,mGenericName,instance,name] var concrete=form==1 ? schema : mGenericName(instance,name);
                        [concrete,issue,wp,name] if (!concrete && issue(wp,"generic-name",name)) {}
                        [tokens,pos,encodeToken,wp,concrete] tokens[pos]=encodeToken(wp,1,concrete);
                    }
                    [pos] pos=pos+1;
                }
                [expanded,end,issue,site,scalar] if (expanded==end && issue(site,"generic-unused",scalar)) {}
                [tokens,expanded,end] tokens[expanded]=tokens[end];
                [expanded] end=expanded;
                [pos,next] while (pos>next) {
                    [pos] pos=pos-1;
                    [tokens,pos] var word=tokens[pos];
                    [tokenKind,word,tokenText] if (tokenKind(word)==2 && tokenText(word)=="@generic") {
                        [last] var fieldEnd=last;
                        [fieldEnd,first] while (fieldEnd>first) {
                            [fieldEnd] fieldEnd=fieldEnd-1;
                            [tokens,fieldEnd] var piece=tokens[fieldEnd];
                            [mRecordToken,tokens,expanded,pos,encodeToken,tokenPosition,word,tokenKind,piece,tokenText]
                                expanded=mRecordToken(tokens[expanded-1,1],pos,expanded,
                                    encodeToken(tokenPosition(word),tokenKind(piece),tokenText(piece)));
                        }
                    } else {
                        [mRecordToken,tokens,expanded,pos,word] expanded=mRecordToken(tokens[expanded-1,1],pos,expanded,word);
                    }
                }
                [expanded,next,error] if (expanded!=next && error("generic-layout")) {}
            }
        }
        // Compact references and parameter groups in place. Each marker
        // yields at least one token, so backward expansion never overwrites
        // a marker or an ordinary source word which is still needed.
        [i,mRecords,tokenKind,tokens,next,tokenText] if (i ? mRecords[0] :
                tokenKind(tokens[next])==1 && tokenText(tokens[next])=="project") {
            [i] var phase = i ? 3 : 0;
            [next] var from = next;
            [next] var compact = next;
            [next] var expanded = next;
            [] var scope = 0;
            [] var inInputs = 0;
            [] var inClause = 0;
            [from,end] while (from<end) {
                [tokens,from] var word = tokens[from];
                [from,next,tokenText,tokens] var prev = from==next ? "" : tokenText(tokens[from-1]);
                [phase,mRecordSection,word] phase = mRecordSection(phase,word,";","events");
                [mRecordPlace,phase,prev] var permit = mRecordPlace(phase,prev);
                [permit,from,end,mRecordForm,tokens] var form = permit && from+3<=end ?
                    mRecordForm(tokens[from,4],permit,".",":","{","}") : 0;
                [tokenText,word] var leftName = tokenText(word);
                [tokenKind,word] var tk = tokenKind(word);
                [from,end,tokenText,tokens] var nextTxt = from+1<end ? tokenText(tokens[from+1]) : "";
                [mRecordHeader,phase,from,next,prev,tk,leftName,nextTxt] var header =
                    mRecordHeader(phase,from==next,prev,tk,leftName,nextTxt);
                [header,nextTxt,leftName,scope] scope = header ? (header==1 ? nextTxt : leftName) : scope;
                [mRecordInputs,inInputs,header,leftName] inInputs = mRecordInputs(inInputs,header,leftName);
                [mRecordFormal,form,inInputs,permit,tk] form = mRecordFormal(form,inInputs,permit,tk);
                // The first parameter may identify a single numeric update
                // of a whole record. Keep the type at both signature sites.
                [form,inInputs,prev,from,end,tokenKind,tokens,tokenText,scope] if (
                        form==2 && inInputs && prev=="(" && from+4<end && scope &&
                        tokenKind(tokens[from+3])==1 && tokenText(tokens[from+3])=="with") {
                    [tokenPosition,word] var at=tokenPosition(word);
                    [tokens,from] var colon=tokens[from+1];
                    [tokens,from] var typeWord=tokens[from+2];
                    [tokenText,typeWord] var schema=tokenText(typeWord);
                    [setToken,cursor,currentToken,from,tokens] setToken(cursor,currentToken,from+4,tokens[from+4]);
                    [readWord] var member=readWord(-2);
                    [readWord] while (readWord(".")) {
                        [mRecordKey,member,readWord] member=mRecordKey(member,readWord(-2));
                        [member,issue,at,leftName] if (!member && issue(at,"record-field-limit",leftName)) {}
                    }
                    [mRecordKey,leftName,member] var qualified=mRecordKey(leftName,member);
                    [mRecords,mRecordMapField,schema,member,qualified,leftName,mEnumIndex,mRecordKey,issue,at] if (
                            (!qualified || !mRecordKey("result",member) || leftName=="result" || mEnumIndex[leftName] ||
                            !mRecords[mRecordMapField(schema,member)] || mRecords[mRecordMapField(schema,"@")]) &&
                            issue(at,"record-return-field",member)) {}
                    [mRecordClaim,mRecords,mRecordSymbol,scope,leftName] var claimed=mRecordClaim(
                            mRecords[mRecordSymbol(scope,leftName,0),1],0,0);
                    [claimed,issue,at,leftName] if (!claimed && issue(at,"record-binding",leftName)) {}
                    [mRecords,mRecordSymbol,scope,mRecordMapKey,schema,member] mRecords[mRecordSymbol(scope,"@result",0)]=mRecordMapKey(schema,member);
                    [mRecords,mRecordSymbol,scope,leftName] mRecords[mRecordSymbol(scope,"@base",0)]=leftName;
                    [mRecords] mRecords["@result"]=1;
                    [mRecords] mRecords["@map"]=1;
                    [encodeToken,at,qualified] word=encodeToken(at,1,qualified);
                    [cursor] from=cursor[0]-3;
                    [tokens,from,colon] tokens[from+1]=colon;
                    [tokens,from,typeWord] tokens[from+2]=typeWord;
                    [] form=0;
                }
                [mRecordClause,inClause,prev,tk,leftName]
                    inClause = mRecordClause(inClause,prev,tk,leftName);
                [mRecords,scope,mRecordSymbol] var resRec = mRecords["@result"] && scope ? mRecords[mRecordSymbol(scope,"@result",0)] : 0;
                [inClause,prev,form,tk,leftName,resRec,issue,tokenPosition,word,scope] if (inClause && prev!="." && !form && tk==1 && leftName=="result" && resRec && issue(tokenPosition(word),"record-result",scope)) {}
                [] var growth = 1;
                [form] if (form) {
                    [tokenText,tokens,from,end] var rightName = from+2<=end ? tokenText(tokens[from+2]) : 0;
                    [tokenPosition,word] var where = tokenPosition(word);
                    // Fold the complete source path before inspecting
                    // its closing delimiter or claiming a projection.
                    [form,mEnumIndex,leftName,mRecords] if (form==1 && !mEnumIndex[leftName] || form==3 && mRecords[leftName]) {
                        [from,end,mRecordForm,tokens] while (from+5<=end &&
                                mRecordForm(tokens[from+2,4],1,".",":","{","}")==1) {
                            [mRecordKey,rightName,tokenText,tokens,from] rightName = mRecordKey(rightName,tokenText(tokens[from+4]));
                            [rightName,issue,where,leftName] if (!rightName && issue(where,"record-field-limit",leftName)) {}
                            [from] from = from+2;
                        }
                        [form,tokenKind,tokens,from,tokenText,issue,where,leftName] if (form==3 && (tokenKind(tokens[from+3])!=4 || tokenText(tokens[from+3])!="}") && issue(where,"record-projection",leftName)) {}
                    }
                    [form,mEnumIndex,leftName] if (form==1 && !mEnumIndex[leftName]) {
                        [mRecordReference,prev,tokenText,tokens,from,inInputs,issue,where,leftName] if (!mRecordReference(prev,tokenText(tokens[from+3]),inInputs) && issue(where,"record-reference",leftName)) {}
                        [mRecordKey,leftName,rightName] var path = mRecordKey(leftName,rightName);
                        [path,issue,where,leftName] if (!path && issue(where,"record-field-limit",leftName)) {}
                        [inClause,leftName,resRec] if (inClause && leftName=="result" && resRec) {
                            [rightName,resRec,issue,where] if (rightName!=resRec%65536 && issue(where,"record-result",rightName)) {}
                            [] path="result";
                        }
                        [encodeToken,where,path] word = encodeToken(where,1,path);
                        [from] from = from+2;
                    }
                    [form,inInputs] if ((form==2 || form==4) && inInputs || form==3 && !inInputs) {
                        [form,leftName,rightName] var schema = form==3 ? leftName : form==2 ? rightName : 0;
                        [schema,mRecords] var layout = schema ? mRecords[schema] : 0;
                        [form,leftName,rightName] var instance = form==3 ? rightName : leftName;
                        [scope,form,layout] if (scope && (form!=3 || layout)) {
                            [mRecordSymbol,scope,instance] var ownerKey = mRecordSymbol(scope,instance,0);
                            [mRecordClaim,mRecords,ownerKey,layout,schema,form] var claim = mRecordClaim(
                                mRecords[ownerKey,1],layout ? schema : 0,form==3);
                            [claim,issue,where,instance] if (!claim && issue(where,"record-binding",instance)) {}
                        }
                        [layout] if (layout) {
                            [instance,mEnumIndex,issue,where] if ((instance=="result" || mEnumIndex[instance]) && issue(where,"record-binding",instance)) {}
                            [layout,issue,where,schema] if (layout%16>8 && issue(where,"record-arity",schema)) {}
                            [mRecordMarker,where,instance,schema,form] word = -mRecordMarker(where,instance,schema,form-2);
                            [mRecordWidth,layout,form] growth = mRecordWidth(layout/16/1048576,layout/16%1048576,layout%16,form-2);
                            [from,form] from = from+form;
                        }
                    }
                }
                [mRecordEnd,expanded,growth] expanded = mRecordEnd(expanded,growth);
                [expanded,issue,fi] if (expanded<0 && issue(1,"limit",fi)) {}
                [tokens,compact,word] tokens[compact] = word;
                [compact] compact = compact+1;
                [from] from = from+1;
            }
            [tokens,expanded,end] tokens[expanded] = tokens[end];
            [expanded] end = expanded;
            // The manifest has only contractions. Its record templates
            // will be indexed after compaction by the signature reader.
            [i,compact,next] while (i && compact>next) {
                [compact] compact = compact-1;
                [tokens,compact] var code = -tokens[compact];
                [code] if (code<0) {
                    [mRecordToken,tokens,expanded,compact,code] expanded = mRecordToken(
                        tokens[expanded-1,1],compact,expanded,-code);
                } else {
                    [code] var where = code/2/65536/65536;
                    [code] var instance = code/2/65536%65536;
                    [code] var sch = code/2%65536;
                    [mRecords,sch] var layout = mRecords[sch];
                    [layout] var start = layout/16/1048576;
                    [layout] var pos = layout/16%1048576;
                    [layout] var ordinal = layout%16;
                    [pos,start] while (pos>start) {
                        [pos] pos = pos-1;
                        [tokenText,tokens,pos] var name = tokenText(tokens[pos]);
                        [name] var raw = name;
                        [pos,start,tokenText,tokens] var isField = pos==start || tokenText(tokens[pos-1])==",";
                        [isField] if (isField) {
                            [mRecordKey,instance,name] name = mRecordKey(instance,name);
                            [name,issue,where,instance] if (!name && issue(where,"record-field-limit",instance)) {}
                            [code,mRecordProjection,sch,instance,raw,mRecordSymbol,name] var typedName = code%2 ?
                                mRecordProjection(sch,instance,raw) : mRecordSymbol(sch,name,1);
                            [mRecords,typedName,mRecordField,sch,ordinal,name] mRecords[typedName] =
                                -mRecordField(sch,ordinal,name);
                            [ordinal] ordinal = ordinal-1;
                            [code] if (code%2) { [typedName] name = typedName; }
                            else { [mRecords,name,instance] mRecords[name] = instance; }
                        }
                        [code,isField,name] if (!(code%2) || isField || name==",") {
                            [mRecordToken,tokens,expanded,compact,encodeToken,where,tokenKind,pos,name] expanded = mRecordToken(
                                tokens[expanded-1,1],compact,expanded,encodeToken(where,tokenKind(tokens[pos]),name));
                        }
                    }
                }
            }
            [i,expanded,next,issue,fi] if (i && expanded!=next && issue(1,"record-layout",fi)) {}
        }
        [mEnums] if (mEnums[0]) {
            [next] var pos = next;
            [pos,end] while (pos+3<=end) {
                [tokens,pos,tokenText,mEnumExpression] if (tokenText(tokens[pos+1])=="." &&
                        mEnumExpression(tokens[pos,4],".","{","..")) {
                    [tokenText,tokens,pos] var tag = tokenText(tokens[pos]);
                    [tokenText,tokens,pos] var member = tokenText(tokens[pos+2]);
                    [tokenPosition,tokens,pos] var at = tokenPosition(tokens[pos]);
                    [mEnumIndex,tag] var layout = mEnumIndex[tag];
                    [layout,issue,at,tag] if (layout<=0 && issue(at,"enum-domain",tag)) {}
                    [layout] var first = layout%65536;
                    [mEnumOrdinal,first,layout,has,member,at] var ordinal =
                        mEnumOrdinal(first,layout/65536,has(first,member,at,-1,1));
                    [ordinal,issue,at,member] if (ordinal<0 && issue(at,"enum-member",member)) {}
                    [mEnumName,tag,member] var key = mEnumName(tag,member);
                    [mEnumTokens,tokens,pos,key,mEnumIndex,mEnumCode,tag,ordinal] mEnumTokens(
                        tokens[pos,3],key,"(",")",mEnumIndex[key,1],mEnumCode(tag,ordinal));
                    [remaining] remaining = remaining+1;
                    [pos] pos = pos+2;
                }
                [pos] pos = pos+1;
            }
        }
        [setToken,cursor,currentToken,next,tokens] setToken(cursor,currentToken,next,tokens[next]);
        [i] if (i) {
            [end] next = end+1;
            [peek,currentToken,error] if ((peek(currentToken,"$string")=="project" || peek(currentToken,"$string")=="{") && error("expected-source")) {}
        } else {
            [readWord] if (readWord("project")) {
                [manifest,root,end] var retained = manifest(root,end);
                [mRecords] if (mRecords[0]) { [retained] next = retained; }
            }
            else {
                [readWord] if (readWord("{")) {
                    [field] field("version",0);
                    [wire,integer] wire[0] = integer(3);
                    [wire,error] if (wire[0]!=1 && wire[0]!=2 && error("graph-version")) {}
                    [need] need(",");
                }
            }
            [separate,mFileModule,issue,root] if (separate && !mFileModule[1] && issue(1,"expected-modules",root)) {}
        }
        // tails holds either the first raw token or the last declaration.
        [i,fileCount] if (i || !fileCount[0]) {
            [wire] if (wire[0]) { [readPure] readPure(); }
            else {
                [cursor,end,separate,sourceSection,currentToken,tokens,nextToken,tokenText] while (cursor[0]<end &&
                    (separate || sourceSection(currentToken,tokens[nextToken(cursor,currentToken)],
                        cursor[0]+5<end && tokenText(tokens[cursor[0]+5])==":" ? "@" : "buffer","unverified","proc"))) {
                    [peek,currentToken] var kind = peek(currentToken,"$string");
                    [separate,kind] if (!separate && kind=="buffer") {
                        [graphProcs] var b = graphProcs(0,1);
                        [b] var bd = 27656+b;
                        [varLo,bd,need,integer] varLo[bd] = need(":") ? 0 : integer(2);
                        [varHi,bd,need,integer] varHi[bd] = need("..") ? 0 : integer(2);
                        [extent,bd,size,b] extent[bd] = size[b];
                        [varLo,varHi,bd,error,need] if (((varLo[bd]>0 || varHi[bd]<0) && error("buffer-size")) || need(";")) {}
                    }
                    else {
                    [mModuleForm,len,kind,separate,deferred,mRecords] var block = mModuleForm(len(kind)>4096 ? "" : kind,separate,deferred || mRecords[0]);
                    // Plain record projects may put the implementation in
                    // an earlier file than its record-valued intent.
                    [mRecords,kind] if (mRecords[0] && kind=="fn") { [] block=0; }
                    [block,separate] if (block<0 && separate) {
                        [cursor] var startAt = cursor[0];
                        [need] need("intent");
                        [readWord] var name = readWord(-2);
                        [mCatalogIntent,mIntentAt,name,startAt] var added =
                            mCatalogIntent(mIntentAt[0,1],mIntentAt[name,1],startAt);
                        [added,error] if (!added && error("limit")) {}
                        [added,issue,tokenPosition,tokens,startAt,name] if (added<0 && issue(tokenPosition(tokens[startAt]),"duplicate",name)) {}
                        // Discover only the first list. The regular parser
                        // will validate all tokens up to the saved endpoint.
                        [readWord] while (!readWord("{")) {
                            [cursor,end,error] if (cursor[0]>=end && error("expected-intent")) {}
                            [readWord] readWord(0);
                        }
                        [need] if (need("uses") || need("[")) {}
                        [mUseAt,name,cursor] mUseAt[name] = cursor[0];
                        [mIntentEnd,name,cursor] mIntentEnd[name] = cursor[0];
                        [] var depth = 1;
                        [depth] while (depth) {
                        [mIntentEnd,name,end,error] if (mIntentEnd[name]>=end && error("unterminated-intent")) {}
                            [mModuleBrace,depth,tokens,mIntentEnd,name,end] depth =
                                mModuleBrace(depth,tokens[mIntentEnd[name]],"{","}",mIntentEnd[name,1],end);
                        }
                        [setToken,cursor,currentToken,mIntentEnd,name,tokens] setToken(cursor,currentToken,mIntentEnd[name],tokens[mIntentEnd[name]]);
                    } else {
                        [block] if (block<0) {
                            [cursor] var st = cursor[0];
                            [] var ef = 0;
                            [] var aft = 0;
                            [kind] if (kind=="intent") {
                                [st] var q = st+1;
                                [] var dst = 0;
                                [q,end,aft] while (q<=end && !aft) {
                                    [tokens,q] var tq = tokens[q];
                                    [mEffectToken,tq,tokens,q] var tk = mEffectToken(tq,tokens[q-1],";","effects","}");
                                    [tk] if (tk==2) {
                                        [ef,issue,tokenPosition,tq] if (ef && issue(tokenPosition(tq),"duplicate","effects")) {}
                                        [setToken,cursor,currentToken,q,tokens] setToken(cursor,currentToken,q+1,tokens[q+1]);
                                        [edges] ef = edges();
                                        [need] need(";");
                                        [q] dst = q;
                                        [cursor] q = cursor[0];
                                    } else {
                                        [dst] if (dst) { [tokens,dst,tq] tokens[dst] = tq; [dst] dst = dst+1; }
                                        [q] q = q+1;
                                        [tk] if (tk==1) { [q] aft = q; }
                                    }
                                }
                                [ef] if (ef) { [setToken,cursor,currentToken,st,tokens] setToken(cursor,currentToken,st,tokens[st]); }
                            }
                            [graphFn] graphFn(0);
                            [ef] if (ef) {
                                [effectList,ns,ef] effectList[ns[0]] = ef;
                                [setToken,cursor,currentToken,aft,tokens] setToken(cursor,currentToken,aft,tokens[aft]);
                            }
                        } else {
                            [kind,error] if ((kind=="unverified" || kind=="buffer") && error("unverified-forbidden")) {}
                            [need,block,kind] need(kind=="map" ? "map" : block==2 ? "match" : block ? "proc" : "fn");
                            [] deferred = 1;
                            [] var id = 0;
                            [cursor] var nameAt = cursor[0];
                            [] var key = 0;
                            [] var signature = 0;
                            [separate] if (separate) {
                                [readWord] key = readWord(-2);
                                [need] need("implements");
                                [readWord] signature = readWord(-2);
                                [mCatalog] id = mCatalog[0]+1;
                                [id,error] if (id>4096 && error("limit")) {}
                            } else {
                                [readDeclaration] id = readDeclaration(0);
                                [need] need("implements");
                                [contract,id,readWord] contract[id] = readWord(-2);
                                [nodeCount,id] nodeCount[id] = 1;
                            }
                            [kind] if (kind=="map") {
                                [separate] if (!separate) { [fnName,id] key=fnName[id]; }
                                [need,readWord] var schema=need("on") ? 0 : readWord(-2);
                                [need,readWord] var member=need("(") ? 0 : readWord(-2);
                                [need] need(")");
                                [mRecords,mRecordMapField,schema,member,issue,tokenPosition,tokens,nameAt] if ((!mRecords[mRecordMapField(schema,member)] || mRecords[mRecordMapField(schema,"@")]) && issue(tokenPosition(tokens[nameAt]),"record-map-field",member)) {}
                                [mRecords,mRecordMapName,key,mRecordMapKey,schema,member] mRecords[mRecordMapName(key)]=mRecordMapKey(schema,member);
                                [mRecords] mRecords["@map"]=1;
                            }
                            [need] need("{");
                            [mModuleHeader,mBodyForm,id,mBodyStart,mBodyEnd,block,cursor] var depth = mModuleHeader(
                                mBodyForm[id,1],mBodyStart[id,1],mBodyEnd[id,1],block,cursor[0]);
                            [depth] while (depth) {
                                [mBodyEnd,id] var be = mBodyEnd[id];
                                [be,end,error] if (be>=end && error("unterminated-body")) {}
                                [block] if (block==2) {
                                    [mMatchOpening,mBodyForm,id,depth,tokens,be] mMatchOpening(
                                        mBodyForm[id,1],depth,tokens[be],"{","proof",tokens[be-1]);
                                }
                                [mModuleBrace,depth,tokens,be,mBodyEnd,id,end] depth =
                                    mModuleBrace(depth,tokens[be],"{","}",mBodyEnd[id,1],end);
                            }
                            [separate] if (separate) {
                                [mCatalogDefinition,mCatalog,mCatalogName,key,mProvider,signature,id,mSignature] var registered =
                                    mCatalogDefinition(mCatalog[0,1],mCatalogName[key,1],mProvider[signature,1],
                                        mCatalog[id,1],mSignature[id,1],key,signature);
                                [registered,issue,tokenPosition,tokens,nameAt,key,signature] if (registered<=0 && issue(tokenPosition(tokens[nameAt]),"duplicate",registered ? key : signature)) {}
                                [mHeaderAt,id,nameAt] mHeaderAt[id] = nameAt;
                            }
                            [setToken,cursor,currentToken,mBodyEnd,id,tokens] setToken(cursor,currentToken,mBodyEnd[id],tokens[mBodyEnd[id]]);
                        }
                    }
                    }
                }
            }
            [separate] if (separate) { [tails,i,mCatalog] tails[i] = mCatalog[0]; }
            else {
                [tails,i,cursor] tails[i] = cursor[0];
                [seq,wire,peek,currentToken] seq = seq || wire[0]==2 || peek(currentToken,"$string");
            }
        }
        [i] i = i+1;
    }
    [mCatalog] var mc = mCatalog[0];
    [separate] if (separate) {
        // Check the bijection before following a single declared edge.
        [mIntentAt,error] if (!mIntentAt[0] && error("missing-intent")) {}
        [] var g = 1;
        [g,mc] while (g<=mc) {
            [mIntentAt,mSignature,g,issue,tokenPosition,tokens,mHeaderAt] if (!mIntentAt[mSignature[g]] && issue(tokenPosition(tokens[mHeaderAt[g]]),"unknown-intent",mSignature[g])) {}
            [g] g = g+1;
        }
        [mIntentAt,mc] if (mIntentAt[0]!=mc) {
            [] var key = 1;
            [mIntentAt,key,mProvider] while (key<65535 && (!mIntentAt[key] || mProvider[key])) { [key] key = key+1; }
            [issue,tokenPosition,tokens,mIntentAt,key] issue(tokenPosition(tokens[mIntentAt[key]-1]),"missing-implementation",key);
        }
        [mEventPolicy,mCatalogName,entryName,issue] if (mEventPolicy[1] && (!mCatalogName[mEventPolicy[1]] ||
                entryName && entryName!=mEventPolicy[1]) && issue(mEventPolicy[0],"event-entry",mEventPolicy[1])) {}
        [] var pass = 1;
        [pass] while (pass>=0) {
            [] g = 1;
            [g,mc] while (g<=mc) {
                [mAssignSlot,mObject,g,mModulePublic,mCatalog,pass] var assigned = mAssignSlot(
                    mObject[0,1],mObject[g,1],mModulePublic[mCatalog[g]]!=0,pass);
                [assigned,error] if (assigned<0 && error("module-link")) {}
                [g] g = g+1;
            }
            [pass] pass = pass-1;
        }
        [mObject,mc,error] if (mObject[0]!=mc && error("module-link")) {}
        // Plan native inclusion only. Binding and proof admission still
        // check the real calls and their exact declared dependencies.
        [entryName] if (entryName) {
            [mCatalogName,entryName] var rootId = mCatalogName[entryName];
            [rootId,issue,entryName] if (!rootId && issue(1,"unknown-entry",entryName)) {}
            [mCatalogReach,mNeeded,rootId,mQueue] var tail = mCatalogReach(mNeeded[rootId,1],mQueue[0,1],0,rootId);
            [] var head = 0;
            [head,tail] while (head<tail) {
                [mUseAt,mSignature,mQueue,head] var list = mUseAt[mSignature[mQueue[head]]];
                [setToken,cursor,currentToken,list,tokens] setToken(cursor,currentToken,list,tokens[list]);
                [readWord] if (!readWord("]")) {
                    [] var more = 1;
                    [more] while (more) {
                        [mProvider,readWord] var callee = mProvider[readWord(-2)];
                        [callee] if (callee) {
                            [mCatalogReach,mNeeded,callee,mQueue,tail] tail = mCatalogReach(mNeeded[callee,1],mQueue[tail,1],tail,callee);
                        }
                        [readWord] more = readWord(",");
                    }
                    [need] need("]");
                }
                [head] head = head+1;
            }
            [mRip] mRip("jmp","module:entry");
        }
    }
    [mProjectLocks] if (mProjectLocks[2]) {
        [] var fileIndex=1;
        [fileIndex,fileCount] while (fileIndex<=fileCount[0]) {
            [mFileModule,fileIndex] var provider=mFileModule[fileIndex];
            [mPackageRow,provider] var base=mPackageRow(provider);
            [mPackageConflict,mProjectLocks,base] if (mPackageConflict(mProjectLocks[base+3,2],mProjectLocks[base])) {
                [capture] capture();
                [] var which=0;
                [which] while (which<2) {
                    [mProjectLocks,base,which] var claim=mProjectLocks[base+3+which];
                    [which,put] if (which && put(" vs ")) {}
                    [put,mModuleName,provider] put(mModuleName[provider]);
                    [put] put("@");
                    [quote,claim,mProjectLocks,base] quote(claim ? claim%65536 : mProjectLocks[base]);
                    [claim] var hop=claim/65536;
                    [hop] while (hop) {
                        [put] put(" <- ");
                        [put,mModuleName,hop] put(mModuleName[hop]);
                        [mModuleLast,hop] hop=mModuleLast[hop];
                    }
                    [which] which=which+1;
                }
                [issue,mModuleLine,provider,finish] issue(mModuleLine[provider],"package-conflict",finish());
            }
            [fileIndex] fileIndex=fileIndex+1;
        }
        [preview,mProjectLocks,mFlags,issue,root] if (!preview && !mProjectLocks[0] && !mFlags[11] && issue(1,"package-lock-required",root)) {}
    }
    // Small projects keep the shared contract prefix. Larger projects
    // link one file at a time, with only its direct providers in memory.
    [mCatalog] var rolling = mCatalog[0]>1024;
    [arg] var cmd = arg(1);
    [cmd,mFlags,preview,projectPolicy,mProjectLocks] var wantContracts = mProjectLocks[2] || cmd=="contracts" || cmd=="preview-contracts" || mFlags[5] || !preview && projectPolicy[1];
    [cmd,mFlags,preview,projectPolicy,mProjectLocks] var wantEffects = mProjectLocks[2] || cmd=="effects" || cmd=="preview-effects" || mFlags[6] || !preview && projectPolicy[2];
    [edgeTop] var permanent = edgeTop[0];
    [] var hitTotal = 0;
    [] var batch = 1;
    [batch] while (batch) {
        [rolling,tails,batch] var before = rolling ? tails[batch-1] : 0;
        [rolling,tails,batch,mCatalog] var stopAt = rolling ? tails[batch] : mCatalog[0];
        [] var importedEnd = 0;
        [separate] if (separate) {
            [before] var sourceId = before+1;
            [rolling,sourceId,stopAt] while (rolling && sourceId<=stopAt) {
                [mUseAt,mSignature,sourceId] var pos = mUseAt[mSignature[sourceId]];
                [setToken,cursor,currentToken,pos,tokens] setToken(cursor,currentToken,pos,tokens[pos]);
                [readWord] if (!readWord("]")) {
                    [] var more = 1;
                    [more] while (more) {
                        [readWord] var requested = readWord(-2);
                        [mProvider,requested] var index = mProvider[requested];
                        [index,before,stopAt] if (index && (index<=before || index>stopAt)) {
                            [mCatalogStage,mStaged,index,batch,before,stopAt,mStamp,mLive] var staged =
                                mCatalogStage(mStaged[index,1],batch,index,before,stopAt,mStamp[index],mLive[0]);
                            [staged,issue,tokenPosition,tokens,mHeaderAt,sourceId,requested] if (staged<0 && issue(tokenPosition(tokens[mHeaderAt[sourceId]]),staged== -2 ? "missing-import" : "limit",staged== -2 ? requested : "module signatures")) {}
                            [staged] if (staged) {
                                [mLive,staged,index] mLive[staged] = index;
                                [mLive,staged] mLive[0] = staged;
                            }
                        }
                        [readWord] more = readWord(",");
                    }
                    [need] need("]");
                }
                [sourceId] sourceId = sourceId+1;
            }
            [stopAt,before,mLive] var liveCount = stopAt-before+mLive[0];
            [liveCount,issue,tokenPosition,tokens,mHeaderAt,stopAt] if (liveCount>1024 && issue(tokenPosition(tokens[mHeaderAt[stopAt]]),"limit","module signatures")) {}
            [] var rowId = 1;
            [rowId,liveCount] while (rowId<=liveCount) {
                [rowId,mLive] var imported = rowId<=mLive[0];
                [imported,mLive,rowId,before] var g = imported ? mLive[rowId] : before+rowId-mLive[0];
                [mLive,rowId,g] mLive[rowId] = g;
                [mSignature,g] var key = mSignature[g];
                [mIntentAt,key] var start = mIntentAt[key]-1;
                [setToken,cursor,currentToken,start,tokens] setToken(cursor,currentToken,start,tokens[start]);
                [graphFn] graphFn(0);
                [cursor,mIntentEnd,key,error] if (cursor[0]!=mIntentEnd[key] && error("module-intent")) {}
                [mHeaderAt,g] var at = mHeaderAt[g];
                [setToken,cursor,currentToken,at,tokens] setToken(cursor,currentToken,at,tokens[at]);
                [readDeclaration] var f = readDeclaration(0);
                [contract,f,key] contract[f] = key;
                [nodeCount,f] nodeCount[f] = 1;
                [mLinkSlot,f,mObject,g] mLinkSlot[f] = mObject[g];
                [reached,f,mNeeded,g] reached[f] = mNeeded[g];
                [f,rowId,ns,fnName,mCatalog,g,intentName,key,error] if ((f!=rowId || ns[0]!=f || fnName[f]!=mCatalog[g] || intentName[f]!=key) && error("module-link")) {}
                [imported] if (imported) {
                    [mCatalogImport,mStamp,g,f,state,mProofRank,schedule,mImportPeak,interfaceMatch] mCatalogImport(
                        mStamp[g],f,state[f,1],mProofRank[f,1],schedule[f-1,1],mImportPeak[f,1],interfaceMatch[f,1]);
                    [eTop] importedEnd = eTop[0];
                }
                // An out-of-window function name is still reserved.
                [] var p = 0;
                [rolling,p,inputs,f] while (rolling && p<inputs[f]) {
                    [parameter,f,p] var param = parameter[f*8+p];
                    [mCatalogName,param,issue,argLine,f,p] if (mCatalogName[param] && issue(argLine[f*8+p],"reserved",param)) {}
                    [p] p = p+1;
                }
                [rowId] rowId = rowId+1;
            }
            [scheduled,mLive] scheduled[0] = mLive[0];
            [mProofProgress,mLive] mProofProgress[0] = mLive[0];
        }
        [rolling,ns,nf,seq] if (!rolling && !ns[0] && (nf[0] || !seq)) { [error] error("missing-intent"); }
        [pureCount,nf] pureCount[0] = nf[0];
        // Capture group identity at each parameter before linking plain
        // field names. Slot 65536+p is disjoint from every interned name.
        [mRecords] if (mRecords[0]) {
            [] var owner = 1;
            [owner,ns] while (owner<=ns[0]) {
                [intentName,owner] var iname = intentName[owner];
                [] var n = 0;
                [n,inputs,owner] while (n<inputs[owner]) {
                    [owner,n] var p = owner*8+n;
                    [parameter,p] var key = parameter[p];
                    [mRecords,key] var prefix = mRecords[key];
                    [mRecords,mRecordSymbol,iname,n] if (!n && mRecords["@result"] && mRecords[mRecordSymbol(iname,"@result",0)]) { [] prefix=0; }
                    [prefix] if (prefix>0 && prefix<=65535) {
                        [mRecords,mRecordSymbol,iname,prefix] var schema =
                            mRecords[mRecordSymbol(iname,prefix,0)]-1;
                        [mRecords,mRecordSymbol,schema,key] var descriptor = -mRecords[mRecordSymbol(schema,key,1)];
                        [mRecordShape,mRecords,p,schema,key,descriptor] mRecordShape(mRecords[65536+p,1],schema,key,descriptor);
                        [rolling,owner,mLive] if (rolling && owner>mLive[0]) {
                            [mSavedField,mLive,owner,n,descriptor] mSavedField[mLive[owner]*8+n] = descriptor;
                        }
                        // A nested projection may precede the formal. Walk
                        // only this leaf's actual parents before any reuse.
                        [schema] var parent = schema;
                        [len,prefix] var start = len(prefix)+1;
                        [start] var k = start;
                        [] var trail = 0;
                        [byte,key,k] while (byte(key,k)) {
                            [byte,key,k] if (byte(key,k)==46) {
                                [part,key,k] var branch = part(key,0,k);
                                [mRecordChild,mRecords,mRecordSymbol,parent,part,key,start,k,iname,branch] parent = mRecordChild(
                                    mRecords[mRecordSymbol(parent,part(key,start,k-start),2)],
                                    mRecords[mRecordSymbol(iname,branch,0)]);
                                [parent,issue,intentLine,owner,branch] if (!parent && issue(intentLine[owner],"record-binding",branch)) {}
                                [mRecordTrail,trail,parent] trail = mRecordTrail(trail,parent);
                                [k] start = k+1;
                            }
                            [k] k = k+1;
                        }
                        [trail] if (trail) { [mRecords,mRecordSymbol,schema,key,trail] mRecords[mRecordSymbol(schema,key,3)] = trail; }
                    }
                    [n] n = n+1;
                }
                [owner] owner = owner+1;
            }
        }
        [link] link();
        [mRecords] if (mRecords["@map"]) {
            [] var f=1;
            [f,nf] while (f<=nf[0]) {
                [fnName,f] var fnId=fnName[f];
                [mRecordMapName,fnId] var mk=mRecordMapName(fnId);
                [mRecords,mk] var mapKey=mRecords[mk];
                [mRecordSymbol,fnId] var wh=mRecordSymbol(fnId,"@whole",0);
                [mRecords,contract,f,mRecordSymbol] var full=mRecords["@result"] ? mRecords[mRecordSymbol(contract[f],"@result",0)] : 0;
                [full] if (full) {
                    [mapKey,mRecords,wh,entryName,fnId,mEventPolicy,issue,fnLine,f] if ((mapKey && !mRecords[wh] || entryName==fnId || mEventPolicy[1]==fnId) && issue(fnLine[f],"record-result-context",fnId)) {}
                    [full] mapKey=full;
                    [mRecords,mk,full] mRecords[mk]=full;
                    [mRecords,wh,mRecordSymbol,contract,f] mRecords[wh]=mRecords[mRecordSymbol(contract[f],"@base",0)];
                }
                [mapKey] if (mapKey) {
                    [spec,f] var s=spec[f];
                    [s] var p=s*8;
                    [mRecords,mRecordMapField,mapKey] var fieldType=mRecords[mRecordMapField(mapKey/65536,mapKey%65536)];
                    [mRecordMapSignature,fieldType,paramUnit,p,realVar,parameterRow,outUnit,s,realOutLow,arity,f,issue,fnLine,fnId] if (!mRecordMapSignature(
                            fieldType,paramUnit[p],realVar[parameterRow(p)],outUnit[s],realOutLow[s],arity[f]) &&
                            issue(fnLine[f],"record-map-type",fnId)) {}
                    [p,s,arity,f] while (p<s*8+arity[f]) {
                        [extent,parameterRow,p,paramUnit,mRecords,issue,fnLine,f,fnId] if ((extent[parameterRow(p)] || paramUnit[p]=="$string" || mRecords[65536+p]) && issue(fnLine[f],"record-map-parameter",fnId)) {}
                        [p] p=p+1;
                    }
                }
                [f] f=f+1;
            }
        }
        [mEnums] if (mEnums[0]) {
            [] var s = 1;
            [s,ns] while (s<=ns[0]) {
                [] var n = 0;
                [n,inputs,s] while (n<=inputs[s]) {
                    [n,inputs,s] var output = n==inputs[s];
                    [s,n] var p = s*8+n;
                    [output,outUnit,s,paramUnit,p] var unit = output ? outUnit[s] : paramUnit[p];
                    [mEnumRange,mEnumIndex,unit,output,realOutLow,s,realVar,parameterRow,p,outLo,lower,outHi,upper,issue,intentLine] if (!mEnumRange(
                            mEnumIndex[unit]/65536,output ? realOutLow[s]!=0 : realVar[parameterRow(p)]!=0,
                            output ? outLo[s] : lower[p],output ? outHi[s] : upper[p]) &&
                            issue(intentLine[s],"enum-range",unit)) {}
                    [n] n = n+1;
                }
                [s] s = s+1;
            }
        }
        [mEventPolicy,rolling,fnIndex,mLive] if (mEventPolicy[1] && (!rolling || fnIndex[mEventPolicy[1]]>mLive[0])) {
            [mEventPolicy] var handler = mEventPolicy[1];
            [fnIndex,handler] var candidate = fnIndex[handler];
            [arity,candidate] var params = arity[candidate];
            [spec,candidate] var sc = spec[candidate];
            [sc,params] var input = params ? sc*8+params-1 : 0;
            [mEventPolicy] var evLine = mEventPolicy[0];
            [mEventPolicy] var ep2 = mEventPolicy[2];
            [mEventPolicy] var ep4 = mEventPolicy[4];
            [mEventPolicy] var ep12 = mEventPolicy[12];
            [mEventPolicy] var ep13 = mEventPolicy[13];
            [ep4] var reported = ep4!=0;
            [extent,parameterRow,input] var lastWidth = input ? extent[parameterRow(input)] : 0;
            [params,input,reported] var payload = params<=reported ? 0 : input-reported;
            [mStartup,params,lastWidth,reported,mRecords,payload,input,ep13] var startup =
                mStartup(params,ep13 ? 0 : lastWidth,1,reported,mRecords[65536+payload],mRecords[65536+input]);
            [mEventInputs,payload,parameter,ep2,ep13,reported,paramUnit,input,ep4,realVar,parameterRow,lower,upper,lastWidth] var validInput =
                mEventInputs(payload && parameter[payload]==ep2,ep13 ? 2 : reported,paramUnit[payload]=="$string",
                    parameter[input]==ep4,input && paramUnit[input]=="InputStatus" && !realVar[parameterRow(input)],
                    lower[input],upper[input],lastWidth);
            [ep13,candidate] if (ep13 && candidate) {
                [outUnit,sc] var resultKind=outUnit[sc];
                [payload,updateCount,mRecords,resultKind,byte,issue,evLine,ep2] if ((!payload || updateCount[payload] ||
                        mRecords[65536+payload] || resultKind=="$string" || byte(resultKind,0)==64) &&
                        issue(evLine,"event-import",ep2)) {}
                [sc] var abiField=sc*8;
                [abiField,input] while (abiField<=input) {
                    [paramUnit,lengthName,parameterRow,abiField,issue,evLine,parameter] if ((paramUnit[abiField]=="$string" || lengthName[parameterRow(abiField)]) &&
                            issue(evLine,"event-import",parameter[abiField])) {}
                    [abiField] abiField=abiField+1;
                }
            }
            [mEventPolicy,candidate] if (mEventPolicy[10] && candidate) {
                [reported,payload,issue,evLine,handler] if ((!reported || !payload) && issue(evLine,"event-parameter",handler)) {}
                [parameterRow,payload] var prPay=parameterRow(payload);
                [mEventPolicy,extent,prPay] mEventPolicy[11]=extent[prPay];
                [ep12] if (ep12) {
                    [startup,issue,evLine,handler] if (startup<1 && issue(evLine,"event-output",handler)) {}
                    [payload] var ack=payload-1;
                    [parameterRow,ack] var prAck=parameterRow(ack);
                    [mFileEventOutput,parameter,ack,ep12,paramUnit,extent,prAck,realVar,mRecords,outUnit,realOutLow,sc,mEventPolicy,lower,upper,outLo,outHi,issue,evLine] if (!mFileEventOutput(
                            parameter[ack]==ep12 && !paramUnit[ack] && !extent[prAck] && !realVar[prAck] && !mRecords[65536+ack],
                            !outUnit[sc] && !realOutLow[sc],mEventPolicy[11],
                            lower[ack],upper[ack],outLo[sc],outHi[sc]) && issue(evLine,"event-output",ep12)) {}
                    [startup] startup=startup-1;
                }
                [mFileEventInputs,parameter,payload,paramUnit,realVar,prPay,lower,upper,mEventPolicy,indexUnit,lengthName,ep12,updateCount,lastWidth] validInput =
                    mFileEventInputs(parameter[payload,2],paramUnit[payload,2],realVar[prPay,2],lower[payload,2],upper[payload,2],
                        mEventPolicy[0,14],indexUnit[prPay] || lengthName[prPay] || !ep12 && updateCount[payload] ? 0 : ep12 ? 2 : 1,lastWidth);
            }
            [candidate,mFileModule,mSourcePages,mSourceOwner,fnLine] var owner = candidate ? mFileModule[mSourceOwner(fnLine[candidate],mSourcePages[fnLine[candidate]/32768])] : 0;
            [owner,mModuleEntry,mModulePublic,handler,mModuleIndex,mFlags] var visible =
                !owner || mModuleEntry(owner,mModulePublic[handler],mModuleIndex[mFlags[10]]);
            [mEventBinding,candidate,entryName,handler,visible,startup,validInput] var bound = mEventBinding(
                candidate,!entryName || entryName==handler,visible,startup,validInput==1);
            [bound] if (bound<0) {
                [issue,evLine,mEventError,bound,validInput,ep4,ep2,handler] return issue(evLine,mEventError(bound),bound== -3 ? (validInput<0 ? ep4 : ep2) : handler);
            }
            [mEnumIndex] var statusId = mEnumIndex["InputStatus"]%65536;
            [reported,statusId,mEventPolicy] if (reported && statusId && !mEventPolicy[10]) {
                [] var code = 0;
                [code] while (code<6) {
                    [mEnumInput,code] var label = mEnumInput(code);
                    [edge,statusId,code,label,issue,evLine] if (edge[statusId+code]!=label && issue(evLine,"event-enum",label)) {}
                    [code] code = code+1;
                }
            }
            [mEventId,bound] mEventId[0] = bound;
            [mEventPolicy,startup] mEventPolicy[5] = startup;
        }
        [nf] var nf0 = nf[0];
        [separate] if (separate) {
            [eTop,rolling] var floorId = rolling ? 0 : eTop[0];
            [edgeTop,rolling,permanent] var edgeFloor = rolling ? permanent : edgeTop[0];
            [batch] var fileId = batch;
            [mLive] var prior = mLive[0];
            [fileId,fileCount,rolling,batch] while (fileId<=(rolling ? batch : fileCount[0])) {
                [tails,fileId,rolling,nf0] var last = rolling ? nf0 : tails[fileId];
                [resolve,prior,last,fileId,floorId,remaining,importedEnd] remaining = resolve(prior,last,1,fileId==1 ? 0 : floorId,remaining,importedEnd);
                [prior] var f = prior+1;
                [f,last] while (f<=last) {
                    [rolling] if (rolling) {
                        [mLive,f] var g = mLive[f];
                        [multiResult,f,issue,intentLine,intentName] if (multiResult[f] && issue(intentLine[f],"unique-intent-required",intentName[f])) {}
                        [mCatalogPublish,mStamp,g,mProofRank,f,prior,last,peakCells,interfaceMatch] var published =
                            mCatalogPublish(mStamp[g,1],mProofRank[f],prior,last,peakCells[f],interfaceMatch[f]);
                        [published,error] if (!published && error("module-order")) {}
                        [mReportOrder,before,mProofRank,f,prior,g] mReportOrder[before+mProofRank[f]-prior] = g;
                        [mReportOrder] mReportOrder[0] = mReportOrder[0]+1;
                        [mReportPaths,g,paths,f] mReportPaths[g] = paths[f];
                        [mReportSplit,g,split,f] mReportSplit[g] = split[f];
                        [mEventId,f,wantContracts] if (f==mEventId[0] || wantContracts) {
                            [capture] capture();
                            [showSource,f] showSource(f,2);
                            [mSavedContract,g,finish] mSavedContract[g] = finish();
                        }
                        [mEventId,f,wantEffects] if (f==mEventId[0] || wantEffects) {
                            [capture] capture();
                            [effectRecord,f] effectRecord(f,2);
                            [mSavedEffect,g,finish] mSavedEffect[g] = finish();
                        }
                    }
                    [reached,f,mFunction] if (reached[f] && mFunction(f)) {}
                    [f] f = f+1;
                }
                // Generate the entry before discarding its guard, but publish
                // nothing until all members and all requested locks pass.
                [rolling,entryName] if (rolling && entryName) {
                    [fnIndex,entryName] var candidate = fnIndex[entryName];
                    [candidate,prior] if (candidate>prior) {
                        [mModuleEntry,mFileModule,fileId,mModulePublic,entryName,mModuleIndex,mFlags,issue,fnLine,candidate] if (!mModuleEntry(
                                mFileModule[fileId],mModulePublic[entryName],mModuleIndex[mFlags[10]]) &&
                                issue(fnLine[candidate],"module-entry",entryName)) {}
                        [mMark] mMark("module:entry");
                        [mApplication,candidate] mApplication(candidate);
                    }
                }
                [fileId,fileCount] if (fileId<fileCount[0]) {
                [eTop] var e = eTop[0];
                [e,floorId] while (e>floorId) {
                    [mModuleClear,child,e,slot,target,evalValue,realText,realExpr] mModuleClear(
                        child[e*8,8],slot[e,1],target[e,1],evalValue[e,1],realText[e,1],realExpr[e,1]);
                    [mModuleRetire,eTop,floorId,op,e,val,loc,height,count,writeSite] e = mModuleRetire(
                        eTop,floorId,op[e,1],val[e,1],loc[e,1],height[e,1],count[e,1],writeSite[e,1]);
                }
                // All reachable bodies have been emitted and every body has
                // been verified. The next batch starts with empty local rows.
                [stTop] var line = stTop[0];
                [line] while (line) {
                    [mClearFields,line,action,stLine,deps,lhs,rhs,yes,no,after] mClearFields(
                        action[line,1],stLine[line,1],deps[line,1],lhs[line,1],rhs[line,1],yes[line,1],no[line,1],after[line,1]);
                    [mRecords,line] mRecords[76808+line]=0;
                    [mClearFields,line,variable,varLine,varLo,varHi,extent,lengthName,lengthSlot,heapCells] mClearFields(
                        variable[line,1],varLine[line,1],varLo[line,1],varHi[line,1],extent[line,1],lengthName[line,1],lengthSlot[line,1],heapCells[line,1]);
                    [mClearFields,line,typed,varSlot,memOffset,invDeps,invExpr,rankDeps,rankExpr,scopeAt] mClearFields(
                        typed[line,1],varSlot[line,1],memOffset[line,1],invDeps[line,1],invExpr[line,1],rankDeps[line,1],rankExpr[line,1],scopeAt[line,1]);
                    [mClearFields,line,invLine,rankLine,statementAfter,lastStore,localTag,loopKind,realVar,realTyped] mClearFields(
                        invLine[line,1],rankLine[line,1],statementAfter[line,1],lastStore[line,1],localTag[line,1],loopKind[line,1],realVar[line,1],realTyped[line,1]);
                    [mPopStatement,stTop,line,realLow,realHigh,varUnit,indexUnit] line = mPopStatement(
                        stTop,realLow[line,1],realHigh[line,1],varUnit[line,1],indexUnit[line,1]);
                }
                [edgeTop] var linkId = edgeTop[0];
                [linkId,edgeFloor] while (linkId>edgeFloor) {
                    [edge,linkId] var key = edge[linkId];
                    [rolling] if (rolling) { [mCatalogEdge,edgeIndex,key,edgeWindow] mCatalogEdge(edgeIndex[key,1],edgeWindow); }
                    [mPopEdge,edgeTop,edgeFloor,edge,linkId,seen,edgeIndex,key,edgeWindow] linkId = mPopEdge(
                        edgeTop,edgeFloor,edge[linkId,1],seen[linkId,1],edgeIndex[key,1],edgeWindow);
                }
                }
                [last] prior = last;
                [fileId] fileId = fileId+1;
            }
        } else {
            [resolve,nf0,remaining] remaining = resolve(0,nf0,0,0,remaining,0);
        }
        // No unexamined suffix may remain, even with an empty final batch.
        [mProofRange,nf0,scheduled,mProofProgress,error] if (!mProofRange(nf0,nf0,nf0,scheduled[0],mProofProgress[0]) && error("module-order")) {}
        [rolling] if (rolling) {
            [hitTotal,proofHits] hitTotal = hitTotal+proofHits[0];
            [proofHits] proofHits[0] = 0;
        }
        [rolling,batch,fileCount] if (rolling && batch<fileCount[0]) {
            // Clear all fields whose validity was tied to this window.
            // The manifest, tokens, proof stamps and image survive intact.
            [nf0] var f = nf0;
            [f] while (f) {
                [f,inputs] var p = f*8+inputs[f];
                [f,p] while (p>f*8) {
                    [p] p = p-1;
                    [parameterRow,p] var d = parameterRow(p);
                    [mClearFields,p,argLine,parameter,lower,upper,paramUnit,updateCount,mRecords,realTyped,d] mClearFields(
                        argLine[p,1],parameter[p,1],lower[p,1],upper[p,1],paramUnit[p,1],updateCount[p,1],mRecords[65536+p,1],realTyped[d,1]);
                    [mClearFields,d,varLo,varHi,varUnit,indexUnit,extent,realVar,realLow,realHigh] mClearFields(
                        varLo[d,1],varHi[d,1],varUnit[d,1],indexUnit[d,1],extent[d,1],realVar[d,1],realLow[d,1],realHigh[d,1]);
                    [lengthName,d] lengthName[d] = 0;
                    [lengthSlot,d] lengthSlot[d] = 0;
                    [lastStore,d] lastStore[d] = 0;
                }
                [f] var j = f*64;
                [j,f] while (j<f*64+64) {
                    [mClear16,local,j] mClear16(local[j,16]);
                    [j] j = j+16;
                }
                [f] var k = f*16;
                [mClear16,updateParam,k] mClear16(updateParam[k,16]);
                [mClear16,updateIndex,k] mClear16(updateIndex[k,16]);
                [mClear16,updateValue,k] mClear16(updateValue[k,16]);
                [mClear16,updateLine,k] mClear16(updateLine[k,16]);
                [f,nodeCount] var n = f*32+nodeCount[f];
                [n,f] while (n>f*32) {
                    [n] n = n-1;
                    [mClearFields,n,nodeName,nodeLine,nodeExpr,nodeDeps,nodeIdLine,order,wave,declaredUnit] mClearFields(
                        nodeName[n,1],nodeLine[n,1],nodeExpr[n,1],nodeDeps[n,1],nodeIdLine[n,1],order[n,1],wave[n,1],declaredUnit[n,1]);
                    [nodeUnit,n] nodeUnit[n] = 0;
                    [realNode,n] realNode[n] = 0;
                }
                [intentIndex,intentName,f] intentIndex[intentName[f]] = 0;
                [effectList,f] effectList[f] = 0;
                [mClearFields,f,mLive,mLinkSlot,reached,mProofRank,interfaceMatch,exempt,mImportPeak,fnIndex,fnName] mClearFields(
                    mLive[f,1],mLinkSlot[f,1],reached[f,1],mProofRank[f,1],interfaceMatch[f,1],exempt[f,1],mImportPeak[f,1],fnIndex[fnName[f],1]);
                [mClearFields,f,fnName,fnLine,arity,uses,intentName,intentLine,spec,impl] mClearFields(
                    fnName[f,1],fnLine[f,1],arity[f,1],uses[f,1],intentName[f,1],intentLine[f,1],spec[f,1],impl[f,1]);
                [mClearFields,f,contract,wide,inputs,outLo,outHi,outUnit,pre,post] mClearFields(
                    contract[f,1],wide[f,1],inputs[f,1],outLo[f,1],outHi[f,1],outUnit[f,1],pre[f,1],post[f,1]);
                [mClearFields,f,realOutLow,realOutHigh,realUse,preLine,postLine,multiResult,nodeCount,body] mClearFields(
                    realOutLow[f,1],realOutHigh[f,1],realUse[f,1],preLine[f,1],postLine[f,1],multiResult[f,1],nodeCount[f,1],body[f,1]);
                [mClearFields,f,split,splitSlot,cut,splitLine,state,visitParent,schedule,orderedUse] mClearFields(
                    split[f,1],splitSlot[f,1],cut[f,1],splitLine[f,1],state[f,1],visitParent[f,1],schedule[f-1,1],orderedUse[f,1]);
                [mClearFields,f,paths,solution,cellsUsed,viewCells,updateSize,writeCount,peakCells,ownedText] mClearFields(
                    paths[f,1],solution[f,1],cellsUsed[f,1],viewCells[f,1],updateSize[f,1],writeCount[f,1],peakCells[f,1],ownedText[f,1]);
                [f] f = f-1;
            }
            [mLive] mLive[0] = 0;
            [ns] ns[0] = 0;
            [nf] nf[0] = 0;
            [mEventId] mEventId[0] = 0;
            [batch] batch = batch+1;
        } else { [] batch = 0; }
    }
    [rolling] if (rolling) {
        [mc,mReportOrder,error] if (mReportOrder[0]!=mc && error("module-order")) {}
        [mc,pureCount] pureCount[0] = mc;
        [proofHits,hitTotal] proofHits[0] = hitTotal;
    }
    [remaining,issue,root] if (remaining && issue(1,"enum-expression",root)) {}
    [seq] if (seq) {
        [nf,mProcedureLimit,pureCount] nf[1] = mProcedureLimit(pureCount[0]);
        [eTop] var rawExpr = eTop[0];
        [fileCount] var j = fileCount[0]!=0;
        [j,fileCount] while (j<=fileCount[0]) {
            [setToken,cursor,currentToken,tails,j,tokens] setToken(cursor,currentToken,tails[j],tokens[tails[j]]);
            [graphProcs,wire] graphProcs(wire[0],0);
            [j] j = j+1;
        }
        [wire,need,peek,currentToken,error] if (wire[0] && (need("}") || (peek(currentToken,"$string") && error("trailing-data")))) {}
        [nf,pureCount,error] if (nf[0]==pureCount[0] && error("missing-procedure")) {}
        // Raw buffers still require a literal slice width. Never allow
        // the interned name to be interpreted as a literal by bindBuffers.
        [rawExpr,eTop] while (rawExpr<eTop[0]) {
            [rawExpr] rawExpr = rawExpr+1;
            [op,rawExpr,child,issue,loc,val] if (op[rawExpr]=="slice" && op[child[rawExpr*8+1]]!="num" && issue(loc[rawExpr],"slice-length",val[rawExpr])) {}
        }
        [checkProcs] checkProcs();
        [pureCount] var checkedFn = pureCount[0];
        [checkedFn] while (checkedFn) {
            [boundaryUse,checkedFn,arity] var pos = boundaryUse[checkedFn] ? arity[checkedFn] : 0;
            [pos] while (pos) {
                [pos] pos = pos-1;
                [lengthName,parameterRow,spec,checkedFn,pos,issue,fnLine,fnName] if (lengthName[parameterRow(spec[checkedFn]*8+pos)] && issue(fnLine[checkedFn],"array-boundary",fnName[checkedFn])) {}
            }
            [checkedFn] checkedFn = checkedFn-1;
        }
    }
    [seq] return seq;
}
