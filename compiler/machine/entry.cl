// Options are unique. Only values 4..7 take an argument.
intent MachineOption(key: string) -> 0..8 {
    uses [];
    ensures result == (key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : key=="--incremental" ? 8 : 0);
}
fn mOption implements MachineOption {
    return [key] = key=="--strict" ? 1 : key=="--allow-procedures" ? 2 :
        key=="--self" ? 3 : key=="--target" ? 4 : key=="--require-contracts" ? 5 :
        key=="--require-effects" ? 6 : key=="-o" ? 7 : key=="--incremental" ? 8 : 0;
}

// RBP-relative displacements use a signed byte down to -128. Larger
// slots use the signed 32-bit displacement supplied to mDword.
intent MachineDisplacement(position: 0..63) -> -512..248 {
    uses [];
    ensures result == (position < 16 ? 256 - 8*(position+1) : -8*(position+1))
        && (position < 16 ? result >= 128 : result < -128);
}
proc mDisplacement implements MachineDisplacement {
    [position] if (position<16) {
        [position] return 248-8*position;
    }
    [position] return -8*(position+1);
}

// Arguments are pushed in source order. Negative displacements keep the
// 64 writable local cells separate from the caller's evaluation stack.
buffer mBuiltin[65536];
buffer mHost[1];
buffer mOutput[1];
buffer mFlags[9];
buffer mNextOutput[1];
buffer mInteractive[1];

unverified proc mLocal(j,writing) uses [mDisplacement,mRaw,mByte,mDword] {
    [mDisplacement,j] var offset = mDisplacement(j);
    [j] if (j<16) {
        [mRaw,writing] mRaw(writing ? "488945" : "488b45");
        [mByte,offset] return mByte(offset);
    }
    [mRaw,writing] mRaw(writing ? "488985" : "488b85");
    [mDword,offset] return mDword(offset);
}
unverified proc mPrologue(f) uses [spec,mRip,mRaw,mIf,arity,mByte,mLocal] {
    [spec,f] if (!spec[f]) {
        [mRip] mRip(139,0,"depth");
        [mRaw] mRaw("483d80010000");
        [mIf] mIf(3,"fault:call depth");
        [mRaw] mRaw("48ffc0");
        [mRip] mRip(137,0,"depth");
    }
    [mRaw] mRaw("55 4889e5 4881ec00020000");
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [mRaw] mRaw("488b45");
        [mByte,arity,f,j] mByte(8*(1+arity[f]-j));
        [mLocal,j] mLocal(j,1);
        [j] j = j+1;
    }
    [] return 0;
}
unverified proc mReturn(f) uses [spec,mRaw,mRel] {
    [spec,f] if (!spec[f]) {
        [mRaw] mRaw("48ff0d");
        [mRel] mRel("depth");
    }
    [mRaw] return mRaw("c9c3");
}

// RAX holds the candidate. Use signed comparisons up to the i64 endpoints.
unverified proc mGuard(p,fault) uses [mImm,lower,mRR,mIf,upper] {
    [mImm,lower,p] mImm(1,lower[p]);
    [mRR] mRR(57,0,1);
    [mIf,fault] mIf(12,fault);
    [mImm,upper,p] mImm(1,upper[p]);
    [mRR] mRR(57,0,1);
    [mIf,fault] return mIf(15,fault);
}

unverified proc mElements(j,p,w,reading) uses [mLocal,mRR,mImm,mFresh,mMark,mArgument,mGuard,mRaw,mSpace,mAppend,mIf] {
    [mLocal,j] mLocal(j,0);
    [mRR] mRR(137,13,0);
    [mImm,w] mImm(14,w);
    [mFresh] var again = mFresh();
    [mMark,again] mMark(again);
    [reading] if (reading) {
        [mArgument] mArgument(0);
        [mGuard,p] mGuard(p,"bad");
        [mRaw] mRaw("49894500");
    } else {
        [mSpace] mSpace();
        [mRaw] mRaw("498b4500");
        [mAppend] mAppend(0);
    }
    [mRaw] mRaw("4983c508 49ffce");
    [mIf,again] return mIf(5,again);
}

unverified proc mCheckedCall(f,fault) uses [spec,pre,mExpr,mRR,mIf,arity,mLocal,mPush,mCall,mRaw,mByte] {
    [spec,f] var s = spec[f];
    [pre,s] if (pre[s]) {
        [mExpr,f,pre,s] mExpr(f,pre[s]);
        [mRR] mRR(133,0,0);
        [mIf,fault] mIf(4,fault);
    }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [mLocal,j] mLocal(j,0);
        [mPush] mPush(0);
        [j] j = j+1;
    }
    [mCall,f] mCall(65536+f);
    [j] if (j) {
        [mRaw] mRaw("4883c4");
        [mByte,j] mByte(8*j);
    }
    [] return 0;
}

unverified proc mApplication(f) uses [spec,mConsoleStart,entryOffset,arity,extent,parameterRow,mRaw,mRip,mBss,mLocal,mElements,updateCount,paramUnit,mArgument,mGuard,mCheckedCall,outUnit,mBegin,mAppend,mFinish] {
    [spec,f] var s = spec[f];
    [mConsoleStart,entryOffset,arity,f,extent,parameterRow,s] mConsoleStart(entryOffset(1,arity[f],extent[parameterRow(s*8),8]));
    [mRaw] mRaw("55 4889e5 4881ec00020000");
    [] var j = 0;
    [] var changed = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [extent,parameterRow,p] var w = extent[parameterRow(p)];
        [w] if (w) {
            [mRip,mBss,w] mRip(141,0,mBss(8*w));
            [mLocal,j] mLocal(j,1);
            [mElements,j,p,w] mElements(j,p,w,1);
            [updateCount,p] if (updateCount[p]) {
                [changed,w] changed = changed+w;
            }
        } else {
            [paramUnit,p] var asText = paramUnit[p]=="$string";
            [mArgument,asText] mArgument(asText);
            [asText] if (!asText) {
                [mGuard,p] mGuard(p,"bad");
            }
            [mLocal,j] mLocal(j,1);
        }
        [j] j = j+1;
    }
    [mCheckedCall,f] mCheckedCall(f,"bad");
    [outUnit,s] var isText = outUnit[s]=="$string";
    [mBegin,isText,changed] mBegin((isText ? 4096 : 20)+21*changed);
    [mAppend,isText] mAppend(isText);
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var key = s*8+j;
        [updateCount,key] if (updateCount[key]) {
            [mElements,j,key,extent,parameterRow] mElements(j,key,extent[parameterRow(key)],0);
        }
        [j] j = j+1;
    }
    [mFinish] return mFinish();
}

// A raw caller checks the physical extent of every view. Reject overlaps
// involving a writer before reading elements or evaluating a precondition.
unverified proc mBoundary(f) uses [spec,outUnit,mFresh,mMark,mImm,mJump,mPrologue,mPush,arity,extent,parameterRow,updateCount,mLocal,mRR,mIf,mRaw,mGuard,paramUnit,mCall,mCheckedCall,mPop,mReturn] {
    [spec,f] var s = spec[f];
    [outUnit,s] var isText = outUnit[s]=="$string";
    [mFresh] var common = mFresh();
    [isText] if (isText) {
        [mMark,f] mMark(69000+f);
        [mImm] mImm(10,1);
        [mJump,common] mJump(common);
    }
    [mMark,f] mMark(67000+f);
    [isText] if (isText) {
        [mImm] mImm(10,0);
        [mMark,common] mMark(common);
    }
    [mPrologue,f] mPrologue(f);
    [isText] if (isText) {
        [mPush] mPush(10);
    }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var p = s*8+j;
        [extent,parameterRow,p] var w = extent[parameterRow(p)];
        [] var i = 0;
        [w,i,j] while (w && i<j) {
            [s,i] var q = s*8+i;
            [extent,parameterRow,q] var other = extent[parameterRow(q)];
            [other,updateCount,p,q] if (other && (updateCount[p] || updateCount[q])) {
                [mFresh] var apart = mFresh();
                [mLocal,i] mLocal(i,0);
                [mRR] mRR(137,1,0);
                [mLocal,j] mLocal(j,0);
                [mImm,other] mImm(2,8*other);
                [mRR] mRR(1,2,1);
                [mRR] mRR(57,2,0);
                [mIf,apart] mIf(6,apart);
                [mImm,w] mImm(2,8*w);
                [mRR] mRR(1,2,0);
                [mRR] mRR(57,2,1);
                [mIf] mIf(7,"fault:update-alias");
                [mMark,apart] mMark(apart);
            }
            [i] i = i+1;
        }
        [j] j = j+1;
    }
    [] j = 0;
    [j,arity,f] while (j<arity[f]) {
        [s,j] var key = s*8+j;
        [extent,parameterRow,key] var width = extent[parameterRow(key)];
        [mLocal,j] mLocal(j,0);
        [width] if (width) {
            [mRR] mRR(137,6,0);
            [mImm,width] mImm(7,width);
            [mFresh] var again = mFresh();
            [mMark,again] mMark(again);
            [mRaw] mRaw("48ad");
            [mGuard,key] mGuard(key,"fault:argument-range");
            [mRaw] mRaw("48ffcf");
            [mIf,again] mIf(5,again);
        } else {
            [paramUnit,key] if (paramUnit[key]=="$string") {
                [mCall] mCall("ptr");
                [mRaw] mRaw("4881f900100000");
                [mIf] mIf(7,"fault:string-length");
                [mLocal,j] mLocal(j,1);
            } else {
                [mGuard,key] mGuard(key,"fault:argument-range");
            }
        }
        [j] j = j+1;
    }
    [mCheckedCall,f] mCheckedCall(f,"fault:precondition");
    [isText] if (isText) {
        [mPop] mPop(1);
        [mRR] mRR(133,1,1);
        [mRaw] mRaw("c9");
        [mIf] mIf(5,"stream");
        [mJump] return mJump("cstr");
    }
    [mReturn,f] return mReturn(f);
}

// Only --self installs the binary output convention. Values 0..2 are
// ordinary process statuses. A larger result is an exact image length.
// Pack into the first bank in place. Its 8 MiB cover both banks' bytes.
unverified proc mPublish() uses [mFresh,mRaw,mIf,mInteractive,mAlias,mBss,mRip,mRR,bufIndex,mImm,mMark,mCall,mFrameCode,mWindows,mApi,mTransfer,mJump,mLit] {
    [mFresh] var done = mFresh();
    [mFresh] var small = mFresh();
    [mRaw] mRaw("4883f802");
    [mIf,done] mIf(6,done);
    [mRaw] mRaw("483d00002000");
    [mIf] mIf(7,"bad");
    [mInteractive] if (mInteractive[0]) {
        [mAlias,mBss] mAlias("published_bytes",mBss(8));
        [mRip] mRip(137,0,"published_bytes");
    }
    [mRR] mRR(137,2,0);
    [mRip,bufIndex] mRip(141,6,71000+bufIndex["mImage"]);
    [mRR] mRR(137,7,6);
    [mRR] mRR(137,1,0);
    [mRaw] mRaw("483d00001000");
    [mIf,small] mIf(6,small);
    [mImm] mImm(1,1048576);
    [mRaw] mRaw("48ad aa e2fb");
    [mRip,bufIndex] mRip(141,6,71000+bufIndex["mImage2"]);
    [mRR] mRR(137,1,2);
    [mRaw] mRaw("4881e900001000");
    [mMark,small] mMark(small);
    [mRaw] mRaw("48ad aa e2fb");
    // A zero output handle selects stdout. Otherwise create a new path
    // exclusively. The first filesystem write follows successful linking.
    [mFresh] var toStdout = mFresh();
    [mFresh] var failure = mFresh();
    [mFresh] var again = mFresh();
    [mRip,bufIndex] mRip(139,0,71000+bufIndex["mOutput"]);
    [mRR] mRR(133,0,0);
    [mIf,toStdout] mIf(4,toStdout);
    [mRR] mRR(137,14,2);
    [mCall] mCall("ptr");
    [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
    [mWindows] if (mWindows[0]) {
        // UTF-8 to UTF-16, GENERIC_WRITE, no sharing, CREATE_NEW.
        [mRR] mRR(137,8,0);
        [mRip,mBss] mRip(141,3,mBss(65536));
        [mImm] mImm(1,65001);
        [mImm] mImm(2,8);
        [mRaw] mRaw("49c7c1ffffffff 48895c2420 c744242800800000");
        [mApi] mApi("MultiByteToWideChar");
        [mRaw] mRaw("85c0");
        [mIf,failure] mIf(4,failure);
        [mRaw] mRaw("4889d9 ba00000040 4531c0 4531c9");
        [mRaw] mRaw("c744242001000000 c744242880000000 48c744243000000000");
        [mApi] mApi("CreateFileW");
        [mRaw] mRaw("4883f8ff");
        [mIf,failure] mIf(4,failure);
    } else {
        // open(path, O_WRONLY | O_CREAT | O_EXCL, 0755)
        [mRaw] mRaw("4889c7 bec1000000 baed010000 b802000000 0f05 4885c0");
        [mIf,failure] mIf(8,failure);
    }
    [mRR] mRR(137,3,0);
    [mRip,bufIndex] mRip(141,6,71000+bufIndex["mImage"]);
    [mRR] mRR(137,7,14);
    [mMark,again] mMark(again);
    [mTransfer] mTransfer(0);
    [mRR] mRR(133,0,0);
    [mIf,failure] mIf(4,failure);
    [mRaw] mRaw("4801c6 4829c7");
    [mIf,again] mIf(5,again);
    [mWindows] if (mWindows[0]) {
        [mRR] mRR(137,1,3);
        [mApi] mApi("CloseHandle");
        [mRaw] mRaw("85c0");
        [mIf,failure] mIf(4,failure);
    } else {
        [mRaw] mRaw("4889df b803000000 0f05 4885c0");
        [mIf,failure] mIf(8,failure);
    }
    [mInteractive,mWindows] if (mInteractive[0] && mWindows[0]) {
        [mRaw] mRaw("c9");
    }
    [mRaw] mRaw("31c0");
    [mJump,mInteractive,done] mJump(mInteractive[0] ? done : "sys_exit");
    [mMark,failure] mMark(failure);
    [mRip,mLit] mRip(141,0,mLit("cannot write output, use a new file name\n"));
    [mJump] mJump("panic");
    [mMark,toStdout] mMark(toStdout);
    [mRip,bufIndex] mRip(141,1,71000+bufIndex["mImage"]);
    [mImm] mImm(0,1);
    [mCall] mCall("sys_write");
    [mRaw] mRaw("31c0");
    [mMark,done] return mMark(done);
}

unverified proc mProgram(f,self) uses [mBase,fnName,size,bufIndex,mError,mInteractive,mSessionMode,mAlias,mBss,mWindows,mCall,mProofStore,mSession,nb,listedMode,mImm,mRip,mPublish,mRaw,mIf,mMark,mRuntime,pureCount,reached,boundaryUse,mBoundary] {
    [self] if (self) {
        [mBase,fnName,f,size,bufIndex] if (!mBase(fnName[f]=="machine",size[bufIndex["mImage"]],size[bufIndex["mImage2"]],size[bufIndex["mHost"]],size[bufIndex["mOutput"]])) {
            [mError] return mError("invalid self interface");
        }
        [mInteractive,mSessionMode,size,bufIndex] mInteractive[0] = mSessionMode(size[bufIndex["mNextOutput"]],size[bufIndex["currentFn"]],size[bufIndex["pureCount"]],size[bufIndex["proofHits"]],size[bufIndex["incremental"]]);
        [mInteractive] if (mInteractive[0]<0) {
            [mError] return mError("invalid self session interface");
        }
    }
    [mAlias,mBss] mAlias("argc",mBss(8));
    [mAlias,mBss] mAlias("argv",mBss(8));
    [mInteractive,mWindows] if (mInteractive[0] && mWindows[0]) {
        [mAlias,mBss] mAlias("argvText",mBss(98304));
    }
    [mCall] mCall("sys_init");
    [mInteractive] if (mInteractive[0]) {
        [mProofStore] mProofStore();
        [mSession] mSession();
    }
    [mAlias,mBss] mAlias("depth",mBss(8));
    [] var b = 1;
    [b,nb] while (b<=nb[0]) {
        [listedMode,b] if (listedMode[b]) {
            [mAlias,b,mBss,size] mAlias(71000+b,mBss(size[b]*8));
        }
        [b] b = b+1;
    }
    [self] if (self) {
        [mImm,mWindows] mImm(0,mWindows[0]);
        [mRip,bufIndex] mRip(137,0,71000+bufIndex["mHost"]);
    }
    [mCall,f] mCall(65536+f);
    [self] if (self) {
        [mPublish] mPublish();
    }
    [mInteractive] if (mInteractive[0]) {
        [mRaw] mRaw("4885c0");
        [mIf] mIf(5,"proof_exit");
        [mRip,bufIndex] mRip(139,1,71000+bufIndex["incremental"]);
        [mRaw] mRaw("4885c9");
        [mIf] mIf(5,"proof_wait");
        [mMark] mMark("proof_exit");
    }
    [mRuntime] mRuntime();
    [] var i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [reached,i,boundaryUse] if (reached[i] && boundaryUse[i]) {
            [mBoundary,i] mBoundary(i);
        }
        [i] i = i+1;
    }
    [] return 0;
}

unverified proc mCompile(f,windows,self) uses [capture,put,builtinNames,mBuiltin,finish,summarize,mInit,spec,mApplication,mProgram,nf,reached,mFunction,mAlias,mBss,mLink] {
    [] var i = 0;
    [i] while (i<21) {
        [capture] capture();
        [put] put("rt_");
        [put,builtinNames,i] put(builtinNames[i]);
        [mBuiltin,builtinNames,i,finish] mBuiltin[builtinNames[i]] = finish();
        [i] i = i+1;
    }
    [summarize,f] summarize(f);
    [mInit,windows] mInit(windows);
    [spec,f] if (spec[f]) {
        [mApplication,f] mApplication(f);
    } else {
        [mProgram,f,self] mProgram(f,self);
    }
    [] i = 1;
    [i,nf] while (i<=nf[0]) {
        [reached,i] if (reached[i]) {
            [mFunction,i] mFunction(i);
        }
        [i] i = i+1;
    }
    [self] if (self) {
        [mAlias,mBss] mAlias("wipe_end",mBss(8));
    }
    [mLink] return mLink();
}


// A raw procedure occupies consecutive rows, in source order, in each
// arena. Its first child is allocated first and the final RHS last. All
// dependency lists include their terminal slot. Do not expand any callee.
unverified proc mExemptions() uses [put,pureCount,nf,body,stTop,lhs,rhs,count,child,uses,edgeTop,quote,fnName,num] {
    [put] put("{\"procedures\":{\n");
    [pureCount] var f = pureCount[0]+1;
    [f,nf] while (f<=nf[0]) {
        [body,f] var first = body[f];
        [f,nf,body,stTop] var end = f<nf[0] ? body[f+1] : stTop[0]+1;
        [lhs,first,rhs] var firstExpr = lhs[first] ? lhs[first] : rhs[first];
        [count,firstExpr] while (count[firstExpr]) {
            [child,firstExpr] firstExpr = child[firstExpr*8];
        }
        [f,nf,uses,edgeTop] var endEdge = f<nf[0] ? uses[f+1] : edgeTop[0]+1;
        [f,pureCount] if (f>pureCount[0]+1) {
            [put] put(",\n");
        }
        [quote,fnName,f] quote(fnName[f]);
        [put] put(":{\"statements\":");
        [num,end,first] num(end-first);
        [put] put(",\"expressions\":");
        [num,rhs,end,firstExpr] num(rhs[end-1]+1-firstExpr);
        [put] put(",\"dependencySlots\":");
        [num,endEdge,uses,f] num(endEdge-uses[f]);
        [put] put("}");
        [f] f = f+1;
    }
    [put] return put("\n}}");
}

unverified proc mUsage() uses [warn] {
    [warn] warn("clself build FILE ENTRY -o NEW_FILE [--target windows-amd64|linux-amd64] [--strict|--allow-procedures [--self]]\n");
    [warn] warn("clself check|diagnose|source|graph|contracts|effects|exemptions FILE [--strict]\n");
    [warn] warn("--incremental for check or build: one further request per input line\n");
    [] return 2;
}

unverified proc machine() uses [installNames,builtinNames,nargs,mUsage,arg,mOption,len,mFlags,cacheOpen,mError,incremental,mNextOutput,mOutput,diagnostics,loadProgram,enforce,warn,projectPolicy,capture,put,finish,mExemptions,matchFile,issue,showEffects,contracts,commandMode,reportProcs,fnIndex,pureCount,arity,exempt,fnLine,fnName,mCompile,mHost] {
    [installNames,builtinNames] installNames(builtinNames[0,7],"arg","len","put","num","read","warn","byte");
    [installNames,builtinNames] installNames(builtinNames[7,7],"part","nargs","quote","finish","number","decode","failAt");
    [installNames,builtinNames] installNames(builtinNames[14,7],"capture","warnNum","cacheGet","cachePut","cacheOpen","matchFile","cacheCommit");
    [nargs] var argc = nargs();
    [argc] if (argc<3) {
        [mUsage] return mUsage();
    }
    [arg] var cmd = arg(1);
    [cmd] var building = cmd=="build";
    [building] var i = 3+building;
    [i,argc] while (i<argc) {
        [arg,i] var flag = arg(i);
        [mOption,len,flag] var choice = mOption(len(flag)>4096 ? "" : flag);
        [choice,mFlags,building,cmd] if (!choice || mFlags[choice] || !building && choice!=1 && choice!=5 && choice!=6 && !(choice==8 && cmd=="check")) {
            [mUsage] return mUsage();
        }
        [i] i = i+1;
        [choice] if (choice>=4 && choice<=7) {
            [i,argc,arg] if (i>=argc || !arg(i)) {
                [mUsage] return mUsage();
            }
            [mFlags,choice,arg,i] mFlags[choice] = arg(i);
            [i] i = i+1;
        } else {
            [mFlags,choice] mFlags[choice] = 1;
        }
    }
    [mFlags] var strict = mFlags[1];
    [mFlags] var raw = mFlags[2];
    [mFlags] var self = mFlags[3];
    [mFlags] var platform = mFlags[4];
    [building,mFlags] if (building && !mFlags[7]) {
        [mUsage] return mUsage();
    }
    [mFlags] if (mFlags[8]) {
        [cacheOpen] if (!cacheOpen(0)) {
            [mError] return mError("rebuild --self to enable incremental sessions");
        }
        [incremental] incremental[0] = 1;
        [mNextOutput] if (mNextOutput[0]) {
            [building] if (!building) {
                [mUsage] return mUsage();
            }
            [mFlags,mNextOutput] mFlags[7] = mNextOutput[0];
        }
    }
    [mOutput,mFlags] mOutput[0] = mFlags[7]=="-" ? 0 : mFlags[7];
    [strict,raw,self,i,argc,platform] if (strict && raw || self && !raw || i>argc || platform && platform!="windows-amd64" && platform!="linux-amd64") {
        [mUsage] return mUsage();
    }
    [cmd] var preview = cmd=="preview-effects" || cmd=="preview-contracts";
    [diagnostics,cmd] diagnostics[0] = cmd=="diagnose";
    [loadProgram,arg] var seq = loadProgram(arg(2));
    [enforce,strict,mFlags,preview] enforce(strict,mFlags[5],mFlags[6],preview);
    [preview] if (preview) {
        [warn] warn("candidate only: project baselines not compared\n");
    }
    [self] if (self) {
        [projectPolicy] if (!projectPolicy[1] || !projectPolicy[2]) {
            [mError] return mError("self build requires contract and effect baselines");
        }
        [capture] capture();
        [put,arg] put(arg(2));
        [put] put(".limits.json");
        [finish] var baseline = finish();
        [capture] capture();
        [mExemptions] mExemptions();
        [matchFile,baseline] if (!matchFile(baseline)) {
            [issue,baseline] return issue(1,"exemption-mismatch",baseline);
        }
    }
    [building] if (!building) {
        [cmd] if (cmd=="exemptions") {
            [mExemptions] mExemptions();
            [put] return put("\n");
        }
        [diagnostics] if (diagnostics[0]) {
            [showEffects] return showEffects(-1);
        }
        [cmd] if (cmd=="contracts" || cmd=="preview-contracts") {
            [contracts] contracts();
            [put] return put("\n");
        }
        [commandMode,len,cmd] var mode = commandMode(len(cmd)>4096 ? "" : cmd,3,0);
        [mode] if (mode<0 || mode>3) {
            [mUsage] return mUsage();
        }
        [reportProcs,mode] reportProcs(mode);
        [mode,put] return mode==3 ? put("\n") : 0;
    }
    [fnIndex,arg] var f = fnIndex[arg(3)];
    [f] if (!f) {
        [issue,arg] return issue(1,"unknown-entry",arg(3));
    }
    [raw,seq,f,pureCount,arity] if (raw!=seq || raw!=(f>pureCount[0]) || raw && arity[f]) {
        [mError] return mError("expected a checked program or --allow-procedures with a zero-argument procedure");
    }
    [] i = 1;
    [i,pureCount] while (i<=pureCount[0]) {
        [exempt,i] if (exempt[i]) {
            [issue,fnLine,i,fnName] return issue(fnLine[i],"unverified-forbidden",fnName[i]);
        }
        [i] i = i+1;
    }
    [mCompile,f,platform,mHost,self] return mCompile(f,platform ? platform=="windows-amd64" : mHost[0],self);
}
