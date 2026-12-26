// RBP-relative displacements use a signed byte down to -128. Larger
// slots use a signed 32-bit displacement packed by mLocal.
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

// An event handler has one line input after its persistent arguments.
// A negative result rejects a missing or array-valued last parameter.
intent MachineStartup(params:0..8, lastWidth:0..1024, events:0..1) -> -1..8 {
    uses [];
    ensures result == (events==0 ? params : params==0 || lastWidth!=0 ? -1 : params-1);
}
proc mStartup implements MachineStartup {
    [events] if (events==0) { [params] return params; }
    [lastWidth] if (lastWidth!=0) { [] return -1; }
    [params] return params-1;
}

// MOV RAX,[RBP+disp] or MOV [RBP+disp],RAX. Negative displacements
// use their low 8 or 32 bits. The mode bits select the same width.
intent MachineLocal<i64>(position:0..63, writing:0..1) -> 4294967296..144115188075855871 {
    uses [MachineDisplacement];
    ensures result==(position<16 ?
        (((256+(248-8*position))*256+69)*256+(writing==1 ? 137 : 139))*256+72 :
        (((8589934592+(-8*(position+1)))*256+133)*256+(writing==1 ? 137 : 139))*256+72)
        && (position<16 ? result<8589934592 : result>=72057594037927936);
}
proc mLocal implements MachineLocal {
    [mDisplacement,position] var offset = mDisplacement(position);
    [writing] var opcode = writing==1 ? 137 : 139;
    [position] if (position<16) {
        [offset,opcode] return (((256+offset)*256+69)*256+opcode)*256+72;
    }
    [offset,opcode] return (((8589934592+offset)*256+133)*256+opcode)*256+72;
}

// Arguments are pushed in source order. Negative displacements keep the
// 64 writable local cells separate from the caller's evaluation stack.
buffer mBuiltin[65536];
buffer mHost[1];
buffer mOutput[1];
buffer mFlags[14];
buffer mNextOutput[1];
buffer mInteractive[1];

unverified proc mPrologue(f) uses [mEmit,spec,mRip,mRaw,mIf,arity,mByte,mLocal] {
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
        [mEmit,mLocal,j] mEmit(mLocal(j,1));
        [j] j = j+1;
    }
    [] return 0;
}
unverified proc mReturn(f) uses [spec,mRaw,mRel,mPos,mRefCount,mRefs] {
    [spec,f] if (!spec[f]) {
        [mRaw] mRaw("48ff0d");
        [mRel,mPos,mRefCount,mRefs] mRel(mPos,mRefCount,mRefs[mRefCount[0],1],"depth");
    }
    [mRaw] return mRaw("c9c3");
}

// RAX holds the candidate. Use signed comparisons up to the i64 endpoints.
unverified proc mGuard(p,fault) uses [mEmit,mImm,lower,mRR,mIf,upper] {
    [mImm,lower,p] mImm(1,lower[p]);
    [mEmit,mRR] mEmit(mRR(57,0,1));
    [mIf,fault] mIf(12,fault);
    [mImm,upper,p] mImm(1,upper[p]);
    [mEmit,mRR] mEmit(mRR(57,0,1));
    [mIf,fault] return mIf(15,fault);
}

unverified proc mElements(j,p,w,reading) uses [mEmit,mLocal,mRR,mImm,mFresh,mMark,mArgument,mGuard,mRaw,mSpace,mAppend,mIf,mNext] {
    [mEmit,mLocal,j] mEmit(mLocal(j,0));
    [mEmit,mRR] mEmit(mRR(137,13,0));
    [mImm,w] mImm(14,w);
    [mFresh,mNext] var again = mFresh(mNext);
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

unverified proc mCheckedCall(f,fault,startup) uses [mEmit,mEventGuard,mEventId,spec,pre,mExpr,mRR,mIf,arity,mLocal,mPush,mCall,mRaw,mByte] {
    [spec,f] var s = spec[f];
    [mEventGuard,f,mEventId,pre,s,startup] var guard = mEventGuard(f,mEventId[0],pre[s],startup ? 0 : 1);
    [guard] if (guard) {
        [mExpr,f,guard] mExpr(f,guard);
        [mEmit,mRR] mEmit(mRR(133,0,0));
        [mIf,fault] mIf(4,fault);
    }
    [startup] if (startup) { [] return 0; }
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [mEmit,mLocal,j] mEmit(mLocal(j,0));
        [mEmit,mPush] mEmit(mPush(0));
        [j] j = j+1;
    }
    [mCall,f] mCall(65536+f);
    [j] if (j) {
        [mRaw] mRaw("4883c4");
        [mByte,j] mByte(8*j);
    }
    [] return 0;
}

unverified proc mApplication(f) uses [mEmit,mEventId,spec,mConsoleStart,entryOffset,arity,extent,parameterRow,mRaw,mRip,mBss,mLocal,mElements,updateCount,paramUnit,mArgument,mGuard,mCheckedCall,outUnit,mBegin,mAppend,mFinish,mFlags,mStartup,mError,mSession,mCall] {
    [spec,f] var s = spec[f];
    [mFlags] var events = mFlags[9];
    [arity,f] var n = arity[f];
    [mStartup,n,extent,parameterRow,s,events] var startup = mStartup(n,n ? extent[parameterRow(s*8+n-1)] : 0,events);
    [startup] if (startup<0) {
        [mError] return mError("--events requires a final string or integer parameter");
    }
    [mConsoleStart,entryOffset,startup,extent,parameterRow,s] mConsoleStart(entryOffset(1,startup,extent[parameterRow(s*8),8]));
    [mRaw] mRaw("55 4889e5 4881ec00020000");
    [] var j = 0;
    [] var changed = 0;
    [j,startup] while (j<startup) {
        [s,j] var p = s*8+j;
        [extent,parameterRow,p] var w = extent[parameterRow(p)];
        [w] if (w) {
            [mRip,mBss,w] mRip(141,0,mBss(8*w));
            [mEmit,mLocal,j] mEmit(mLocal(j,1));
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
            [mEmit,mLocal,j] mEmit(mLocal(j,1));
        }
        [j] j = j+1;
    }
    // Keep the frame and its array storage across calls. The line is
    // valid only until the handler's result has been written.
    [events] if (events) {
        [mEventId,f] if (mEventId[0]==f) { [mCheckedCall,f] mCheckedCall(f,"bad",1); }
        [mSession] mSession();
        [s,startup] var input = s*8+startup;
        [paramUnit,input] if (paramUnit[input]!="$string") {
            [mRaw] mRaw("4889c6");
            [mCall] mCall("io_integer");
            [mGuard,input] mGuard(input,"bad");
        }
        [mEmit,mLocal,startup] mEmit(mLocal(startup,1));
        [] changed = 0;
    }
    [mCheckedCall,f] mCheckedCall(f,"bad",0);
    [outUnit,s] var isText = outUnit[s]=="$string";
    [mBegin,isText,changed] mBegin((isText ? 4096 : 20)+21*changed);
    [mAppend,isText] mAppend(isText);
    [events] if (events) { [mFinish] return mFinish(); }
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
unverified proc mBoundary(f) uses [mEmit,spec,outUnit,mFresh,mMark,mImm,mJump,mPrologue,mPush,arity,extent,parameterRow,updateCount,mLocal,mRR,mIf,mRaw,mGuard,paramUnit,mCall,mCheckedCall,mPop,mReturn,mNext] {
    [spec,f] var s = spec[f];
    [outUnit,s] var isText = outUnit[s]=="$string";
    [mFresh,mNext] var common = mFresh(mNext);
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
        [mEmit,mPush] mEmit(mPush(10));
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
                [mFresh,mNext] var apart = mFresh(mNext);
                [mEmit,mLocal,i] mEmit(mLocal(i,0));
                [mEmit,mRR] mEmit(mRR(137,1,0));
                [mEmit,mLocal,j] mEmit(mLocal(j,0));
                [mImm,other] mImm(2,8*other);
                [mEmit,mRR] mEmit(mRR(1,2,1));
                [mEmit,mRR] mEmit(mRR(57,2,0));
                [mIf,apart] mIf(6,apart);
                [mImm,w] mImm(2,8*w);
                [mEmit,mRR] mEmit(mRR(1,2,0));
                [mEmit,mRR] mEmit(mRR(57,2,1));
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
        [mEmit,mLocal,j] mEmit(mLocal(j,0));
        [width] if (width) {
            [mEmit,mRR] mEmit(mRR(137,6,0));
            [mImm,width] mImm(7,width);
            [mFresh,mNext] var again = mFresh(mNext);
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
                [mEmit,mLocal,j] mEmit(mLocal(j,1));
            } else {
                [mGuard,key] mGuard(key,"fault:argument-range");
            }
        }
        [j] j = j+1;
    }
    [mCheckedCall,f] mCheckedCall(f,"fault:precondition",0);
    [isText] if (isText) {
        [mEmit,mPop] mEmit(mPop(1));
        [mEmit,mRR] mEmit(mRR(133,1,1));
        [mRaw] mRaw("c9");
        [mIf] mIf(5,"stream");
        [mJump] return mJump("cstr");
    }
    [mReturn,f] return mReturn(f);
}

// Only --self installs the binary output convention. Values 0..2 are
// ordinary process statuses. A larger result is an exact image length.
// Pack into the first bank in place. Its 8 MiB cover both banks' bytes.
unverified proc mPublish() uses [mEmit,mFresh,mRaw,mIf,mInteractive,mAlias,mBss,mRip,mRR,bufIndex,mImm,mMark,mCall,mFrameCode,mWindows,mApi,mTransfer,mJump,mLit,mNext] {
    [mFresh,mNext] var done = mFresh(mNext);
    [mFresh,mNext] var small = mFresh(mNext);
    [mRaw] mRaw("4883f802");
    [mIf,done] mIf(6,done);
    [mRaw] mRaw("483d00002000");
    [mIf] mIf(7,"bad");
    [mInteractive] if (mInteractive[0]) {
        [mAlias,mBss] mAlias("published_bytes",mBss(8));
        [mRip] mRip(137,0,"published_bytes");
    }
    [mEmit,mRR] mEmit(mRR(137,2,0));
    [mRip,bufIndex] mRip(141,6,71000+bufIndex["mImage"]);
    [mEmit,mRR] mEmit(mRR(137,7,6));
    [mEmit,mRR] mEmit(mRR(137,1,0));
    [mRaw] mRaw("483d00001000");
    [mIf,small] mIf(6,small);
    [mImm] mImm(1,1048576);
    [mRaw] mRaw("48ad aa e2fb");
    [mRip,bufIndex] mRip(141,6,71000+bufIndex["mImage2"]);
    [mEmit,mRR] mEmit(mRR(137,1,2));
    [mRaw] mRaw("4881e900001000");
    [mMark,small] mMark(small);
    [mRaw] mRaw("48ad aa e2fb");
    // A zero output handle selects stdout. Otherwise create a new path
    // exclusively. The first filesystem write follows successful linking.
    [mFresh,mNext] var toStdout = mFresh(mNext);
    [mFresh,mNext] var failure = mFresh(mNext);
    [mFresh,mNext] var again = mFresh(mNext);
    [mRip,bufIndex] mRip(139,0,71000+bufIndex["mOutput"]);
    [mEmit,mRR] mEmit(mRR(133,0,0));
    [mIf,toStdout] mIf(4,toStdout);
    [mEmit,mRR] mEmit(mRR(137,14,2));
    [mCall] mCall("ptr");
    [mRaw,mFrameCode,mWindows] mRaw(mFrameCode(mWindows[0],0));
    [mWindows] if (mWindows[0]) {
        // UTF-8 to UTF-16, GENERIC_WRITE, no sharing, CREATE_NEW.
        [mEmit,mRR] mEmit(mRR(137,8,0));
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
    [mEmit,mRR] mEmit(mRR(137,3,0));
    [mRip,bufIndex] mRip(141,6,71000+bufIndex["mImage"]);
    [mEmit,mRR] mEmit(mRR(137,7,14));
    [mMark,again] mMark(again);
    [mTransfer] mTransfer(0);
    [mEmit,mRR] mEmit(mRR(133,0,0));
    [mIf,failure] mIf(4,failure);
    [mRaw] mRaw("4801c6 4829c7");
    [mIf,again] mIf(5,again);
    [mWindows] if (mWindows[0]) {
        [mEmit,mRR] mEmit(mRR(137,1,3));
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

unverified proc mProgram(f,self) uses [mSymbols,mBase,fnName,size,bufIndex,mError,mInteractive,mSessionMode,mAlias,mBss,mWindows,mCall,mProofStore,mSession,nb,listedMode,mImm,mRip,mPublish,mRaw,mIf,mMark,mRuntime,pureCount,reached,boundaryUse,mBoundary] {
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
        [listedMode,b,mSymbols] if (listedMode[b] && !mSymbols[71000+b]) {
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
