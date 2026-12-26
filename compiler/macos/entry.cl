// Host IDs 0 and 1 come from the Linux and Windows seeds. A compiler
// built on either host needs an explicit target. Only ID 2 is native.
intent MachineTarget(host:0..2,key:string) -> -1..2 {
    uses [];
    ensures result == (key=="macos-arm64" || (key=="" && host==2) ? 2 : -1);
}
fn mTarget implements MachineTarget {
    return [host,key] = key=="macos-arm64" || (key=="" && host==2) ? 2 : -1;
}

// Frame offsets are scaled by eight. Keep 64 writable cells below the
// saved FP/LR pair and above them the caller's 16-byte argument slots.
intent ArmLocal<i64>(j:0..63, writing:0..1) -> 4177527712..4181786528 {
    uses [];
    ensures result == (writing==1 ? 4177527712 : 4181722016) + 1024*j;
}
fn armLocal implements ArmLocal {
    return [writing,j] = (writing==1 ? 4177527712 : 4181722016) + 1024*j;
}

buffer mBuiltin[65536];
buffer mHost[1];
buffer mOutput[1];
buffer mFlags[9];
buffer mNextOutput[1];
buffer mInteractive[1];

unverified proc mLocal(j,writing) uses [mDword,armLocal] {
    [mDword,armLocal,j,writing] return mDword(armLocal(j,writing));
}

unverified proc mPrologue(f) uses [spec,mRip,mRaw,mIf,mEnter,arity,mDword,mLocal] {
    [spec,f] if (!spec[f]) {
        [mRip] mRip(139,0,"depth");
        [mRaw] mRaw("1f0006f1");
        [mIf] mIf(3,"fault:call depth");
        [mRaw] mRaw("00040091");
        [mRip] mRip(137,0,"depth");
    }
    [mEnter] mEnter();
    [] var j = 0;
    [j,arity,f] while (j<arity[f]) {
        [mDword,arity,f,j] mDword(4181787552+2048*(arity[f]-j));
        [mLocal,j] mLocal(j,1);
        [j] j = j+1;
    }
    [] return 0;
}

unverified proc mReturn(f) uses [spec,mRip,mRaw,mLeave] {
    [spec,f] if (!spec[f]) {
        [mRip] mRip(139,1,"depth");
        [mRaw] mRaw("210400d1");
        [mRip] mRip(137,1,"depth");
    }
    [mLeave] mLeave();
    [mRaw] return mRaw("c0035fd6");
}

unverified proc mDrop(n) uses [mDword] {
    [mDword,n] return mDword(2432697343+n*16384); // add sp,sp,#16*n
}

// Save FP and LR together, keep SP aligned. The boundary loops walk X6
// counting down X7. A checked string contains at most 4096 bytes.
unverified proc mEnter() uses [mRaw] {
    [mRaw] return mRaw("fd7bbfa9 ff0308d1 fd030091");
}
unverified proc mLeave() uses [mRaw] {
    [mRaw] return mRaw("bf030891 fd7bc1a8");
}

unverified proc mElements(j,p,w,reading) uses [mLocal,mRR,mImm,mFresh,mMark,mArgument,mGuard,mRaw,mSpace,mAppend,mIf] {
    [mLocal,j] mLocal(j,0);
    [mRR] mRR(137,20,0);
    [mImm,w] mImm(21,w);
    [mFresh] var again = mFresh();
    [mMark,again] mMark(again);
    [reading] if (reading) {
        [mArgument] mArgument(0);
        [mGuard,p] mGuard(p,"bad");
        [mRaw] mRaw("800200f9");
    } else {
        [mSpace] mSpace();
        [mRaw] mRaw("800240f9");
        [mAppend] mAppend(0);
    }
    [mRaw] mRaw("94220091 b50600f1");
    [mIf,again] return mIf(5,again);
}

// Pack each eight-byte cell into a byte. X10 reads the current bank,
// X11 writes the first bank and X12 counts down its remaining cells.
unverified proc macPack() uses [mFresh,mMark,mRaw,mIf] {
    [mFresh] var loop = mFresh();
    [mMark,loop] mMark(loop);
    [mRaw] mRaw("438540f8 63150038 8c0500f1"); // ldr x3,[x10],#8; strb w3,[x11],#1; subs x12,x12,#1
    [mIf,loop] return mIf(5,loop);
}

// Only --self installs this convention. Results 0..2 are exit codes.
// Keep the signed image size in X20 until the output has been opened.
unverified proc mPublish() uses [mFresh,mRaw,mIf,mInteractive,mAlias,mBss,mRR,mRip,bufIndex,mImm,macPack,mMark,mCall,mJump,mLit] {
    [mFresh] var done = mFresh();
    [mFresh] var small = mFresh();
    [mRaw] mRaw("1f0800f1");
    [mIf,done] mIf(6,done);
    [mRaw] mRaw("1f0048f1"); // cmp x0,#2097152
    [mIf] mIf(7,"bad");
    [mInteractive] if (mInteractive[0]) {
        [mAlias,mBss] mAlias("published_bytes",mBss(8));
        [mRip] mRip(137,0,"published_bytes");
    }
    [mRR] mRR(137,20,0);
    [mRip,bufIndex] mRip(141,10,71000+bufIndex["mImage"]);
    [mRR] mRR(137,11,10);
    [mRR] mRR(137,12,0);
    [mRaw] mRaw("1f0044f1"); // cmp x0,#1048576
    [mIf,small] mIf(6,small);
    [mImm] mImm(12,1048576);
    [macPack] macPack();
    [mRip,bufIndex] mRip(141,10,71000+bufIndex["mImage2"]);
    [mRaw] mRaw("8c0244d1"); // sub x12,x20,#1048576
    [mMark,small] mMark(small);
    [macPack] macPack();

    // Darwin open(path, O_WRONLY | O_CREAT | O_EXCL, 0755).
    // Carry set indicates an error. No file exists before signing succeeds.
    [mFresh] var toStdout = mFresh();
    [mFresh] var failure = mFresh();
    [mRip,bufIndex] mRip(139,0,71000+bufIndex["mOutput"]);
    [mRR] mRR(133,0,0);
    [mIf,toStdout] mIf(4,toStdout);
    [mCall] mCall("ptr");
    [mImm] mImm(1,2561);
    [mImm] mImm(2,493);
    [mImm] mImm(16,5);
    [mRaw] mRaw("011000d4");
    [mIf,failure] mIf(3,failure);
    [mRR] mRR(137,21,0);
    [mRip,bufIndex] mRip(141,1,71000+bufIndex["mImage"]);
    [mRR] mRR(137,2,20);
    [mCall] mCall("sys_write");
    [mRR] mRR(137,0,21);
    [mImm] mImm(16,6);
    [mRaw] mRaw("011000d4");
    [mIf,failure] mIf(3,failure);
    [mImm] mImm(0,0);
    [mJump,mInteractive,done] mJump(mInteractive[0] ? done : "sys_exit");
    [mMark,failure] mMark(failure);
    [mRip,mLit] mRip(141,0,mLit("cannot write output, use a new file name\n"));
    [mJump] mJump("panic");
    [mMark,toStdout] mMark(toStdout);
    [mRip,bufIndex] mRip(141,1,71000+bufIndex["mImage"]);
    [mRR] mRR(137,2,20);
    [mImm] mImm(0,1);
    [mCall] mCall("sys_write");
    [mImm] mImm(0,0);
    [mMark,done] return mMark(done);
}

// Register 0 holds the candidate. Use signed comparisons up to the i64 endpoints.
unverified proc mGuard(p,fault) uses [mImm,lower,mRR,mIf,upper] {
    [mImm,lower,p] mImm(1,lower[p]);
    [mRR] mRR(57,0,1);
    [mIf,fault] mIf(12,fault);
    [mImm,upper,p] mImm(1,upper[p]);
    [mRR] mRR(57,0,1);
    [mIf,fault] return mIf(15,fault);
}

unverified proc mCheckedCall(f,fault) uses [spec,pre,mExpr,mRR,mIf,arity,mLocal,mPush,mCall,mDrop] {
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
        [mDrop,j] mDrop(j);
    }
    [] return 0;
}

unverified proc mApplication(f) uses [spec,mConsoleStart,entryOffset,arity,extent,parameterRow,mEnter,mRip,mBss,mLocal,mElements,updateCount,paramUnit,mArgument,mGuard,mCheckedCall,outUnit,mBegin,mAppend,mFinish] {
    [spec,f] var s = spec[f];
    [mConsoleStart,entryOffset,arity,f,extent,parameterRow,s] mConsoleStart(entryOffset(1,arity[f],extent[parameterRow(s*8),8]));
    [mEnter] mEnter();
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
unverified proc mBoundary(f) uses [spec,outUnit,mFresh,mMark,mImm,mJump,mPrologue,mPush,arity,extent,parameterRow,updateCount,mLocal,mRR,mIf,mRaw,mLeave,mGuard,paramUnit,mCall,mCheckedCall,mPop,mReturn] {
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
            [mRaw] mRaw("c08440f8"); // ldr x0,[x6],#8
            [mGuard,key] mGuard(key,"fault:argument-range");
            [mRaw] mRaw("e70400f1"); // subs x7,x7,#1
            [mIf,again] mIf(5,again);
        } else {
            [paramUnit,key] if (paramUnit[key]=="$string") {
                [mCall] mCall("ptr");
                [mRaw] mRaw("3f0440f1"); // cmp x1,#4096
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
        [mLeave] mLeave();
        [mIf] mIf(5,"stream");
        [mJump] return mJump("cstr");
    }
    [mReturn,f] return mReturn(f);
}

unverified proc mProgram(f,self) uses [mBase,fnName,size,bufIndex,mError,mInteractive,mSessionMode,mAlias,mBss,mCall,mProofStore,mSession,nb,listedMode,mImm,mRip,mPublish,mRR,mIf,mMark,mRuntime,pureCount,reached,boundaryUse,mBoundary] {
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
        [mImm] mImm(0,2);
        [mRip,bufIndex] mRip(137,0,71000+bufIndex["mHost"]);
    }
    [mCall,f] mCall(65536+f);
    [self] if (self) {
        [mPublish] mPublish();
    }
    [mInteractive] if (mInteractive[0]) {
        [mRR] mRR(133,0,0);
        [mIf] mIf(5,"proof_exit");
        [mRip,bufIndex] mRip(139,1,71000+bufIndex["incremental"]);
        [mRR] mRR(133,1,1);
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
