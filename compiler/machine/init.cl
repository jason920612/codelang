// Emit code in place at its final file offset. The PE text RVA is 7168
// bytes above that offset. In ELF the two coordinates coincide.
buffer mWindows[1];

unverified proc mError(msg) uses [failAt] {
    [failAt,msg] return failAt(0,"amd64",msg);
}

unverified proc mInit(windows) uses [mNext,mWindows,mImports,mPos,mBias,mError] {
    [mNext,windows] if (mNext[0] || windows<0 || windows>1) { [mError] return mError("invalid initialization"); }
    [mNext] mNext[0] = 80000;
    [mWindows,windows] mWindows[0] = windows;
    [windows] if (windows) { [mImports] mImports(); }
    [mPos,windows] mPos[0] = windows ? 1024 : 4096;
    [mBias,windows] mBias[0] = windows ? 7168 : 0;
    [] return 0;
}
