// One context, one immutable indexed mesh, one paired color/depth target.
// The caller supplies byte lengths and the largest unsigned index in the draw.
intent GpuStep<i64>(phase[1]:0..4 @GpuState, target[2]:0..4096, op:0..5 @GpuOp,
        vertex[2]:0..2147483647, index[3]:0..4294967295, uniforms[2]:0..1024,
        width:0..4096, height:0..4096) -> 0..4 @GpuState {
    uses [];
    requires ((op==GpuOp.Upload && (phase[0]==GpuState.Empty || phase[0]==GpuState.Idle)) ||
        (op==GpuOp.Resize && phase[0]==GpuState.Idle) ||
        (op==GpuOp.Draw && phase[0]==GpuState.Idle && width>0 && height>0 &&
            width==target[0] && height==target[1]) ||
        (op==GpuOp.Finish && phase[0]==GpuState.Busy) ||
        (op==GpuOp.Lose && phase[0]!=GpuState.Closed) ||
        (op==GpuOp.Close && phase[0]!=GpuState.Busy)) &&
        ((op!=GpuOp.Draw && op!=GpuOp.Upload) ||
        (vertex[1]==24 && vertex[0]%24==0 && (index[2]+1)*24<=vertex[0] &&
        index[0]%4==0 && index[1]>0 && index[1]%3==0 && index[1]*4<=index[0] &&
        uniforms[0]==64 && uniforms[1]==12));
    updates target[0]=op==GpuOp.Resize ? width : op==GpuOp.Close || op==GpuOp.Lose ? 0 : target[0];
    updates target[1]=op==GpuOp.Resize ? height : op==GpuOp.Close || op==GpuOp.Lose ? 0 : target[1];
    updates phase[0]=op==GpuOp.Draw ? GpuState.Busy : op==GpuOp.Lose ? GpuState.Lost :
        op==GpuOp.Close ? GpuState.Closed : GpuState.Idle;
    ensures result==(op==GpuOp.Draw ? GpuState.Busy : op==GpuOp.Lose ? GpuState.Lost :
        op==GpuOp.Close ? GpuState.Closed : GpuState.Idle);
}
proc gpuStep implements GpuStep {
    [op] var clear=op==GpuOp.Close || op==GpuOp.Lose ? 1 : 0;
    [target,op,width,clear] target[0]=op==GpuOp.Resize ? width : clear==1 ? 0 : target[0];
    [target,op,height,clear] target[1]=op==GpuOp.Resize ? height : clear==1 ? 0 : target[1];
    [phase,op] phase[0]=op==GpuOp.Draw ? GpuState.Busy : op==GpuOp.Lose ? GpuState.Lost :
        op==GpuOp.Close ? GpuState.Closed : GpuState.Idle;
    [phase] return phase[0];
}
