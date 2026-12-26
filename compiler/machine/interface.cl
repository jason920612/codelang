// The original self ABI only needs an entry point, two image banks,
// a host indicator and an output handle. A missing buffer has size zero.
intent MachineBase(entryOK:0..1, bankA:0..1048576, bankB:0..1048576, hostCell:0..1048576, outputCell:0..1048576) -> 0..1 {
    uses [];
    ensures result == (entryOK==1 && bankA==1048576 && bankB==1048576 &&
        hostCell==1 && outputCell==1 ? 1 : 0);
}
fn mBase implements MachineBase {
    return [entryOK,bankA,bankB,hostCell,outputCell] = entryOK==1 &&
        bankA==1048576 && bankB==1048576 && hostCell==1 && outputCell==1 ? 1 : 0;
}

// The presence of mNextOutput selects the session extension. Once
// requested, a partial or malformed extension must fail closed.
intent MachineSessionMode(nextCell:0..1048576, functionCell:0..1048576, totalCell:0..1048576,
                          hitCell:0..1048576, modeCell:0..1048576) -> -1..1 {
    uses [];
    ensures result == (nextCell==0 ? 0 : nextCell==1 && functionCell==1 &&
        totalCell==1 && hitCell==1 && modeCell==1 ? 1 : -1);
}
proc mSessionMode implements MachineSessionMode {
    [nextCell] if (nextCell==0) { [] return 0; }
    [nextCell,functionCell,totalCell,hitCell,modeCell] return nextCell==1 &&
        functionCell==1 && totalCell==1 && hitCell==1 && modeCell==1 ? 1 : -1;
}
