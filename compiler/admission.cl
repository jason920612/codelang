// A strict request or manifest forbids both exemptions and nonunique
// results. Mac build mode 2 permits explicitly raw helpers and allows,
// but still rejects every opted-out contracted definition.
intent Admission(mode:0..2, locked:0..1, definition:1..1408, endId:0..1408,
        optedOut:0..1, multiple:0..1) -> -1..1 {
    uses [StrictViolation];
    ensures result==(locked==1 || mode==1 ? (definition>endId || optedOut==1 ? 0 : multiple==1 ? 1 : -1) :
        mode==2 && definition<=endId && optedOut==1 ? 0 : -1);
}
proc admission implements Admission {
    [mode,locked] if (mode==1 || locked==1) {
        [definition,endId] if (definition>endId) { [] return 0; }
        [strictViolation,definition,endId,optedOut,multiple] return strictViolation(definition,endId,optedOut,multiple)-1;
    }
    [mode,definition,endId,optedOut] return mode==2 && definition<=endId && optedOut==1 ? 0 : -1;
}
