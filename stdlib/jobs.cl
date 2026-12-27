// A group owns a fresh staging array. Coordinates are vertex indices.
// The host serializes these transitions. Record Arrival only after that
// worker has exited, including a worker that failed to start.
intent JobGate<i64>(phase[1]:0..5 @JobState, done[4]:0..1, op:0..5 @JobOp,
        worker:0..3, ok:0..1, begin[4]:0..1048576, end[4]:0..1048576,
        count:1..1048576) -> 0..5 @JobState {
    uses [];
    requires (op==JobOp.Start && phase[0]==JobState.Fresh &&
        done[0]+done[1]+done[2]+done[3]==0 && begin[0]==0 && end[3]==count &&
        begin[0]<=end[0] && begin[1]<=end[1] && begin[2]<=end[2] && begin[3]<=end[3] &&
        end[0]==begin[1] && end[1]==begin[2] && end[2]==begin[3]) ||
        (op==JobOp.Stop && (phase[0]==JobState.Running || phase[0]==JobState.Stopping)) ||
        (op==JobOp.Arrive && done[worker]==0 && (phase[0]==JobState.Running || phase[0]==JobState.Stopping)) ||
        (op==JobOp.Join && done[0]+done[1]+done[2]+done[3]==4 &&
            (phase[0]==JobState.Running || phase[0]==JobState.Stopping)) ||
        (op==JobOp.Read && phase[0]==JobState.Published && done[0]+done[1]+done[2]+done[3]==4) ||
        (op==JobOp.Drop && (phase[0]==JobState.Published || phase[0]==JobState.Discarded) &&
            done[0]+done[1]+done[2]+done[3]==4);
    updates done[worker]=op==JobOp.Arrive ? 1 : done[worker];
    updates phase[0]=op==JobOp.Start ? JobState.Running :
        op==JobOp.Stop || op==JobOp.Arrive && ok==0 ? JobState.Stopping :
        op==JobOp.Join ? (phase[0]==JobState.Running ? JobState.Published : JobState.Discarded) :
        op==JobOp.Drop ? JobState.Released : phase[0];
    ensures result==(op==JobOp.Start ? JobState.Running :
        op==JobOp.Stop || op==JobOp.Arrive && ok==0 ? JobState.Stopping :
        op==JobOp.Join ? (phase[0]==JobState.Running ? JobState.Published : JobState.Discarded) :
        op==JobOp.Drop ? JobState.Released : phase[0]);
}
proc jobGate implements JobGate {
    [done,op,worker] done[worker]=op==JobOp.Arrive ? 1 : done[worker];
    [phase,op,ok] phase[0]=op==JobOp.Start ? JobState.Running :
        op==JobOp.Stop || op==JobOp.Arrive && ok==0 ? JobState.Stopping :
        op==JobOp.Join ? (phase[0]==JobState.Running ? JobState.Published : JobState.Discarded) :
        op==JobOp.Drop ? JobState.Released : phase[0];
    [phase] return phase[0];
}
