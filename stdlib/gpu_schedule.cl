// The host reports usable queues on one device, capped at two. A second
// queue is usable only with cross-queue synchronization. Zero refuses the
// request. The minimum distinguishes a preference from a requirement.
intent GpuQueuePlan<i64>(available:0..2,sync:0..1,minimum:1..2) -> 0..2 {
    uses [];
    ensures result<=available && (result==0 || result>=minimum) &&
        (result<2 || sync==1) &&
        result==(available==2 && sync==1 ? 2 : available>=1 && minimum==1 ? 1 : 0);
}
fn gpuQueuePlan implements GpuQueuePlan {
    return [available,sync,minimum] = available==2 && sync==1 ? 2 :
        available>=1 && minimum==1 ? 1 : 0;
}

// Ticket 0 is idle. Odd tickets use queue 0, even tickets queue 1.
// In slot 0 an even ticket is bounded by zero. In slot 1 it is the
// odd tickets that are forbidden. The writer must be covered by its slot.
// Keep both readers until a write joins them. The peer's later ticket
// covers its earlier work, so a command needs at most one wait.
intent GpuSchedule<i64>(source[2]:0..2147483647, target[2]:0..2147483647,
        written:0..2147483647, submitted:0..2147483646) -> 0..2147483646 {
    uses [];
    requires source[0]<=submitted && source[1]<=submitted &&
        target[0]<=submitted && target[1]<=submitted && written<=submitted &&
        source[0]<=(source[0]%2)*2147483647 && source[1]%2==0 &&
        target[0]<=(target[0]%2)*2147483647 && target[1]%2==0 &&
        (written%2)*written<=source[0] && (1-written%2)*written<=source[1];
    updates source[submitted%2]=submitted+1;
    updates target[0]=submitted%2==0 ? submitted+1 : 0;
    updates target[1]=submitted%2==1 ? submitted+1 : 0;
    ensures result<=submitted && result==(submitted%2==0 ?
        (written%2==0 && written>target[1] ? written : target[1]) :
        (written%2==1 && written>target[0] ? written : target[0]));
}
proc gpuSchedule implements GpuSchedule {
    [submitted,target] var peer=submitted%2==0 ? target[1] : target[0];
    [submitted,written,peer] var waitFor=written%2==submitted%2 && written>peer ? written : peer;
    [source,submitted] source[submitted%2]=submitted+1;
    [target,submitted] target[0]=submitted%2==0 ? submitted+1 : 0;
    [target,submitted] target[1]=submitted%2==1 ? submitted+1 : 0;
    [waitFor] return waitFor;
}
