// On read, available is writable room. On write, it is the initialized
// prefix still to send. Zero means no request should be issued.
intent FileChunk<i64>(position:0..9223372036854775807,remaining:0..9223372036854775807,
        available:0..1048576) -> 0..1048576 {
    uses [];
    ensures result==(remaining<available ?
        (remaining<=9223372036854775807-position ? remaining : 9223372036854775807-position) :
        (available<=9223372036854775807-position ? available : 9223372036854775807-position)) &&
        result<=available && result<=remaining && result<=9223372036854775807-position;
}
proc fileChunk implements FileChunk {
    [available,remaining] var want=remaining<available ? remaining : available;
    [position] var room=9223372036854775807-position;
    [room,want] return want<=room ? want : room;
}

// The caller always keeps the separate actual count. Ended is legal
// only for a reader. exact=1 means a missing suffix is truncation.
intent FileOutcome(mode:0..2 @Access,request:1..1048576,actual:0..1048576,
        signal:0..4 @FileSignal,exact:0..1) -> 0..7 @FileStatus {
    uses [];
    ensures result==(mode==Access.Closed || actual>request || mode==Access.Write && signal==FileSignal.Ended ?
        FileStatus.Invalid :
        signal==FileSignal.Cancelled ? FileStatus.Cancelled :
        signal==FileSignal.Failed ? FileStatus.Failed :
        actual==request ? FileStatus.Complete :
        signal==FileSignal.Again ? FileStatus.Retry :
        signal==FileSignal.Ended ? (exact==1 ? FileStatus.Truncated : actual==0 ? FileStatus.End : FileStatus.Partial) :
        actual==0 ? FileStatus.Invalid : FileStatus.Partial);
}
proc fileStatus implements FileOutcome {
    [mode,actual,request,signal,exact] return mode==Access.Closed || actual>request || mode==Access.Write && signal==FileSignal.Ended ?
        FileStatus.Invalid :
        signal==FileSignal.Cancelled ? FileStatus.Cancelled :
        signal==FileSignal.Failed ? FileStatus.Failed :
        actual==request ? FileStatus.Complete :
        signal==FileSignal.Again ? FileStatus.Retry :
        signal==FileSignal.Ended ? (exact==1 ? FileStatus.Truncated : actual==0 ? FileStatus.End : FileStatus.Partial) :
        actual==0 ? FileStatus.Invalid : FileStatus.Partial;
}

// A consumer can only index into the initialized prefix of this chunk.
intent FileByte(n:1..1048576,data[n]:u8,ready:0..1048576,index:0..1048575) -> u8 {
    uses [];
    requires index<ready && ready<=n;
    ensures result==data[index];
}
fn fileByte implements FileByte {
    return [data,index] = data[index];
}

// Publish the caller's new resource ID only after the entire payload
// and the final close both succeeded. A retry sees the same old ID.
intent FilePublish<i64>(current[1]:0..2147483647,candidate:1..2147483647,
        outcome:0..7 @FileStatus,remaining:0..9223372036854775807,closed:0..1) -> 0..1 {
    uses [];
    updates current[0]=outcome==FileStatus.Complete && remaining==0 && closed==1 ? candidate : current[0];
    ensures result==(outcome==FileStatus.Complete && remaining==0 && closed==1 ? 1 : 0);
}
proc filePublish implements FilePublish {
    [outcome,remaining,closed] var accept=outcome==FileStatus.Complete && remaining==0 && closed==1 ? 1 : 0;
    [current,candidate,accept] current[0]=accept==1 ? candidate : current[0];
    [accept] return accept;
}
