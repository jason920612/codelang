// A host attempted a four-byte read near a 64-bit offset. Only a
// prefix was available. Close, reopen, seek back and retry the read.
intent RetryImport<i64>(start:0..9223372036854775803,got:1..3) -> 0..9223372036854775807 {
    uses [FileOpen, FileTell, FileSeek, FileAdvance, FileClose, FileOutcome];
    ensures result==start+4;
}
proc retryImport implements RetryImport {
    [] var access[1]:0..2 @Access=0;
    [] var sequence[1]:0..2147483647 @FileId=0;
    [] var generation[1]:0..2147483647 @FileId=0;
    [] var position[1]:0..9223372036854775807=0;
    [fileOpen,access,generation,position,sequence] var first:0..2147483647 @FileId=
        fileOpen(access,generation,position,sequence,Access.Read,1);
    [first] assert first==1;
    [fileSeek,access,generation,position,first,start] var offset=
        fileSeek(access,generation,position,first,start,1);
    [fileAdvance,access,generation,position,first,got] var end=
        fileAdvance(access,generation,position,first,Access.Read,4,4,got);
    [end,offset,got] assert end==offset+got;
    [fileStatus,got] var status:0..7 @FileStatus=fileStatus(Access.Read,4,got,FileSignal.Ended,1);
    [status] assert status==FileStatus.Truncated;
    [fileClose,access,generation,position,first] var done=
        fileClose(access,generation,position,first,1);
    [done,access] assert done==1 && access[0]==Access.Closed;
    [fileOpen,access,generation,position,sequence] var next:0..2147483647 @FileId=
        fileOpen(access,generation,position,sequence,Access.Read,1);
    [first,next] assert first!=next && next==2;
    [fileSeek,access,generation,position,next,offset] offset=
        fileSeek(access,generation,position,next,offset,1);
    [fileAdvance,access,generation,position,next] end=
        fileAdvance(access,generation,position,next,Access.Read,4,4,4);
    [fileTell,access,generation,position,next] var location=fileTell(access,generation,position,next);
    [location,end,offset] assert location==end && location==offset+4;
    [fileClose,access,generation,position,next] done=fileClose(access,generation,position,next,1);
    [done] assert done==1;
    [location] return location;
}

// A three-byte payload includes zero. The first save reports a short
// write, then fails. Closing it cannot publish its staging resource.
// The retry starts from the original payload and checks close as well.
intent RetrySave<i64>(closed:0..1) -> 1..3 {
    uses [FileOpen, FileAdvance, FileClose, FileOutcome, FileChunk, FileByte, FilePublish];
    ensures result==(closed==1 ? 3 : 1);
}
proc retrySave implements RetrySave {
    [] var access[1]:0..2 @Access=0;
    [] var sequence[1]:0..2147483647 @FileId=0;
    [] var generation[1]:0..2147483647 @FileId=0;
    [] var position[1]:0..9223372036854775807=0;
    [] var current[1]:0..2147483647=0;
    [current] current[0]=1;
    [] var data[4]:u8=0;
    [data] data[0]=255;
    [data] data[2]=128;
    [] var size=4;
    [fileByte,data,size] var middle=fileByte(size,data[0,size],3,1);
    [middle] assert middle==0;
    [fileOpen,access,generation,position,sequence] var first:0..2147483647 @FileId=
        fileOpen(access,generation,position,sequence,Access.Write,1);
    [fileChunk,position] var count=fileChunk(position[0],3,3);
    [fileAdvance,access,generation,position,first,count] var used=
        fileAdvance(access,generation,position,first,Access.Write,3,count,2);
    [fileStatus,count] var status:0..7 @FileStatus=fileStatus(Access.Write,count,2,FileSignal.Ready,1);
    [used,status] assert used==2 && status==FileStatus.Partial;
    [fileChunk,used] count=fileChunk(used,3-used,1);
    [fileStatus,count] status=fileStatus(Access.Write,count,0,FileSignal.Failed,1);
    [status] assert status==FileStatus.Failed;
    [fileClose,access,generation,position,first] var done=
        fileClose(access,generation,position,first,1);
    [filePublish,current,status,used,done] var change=filePublish(current,2,status,3-used,done);
    [current,change,access] assert current[0]==1 && change==0 && access[0]==Access.Closed;
    [fileOpen,access,generation,position,sequence] var next:0..2147483647 @FileId=
        fileOpen(access,generation,position,sequence,Access.Write,1);
    [fileAdvance,access,generation,position,next] used=
        fileAdvance(access,generation,position,next,Access.Write,3,3,3);
    [fileStatus] status=fileStatus(Access.Write,3,3,FileSignal.Ready,1);
    [fileClose,access,generation,position,next,closed] done=fileClose(access,generation,position,next,closed);
    [filePublish,current,status,used,done] change=filePublish(current,3,status,3-used,done);
    [change,closed,access,data] assert change==closed && access[0]==Access.Closed &&
        data[0]==255 && data[1]==0 && data[2]==128;
    [current] return current[0];
}
