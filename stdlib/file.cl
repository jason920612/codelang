// Share the same sequence among all live file slots. Zero signals an
// unsuccessful open. A successful open always receives a new nonzero ID.
intent FileOpen<i64>(access[1]:0..2 @Access,generation[1]:0..2147483647 @FileId,
        position[1]:0..9223372036854775807,sequence[1]:0..2147483647 @FileId,
        mode:0..2 @Access,opened:0..1) -> 0..2147483647 @FileId {
    uses [];
    requires access[0]==Access.Closed && mode!=Access.Closed && generation[0]<=sequence[0] && sequence[0]<2147483647;
    updates access[0]=opened==1 ? mode : Access.Closed;
    updates generation[0]=opened==1 ? sequence[0]+1 : generation[0];
    updates sequence[0]=opened==1 ? sequence[0]+1 : sequence[0];
    updates position[0]=opened==1 ? 0 : position[0];
    ensures result==(opened==1 ? sequence[0]+1 : 0);
}
proc fileOpen implements FileOpen {
    [sequence] var old:0..2147483647 @FileId=sequence[0];
    [access,opened,mode] access[0]=opened==1 ? mode : Access.Closed;
    [generation,opened,old] generation[0]=opened==1 ? old+1 : generation[0];
    [sequence,opened,old] sequence[0]=opened==1 ? old+1 : old;
    [position,opened] position[0]=opened==1 ? 0 : position[0];
    [opened,old] return opened==1 ? old+1 : 0;
}

intent FileTell<i64>(access[1]:0..2 @Access,generation[1]:0..2147483647 @FileId,
        position[1]:0..9223372036854775807,id:1..2147483647 @FileId) -> 0..9223372036854775807 {
    uses [];
    requires access[0]!=Access.Closed && generation[0]==id;
    ensures result==position[0];
}
fn fileTell implements FileTell {
    return [position] = position[0];
}

intent FileSeek<i64>(access[1]:0..2 @Access,generation[1]:0..2147483647 @FileId,
        position[1]:0..9223372036854775807,id:1..2147483647 @FileId,absolute:0..9223372036854775807,
        positioned:0..1) -> 0..9223372036854775807 {
    uses [];
    requires access[0]!=Access.Closed && generation[0]==id;
    updates position[0]=positioned==1 ? absolute : position[0];
    ensures result==(positioned==1 ? absolute : position[0]);
}
proc fileSeek implements FileSeek {
    [position,positioned,absolute] position[0]=positioned==1 ? absolute : position[0];
    [position] return position[0];
}

// A failed or cancelled transfer may still have a committed prefix.
// Count only confirmed bytes. Never advance by the requested length.
intent FileAdvance<i64>(access[1]:0..2 @Access,generation[1]:0..2147483647 @FileId,
        position[1]:0..9223372036854775807,id:1..2147483647 @FileId,operation:0..2 @Access,
        available:0..1048576,request:1..1048576,actual:0..1048576) -> 0..9223372036854775807 {
    uses [];
    requires operation!=Access.Closed && access[0]==operation && generation[0]==id &&
        request<=available && actual<=request && position[0]<=9223372036854775807-actual;
    updates position[0]=position[0]+actual;
    ensures result==position[0]+actual;
}
proc fileAdvance implements FileAdvance {
    [position,actual] position[0]=position[0]+actual;
    [position] return position[0];
}

// Regardless of the host close result the token is no longer usable.
intent FileClose<i64>(access[1]:0..2 @Access,generation[1]:0..2147483647 @FileId,
        position[1]:0..9223372036854775807,id:1..2147483647 @FileId,closed:0..1) -> 0..1 {
    uses [];
    requires access[0]!=Access.Closed && generation[0]==id;
    updates access[0]=Access.Closed;
    ensures result==closed;
}
proc fileClose implements FileClose {
    [access] access[0]=Access.Closed;
    [closed] return closed;
}
