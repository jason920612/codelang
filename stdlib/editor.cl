// Two names in one text buffer. The first contains ASCII and U+4E2D.
// The second contains e, a combining acute accent and U+1F600.
intent ReadNames(which:0..4) -> 0..1114111 {
    uses [Utf8Width, Utf8Append, Utf8Slice, Utf8Next, NameCommit, NameStart, NameEnd, NameByte];
    ensures result==(which==0 ? 65 : which==1 ? 20013 : which==2 ? 101 :
        which==3 ? 769 : 128512);
}
proc readNames implements ReadNames {
    [] var bytes[16]:u8=0;
    [] var n=16;
    [] var ends[2]:0..1048576=0;
    [] var slots=2;
    [utf8Append,n,bytes] var written=utf8Append(n,bytes[0,n],0,65);
    [written] assert written==1;
    [utf8Append,n,bytes] written=utf8Append(n,bytes[0,n],1,20013);
    [written] assert written==3;
    [nameCommit,slots,ends] var ok=nameCommit(slots,ends[0,slots],0,4,0);
    [ok] assert ok==1;
    [utf8Append,n,bytes] written=utf8Append(n,bytes[0,n],4,101);
    [written] assert written==1;
    [utf8Append,n,bytes] written=utf8Append(n,bytes[0,n],5,769);
    [written] assert written==2;
    [utf8Append,n,bytes] written=utf8Append(n,bytes[0,n],7,128512);
    [written] assert written==4;
    [nameCommit,slots,ends] ok=nameCommit(slots,ends[0,slots],1,11,0);
    [ok] assert ok==1;
    [nameStart,slots,ends] var begin=nameStart(slots,ends[0,slots],2,1);
    [nameEnd,slots,ends] var end=nameEnd(slots,ends[0,slots],2,1);
    [begin,end] assert begin==4 && end==11;
    [nameByte,n,bytes,slots,ends] var lead=nameByte(n,bytes[0,n],slots,ends[0,slots],2,0,1);
    [lead] assert lead==228;
    [nameByte,n,bytes,slots,ends] var past=nameByte(n,bytes[0,n],slots,ends[0,slots],2,0,4);
    [past] assert past== -1;
    [utf8Slice,n,bytes,begin,end] var good=utf8Slice(n,bytes[0,n],11,begin,end);
    [good] assert good==7;
    [utf8Slice,n,bytes] var split=utf8Slice(n,bytes[0,n],11,6,11);
    [split] assert split== -1;
    // Walk by decoded scalar width, stopping at each name's own end.
    [utf8Next,n,bytes] var scalar=utf8Next(n,bytes[0,n],0,4);
    [which] if (which==0) { [scalar] return scalar; }
    [utf8Width,scalar] var pos=utf8Width(scalar);
    [utf8Next,n,bytes,pos] scalar=utf8Next(n,bytes[0,n],pos,4);
    [which] if (which==1) { [scalar] return scalar; }
    [pos,utf8Width,scalar] pos=pos+utf8Width(scalar);
    [pos,begin] assert pos==begin;
    [utf8Next,n,bytes,pos,end] scalar=utf8Next(n,bytes[0,n],pos,end);
    [which] if (which==2) { [scalar] return scalar; }
    [pos,utf8Width,scalar] pos=pos+utf8Width(scalar);
    [utf8Next,n,bytes,pos,end] scalar=utf8Next(n,bytes[0,n],pos,end);
    [which] if (which==3) { [scalar] return scalar; }
    [pos,utf8Width,scalar] pos=pos+utf8Width(scalar);
    [utf8Next,n,bytes,pos,end] scalar=utf8Next(n,bytes[0,n],pos,end);
    [pos,utf8Width,scalar,end] assert pos+utf8Width(scalar)==end;
    [scalar] return scalar;
}

// The first chunk ends inside U+1F600. An invalid byte in the next
// chunk is not appended. Retry from the same state and byte position.
intent RetryChunk() -> 128512..128512 {
    uses [Utf8Feed, Utf8Next, Utf8Error, NameCommit];
    ensures result==128512;
}
proc retryChunk implements RetryChunk {
    [] var n=5;
    [] var data[5]:u8=0;
    [] var ends[2]:0..1048576=0;
    [] var slots=2;
    [utf8Feed,n,data] var state=utf8Feed(n,data[0,n],0,0,65);
    [state] assert state==0;
    [nameCommit,slots,ends,state] var ok=nameCommit(slots,ends[0,slots],0,1,state);
    [ok] assert ok==1;
    [utf8Feed,n,data,state] state=utf8Feed(n,data[0,n],1,state,240);
    [utf8Feed,n,data,state] state=utf8Feed(n,data[0,n],2,state,159);
    [utf8Next,n,data] var partial=utf8Next(n,data[0,n],1,3);
    [partial,state] assert partial== -5 && state==2;
    [utf8Error,partial] var at=utf8Error(1,partial);
    [at] assert at==1;
    [nameCommit,slots,ends,state] ok=nameCommit(slots,ends[0,slots],1,3,state);
    [ok,ends] assert ok==0 && ends[0]==1 && ends[1]==0;
    [utf8Feed,n,data,state] var failed=utf8Feed(n,data[0,n],3,state,65);
    [failed,data] assert failed== -1 && data[0]==65 && data[3]==0;
    [utf8Feed,n,data,state] state=utf8Feed(n,data[0,n],3,state,152);
    [utf8Feed,n,data,state] state=utf8Feed(n,data[0,n],4,state,128);
    [state] assert state==0;
    [nameCommit,slots,ends,state] ok=nameCommit(slots,ends[0,slots],1,5,state);
    [ok,ends] assert ok==1 && ends[0]==1 && ends[1]==5;
    [utf8Next,n,data] return utf8Next(n,data[0,n],1,5);
}

// An empty name and U+0000 occupy distinct slots. An invalid scalar,
// a decreasing end or a full table must not damage earlier values.
intent NameLimits() -> 1..1 {
    uses [Utf8Append, Utf8Next, NameCommit, NameByte, NameStart, NameEnd];
    ensures result==1;
}
proc nameLimits implements NameLimits {
    [] var n=8;
    [] var data[8]:u8=0;
    [] var slots=3;
    [] var ends[3]:0..1048576=0;
    [nameCommit,slots,ends] var ok=nameCommit(slots,ends[0,slots],0,0,0);
    [ok] assert ok==1;
    [utf8Append,n,data] var width=utf8Append(n,data[0,n],0,0);
    [width] assert width==1;
    [nameCommit,slots,ends] ok=nameCommit(slots,ends[0,slots],1,1,0);
    [ok] assert ok==1;
    [nameCommit,slots,ends] ok=nameCommit(slots,ends[0,slots],2,0,0);
    [ok,ends] assert ok==0 && ends[1]==1 && ends[2]==0;
    [utf8Append,n,data] width=utf8Append(n,data[0,n],1,1114111);
    [width,data] assert width==4 && data[1]==244 && data[2]==143 && data[3]==191 && data[4]==191;
    [utf8Append,n,data] width=utf8Append(n,data[0,n],1,55296);
    [width,data] assert width==0 && data[1]==244 && data[2]==143 && data[3]==191 && data[4]==191;
    [utf8Next,n,data] var last=utf8Next(n,data[0,n],1,5);
    [last] assert last==1114111;
    [nameCommit,slots,ends] ok=nameCommit(slots,ends[0,slots],2,5,0);
    [ok] assert ok==1;
    [nameCommit,slots,ends] ok=nameCommit(slots,ends[0,slots],3,8,0);
    [ok,ends] assert ok==0 && ends[0]==0 && ends[1]==1 && ends[2]==5;
    [nameByte,n,data,slots,ends] var empty=nameByte(n,data[0,n],slots,ends[0,slots],3,0,0);
    [nameByte,n,data,slots,ends] var zero=nameByte(n,data[0,n],slots,ends[0,slots],3,1,0);
    [empty,zero] assert empty== -1 && zero==0;
    [nameStart,slots,ends] var begin=nameStart(slots,ends[0,slots],3,3);
    [nameEnd,slots,ends] var end=nameEnd(slots,ends[0,slots],3,3);
    [begin,end] assert begin== -1 && end== -1;
    [] return 1;
}
