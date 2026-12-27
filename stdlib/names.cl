// Store adjacent names in the committed UTF-8 prefix. One entry per
// name is its exclusive end. Empty names and embedded zero are valid.
// Start with count=0. A rejected commit cannot change the index.
intent NameCommit(slots:1..1048576,ends[slots]:0..1048576,count:0..1048576,
        used:0..1048576,state:-1..7) -> 0..1 {
    uses [];
    requires count<=slots;
    updates ends[count<slots ? count : 0]=state==0 && count<slots &&
        (count==0 || ends[count-1]<=used) ? used : ends[count<slots ? count : 0];
    ensures result==(state==0 && count<slots && (count==0 || ends[count-1]<=used) ? 1 : 0);
}
proc nameCommit implements NameCommit {
    [count,slots] var pos=count<slots ? count : 0;
    [state,count,slots,ends,used] var ok=state==0 && count<slots &&
        (count==0 || ends[count-1]<=used) ? 1 : 0;
    [ends,pos,ok,used] ends[pos]=ok==1 ? used : ends[pos];
    [ok] return ok;
}

intent NameStart(slots:1..1048576,ends[slots]:0..1048576,count:0..1048576,
        index:0..1048575) -> -1..1048576 {
    uses [];
    requires count<=slots;
    ensures result==(index>=count ? -1 : index==0 ? 0 : ends[index-1]);
}
proc nameStart implements NameStart {
    [index,count,ends] return index>=count ? -1 : index==0 ? 0 : ends[index-1];
}

intent NameEnd(slots:1..1048576,ends[slots]:0..1048576,count:0..1048576,
        index:0..1048575) -> -1..1048576 {
    uses [];
    requires count<=slots;
    ensures result==(index>=count ? -1 : ends[index]);
}
proc nameEnd implements NameEnd {
    [index,count,ends] return index>=count ? -1 : ends[index];
}

// Read a relative byte without crossing into the next name.
intent NameByte(n:0..1048576,data[n]:u8,slots:1..1048576,ends[slots]:0..1048576,
        count:0..1048576,index:0..1048575,offset:0..1048575) -> -1..255 {
    uses [];
    requires count<=slots;
    ensures result==(index>=count || ends[index]>n ? -1 : index==0 ?
        (offset<ends[index] ? data[offset] : -1) :
        ends[index-1]+offset<ends[index] ? data[ends[index-1]+offset] : -1);
}
proc nameByte implements NameByte {
    [index,count,ends,n,offset,data] return index>=count || ends[index]>n ? -1 : index==0 ?
        (offset<ends[index] ? data[offset] : -1) :
        ends[index-1]+offset<ends[index] ? data[ends[index-1]+offset] : -1;
}
