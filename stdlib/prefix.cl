// Sparse radix-16 index for byte strings. Node zero is the root.
// Every node owns a page of 16 consecutive child indices. A zero link
// is missing. Allocate pages monotonically, never recycle a name ID.
// Grow the links array before the next digit if a new page cannot fit.
intent TrieDigit(n:16..1048576,links[n]:0..65535,top[1]:0..65535,
        parent:0..65535,digit:0..15) -> -1..65535 {
    uses [];
    requires parent<=top[0] && top[0]*16+15<n && parent*16+digit<n;
    updates links[parent*16+digit]=links[parent*16+digit]==0 && top[0]<65535 && top[0]*16+31<n ?
        top[0]+1 : links[parent*16+digit];
    updates top[0]=links[parent*16+digit]==0 && top[0]<65535 && top[0]*16+31<n ? top[0]+1 : top[0];
    ensures result==(links[parent*16+digit]!=0 ? links[parent*16+digit] :
        top[0]<65535 && top[0]*16+31<n ? top[0]+1 : -1);
}
proc trieDigit implements TrieDigit {
    [parent,digit] var index=parent*16+digit;
    [links,index] var old=links[index];
    [old,top,n] var add=old==0 && top[0]<65535 && top[0]*16+31<n ? 1 : 0;
    [old,add,top] var next=add==1 ? top[0]+1 : old;
    [links,index,next] links[index]=next;
    [top,add] top[0]=add==1 ? top[0]+1 : top[0];
    [next] return next==0 ? -1 : next;
}

// Follow both digits of one byte. A failed lookup remains missing
// through every subsequent byte, even when the suffix names a key.
intent TrieByte(n:16..1048576,links[n]:0..65535,parent:-1..65535,b:u8) -> -1..65535 {
    uses [];
    ensures result==(parent<0 || parent*16+15>=n || links[parent*16+b/16]==0 ||
        links[parent*16+b/16]*16+15>=n || links[links[parent*16+b/16]*16+b%16]==0 ||
        links[links[parent*16+b/16]*16+b%16]*16+15>=n ?
        -1 : links[links[parent*16+b/16]*16+b%16]);
}
proc trieByte implements TrieByte {
    [parent,n] if (parent<0 || parent*16+15>=n) { [] return -1; }
    [links,parent,b] var child=links[parent*16+b/16];
    [child,n] if (child==0 || child*16+15>=n) { [] return -1; }
    [links,child,b] var found=links[child*16+b%16];
    [found,n] return found==0 || found*16+15>=n ? -1 : found;
}
