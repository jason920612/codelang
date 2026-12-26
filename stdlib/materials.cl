// Two material names share a prefix. Key identity uses all bytes
// in order. An empty string uses node zero.
intent Material<i64>(step:0..4) -> -1..37 {
    uses [TrieDigit, TrieByte, MapChange, MapGet];
    ensures result==(step==0 ? 7 : step==1 ? 29 : step==2 ? 37 : step==3 ? -1 : 29);
}
proc material implements Material {
    [] var n=176;
    [] var links[176]:0..65535=0;
    [] var top[1]:0..65535=0;
    [] var slots=11;
    [] var values[11]:0..4294967296=0;
    [] var meta[2]:0..2147483647=0;
    [] var wood:string="oak";
    [] var rock:string="ore";
    [] var node=0;
    [trieDigit,n,links,top,node,wood] node=trieDigit(n,links[0,n],top,node,wood[0]/16);
    [trieDigit,n,links,top,node,wood] node=trieDigit(n,links[0,n],top,node,wood[0]%16);
    [trieDigit,n,links,top,node,wood] node=trieDigit(n,links[0,n],top,node,wood[1]/16);
    [trieDigit,n,links,top,node,wood] node=trieDigit(n,links[0,n],top,node,wood[1]%16);
    [trieDigit,n,links,top,node,wood] node=trieDigit(n,links[0,n],top,node,wood[2]/16);
    [trieDigit,n,links,top,node,wood] node=trieDigit(n,links[0,n],top,node,wood[2]%16);
    [node] assert node==6;
    [mapChange,slots,values,meta,node] var ok=mapChange(slots,values[0,slots],meta,node,7);
    [ok] assert ok==1;
    [] node=0;
    [trieDigit,n,links,top,node,rock] node=trieDigit(n,links[0,n],top,node,rock[0]/16);
    [trieDigit,n,links,top,node,rock] node=trieDigit(n,links[0,n],top,node,rock[0]%16);
    [trieDigit,n,links,top,node,rock] node=trieDigit(n,links[0,n],top,node,rock[1]/16);
    [trieDigit,n,links,top,node,rock] node=trieDigit(n,links[0,n],top,node,rock[1]%16);
    [trieDigit,n,links,top,node,rock] node=trieDigit(n,links[0,n],top,node,rock[2]/16);
    [trieDigit,n,links,top,node,rock] node=trieDigit(n,links[0,n],top,node,rock[2]%16);
    [node] assert node==10;
    [mapChange,slots,values,meta,node] ok=mapChange(slots,values[0,slots],meta,node,29);
    [ok] assert ok==1;
    [top,meta] assert top[0]==10 && meta[0]==2;
    [trieDigit,n,links,top] var full=trieDigit(n,links[0,n],top,0,4);
    [full,top,links] assert full== -1 && top[0]==10 && links[4]==0;
    [trieByte,n,links,wood] var common=trieByte(n,links[0,n],0,wood[0]);
    [trieByte,n,links,common,wood] var oak=trieByte(n,links[0,n],common,wood[1]);
    [trieByte,n,links,oak,wood] oak=trieByte(n,links[0,n],oak,wood[2]);
    [trieByte,n,links,common,rock] var ore=trieByte(n,links[0,n],common,rock[1]);
    [trieByte,n,links,ore,rock] ore=trieByte(n,links[0,n],ore,rock[2]);
    [trieByte,n,links] var miss=trieByte(n,links[0,n],0,65);
    [trieByte,n,links,miss,wood] miss=trieByte(n,links[0,n],miss,wood[0]);
    [miss,oak,ore] assert miss== -1 && oak==6 && ore==10;
    [step] if (step==0) { [mapGet,slots,values,oak] return mapGet(slots,values[0,slots],oak); }
    [step] if (step==1) { [mapGet,slots,values,ore] return mapGet(slots,values[0,slots],ore); }
    [mapChange,slots,values,meta,oak] ok=mapChange(slots,values[0,slots],meta,oak,37);
    [ok,meta] assert ok==2 && meta[0]==2;
    [step] if (step==2) { [mapGet,slots,values,oak] return mapGet(slots,values[0,slots],oak); }
    [mapChange,slots,values,meta,oak] ok=mapChange(slots,values[0,slots],meta,oak,-1);
    [ok,meta] assert ok==3 && meta[0]==1;
    [step] if (step==3) { [mapGet,slots,values,oak] return mapGet(slots,values[0,slots],oak); }
    [mapGet,slots,values,ore] return mapGet(slots,values[0,slots],ore);
}
