// Reverse the order of the stores, then reverse the order of the
// declarations in the forwarding contract. Both must use entry values.
intent Rotate(data[16]:0..100) -> 0..0 {
    uses [];
    updates data[0]=data[15];
    updates data[1]=data[0];
    updates data[2]=data[1];
    updates data[3]=data[2];
    updates data[4]=data[3];
    updates data[5]=data[4];
    updates data[6]=data[5];
    updates data[7]=data[6];
    updates data[8]=data[7];
    updates data[9]=data[8];
    updates data[10]=data[9];
    updates data[11]=data[10];
    updates data[12]=data[11];
    updates data[13]=data[12];
    updates data[14]=data[13];
    updates data[15]=data[14];
    ensures result==0;
}
proc rotate implements Rotate {
    [data] var saved=data[15];
    [data] data[15]=data[14];
    [data] data[14]=data[13];
    [data] data[13]=data[12];
    [data] data[12]=data[11];
    [data] data[11]=data[10];
    [data] data[10]=data[9];
    [data] data[9]=data[8];
    [data] data[8]=data[7];
    [data] data[7]=data[6];
    [data] data[6]=data[5];
    [data] data[5]=data[4];
    [data] data[4]=data[3];
    [data] data[3]=data[2];
    [data] data[2]=data[1];
    [data] data[1]=data[0];
    [data,saved] data[0]=saved;
    [] return 0;
}
intent Shift(window[18]:0..100) -> 0..0 {
    uses [Rotate];
    updates window[16]=window[15];
    updates window[15]=window[14];
    updates window[14]=window[13];
    updates window[13]=window[12];
    updates window[12]=window[11];
    updates window[11]=window[10];
    updates window[10]=window[9];
    updates window[9]=window[8];
    updates window[8]=window[7];
    updates window[7]=window[6];
    updates window[6]=window[5];
    updates window[5]=window[4];
    updates window[4]=window[3];
    updates window[3]=window[2];
    updates window[2]=window[1];
    updates window[1]=window[16];
    ensures result==0;
}
proc shift implements Shift {
    [window,rotate] return rotate(window[1,16]);
}
intent Cycle(value:0..100) -> 0..100 {
    uses [Shift];
    ensures result==value;
}
proc cycle implements Cycle {
    [] var cells[20]:0..100=0;
    [cells] cells[2]=1;
    [cells] cells[3]=2;
    [cells] cells[4]=3;
    [cells] cells[5]=4;
    [cells] cells[6]=5;
    [cells] cells[7]=6;
    [cells] cells[8]=7;
    [cells] cells[9]=8;
    [cells] cells[10]=9;
    [cells] cells[11]=10;
    [cells] cells[12]=11;
    [cells] cells[13]=12;
    [cells] cells[14]=13;
    [cells] cells[15]=14;
    [cells] cells[16]=15;
    [cells,value] cells[17]=value;
    [cells,shift] var done=shift(cells[1,18]);
    [cells] assert cells[0]==0 && cells[1]==0 && cells[18]==0 && cells[19]==0;
    [cells] assert cells[3]==1;
    [cells] assert cells[4]==2;
    [cells] assert cells[5]==3;
    [cells] assert cells[6]==4;
    [cells] assert cells[7]==5;
    [cells] assert cells[8]==6;
    [cells] assert cells[9]==7;
    [cells] assert cells[10]==8;
    [cells] assert cells[11]==9;
    [cells] assert cells[12]==10;
    [cells] assert cells[13]==11;
    [cells] assert cells[14]==12;
    [cells] assert cells[15]==13;
    [cells] assert cells[16]==14;
    [cells] assert cells[17]==15;
    [cells] return cells[2];
}

// The last argument uses the old value of the first argument as
// both a destination index and the source of a second index.
intent Flip(flag[1]:0..1,a:0..1,b:0..1,c:0..1,d:0..1,e:0..1,f:0..1,table[2]:0..99) -> 0..0 {
    uses [];
    updates flag[0]=1-flag[0];
    updates table[flag[0]]=table[1-flag[0]];
    ensures result==0;
}
proc flip implements Flip {
    [flag] var old=flag[0];
    [flag,old] flag[0]=1-old;
    [table,old] table[old]=table[1-old];
    [] return 0;
}
intent Choose(which:0..1) -> 0..199 {
    uses [Flip];
    ensures result==(which==0 ? 173 : 21);
}
proc choose implements Choose {
    [] var flags[1]:0..1=0;
    [] var cells[4]:0..99=0;
    [flags,which] flags[0]=which;
    [cells] cells[1]=21;
    [cells] cells[2]=73;
    [flip,flags,cells] var done=flip(flags,0,0,0,0,0,0,cells[1,2]);
    [cells,flags,which] return cells[which+1]+100*flags[0];
    proof { split which at 1; }
}
