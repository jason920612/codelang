// mode: 0 unfocused, 1 name, 2 angle, 3 viewport, 4 IME, 5 captured.
// A text slot counts committed UTF-8 bytes. Drafts live in the native edit box.
// Each event contains a kind, its object (1 or 2), and a value.
intent Inspector<i64>(selected[1]:0..2, mode[1]:0..5, angles[2]:-180..180,
        names[2]:1..96, event[3]:-65535..65535) -> -1..1 {
    uses [];
    requires selected[0]!=0 || mode[0]==0;
    updates selected[0]=selected[0]==0 || event[0]==9 ? 0 :
        event[0]==1 && (event[1]==1 || event[1]==2) ? event[1] : selected[0];
    updates mode[0]=selected[0]==0 || event[0]==9 ? 0 :
        event[0]==1 && (event[1]==1 || event[1]==2) ? 0 :
        event[1]!=selected[0] ? mode[0] :
        event[0]==2 && mode[0]==4 && event[2]==1 ? 4 :
        event[0]==2 && mode[0]==5 && event[2]==3 ? 5 :
        event[0]==2 && event[2]>=0 && event[2]<=3 ? event[2] :
        event[0]==3 && mode[0]==1 ? 4 : event[0]==4 && mode[0]==4 ? 1 :
        event[0]==7 && mode[0]==3 ? 5 : event[0]==8 && mode[0]==5 ? 3 : mode[0];
    updates angles[0]=selected[0]==1 && event[1]==selected[0] && event[2]>= -180 && event[2]<=180 &&
        (event[0]==6 && mode[0]==2 || event[0]==10 && mode[0]==5) ? event[2] : angles[0];
    updates angles[1]=selected[0]==2 && event[1]==selected[0] && event[2]>= -180 && event[2]<=180 &&
        (event[0]==6 && mode[0]==2 || event[0]==10 && mode[0]==5) ? event[2] : angles[1];
    updates names[0]=selected[0]==1 && event[1]==selected[0] && event[0]==5 && mode[0]==1 &&
        event[2]>0 && event[2]<=96 ? event[2] : names[0];
    updates names[1]=selected[0]==2 && event[1]==selected[0] && event[0]==5 && mode[0]==1 &&
        event[2]>0 && event[2]<=96 ? event[2] : names[1];
    ensures result==(selected[0]==0 || event[0]==9 ? -1 :
        event[0]==1 && (event[1]==1 || event[1]==2) ? 1 :
        event[1]==selected[0] && (event[0]==5 && mode[0]==1 && event[2]>0 && event[2]<=96 ||
        (event[0]==6 && mode[0]==2 || event[0]==10 && mode[0]==5) &&
        event[2]>= -180 && event[2]<=180) ? 1 : 0);
}
proc inspector implements Inspector {
    [event] var kind=event[0];
    [event] var id=event[1];
    [event] var value=event[2];
    [selected] var old=selected[0];
    [mode] var field=mode[0];
    [kind,old] var closed=kind==9 || old==0 ? 1 : 0;
    [kind,id] var pick=kind==1 && (id==1 || id==2) ? 1 : 0;
    [old,id,kind,field,value] var rename=old==id && kind==5 && field==1 && value>0 && value<=96 ? 1 : 0;
    [old,id,kind,field,value] var edit=old==id &&
        (kind==6 && field==2 || kind==10 && field==5) && value>= -180 && value<=180 ? 1 : 0;
    [selected,closed,pick,id,old] selected[0]=closed==1 ? 0 : pick==1 ? id : old;
    [mode,closed,pick,id,old,field,kind,value] mode[0]=closed==1 || pick==1 ? 0 :
        id!=old ? field : kind==2 && field==4 && value==1 ? 4 :
        kind==2 && field==5 && value==3 ? 5 : kind==2 && value>=0 && value<=3 ? value :
        kind==3 && field==1 ? 4 : kind==4 && field==4 ? 1 :
        kind==7 && field==3 ? 5 : kind==8 && field==5 ? 3 : field;
    [angles,old,edit,value] angles[0]=old==1 && edit==1 ? value : angles[0];
    [angles,old,edit,value] angles[1]=old==2 && edit==1 ? value : angles[1];
    [names,old,rename,value] names[0]=old==1 && rename==1 ? value : names[0];
    [names,old,rename,value] names[1]=old==2 && rename==1 ? value : names[1];
    [closed,pick,rename,edit] return closed==1 ? -1 : pick==1 || rename==1 || edit==1 ? 1 : 0;
}
