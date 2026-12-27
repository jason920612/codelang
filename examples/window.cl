// Each event is (kind, a, b). Sizes and pointer deltas use pixels.
// The timer supplies elapsed milliseconds. Angles use millidegrees.
// Mode: 0 blurred, 1 focused, 2 dragging, 3 closed.
intent WindowStep<i64>(size[2]:0..65535, mode[1]:0..3, key[1]:-1..1,
        yaw[1]:-180000..180000, pitch[1]:-85000..85000, event[3]:-65535..65535) -> -1..1 {
    uses [];
    requires mode[0]==1 || mode[0]==2 || key[0]==0;
    updates size[0]=mode[0]!=3 && event[0]==1 && event[1]>=0 && event[2]>=0 ? event[1] : size[0];
    updates size[1]=mode[0]!=3 && event[0]==1 && event[1]>=0 && event[2]>=0 ? event[2] : size[1];
    updates mode[0]=mode[0]==3 || event[0]==11 ? 3 :
        event[0]==3 ? 0 : event[0]==2 ? 1 :
        event[0]==4 && mode[0]==1 && size[0]>0 && size[1]>0 ? 2 :
        mode[0]==2 && (event[0]==5 || event[0]==1) ? 1 : mode[0];
    updates key[0]=mode[0]==3 || event[0]==11 || event[0]==3 || event[0]==8 ||
        event[0]==1 && (event[1]==0 || event[2]==0) ? 0 :
        event[0]==7 && mode[0]!=0 && size[0]>0 && size[1]>0 ?
        (event[1]<0 ? -1 : event[1]>0 ? 1 : 0) : key[0];
    updates yaw[0]=size[0]==0 || size[1]==0 ? yaw[0] :
        mode[0]==2 && event[0]==6 ?
        (yaw[0]+event[1]*250>180000 ? 180000 : yaw[0]+event[1]*250< -180000 ? -180000 : yaw[0]+event[1]*250) :
        (mode[0]==1 || mode[0]==2) && event[0]==9 && event[1]>0 ?
        (yaw[0]+(key[0]==0 ? 0 : key[0]==1 ? (event[1]>100 ? 100 : event[1])*60 : (event[1]>100 ? 100 : event[1])*(-60))>180000 ? 180000 :
         yaw[0]+(key[0]==0 ? 0 : key[0]==1 ? (event[1]>100 ? 100 : event[1])*60 : (event[1]>100 ? 100 : event[1])*(-60))< -180000 ? -180000 :
         yaw[0]+(key[0]==0 ? 0 : key[0]==1 ? (event[1]>100 ? 100 : event[1])*60 : (event[1]>100 ? 100 : event[1])*(-60))) : yaw[0];
    updates pitch[0]=mode[0]==2 && event[0]==6 && size[0]>0 && size[1]>0 ?
        (pitch[0]+event[2]*250>85000 ? 85000 :
         pitch[0]+event[2]*250< -85000 ? -85000 : pitch[0]+event[2]*250) : pitch[0];
    ensures result==(mode[0]==3 || event[0]==11 ? -1 :
        event[0]==1 ? (event[1]>0 && event[2]>0 ? 1 : 0) :
        size[0]>0 && size[1]>0 && (event[0]==10 || mode[0]==2 && event[0]==6 ||
        event[0]==9 && key[0]!=0 && event[1]>0) ? 1 : 0);
}
proc windowStep implements WindowStep {
    [event] var kind=event[0];
    [event] var a=event[1];
    [event] var b=event[2];
    [mode] var phase=mode[0];
    [key] var drive=key[0];
    [size] var visible=size[0]>0 && size[1]>0 ? 1 : 0;
    [phase,kind] var closing=phase==3 || kind==11 ? 1 : 0;
    [phase,kind,visible] var drag=phase==2 && kind==6 && visible==1 ? 1 : 0;
    [phase,kind,a] var tick=(phase==1 || phase==2) && kind==9 && a>0 ? 1 : 0;
    [phase,kind,a,b] var resize=phase!=3 && kind==1 && a>=0 && b>=0 ? 1 : 0;
    [size,resize,a] size[0]=resize==1 ? a : size[0];
    [size,resize,b] size[1]=resize==1 ? b : size[1];
    [mode,closing,kind,phase,visible] mode[0]=closing==1 ? 3 : kind==3 ? 0 : kind==2 ? 1 :
        kind==4 && phase==1 && visible==1 ? 2 : phase==2 && (kind==5 || kind==1) ? 1 : phase;
    [key,closing,kind,phase,a,b,visible,drive] key[0]=closing==1 || kind==3 || kind==8 ||
        kind==1 && (a==0 || b==0) ? 0 :
        kind==7 && phase!=0 && visible==1 ? (a<0 ? -1 : a>0 ? 1 : 0) : drive;
    [yaw,drag,a,tick,visible,drive] var turn=yaw[0]+(drag==1 ? a*250 :
        tick==1 && visible==1 ? (drive==0 ? 0 : drive==1 ? (a>100 ? 100 : a)*60 : (a>100 ? 100 : a)*(-60)) : 0);
    [yaw,visible,turn] yaw[0]=visible==1 ? (turn>180000 ? 180000 : turn< -180000 ? -180000 : turn) : yaw[0];
    [pitch,b] var next=pitch[0]+b*250;
    [pitch,drag,next] pitch[0]=drag==1 ? (next>85000 ? 85000 : next< -85000 ? -85000 : next) : pitch[0];
    [closing,kind,a,b,visible,drag,drive] return closing==1 ? -1 :
        kind==1 ? (a>0 && b>0 ? 1 : 0) :
        visible==1 && (kind==10 || drag==1 || kind==9 && drive!=0 && a>0) ? 1 : 0;
}
