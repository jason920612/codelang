// Layouts for the mesh shaders. The caller supplies the trailing operands.
// 0 = no result, 1 = result ID, 2 = type and result ID. No manually
// reserved IDs. Start at 1 and thread prefix[0] through all sections.
// The two entry points have 8 and 5 interface variables respectively.
intent MachineSpvMesh<i64>(prefix[4]:0..4294967295,cursor:1..4194303,
        code:0..65535,mode:0..2,valueType:0..4194302,tail:0..12) -> 1..3 {
    uses [MachineSpvHeader];
    requires (mode==0 || cursor<4194303) &&
        (mode==2 ? valueType>0 && valueType<cursor : valueType==0) &&
        (mode==0 ?
            ((code==56 || code==253) && tail==0 ||
             code==17 && tail==1 ||
             (code==14 || code==16 || code==62) && tail==2 ||
             code==71 && (tail==2 || tail==3) ||
             code==72 && (tail==3 || tail==4) ||
             code==15 && (tail==9 || tail==12)) :
         mode==1 ?
            ((code==19 || code==248) && tail==0 ||
             (code==22 || code==27 || code==33) && tail==1 ||
             (code==21 || code==23 || code==24 || code==32) && tail==2 ||
             code==30 && tail==3 || code==11 && tail==4 || code==25 && tail==7) :
            ((code==43 || code==59 || code==61) && tail==1 ||
             (code==54 || code==65 || code==87 || code==129 || code==131 || code==133 ||
                code==142 || code==145 || code==148) && tail==2 ||
             code==44 && tail==3 || code==79 && tail==5 ||
             code==80 && tail>=2 && tail<=4 ||
             code==81 && (tail==2 || tail==3) ||
             code==12 && tail>=3 && tail<=5));
    updates prefix[0]=cursor+(mode==0 ? 0 : 1);
    updates prefix[1]=(tail+mode+1)*65536+code;
    updates prefix[2]=mode==0 ? 0 : mode==1 ? cursor : valueType;
    updates prefix[3]=mode==2 ? cursor : 0;
    ensures result==mode+1;
}
proc mSpvMesh implements MachineSpvMesh {
    [prefix,cursor,mode] prefix[0]=cursor+(mode==0 ? 0 : 1);
    [prefix,mSpvHeader,code,tail,mode] prefix[1]=mSpvHeader(code,tail+mode+1);
    [prefix,mode,cursor,valueType] prefix[2]=mode==0 ? 0 : mode==1 ? cursor : valueType;
    [prefix,mode,cursor] prefix[3]=mode==2 ? cursor : 0;
    [mode] return mode+1;
}
