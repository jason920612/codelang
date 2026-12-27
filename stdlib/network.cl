// One frame per TCP socket. Positive replies are actual byte counts.
// -1 would block, -2 receive EOF, -3 timed out, -4 cancelled, -5 failed.
// A request is consumed once. Zeroing it restores the dispatch invariant.
intent SocketEvent<i64>(phase[1]:0..7 @SocketState, total[2]:0..9000000000000000000,
        op[1]:0..8 @SocketOp, request[1]:0..1048576, reply:-5..1048576) -> -5..1048576 {
    uses [];
    requires (request[0]==0 && (op[0]==SocketOp.Idle || op[0]==SocketOp.Close ||
        op[0]==SocketOp.Cancel && phase[0]<5 ||
        (op[0]==SocketOp.Listen || op[0]==SocketOp.Adopt) && phase[0]==SocketState.Fresh ||
        op[0]==SocketOp.Connect && (phase[0]==SocketState.Fresh || phase[0]==SocketState.Connecting) ||
        op[0]==SocketOp.Accept && phase[0]==SocketState.Listening)) ||
        (request[0]>0 && (op[0]==SocketOp.Receive && phase[0]==SocketState.Open &&
            total[0]<=9000000000000000000-request[0] ||
         op[0]==SocketOp.Send && (phase[0]==SocketState.Open || phase[0]==SocketState.Ended) &&
            total[1]<=9000000000000000000-request[0]));
    updates op[0]=SocketOp.Idle;
    updates request[0]=0;
    updates total[0]=op[0]==SocketOp.Receive && reply>0 && reply<=request[0] &&
        total[0]+reply<=9000000000000000000 ? total[0]+reply : total[0];
    updates total[1]=op[0]==SocketOp.Send && reply>0 && reply<=request[0] &&
        total[1]+reply<=9000000000000000000 ? total[1]+reply : total[1];
    updates phase[0]=op[0]==SocketOp.Idle ? phase[0] : op[0]==SocketOp.Close ? SocketState.Closed :
        op[0]==SocketOp.Cancel || reply== -4 ? SocketState.Cancelled :
        reply== -5 || reply>request[0] || reply==0 && request[0]>0 ||
        reply== -2 && op[0]!=SocketOp.Receive ? SocketState.Failed :
        reply== -2 ? SocketState.Ended :
        reply== -1 && op[0]==SocketOp.Connect ? SocketState.Connecting :
        reply<0 ? phase[0] : op[0]==SocketOp.Listen ? SocketState.Listening :
        op[0]==SocketOp.Connect || op[0]==SocketOp.Adopt ? SocketState.Open : phase[0];
    ensures result==(op[0]==SocketOp.Idle ? 0 : op[0]==SocketOp.Close ? (reply==0 ? 0 : -5) :
        op[0]==SocketOp.Cancel ? -4 :
        reply>request[0] || reply==0 && request[0]>0 || reply== -2 && op[0]!=SocketOp.Receive ? -5 : reply);
}
proc socketEvent implements SocketEvent {
    [op] var kind:0..8 @SocketOp=op[0];
    [request] var limit=request[0];
    [op] op[0]=SocketOp.Idle;
    [request] request[0]=0;
    [kind,total,limit,reply] total[0]=kind==SocketOp.Receive && reply>0 && reply<=limit &&
        total[0]+reply<=9000000000000000000 ? total[0]+reply : total[0];
    [kind,total,limit,reply] total[1]=kind==SocketOp.Send && reply>0 && reply<=limit &&
        total[1]+reply<=9000000000000000000 ? total[1]+reply : total[1];
    [kind,reply,limit] var invalid=reply>limit || reply==0 && limit>0 ||
        reply== -2 && kind!=SocketOp.Receive ? 1 : 0;
    [phase,kind,invalid,reply] phase[0]=kind==SocketOp.Idle ? phase[0] : kind==SocketOp.Close ? SocketState.Closed :
        kind==SocketOp.Cancel || reply== -4 ? SocketState.Cancelled :
        reply== -5 || invalid==1 ? SocketState.Failed : reply== -2 ? SocketState.Ended :
        reply== -1 && kind==SocketOp.Connect ? SocketState.Connecting :
        reply<0 ? phase[0] : kind==SocketOp.Listen ? SocketState.Listening :
        kind==SocketOp.Connect || kind==SocketOp.Adopt ? SocketState.Open : phase[0];
    [kind,invalid,reply] return kind==SocketOp.Idle ? 0 : kind==SocketOp.Close ? (reply==0 ? 0 : -5) :
        kind==SocketOp.Cancel ? -4 : invalid==1 ? -5 : reply;
}
