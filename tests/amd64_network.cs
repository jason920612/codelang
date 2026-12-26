using System;
using System.Net;
using System.Threading;
using static CodelangTcp;

public static class LoopbackCheck {
    static void Check(bool ok,string label) {
        if (!ok) throw new Exception("Loopback check failed: "+label);
    }
    static void Soon(long limit) {
        if (Environment.TickCount64>=limit) throw new TimeoutException("Loopback stalled");
        Thread.Sleep(1);
    }
    static CodelangTcp Pair(CodelangTcp listener,CodelangTcp client,long limit) {
        int code;
        while ((code=client.Connect(listener.Local))==Again) Soon(limit);
        Check(code==0 && client.Phase==3,"connect");
        CodelangTcp peer;
        while ((code=listener.Accept(out peer))==Again) Soon(limit);
        Check(code==0 && peer.Phase==3 && listener.Phase==1,"accept");
        return peer;
    }
    static void Rejected(CodelangTcp socket,Action bad) {
        int calls=socket.CallbackCount;
        try { bad(); throw new Exception("Invalid operation was accepted"); }
        catch (InvalidOperationException e) when (e.Message.Contains("status 5")) {}
        Check(calls==socket.CallbackCount,"invalid operation reached provider");
    }
    public static string Run(IntPtr entry) {
        long limit=After(10000);
        using var listener=new CodelangTcp(entry);
        using var slow=new CodelangTcp(entry);
        using var fast=new CodelangTcp(entry);
        var scratch=new byte[1];
        Rejected(slow,()=>slow.Send(scratch,0,1));
        Check(listener.Listen(new IPEndPoint(IPAddress.Loopback,0))==0,"listen");
        Check(listener.Accept(out var unused)==Again && unused==null,"empty listener");
        using var left=Pair(listener,slow,limit);
        using var right=Pair(listener,fast,limit);
        Check(left.Receive(scratch,0,1)==Again,"no input");
        Check(left.Receive(scratch,0,1,default,After(0))==CodelangTcp.Timeout && left.Phase==3,"timeout");
        var a=new byte[97];
        var b=new byte[]{0,255,13,10,7,0,6,2};
        for (int i=0;i<a.Length;i++) a[i]=(byte)(i*11);
        var x=new byte[a.Length];
        var y=new byte[b.Length];
        bool blocked=false, fastFirst=false;
        while (left.Received<a.Length || right.Received<b.Length) {
            // Each connection gets at most one send and receive per pass.
            if (slow.Sent<a.Length) {
                int budget=fastFirst ? 3 : slow.Sent==0 ? 1 : 3-(int)slow.Sent;
                int n=slow.SendBudget(a,(int)slow.Sent,a.Length-(int)slow.Sent,budget);
                Check(n==Again || n>0 && n<=3,"short send");
                if (budget==0) { Check(n==Again && slow.Sent==3,"blocked cursor"); blocked=true; }
            }
            if (left.Received<a.Length) {
                int k=(int)left.Received;
                int n=left.Receive(x,k,Math.Min(2,x.Length-k));
                Check(n==Again || n>0,"slow receive");
            }
            if (blocked && fast.Sent<b.Length) {
                int n=fast.SendBudget(b,(int)fast.Sent,b.Length-(int)fast.Sent,2);
                Check(n==Again || n>0,"fast send");
            }
            if (right.Received<b.Length) {
                int n=right.Receive(y,(int)right.Received,b.Length-(int)right.Received);
                Check(n==Again || n>0,"fast receive");
                if (right.Received==b.Length) {
                    Check(blocked && left.Received<=3,"independent fast connection");
                    fastFirst=true;
                }
            }
            Soon(limit);
        }
        Check(fastFirst && a.AsSpan().SequenceEqual(x) && b.AsSpan().SequenceEqual(y),"byte identity");
        Check(slow.Sent==a.Length && fast.Sent==b.Length,"write totals");
        Check(slow.Close()==0 && slow.Close()==0,"repeat close");
        int result;
        while ((result=left.Receive(scratch,0,1))==Again) Soon(limit);
        Check(result==Ended && left.Received==a.Length && left.Phase==4,"EOF without duplicate bytes");
        Rejected(left,()=>left.Receive(scratch,0,1));
        Check(right.Receive(scratch,0,1)==Again,"no duplicate on fast connection");
        using var cancel=new CancellationTokenSource();
        cancel.CancelAfter(10);
        while ((result=right.Receive(scratch,0,1,cancel.Token))==Again) Soon(limit);
        Check(result==Cancelled && right.Phase==5 && right.Received==b.Length,"cancel while waiting");
        Rejected(right,()=>right.Send(scratch,0,1));
        Check(right.Close()==0 && right.Phase==7,"close after cancellation");
        Rejected(right,()=>right.Receive(scratch,0,1));
        Check(listener.Cancel()==Cancelled,"cancel listener");
        Rejected(listener,()=>listener.Accept(out _));
        return "Two loopback clients passed nonblocking connect, partial sends, backpressure, timeout, cancellation, EOF and close";
    }
}
