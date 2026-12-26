// Count nonempty complete lines. An incomplete prefix can never enter
// the count. Clean EOF reports the total, failures have negative results.
intent Summarize(total[1]:0..1000000, line:string, status:0..5 @InputStatus) -> -5..1000000 {
    uses [];
    updates total[0] = status==0 && line!="" && total[0]<1000000 ? total[0]+1 : total[0];
    ensures result==(status==0 ? (line!="" && total[0]<1000000 ? total[0]+1 : total[0]) :
        status==1 ? total[0] : status==2 ? -2 : status==3 ? -3 : status==4 ? -4 : -5);
}
proc summarize implements Summarize {
    [total] var count = total[0];
    [status,line,count] if (status==0 && line!="" && count<1000000) {
        [count] count = count+1;
    }
    [total,count] total[0] = count;
    [status,count] return status<=1 ? count : status==2 ? -2 : status==3 ? -3 : status==4 ? -4 : -5;
}
