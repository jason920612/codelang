// One outstanding operation. A retry never increments the completed
// count. An acknowledgement consumes the pending operation exactly once.
// At capacity a new start is ignored, so no completion can overflow.
intent Delivery(completed[1]:0..1000000, pending[1]:0..1, event:string) -> 0..1000000 {
    uses [];
    requires pending[0]==0 || completed[0]<1000000;
    updates completed[0] = event=="ack" ? completed[0]+pending[0] : completed[0];
    updates pending[0] = event=="ack" || event=="cancel" ? 0 :
        event=="start" && completed[0]<1000000 ? 1 : pending[0];
    ensures result == (event=="ack" ? completed[0]+pending[0] : completed[0]);
}
proc delivery implements Delivery {
    [completed] var count = completed[0];
    [pending] var waiting = pending[0];
    [event] if (event=="ack") {
        [count,waiting] count = count+waiting;
        [] waiting = 0;
    } else {
        [event] if (event=="cancel") {
            [] waiting = 0;
        } else {
            [event,count] if (event=="start" && count<1000000) {
                [] waiting = 1;
            }
        }
    }
    [count,waiting] assert waiting==0 || count<1000000;
    [completed,count] completed[0] = count;
    [pending,waiting] pending[0] = waiting;
    [count] return count;
}
