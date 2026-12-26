// Positive inputs append one item. Zero returns the number of items.
// A negative input reads an item by its one-based position. A read
// outside the initialized prefix returns -1, even if storage was reserved.
intent Scene(capacity:1..1048576, cells[capacity]:0..1000000,
        used[1]:0..1048576, event:-1048576..1000000) -> -1..1048576 {
    uses [];
    requires used[0]<=capacity;
    updates cells[used[0]<capacity ? used[0] : 0] =
        event>0 && used[0]<capacity ? event : cells[used[0]<capacity ? used[0] : 0];
    updates used[0]=event>0 && used[0]<capacity ? used[0]+1 : used[0];
    ensures result==(event<0 ? (-event<=used[0] ? cells[-event-1] : -1) :
        event>0 && used[0]<capacity ? used[0]+1 : used[0]);
}
proc scene implements Scene {
    [used] var count=used[0];
    [count,capacity] var idx=count<capacity ? count : 0;
    [cells,idx] var value=cells[idx];
    [event,count,capacity] if (event>0 && count<capacity) {
        [event] value=event;
        [count] count=count+1;
    }
    [count] var answer=count;
    [event] if (event<0) {
        [event,count,cells] answer=-event<=count ? cells[-event-1] : -1;
    }
    [cells,idx,value] cells[idx]=value;
    [used,count] used[0]=count;
    [answer] return answer;
}
