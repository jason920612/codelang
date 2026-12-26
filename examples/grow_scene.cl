// Positive events request an absolute capacity and return the actual
// capacity. Zero reads the count. -1 through -1000000 append an item.
// -1000001 reads item 1, -1000002 reads item 2, and so on.
// -3000000 minus a value replaces the first item if it exists.
intent Scene(capacity:1..1048576, cells[capacity]:0..1000000,
        used[1]:0..1048576, event:-4000000..2147483647) -> -1..1048576 {
    uses [];
    requires used[0]<=capacity;
    updates cells[event<0 && event>= -1000000 && used[0]<capacity ? used[0] : 0] =
        event<0 && event>= -1000000 && used[0]<capacity ? -event :
        event<= -3000000 && used[0]>0 ? -event-3000000 : cells[0];
    updates used[0]=event<0 && event>= -1000000 && used[0]<capacity ? used[0]+1 : used[0];
    ensures result==(event>0 ? capacity : event==0 ? used[0] :
        event>= -1000000 ? (used[0]<capacity ? used[0]+1 : -1) :
        event<= -3000000 ? (used[0]>0 ? -event-3000000 : -1) :
        -event-1000000<=used[0] ? cells[-event-1000001] : -1);
}
proc scene implements Scene {
    [used] var count=used[0];
    [cells] var value=cells[0];
    [] var idx=0;
    [] var answer= -1;
    [event] if (event>0) {
        [capacity] answer=capacity;
    } else {
        [event] if (event==0) {
            [count] answer=count;
        } else {
            [event] if (event>= -1000000) {
                [count,capacity] if (count<capacity) {
                    [count] idx=count;
                    [event] value= -event;
                    [count] count=count+1;
                    [count] answer=count;
                }
            } else {
                [event] if (event<= -3000000) {
                    [count] if (count>0) {
                        [event] value= -event-3000000;
                        [value] answer=value;
                    }
                } else {
                    [event] var pos= -event-1000000;
                    [pos,count] if (pos<=count) { [cells,pos] answer=cells[pos-1]; }
                }
            }
        }
    }
    [cells,idx,value] cells[idx]=value;
    [used,count] used[0]=count;
    [answer] return answer;
}
