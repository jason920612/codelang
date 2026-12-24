intent Last<i64>(items[2]: 0..9) -> 0..9 {
    uses []; ensures result == items[1];
}
fn last implements Last { return [items] = items[1]; }
intent Pick<i64>(n: 0..8, x: 0..7, v: 0..9) -> 0..9 {
    uses [Last]; ensures result == (x*x+2 <= n ? v : 0);
}
proc pick implements Pick {
    [n] var data[n]: 0..9 = 0;
    [x] var i = x*x;
    [i,n] if (i+2 <= n) {
        [data,i,v] data[i+1] = v;
        [data] seal data;
        [last,data,i] return last(data[i,2]);
    }
    [] return 0;
}
