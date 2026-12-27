// Value is the declared range and unit of T.id. The module name
// qualifies the four symbols starting with an underscore.
generic T(id:Value);

intent _Fetch(n:1..1048576, items[n]:Value, index:0..1048575) -> Value {
    uses [];
    requires index<n;
    ensures result==items[index];
}
proc _fetch implements _Fetch {
    [items,index] return items[index];
}

intent _Put(n:1..1048576, items[n]:Value, index:0..1048575, entry:T) -> Value {
    uses [];
    requires index<n;
    updates items[index]=entry.id;
    ensures result==entry.id;
}
proc _put implements _Put {
    [items,index,entry.id] items[index]=entry.id;
    [entry.id] return entry.id;
}
