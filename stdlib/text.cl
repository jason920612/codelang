// Surrogates have no encoding. Zero is a valid one-byte scalar.
intent Utf8Width(scalar:0..1114111) -> 0..4 {
    uses [];
    ensures result==(scalar<128 ? 1 : scalar<2048 ? 2 :
        scalar>=55296 && scalar<57344 ? 0 : scalar<65536 ? 3 : 4);
}
proc utf8Width implements Utf8Width {
    [scalar] return scalar<128 ? 1 : scalar<2048 ? 2 :
        scalar>=55296 && scalar<57344 ? 0 : scalar<65536 ? 3 : 4;
}

// On a committed UTF-8 prefix both endpoints must be scalar boundaries.
intent Utf8Slice(n:0..1048576,data[n]:u8,used:0..1048576,first:0..1048576,last:0..1048576) -> -1..1048576 {
    uses [];
    requires used<=n;
    ensures result==(first>last || last>used ||
        first<used && data[first]/64==2 || last<used && data[last]/64==2 ? -1 : last-first);
}
proc utf8Slice implements Utf8Slice {
    [first,last,used,data] return first>last || last>used ||
        first<used && data[first]/64==2 || last<used && data[last]/64==2 ? -1 : last-first;
}

// Capacity for the next operation. The caller decides when to reserve.
intent Utf8Room(n:0..1048576,used:0..1048576,need:1..4) -> -1..1048576 {
    uses [];
    requires used<=n;
    ensures result==(used+need>1048576 ? -1 : used+need<=n ? n :
        n<4 ? (used+need>4 ? used+need : 4) : n<524288 ? n*2 : 1048576);
}
proc utf8Room implements Utf8Room {
    [n,used,need] return used+need>1048576 ? -1 : used+need<=n ? n :
        n<4 ? (used+need>4 ? used+need : 4) : n<524288 ? n*2 : 1048576;
}

// A truncated scalar starts at pos. Otherwise identify the bad byte.
intent Utf8Error(pos:0..1048575,status:-5..-1) -> 0..1048578 {
    uses [];
    ensures result==(status== -5 ? pos : pos-status-1);
}
proc utf8Error implements Utf8Error {
    [pos,status] return status== -5 ? pos : pos-status-1;
}

// Reserve four cells at used before encoding. Only the returned
// number of bytes is part of the text. Never write on a surrogate.
intent Utf8Append(n:4..1048576,data[n]:u8,used:0..1048572,scalar:0..1114111) -> 0..4 {
    uses [];
    requires used+3<n;
    updates data[used]=scalar<128 ? scalar : scalar<2048 ? 192+scalar/64 :
        scalar>=55296 && scalar<57344 ? data[used] : scalar<65536 ? 224+scalar/4096 : 240+scalar/262144;
    updates data[used+1]=scalar<128 || scalar>=55296 && scalar<57344 ? data[used+1] :
        scalar<2048 ? 128+scalar%64 : scalar<65536 ? 128+scalar/64%64 : 128+scalar/4096%64;
    updates data[used+2]=scalar<2048 || scalar>=55296 && scalar<57344 ? data[used+2] :
        scalar<65536 ? 128+scalar%64 : 128+scalar/64%64;
    updates data[used+3]=scalar<65536 ? data[used+3] : 128+scalar%64;
    ensures result==(scalar<128 ? 1 : scalar<2048 ? 2 :
        scalar>=55296 && scalar<57344 ? 0 : scalar<65536 ? 3 : 4);
}
proc utf8Append implements Utf8Append {
    [data,used,scalar] data[used]=scalar<128 ? scalar : scalar<2048 ? 192+scalar/64 :
        scalar>=55296 && scalar<57344 ? data[used] : scalar<65536 ? 224+scalar/4096 : 240+scalar/262144;
    [data,used,scalar] data[used+1]=scalar<128 || scalar>=55296 && scalar<57344 ? data[used+1] :
        scalar<2048 ? 128+scalar%64 : scalar<65536 ? 128+scalar/64%64 : 128+scalar/4096%64;
    [data,used,scalar] data[used+2]=scalar<2048 || scalar>=55296 && scalar<57344 ? data[used+2] :
        scalar<65536 ? 128+scalar%64 : 128+scalar/64%64;
    [data,used,scalar] data[used+3]=scalar<65536 ? data[used+3] : 128+scalar%64;
    [scalar] return scalar<128 ? 1 : scalar<2048 ? 2 :
        scalar>=55296 && scalar<57344 ? 0 : scalar<65536 ? 3 : 4;
}

// The input must already be valid UTF-8. For a nonempty request,
// an empty result means the byte range was rejected.
intent Utf8Part(text:string,first:0..4096,last:0..4096) -> string {
    uses [];
    ensures result==(first>last || last>#text ||
        first<#text && text[first]/64==2 || last<#text && text[last]/64==2 ? "" : text[first:last]);
}
proc utf8Part implements Utf8Part {
    [first,last,text] return first>last || last>#text ||
        first<#text && text[first]/64==2 || last<#text && text[last]/64==2 ? "" : text[first:last];
}
