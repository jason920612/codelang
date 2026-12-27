// Fill a page of ASCII and grow it to append a supplementary scalar.
// If a larger allocation is unavailable, keep the page and edit a separate tail.
intent Letters(n:1..1048576,data[n]:u8) -> 0..0 {
    uses [];
    updates data[each]=65;
    ensures result==0;
}
proc letters implements Letters {
    [] var each:0..1048576=0;
    [each,n] while (each<n)
        invariant [each,n] each<=n;
        decreases [n,each] n-each;
    {
        [data,each] data[each]=65;
        [each] each=each+1;
    }
    [] return 0;
}

intent EditDocument(n:4096..4096,larger:0..1048576) -> 128578..128578 {
    uses [Letters, Utf8Append, Utf8Next, Utf8Slice];
    requires larger==0 || larger>=4100;
    ensures result==128578;
}
proc editDocument implements EditDocument {
    [n,letters] var page[heap n]:u8=letters(n);
    [page] assert page[0]==65 && page[4095]==65;
    [reserve,page,larger] if (reserve(page,larger)) {
        [page,larger] var doc[move larger]:u8=page;
        [utf8Append,larger,doc,n] var width=utf8Append(larger,doc[0,larger],n,128512);
        [width] assert width==4;
        [doc] assert doc[0]==65 && doc[4095]==65;
        [utf8Next,larger,doc,n] var last=utf8Next(larger,doc[0,larger],n,4100);
        [last] assert last==128512;
        [utf8Slice,larger,doc] var bad=utf8Slice(larger,doc[0,larger],4100,4095,4099);
        [bad] assert bad== -1;
        [utf8Append,larger,doc,n] width=utf8Append(larger,doc[0,larger],n,128578);
        [width] assert width==4;
        [utf8Next,larger,doc,n] last=utf8Next(larger,doc[0,larger],n,4100);
        [last] assert last==128578;
        [last] return last;
    }
    [page] assert page[0]==65 && page[4095]==65;
    [] var extra=4;
    [] var tail[4]:u8=0;
    [utf8Append,extra,tail] var saved=utf8Append(extra,tail[0,extra],0,128512);
    [saved] assert saved==4;
    [utf8Append,extra,tail] saved=utf8Append(extra,tail[0,extra],0,128578);
    [saved] assert saved==4;
    [utf8Next,extra,tail] return utf8Next(extra,tail[0,extra],0,4);
}
