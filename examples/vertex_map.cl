// The logical argument and result each contain twelve numeric leaves.
intent Edit<i64>(index:0..2, start:-50..50 @Metre, delta:-50..50 @Metre,
                 light:-1.0..1.0, u:0.0..1.0, red:0..255) -> -100..100 @Metre {
    uses [Translate];
    ensures result==start+delta;
}
proc edit implements Edit {
    [] var source:Vertex={
        [start] position.x=start;
        [] position.y=0;
        [] position.z=0;
        [] normal.x=0.5;
        [] normal.y=-0.5;
        [light] normal.z=light;
        [u] uv.u=u;
        [] uv.v=0.625;
        [red] color.r=red;
        [] color.g=0;
        [] color.b=0;
        [] color.a=255;
    };
    [translate,source,delta] var moved:Vertex=translate(source,delta);
    [] var mesh[3]:Vertex=0;
    [mesh,index,moved] mesh[index]=Vertex{moved};
    [mesh,index] var saved:Vertex=Vertex{mesh[index]};
    [source.position.x,start] assert source.position.x==start;
    [saved.normal.x,source.normal.x] assert saved.normal.x==source.normal.x;
    [saved.normal.y,source.normal.y] assert saved.normal.y==source.normal.y;
    [saved.normal.z,source.normal.z] assert saved.normal.z==source.normal.z;
    [saved.uv.u,source.uv.u] assert saved.uv.u==source.uv.u;
    [saved.uv.v,source.uv.v] assert saved.uv.v==source.uv.v;
    [saved.color.r,red] assert saved.color.r==red;
    [saved.position.x] return saved.position.x;
}
