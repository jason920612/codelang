// A Vertex has twelve numeric fields. The dependency on the field
// and the dependency on the element index are both explicit.
intent Edit<i64>(index:0..2, next:-100..100 @Metre, light:-1.0..1.0,
                 u:0.0..1.0, red:0..255) -> -100..100 @Metre {
    uses [];
    ensures result==next;
}
proc edit implements Edit {
    [] var source:Vertex=0;
    [light] source.normal.z=light;
    [u] source.uv.u=u;
    [red] source.color.r=red;
    [] var mesh[3]:Vertex=0;
    [mesh.normal.z,index,source.normal.z] mesh[index].normal.z=source.normal.z;
    [mesh.uv.u,index,source.uv.u] mesh[index].uv.u=source.uv.u;
    [mesh.color.r,index,source.color.r] mesh[index].color.r=source.color.r;
    [mesh.position.x,index,next] mesh[index].position.x=next;
    [mesh.normal.z,index,light] assert mesh[index].normal.z==light;
    [mesh.uv.u,index,u] assert mesh[index].uv.u==u;
    [mesh.color.r,index,red] assert mesh[index].color.r==red;
    [mesh.position.y,index] assert mesh[index].position.y==0;
    [mesh.position.x,index] return mesh[index].position.x;
}
