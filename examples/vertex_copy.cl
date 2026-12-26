// Copy a whole vertex into the mesh, edit one coordinate, and take a
// snapshot. Overwrite the same element to show the snapshot is independent.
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
    [mesh,index,source] mesh[index]=Vertex{source};
    [mesh.position.x,index,next] mesh[index].position.x=next;
    [mesh,index] var saved:Vertex=Vertex{mesh[index]};
    [mesh,index,source] mesh[index]=Vertex{source};
    [mesh.position.x,index] assert mesh[index].position.x==0;
    [saved.normal.z,light] assert saved.normal.z==light;
    [saved.uv.u,u] assert saved.uv.u==u;
    [saved.color.r,red] assert saved.color.r==red;
    [saved.position.y] assert saved.position.y==0;
    [saved.position.x] return saved.position.x;
}
