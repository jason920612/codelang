// Each instance owns its own typed array. Both operations take only
// the requested window, and the two record arguments stay distinct.
intent Lookup(vertex:Vertex, material:Material, n:1..1048576, index:0..1048575) -> 0..65535 @Vertex {
    uses [Vertices_Fetch, Vertices_Put, Materials_Fetch, Materials_Put];
    requires index<n;
    ensures result==vertex.id;
}
proc lookup implements Lookup {
    [n] var positions[heap n]:0..65535 @Vertex=0;
    [n] var surfaces[heap n]:0..255 @Material=0;
    [Vertices_put,n,positions,index,vertex.id] var id:0..65535 @Vertex=Vertices_put(n,positions[0,n],index,Vertex{vertex});
    [Materials_put,n,surfaces,index,material.id] var color:0..255 @Material=Materials_put(n,surfaces[0,n],index,Material{material});
    [Materials_fetch,n,surfaces,index,color] assert Materials_fetch(n,surfaces[0,n],index)==color;
    [id,vertex.id] assert id==vertex.id;
    [Vertices_fetch,n,positions,index] return Vertices_fetch(n,positions[0,n],index);
}
