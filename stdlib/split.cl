// Two faces traverse the same boundary in opposite directions.
// Occupy the midpoint (busy=1) or the second edge (busy=2) before
// splitting. Read back the actual path on the requested side.
intent Split(busy:0..2, side:1..2) -> 102..231 {
    uses [Vertices_Open, Vertices_Next, Vertices_Take, Vertices_Resolve,
          Edges_Open, Edges_Take, Edges_Resolve, Faces_Open, Faces_Take, Faces_Resolve];
    ensures result==(busy==0 ? (side==1 ? 132 : 231) : (side==1 ? 102 : 201));
}
proc split implements Split {
    [] var n=4;
    [] var v[4]:0..2147483646 @Vertex=0;
    [] var e[4]:0..2147483646 @Edge=0;
    [] var f[4]:0..2147483646 @Face=0;
    [] var vs[1]:0..2147483646 @Vertex=0;
    [] var es[1]:0..2147483646 @Edge=0;
    [] var fs[1]:0..2147483646 @Face=0;
    [] var vertex:Vertex=0;
    [] var edge:Edge=0;
    [] var face:Face=0;
    [Vertices_open,n,v,vs] vertex.pool=Vertices_open(n,v[0,n],vs);
    [Edges_open,n,e,es] edge.pool=Edges_open(n,e[0,n],es);
    [Faces_open,n,f,fs] face.pool=Faces_open(n,f[0,n],fs);

    // Edge -> endpoints and incident faces. Face -> ordered edge handles.
    [] var src[3]:Vertex=0;
    [] var dst[3]:Vertex=0;
    [] var left[3]:Face=0;
    [] var right[3]:Face=0;
    [] var first[3]:Edge=0;
    [] var second[3]:Edge=0;
    [] vertex.slot=1;
    [Vertices_take,n,v] vertex.id=Vertices_take(n,v[0,n],1);
    [src,vertex] src[1]=Vertex{vertex};
    [] vertex.slot=2;
    [Vertices_take,n,v] vertex.id=Vertices_take(n,v[0,n],2);
    [dst,vertex] dst[1]=Vertex{vertex};
    [] face.slot=1;
    [Faces_take,n,f] face.id=Faces_take(n,f[0,n],1);
    [left,face] left[1]=Face{face};
    [] face.slot=2;
    [Faces_take,n,f] face.id=Faces_take(n,f[0,n],2);
    [right,face] right[1]=Face{face};
    [] edge.slot=1;
    [Edges_take,n,e] edge.id=Edges_take(n,e[0,n],1);
    [first,edge] first[1]=Edge{edge};
    [first,edge] first[2]=Edge{edge};

    [src.slot,dst.slot,left.slot,right.slot,first.slot] assert src[1].slot==1 && dst[1].slot==2 &&
        left[1].slot==1 && right[1].slot==2 && first[1].slot==1 && first[2].slot==1;
    [busy] if (busy==1) {
        [Vertices_take,n,v] var occupied:0..2147483646 @Vertex=Vertices_take(n,v[0,n],3);
    }
    [busy] if (busy==2) {
        [Edges_take,n,e] var taken:0..2147483646 @Edge=Edges_take(n,e[0,n],2);
    }
    [v] var beforeV:0..2147483646 @Vertex=v[3];
    [e] var beforeE:0..2147483646 @Edge=e[2];

    // Preview the midpoint without consuming it. If the edge reservation
    // succeeds, the vertex pool is unchanged and the preview must commit.
    [Vertices_next,n,v] var mid:0..2147483646 @Vertex=Vertices_next(n,v[0,n],3);
    [mid] if (mid!=0) {
        [Edges_take,n,e] edge.id=Edges_take(n,e[0,n],2);
        [edge.id] if (edge.id!=0) {
            [] edge.slot=2;
            [] vertex.slot=3;
            [Vertices_take,n,v] vertex.id=Vertices_take(n,v[0,n],3);
            [vertex.id,mid] assert vertex.id==mid;
            [dst] dst[2]=Vertex{dst[1]};
            [dst,vertex] dst[1]=Vertex{vertex};
            [src,vertex] src[2]=Vertex{vertex};
            [left] left[2]=Face{left[1]};
            [right] right[2]=Face{right[1]};
            [second,edge] second[1]=Edge{edge};
            [second,first] second[2]=Edge{first[2]};
            [first,edge] first[2]=Edge{edge};
        }
    }
    [busy] if (busy!=0) {
        [v,beforeV,e,beforeE] assert v[3]==beforeV && e[2]==beforeE;
        [second.id,src.id,dst.id,left.id,right.id] assert second[1].id==0 &&
            second[2].id==0 && src[2].id==0 && dst[2].id==0 && left[2].id==0 && right[2].id==0;
        [second.slot,src.slot,dst.slot,left.slot,right.slot] assert second[1].slot==0 &&
            second[2].slot==0 && src[2].slot==0 && dst[2].slot==0 && left[2].slot==0 && right[2].slot==0;
        [second.pool,src.pool,dst.pool,left.pool,right.pool] assert second[1].pool==0 &&
            second[2].pool==0 && src[2].pool==0 && dst[2].pool==0 && left[2].pool==0 && right[2].pool==0;
    }

    // Follow both edge references, including the empty second reference
    // in an unchanged mesh. Never index payloads using an unresolved key.
    [first,side] edge=Edge{first[side]};
    [Edges_resolve,n,e,edge.id,edge.slot,edge.pool] var x=Edges_resolve(n,e[0,n],Edge{edge});
    [second,side] edge=Edge{second[side]};
    [Edges_resolve,n,e,edge.id,edge.slot,edge.pool] var y=Edges_resolve(n,e[0,n],Edge{edge});
    [x,y,busy,side] assert x==(busy==0 ? side : 1) && y==(busy==0 ? 3-side : 0);
    [x,y] var tail=y==0 ? x : y;
    [left,x] face=Face{left[x]};
    [Faces_resolve,n,f,face.id,face.slot,face.pool] var a=Faces_resolve(n,f[0,n],Face{face});
    [right,x] face=Face{right[x]};
    [Faces_resolve,n,f,face.id,face.slot,face.pool] var b=Faces_resolve(n,f[0,n],Face{face});
    [a,b] assert a==1 && b==2;
    [left,tail] face=Face{left[tail]};
    [Faces_resolve,n,f,face.id,face.slot,face.pool,a] assert Faces_resolve(n,f[0,n],Face{face})==a;
    [right,tail] face=Face{right[tail]};
    [Faces_resolve,n,f,face.id,face.slot,face.pool,b] assert Faces_resolve(n,f[0,n],Face{face})==b;

    [side,a] if (side==a) { [src,x] vertex=Vertex{src[x]}; }
    else { [dst,x] vertex=Vertex{dst[x]}; }
    [Vertices_resolve,n,v,vertex.id,vertex.slot,vertex.pool] var start=Vertices_resolve(n,v[0,n],Vertex{vertex});
    [] var middle=0;
    [y] if (y!=0) {
        [side,a] if (side==a) { [dst,x] vertex=Vertex{dst[x]}; }
        else { [src,x] vertex=Vertex{src[x]}; }
        [Vertices_resolve,n,v,vertex.id,vertex.slot,vertex.pool] middle=Vertices_resolve(n,v[0,n],Vertex{vertex});
        [side,a] if (side==a) { [src,y] vertex=Vertex{src[y]}; }
        else { [dst,y] vertex=Vertex{dst[y]}; }
        [Vertices_resolve,n,v,vertex.id,vertex.slot,vertex.pool,middle] assert Vertices_resolve(n,v[0,n],Vertex{vertex})==middle;
    }
    [side,b] if (side==b) { [src,tail] vertex=Vertex{src[tail]}; }
    else { [dst,tail] vertex=Vertex{dst[tail]}; }
    [Vertices_resolve,n,v,vertex.id,vertex.slot,vertex.pool] var end=Vertices_resolve(n,v[0,n],Vertex{vertex});
    [start,middle,end] return start*100+middle*10+end;
    proof { split side at 2; }
}
