intent Translate(vertex:Vertex with position.x, delta:-50..50 @Metre) -> Vertex {
    uses [];
    requires vertex.position.x+delta>= -100 && vertex.position.x+delta<=100;
    ensures result.position.x==vertex.position.x+delta;
}
fn translate implements Translate {
    let next [vertex.position.x,delta] = vertex.position.x+delta;
    return [next] = vertex with position.x=next;
}
