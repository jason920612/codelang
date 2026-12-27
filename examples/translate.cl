// This verified scalar operation also maps Vertex to Vertex. Only
// position.x can change. All other fields are copied from the input.
intent Translate(x:-100..100 @Metre, delta:-50..50 @Metre) -> -100..100 @Metre {
    uses [];
    requires x+delta>= -100 && x+delta<=100;
    ensures result==x+delta;
}
map translate implements Translate on Vertex(position.x) {
    [x,delta] return x+delta;
}
