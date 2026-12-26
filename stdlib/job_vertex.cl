// The group hands each worker an immutable copy of Start's return value
// and a half-open range. The host supplies the corresponding vertex.
intent JobVertex<i64>(ticket:0..5 @JobState, begin:0..1048576, end:0..1048576,
        index:0..1048575, matrix[12]:-1.0e20..1.0e20, source[3]:-1.0e20..1.0e20,
        staging[3]:-5.0e40..5.0e40) -> 0..0 {
    uses [TransformPoint];
    requires ticket==JobState.Running && begin<=index && index<end;
    updates staging[0]=matrix[0]*source[0]+matrix[1]*source[1]+matrix[2]*source[2]+matrix[3];
    updates staging[1]=matrix[4]*source[0]+matrix[5]*source[1]+matrix[6]*source[2]+matrix[7];
    updates staging[2]=matrix[8]*source[0]+matrix[9]*source[1]+matrix[10]*source[2]+matrix[11];
    ensures result==0;
}
proc jobVertex implements JobVertex {
    [transformPoint,matrix,source,staging] return transformPoint(matrix,source,staging);
}
