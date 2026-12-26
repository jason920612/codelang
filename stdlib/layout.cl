// Check the whole span, including the final record but no trailing gap.
intent RecordAt<i64>(fmt:RecordFormat,count:0..65536,index:0..65535,n:0..1048576) -> -1..1048575 {
    uses [];
    ensures result==((fmt.alignment==1 || fmt.alignment==2 || fmt.alignment==4 || fmt.alignment==8 || fmt.alignment==16) &&
        fmt.start%fmt.alignment==0 && fmt.stride%fmt.alignment==0 &&
        fmt.stride>=fmt.size && fmt.size>0 && fmt.endian<2 && index<count &&
        fmt.start+(count-1)*fmt.stride+fmt.size<=n &&
        fmt.start+index*fmt.stride<1048576 ? fmt.start+index*fmt.stride : -1);
}
proc recordAt implements RecordAt {
    [fmt.alignment] if (fmt.alignment!=1 && fmt.alignment!=2 && fmt.alignment!=4 &&
            fmt.alignment!=8 && fmt.alignment!=16) { [] return -1; }
    [fmt.start,fmt.stride,fmt.alignment] if (fmt.start%fmt.alignment!=0 || fmt.stride%fmt.alignment!=0) { [] return -1; }
    [fmt.stride,fmt.size,fmt.endian,index,count] if (fmt.stride<fmt.size || fmt.size==0 ||
            fmt.endian>1 || index>=count) { [] return -1; }
    [fmt.start,count,fmt.stride,fmt.size,n,index] if (fmt.start+(count-1)*fmt.stride+fmt.size>n ||
            fmt.start+index*fmt.stride>=1048576) { [] return -1; }
    [fmt.start,index,fmt.stride] return fmt.start+index*fmt.stride;
}

// Check the scalar field once per format. Combine with recordAt on success.
intent FieldOffset<i64>(fmt:RecordFormat,offset:u16,width:1..4,order:0..1) -> -1..65534 {
    uses [];
    ensures result==((fmt.alignment==1 || fmt.alignment==2 || fmt.alignment==4 || fmt.alignment==8 || fmt.alignment==16) &&
        width!=3 && width<=fmt.alignment && offset%width==0 && offset+width<=fmt.size &&
        fmt.endian==order && offset<65535 ? offset : -1);
}
proc fieldOffset implements FieldOffset {
    [fmt.alignment] if (fmt.alignment!=1 && fmt.alignment!=2 && fmt.alignment!=4 &&
            fmt.alignment!=8 && fmt.alignment!=16) { [] return -1; }
    [width,fmt.alignment,offset,fmt.size,fmt.endian,order] if (width==3 || width>fmt.alignment ||
            offset%width!=0 || offset+width>fmt.size || fmt.endian!=order || offset==65535) { [] return -1; }
    [offset] return offset;
}

// The 16-byte record contains three binary32 coordinates at 0,4,8.
// The four padding bytes belong to the caller. Stride is fixed here.
// Every access validates the full record span including padding.
// Endian 0 selects LE and 1 selects BE.
intent VertexAt<i64>(fmt:RecordFormat,count:0..65536,index:0..65535,n:0..1048576) -> -1..1048560 {
    uses [];
    ensures result==(fmt.size==16 && fmt.alignment==4 && fmt.stride==16 && fmt.endian<2 &&
        fmt.start%4==0 && index<count && fmt.start+count*16<n+1 &&
        fmt.start+index*16<1048561 ? fmt.start+index*16 : -1);
}
proc vertexAt implements VertexAt {
    [fmt.size,fmt.alignment,fmt.stride,fmt.endian] if (fmt.size!=16 || fmt.alignment!=4 ||
            fmt.stride!=16 || fmt.endian>1) { [] return -1; }
    [fmt.start,index,count,n] if (fmt.start%4!=0 || index>=count || fmt.start+count*16>n ||
            fmt.start+index*16>1048560) { [] return -1; }
    [fmt.start,index] return fmt.start+index*16;
}

intent StoreVertexLE<i64>(n:16..1048576,bytes[n]:u8,start:0..1048560,item:Vertex) -> 0..0 {
    uses [StoreF32LE];
    requires start%4==0 && start+15<n;
    updates bytes[start]=f32Bits(item.x)%256;
    updates bytes[start+1]=f32Bits(item.x)/256%256;
    updates bytes[start+2]=f32Bits(item.x)/65536%256;
    updates bytes[start+3]=f32Bits(item.x)/16777216%256;
    updates bytes[start+4]=f32Bits(item.y)%256;
    updates bytes[start+5]=f32Bits(item.y)/256%256;
    updates bytes[start+6]=f32Bits(item.y)/65536%256;
    updates bytes[start+7]=f32Bits(item.y)/16777216%256;
    updates bytes[start+8]=f32Bits(item.z)%256;
    updates bytes[start+9]=f32Bits(item.z)/256%256;
    updates bytes[start+10]=f32Bits(item.z)/65536%256;
    updates bytes[start+11]=f32Bits(item.z)/16777216%256;
    ensures result==0;
}
proc storeVertexLE implements StoreVertexLE {
    [storeF32LE,item.x,bytes,start] var xdone=storeF32LE(item.x,bytes[start,4]);
    [storeF32LE,item.y,bytes,start] var ydone=storeF32LE(item.y,bytes[start+4,4]);
    [storeF32LE,item.z,bytes,start] var zdone=storeF32LE(item.z,bytes[start+8,4]);
    [] return 0;
}

intent StoreVertexBE<i64>(n:16..1048576,bytes[n]:u8,start:0..1048560,item:Vertex) -> 0..0 {
    uses [StoreF32BE];
    requires start%4==0 && start+15<n;
    updates bytes[start]=f32Bits(item.x)/16777216%256;
    updates bytes[start+1]=f32Bits(item.x)/65536%256;
    updates bytes[start+2]=f32Bits(item.x)/256%256;
    updates bytes[start+3]=f32Bits(item.x)%256;
    updates bytes[start+4]=f32Bits(item.y)/16777216%256;
    updates bytes[start+5]=f32Bits(item.y)/65536%256;
    updates bytes[start+6]=f32Bits(item.y)/256%256;
    updates bytes[start+7]=f32Bits(item.y)%256;
    updates bytes[start+8]=f32Bits(item.z)/16777216%256;
    updates bytes[start+9]=f32Bits(item.z)/65536%256;
    updates bytes[start+10]=f32Bits(item.z)/256%256;
    updates bytes[start+11]=f32Bits(item.z)%256;
    ensures result==0;
}
proc storeVertexBE implements StoreVertexBE {
    [storeF32BE,item.x,bytes,start] var xdone=storeF32BE(item.x,bytes[start,4]);
    [storeF32BE,item.y,bytes,start] var ydone=storeF32BE(item.y,bytes[start+4,4]);
    [storeF32BE,item.z,bytes,start] var zdone=storeF32BE(item.z,bytes[start+8,4]);
    [] return 0;
}

intent LoadVertexLE<i64>(n:16..1048576,bytes[n]:u8,start:0..1048560,out[3]:f32) -> 0..1 {
    uses [LoadF32LE];
    requires start%4==0 && start+15<n;
    updates out[0]=((bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)<2139095040 || (bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)>2147483648 && (bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)<4286578688) &&
        ((bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)<2139095040 || (bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)>2147483648 && (bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)<4286578688) &&
        ((bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)<2139095040 || (bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)>2147483648 && (bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)<4286578688) ?
        fromBitsF32((bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)) : out[0];
    updates out[1]=((bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)<2139095040 || (bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)>2147483648 && (bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)<4286578688) &&
        ((bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)<2139095040 || (bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)>2147483648 && (bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)<4286578688) &&
        ((bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)<2139095040 || (bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)>2147483648 && (bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)<4286578688) ?
        fromBitsF32((bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)) : out[1];
    updates out[2]=((bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)<2139095040 || (bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)>2147483648 && (bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)<4286578688) &&
        ((bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)<2139095040 || (bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)>2147483648 && (bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)<4286578688) &&
        ((bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)<2139095040 || (bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)>2147483648 && (bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)<4286578688) ?
        fromBitsF32((bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)) : out[2];
    ensures result==(((bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)<2139095040 || (bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)>2147483648 && (bytes[start+0]+bytes[start+1]*256+bytes[start+2]*65536+bytes[start+3]*16777216)<4286578688) &&
        ((bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)<2139095040 || (bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)>2147483648 && (bytes[start+4]+bytes[start+5]*256+bytes[start+6]*65536+bytes[start+7]*16777216)<4286578688) &&
        ((bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)<2139095040 || (bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)>2147483648 && (bytes[start+8]+bytes[start+9]*256+bytes[start+10]*65536+bytes[start+11]*16777216)<4286578688) ? 1 : 0);
}
proc loadVertexLE implements LoadVertexLE {
    [] var candidate[3]:f32=0.0;
    [loadF32LE,bytes,start,candidate] var ok0=loadF32LE(bytes[start+0,4],candidate[0,1]);
    [ok0] if (ok0==0) {
        [out] out[0,3]=out[0,3];
        [] return 0;
    }
    [loadF32LE,bytes,start,candidate] var ok1=loadF32LE(bytes[start+4,4],candidate[1,1]);
    [ok1] if (ok1==0) {
        [out] out[0,3]=out[0,3];
        [] return 0;
    }
    [loadF32LE,bytes,start,candidate] var ok2=loadF32LE(bytes[start+8,4],candidate[2,1]);
    [ok2] if (ok2==0) {
        [out] out[0,3]=out[0,3];
        [] return 0;
    }
    [candidate,out] out[0,3]=candidate[0,3];
    [] return 1;
}

intent LoadVertexBE<i64>(n:16..1048576,bytes[n]:u8,start:0..1048560,out[3]:f32) -> 0..1 {
    uses [LoadF32BE];
    requires start%4==0 && start+15<n;
    updates out[0]=((bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])<2139095040 || (bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])>2147483648 && (bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])<4286578688) &&
        ((bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])<2139095040 || (bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])>2147483648 && (bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])<4286578688) &&
        ((bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])<2139095040 || (bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])>2147483648 && (bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])<4286578688) ?
        fromBitsF32((bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])) : out[0];
    updates out[1]=((bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])<2139095040 || (bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])>2147483648 && (bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])<4286578688) &&
        ((bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])<2139095040 || (bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])>2147483648 && (bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])<4286578688) &&
        ((bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])<2139095040 || (bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])>2147483648 && (bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])<4286578688) ?
        fromBitsF32((bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])) : out[1];
    updates out[2]=((bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])<2139095040 || (bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])>2147483648 && (bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])<4286578688) &&
        ((bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])<2139095040 || (bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])>2147483648 && (bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])<4286578688) &&
        ((bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])<2139095040 || (bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])>2147483648 && (bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])<4286578688) ?
        fromBitsF32((bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])) : out[2];
    ensures result==(((bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])<2139095040 || (bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])>2147483648 && (bytes[start+0]*16777216+bytes[start+1]*65536+bytes[start+2]*256+bytes[start+3])<4286578688) &&
        ((bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])<2139095040 || (bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])>2147483648 && (bytes[start+4]*16777216+bytes[start+5]*65536+bytes[start+6]*256+bytes[start+7])<4286578688) &&
        ((bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])<2139095040 || (bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])>2147483648 && (bytes[start+8]*16777216+bytes[start+9]*65536+bytes[start+10]*256+bytes[start+11])<4286578688) ? 1 : 0);
}
proc loadVertexBE implements LoadVertexBE {
    [] var candidate[3]:f32=0.0;
    [loadF32BE,bytes,start,candidate] var ok0=loadF32BE(bytes[start+0,4],candidate[0,1]);
    [ok0] if (ok0==0) {
        [out] out[0,3]=out[0,3];
        [] return 0;
    }
    [loadF32BE,bytes,start,candidate] var ok1=loadF32BE(bytes[start+4,4],candidate[1,1]);
    [ok1] if (ok1==0) {
        [out] out[0,3]=out[0,3];
        [] return 0;
    }
    [loadF32BE,bytes,start,candidate] var ok2=loadF32BE(bytes[start+8,4],candidate[2,1]);
    [ok2] if (ok2==0) {
        [out] out[0,3]=out[0,3];
        [] return 0;
    }
    [candidate,out] out[0,3]=candidate[0,3];
    [] return 1;
}
