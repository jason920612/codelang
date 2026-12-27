// Optional export for the offscreen scene. Convert bottom-up RGBA8 rows
// to unfiltered PNG scanlines without a display or an external encoder.
using System;
using System.Buffers.Binary;
using System.IO;
using System.IO.Compression;
using System.Text;

public static class CodelangFramePng {
    static uint Update(uint value, byte[] bytes) {
        foreach (byte b in bytes) {
            value^=b;
            for (int bit=0;bit<8;bit++) value=(value>>1)^((value&1)==0 ? 0u : 0xedb88320u);
        }
        return value;
    }
    static void Chunk(Stream file, string kind, byte[] data) {
        var key=Encoding.ASCII.GetBytes(kind);
        var word=new byte[4];
        BinaryPrimitives.WriteInt32BigEndian(word,data.Length);
        file.Write(word);
        file.Write(key);
        file.Write(data);
        BinaryPrimitives.WriteUInt32BigEndian(word,~Update(Update(uint.MaxValue,key),data));
        file.Write(word);
    }
    public static void Save(string path, int width, int height, byte[] pixels) {
        if (width<=0 || height<=0 || pixels.Length!=checked(width*height*4))
            throw new ArgumentException("Expected a complete RGBA8 frame");
        using var encoded=new MemoryStream();
        using (var zip=new ZLibStream(encoded,CompressionLevel.Fastest,true)) {
            for (int row=height-1;row>=0;row--) {
                zip.WriteByte(0);
                zip.Write(pixels,row*width*4,width*4);
            }
        }
        using var file=new FileStream(path,FileMode.CreateNew,FileAccess.Write);
        file.Write(new byte[]{137,80,78,71,13,10,26,10});
        var header=new byte[13];
        BinaryPrimitives.WriteInt32BigEndian(header,width);
        BinaryPrimitives.WriteInt32BigEndian(header.AsSpan(4),height);
        header[8]=8;
        header[9]=6;
        Chunk(file,"IHDR",header);
        Chunk(file,"IDAT",encoded.ToArray());
        Chunk(file,"IEND",Array.Empty<byte>());
    }
}
