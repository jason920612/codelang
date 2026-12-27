intent Handle(available:0..65535, format:0..65535, mesh:0..65535) -> -131072..65535 {
    uses [ReadMesh, Import];
    ensures result==(available<8 ? -1-available : format!=1 ? -65537-format : mesh);
}
proc handle implements Handle {
    [readMesh,available,format,mesh] var reply:ImportResult=readMesh(available,format,mesh);
    [importResult,reply] return importResult(reply);
}
