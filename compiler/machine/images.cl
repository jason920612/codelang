// Offsets relative to the first DLL name. The kernel32 list terminator
// has no hint/name record. Reuse its row to place the second DLL name.
// The heap layout appends two 16-byte records before relocation.
intent MachineImportOffset(index:0..13, extra:0..1) -> 14..224 {
    uses [];
    requires index<=12+extra;
    ensures result==(index==0 ? 14 : index==1 ? 26 : index==2 ? 42 :
        index==3 ? 56 : index==4 ? 74 : index==5 ? 96 : index==6 ? 118 :
        index==7 ? 132 : index==8 ? 144 : index==9 ? 158 :
        index==9+extra ? 173 : index==10+extra ? 170+16*extra : 16*(index+1))
        && (index==9+extra || result%2==0)
        && (index<11+extra ? result<=186 : result==16*(index+1));
}
match mImportOffset implements MachineImportOffset {
    [index]
    0 { [] return 14; }
    1 { [] return 26; }
    2 { [] return 42; }
    3 { [] return 56; }
    4 { [] return 74; }
    5 { [] return 96; }
    6 { [] return 118; }
    7 { [] return 132; }
    8 { [] return 144; }
    9 { [] return 158; }
    10 { [extra] return extra==1 ? 173 : 170; }
    11 { [extra] return extra==1 ? 186 : 192; }
    12 { [] return 208; }
    13 { [] return 224; }
}

// No import can use a null terminator. The optional GetLastError
// changes both the end of the first list and the base of the second.
// Only the two names sharing slot 5 depend on the file source.
intent MachineApiSlot(name:string, extra:0..1, fileSource:0..1) -> -1..11 {
    uses [];
    ensures result==(name=="WriteFile" ? 0 : name=="GetStdHandle" ? 1 :
        name=="ExitProcess" ? 2 : name=="GetCommandLineW" ? 3 :
        name=="WideCharToMultiByte" ? 4 :
        name=="SetFilePointerEx" ? (fileSource==1 ? 5 : -1) :
        name=="MultiByteToWideChar" ? (fileSource==0 ? 5 : -1) :
        name=="CreateFileW" ? 6 : name=="ReadFile" ? 7 : name=="CloseHandle" ? 8 :
        name=="GetLastError" ? (extra==1 ? 9 : -1) : name=="CommandLineToArgvW" ? 10+extra : -1)
        && result!=9+extra && result<=10+extra;
}
fn mApiSlot implements MachineApiSlot {
    return [name,extra,fileSource] = name=="WriteFile" ? 0 : name=="GetStdHandle" ? 1 :
        name=="ExitProcess" ? 2 : name=="GetCommandLineW" ? 3 :
        name=="WideCharToMultiByte" ? 4 :
        name=="SetFilePointerEx" ? (fileSource==1 ? 5 : -1) :
        name=="MultiByteToWideChar" ? (fileSource==0 ? 5 : -1) :
        name=="CreateFileW" ? 6 : name=="ReadFile" ? 7 : name=="CloseHandle" ? 8 :
        name=="GetLastError" ? (extra==1 ? 9 : -1) : name=="CommandLineToArgvW" ? 10+extra : -1;
}

intent MachineImportName(index:0..13, extra:0..1, fileSource:0..1) -> string {
    uses [MachineApiSlot,MachineImportOffset];
    requires index<=12+extra;
    ensures result==(index==12+extra ? "VirtualFree" : index==11+extra ? "VirtualAlloc" :
        index==0 ? "WriteFile" : index==1 ? "GetStdHandle" :
        index==2 ? "ExitProcess" : index==3 ? "GetCommandLineW" :
        index==4 ? "WideCharToMultiByte" : index==5 ? (fileSource==1 ? "SetFilePointerEx" : "MultiByteToWideChar") :
        index==6 ? "CreateFileW" : index==7 ? "ReadFile" : index==8 ? "CloseHandle" :
        index==9+extra ? "shell32.dll" : index==9 ? "GetLastError" : "CommandLineToArgvW");
}
proc mImportName implements MachineImportName {
    // Two extra hint/name records fill the last 32 bytes before the
    // relocation block. The intervening shell32 terminator has no name.
    [index,extra] if (index>=11+extra) {
        [index,extra] var apiName:string=index==11+extra ? "VirtualAlloc" : "VirtualFree";
        [index,extra,mImportOffset,apiName] assert mImportOffset(index,extra)+2+#apiName+1<=
            16*(index+2);
        [apiName] return apiName;
    }
    [index,extra,fileSource] var name:string = index==0 ? "WriteFile" : index==1 ? "GetStdHandle" :
        index==2 ? "ExitProcess" : index==3 ? "GetCommandLineW" :
        index==4 ? "WideCharToMultiByte" : index==5 ? (fileSource==1 ? "SetFilePointerEx" : "MultiByteToWideChar") :
        index==6 ? "CreateFileW" : index==7 ? "ReadFile" : index==8 ? "CloseHandle" :
        index==9 ? (extra==1 ? "GetLastError" : "shell32.dll") :
        index==10 && extra==1 ? "shell32.dll" : "CommandLineToArgvW";
    [mApiSlot,name,extra,index,fileSource] assert mApiSlot(name,extra,fileSource)==(index==9+extra ? -1 : index);
    // Two hint bytes precede every function. Every name includes a NUL.
    [mImportOffset,index,extra,name] assert mImportOffset(index,extra)+
        (index==9+extra ? 0 : 2)+#name+1<=mImportOffset(index+1,extra);
    [name] return name;
    // The optional GetLastError entry shifts the suffix from slot nine.
    proof { split index at 9; }
}

// A PE32+ thunk is a complete 64-bit little-endian entry. An RVA
// in this image needs only the low two bytes. A zero entry terminates
// the list, even when the destination previously contained other data.
intent MachineImportRow(rowBytes[8]:0..255, rva:0..65535) -> 0..65535 {
    uses [];
    updates rowBytes[0] = rva%256;
    updates rowBytes[1] = rva/256;
    updates rowBytes[2] = 0;
    updates rowBytes[3] = 0;
    updates rowBytes[4] = 0;
    updates rowBytes[5] = 0;
    updates rowBytes[6] = 0;
    updates rowBytes[7] = 0;
    ensures result==rva;
}
proc mImportRow implements MachineImportRow {
    [rowBytes,rva] rowBytes[0] = rva%256;
    [rowBytes,rva] rowBytes[1] = rva/256;
    [rowBytes] rowBytes[2] = 0;
    [rowBytes] rowBytes[3] = 0;
    [rowBytes] rowBytes[4] = 0;
    [rowBytes] rowBytes[5] = 0;
    [rowBytes] rowBytes[6] = 0;
    [rowBytes] rowBytes[7] = 0;
    [rowBytes] return rowBytes[0]+256*rowBytes[1];
}

// All import RVAs fit in two bytes. Both eight-byte table entries
// receive the same low word. Write the six high bytes explicitly in
// each entry. A DLL row terminates the preceding list with zero.
intent MachineImportEntry(tables[208]:0..255, index:0..11, extra:0..1, offset:14..186) -> 778..968 {
    uses [MachineImportRow];
    requires index<11+extra;
    updates tables[8*index] = index==9+extra ? 0 : (4096+16*(12+extra)+60+offset)%256;
    updates tables[8*index+1] = index==9+extra ? 0 : (4096+16*(12+extra)+60+offset)/256;
    updates tables[8*(12+extra+index)] = index==9+extra ? 0 : (4096+16*(12+extra)+60+offset)%256;
    updates tables[8*(12+extra+index)+1] = index==9+extra ? 0 : (4096+16*(12+extra)+60+offset)/256;
    updates tables[8*index+2] = 0;
    updates tables[8*index+3] = 0;
    updates tables[8*index+4] = 0;
    updates tables[8*index+5] = 0;
    updates tables[8*index+6] = 0;
    updates tables[8*index+7] = 0;
    updates tables[8*(12+extra+index)+2] = 0;
    updates tables[8*(12+extra+index)+3] = 0;
    updates tables[8*(12+extra+index)+4] = 0;
    updates tables[8*(12+extra+index)+5] = 0;
    updates tables[8*(12+extra+index)+6] = 0;
    updates tables[8*(12+extra+index)+7] = 0;
    ensures result==512+16*(12+extra)+60+offset+(index==9+extra ? 0 : 2);
}
proc mImportEntry implements MachineImportEntry {
    [extra,offset] var at = 764+16*extra+offset;
    [index,extra,at] var rva = index==9+extra ? 0 : at+3584;
    [index] var first = 8*index;
    [first,extra] var second = first+96+8*extra;
    [first,second,extra] assert first+8<=96+8*extra && second+8<=192+16*extra;
    [mImportRow,tables,first,rva] var mirror = mImportRow(tables[first,8],rva);
    [mImportRow,tables,second,mirror] var stored = mImportRow(tables[second,8],mirror);
    [stored,rva] assert stored==rva;
    [at,index,extra] return index==9+extra ? at : at+2;
}

// FF 15 disp32 calls through the selected IAT entry. Its signed RIP
// displacement is measured from the end of the six-byte instruction.
intent MachineApiCall<i64>(index:0..14, position:1024..8388602) -> 281474976710656..562949953421311 {
    uses [];
    ensures result==(8589934592+(4096+8*index-(position+7168+6)))*65536+21*256+255;
}
proc mApiCall implements MachineApiCall {
    [index,position] var displacement = 4096+8*index-(position+7168+6);
    [displacement] assert displacement>= -2147483648 && displacement<0;
    [displacement,index,position] assert position+7168+6+displacement==4096+8*index;
    [displacement] return ((8589934592+displacement)*256+21)*256+255;
}

// The heap layout has only one address table. The two memory
// imports start after shell32's terminator. The DLL name occupies a
// zero thunk and, unlike an imported function, needs no hint bytes.
intent MachineHeapEntry(tables[128]:0..255, index:0..13, extra:0..1, offset:14..224) -> 726..960 {
    uses [MachineImportRow];
    requires index<=12+extra;
    updates tables[8*(index<11+extra ? index : index+1)] = index==9+extra ? 0 : (4296+8*extra+offset)%256;
    updates tables[8*(index<11+extra ? index : index+1)+1] = index==9+extra ? 0 : (4296+8*extra+offset)/256;
    updates tables[8*(index<11+extra ? index : index+1)+2] = 0;
    updates tables[8*(index<11+extra ? index : index+1)+3] = 0;
    updates tables[8*(index<11+extra ? index : index+1)+4] = 0;
    updates tables[8*(index<11+extra ? index : index+1)+5] = 0;
    updates tables[8*(index<11+extra ? index : index+1)+6] = 0;
    updates tables[8*(index<11+extra ? index : index+1)+7] = 0;
    ensures result==712+8*extra+offset+(index==9+extra ? 0 : 2);
}
proc mHeapEntry implements MachineHeapEntry {
    [index,extra] var slotId=index<11+extra ? index : index+1;
    [extra,slotId] assert slotId<15+extra && slotId!=11+extra;
    [extra,offset] var start=712+8*extra+offset;
    [start,index,extra] var rva=index==9+extra ? 0 : 3584+start;
    [mImportRow,tables,slotId,rva] var stored=mImportRow(tables[8*slotId,8],rva);
    [stored,rva] assert stored==rva;
    [start,index,extra] return index==9+extra ? start : start+2;
}

// Patch exactly the four six-byte holes in the PE heap body. The last
// ends at the external JMP. Each step accepts only its predecessor's end.
intent MachineHeapCall<i64>(pos[1]:0..8388608, start:1024..8388412, extra:0..1,
        step:0..3) -> 281474976710656..562949953421311 {
    uses [MachineApiCall];
    requires pos[0]==start+(step==0 ? 191 : step==1 ? 57 : step==2 ? 132 : 155);
    updates pos[0]=start+(step==0 ? 51 : step==1 ? 126 : step==2 ? 149 : 185);
    ensures result==(8589934592+4096+8*(step==0 ? 12+extra : step==1 ? 13+extra : step==2 ? 1 : 0)-
        (start+7168+(step==0 ? 57 : step==1 ? 132 : step==2 ? 155 : 191)))*65536+21*256+255;
}
proc mHeapCall implements MachineHeapCall {
    [step] var begin=step==0 ? 51 : step==1 ? 126 : step==2 ? 149 : 185;
    [step,extra] var slotId=step==0 ? 12+extra : step==1 ? 13+extra : step==2 ? 1 : 0;
    [pos,start,begin] pos[0]=start+begin;
    [pos,start] assert pos[0]+6<=start+191;
    [mApiCall,slotId,pos] return mApiCall(slotId,pos[0]);
}

// The PE base relocation block starts at RVA 8192, has size twelve
// and contains two zero padding entries. Both import layouts use it.
intent MachineRelocation() -> string {
    uses [];
    ensures result=="002000000c00000000000000";
}
fn mRelocation implements MachineRelocation {
    return [] = "00200000"+"0c000000"+"00000000";
}

// The IAT and ILT each end both DLL lists with a zero entry. Reading
// lines needs one more kernel32 import and a 16-byte hint/name record.
// The three import descriptors occupy 60 bytes. The last 12 bytes
// of the section contain the base-relocation block.
intent MachineImports<i64>(fields[5]: 0..1024, directory[10]:0..4294967295, extra: 0..1) -> 0..0 {
    uses [MachineImportOffset];
    updates fields[0] = 8 * (12 + extra);
    updates fields[1] = 512 + 16 * (12 + extra);
    updates fields[2] = 512 + 16 * (12 + extra) + 60;
    updates fields[3] = 512 + 16 * (12 + extra) + 60 + 192 + 16 * extra;
    updates fields[4] = 16 * (12 + extra) + 60 + 192 + 16 * extra + 12;
    updates directory[0] = 4096+8*(12+extra);
    updates directory[3] = 4096+16*(12+extra)+60;
    updates directory[4] = 4096;
    updates directory[5] = 4096+8*(12+extra)+8*(10+extra);
    updates directory[8] = 4096+16*(12+extra)+60+158+15*extra;
    updates directory[9] = 4096+8*(10+extra);
    ensures result == 0;
}
proc mImportLayout implements MachineImports {
    [extra] var table: 96..104 = 96 + 8 * extra;
    [fields,table] fields[0] = table;
    [fields,table] fields[1] = 512 + 2 * table;
    [fields,table] fields[2] = 572 + 2 * table;
    [fields,extra] fields[3] = 956 + 32 * extra;
    [fields,extra] fields[4] = 456 + 32 * extra;
    [directory,table] directory[0] = 4096+table;
    [directory,fields] directory[3] = 3584+fields[2];
    [directory] directory[4] = 4096;
    [directory,table] directory[5] = 4096+2*table-16;
    [directory,fields,mImportOffset,extra] directory[8] = 3584+fields[2]+mImportOffset(9+extra,extra);
    [directory,table] directory[9] = 4096+table-16;
    [mImportOffset,extra] assert #"kernel32.dll"+1<=mImportOffset(0,extra);
    [fields,mImportOffset,extra] assert fields[2]+mImportOffset(11+extra,extra)==fields[3] && fields[3]+12<=1024;
    [] return 0;
}

// With the two memory imports the lookup tables are omitted and each
// descriptor binds through its address table. The second kernel32 group
// follows shell32, so every slot of the default layout keeps its place.
// Four descriptors occupy 80 bytes. The names grow by 32 bytes.
intent MachineHeapImports<i64>(fields[5]: 0..1024, directory[15]:0..4294967295, extra: 0..1) -> 0..0 {
    uses [MachineImportOffset];
    updates fields[0] = 8 * (15 + extra);
    updates fields[1] = 512 + 8 * (15 + extra);
    updates fields[2] = 512 + 8 * (15 + extra) + 80;
    updates fields[3] = 512 + 8 * (15 + extra) + 80 + 224 + 16 * extra;
    updates fields[4] = 8 * (15 + extra) + 80 + 224 + 16 * extra + 12;
    updates directory[3] = 4096+8*(15+extra)+80;
    updates directory[4] = 4096;
    updates directory[8] = 4096+8*(15+extra)+80+158+15*extra;
    updates directory[9] = 4096+8*(10+extra);
    updates directory[13] = 4096+8*(15+extra)+80;
    updates directory[14] = 4096+8*(12+extra);
    ensures result == 0;
}
proc mHeapImportLayout implements MachineHeapImports {
    [extra] var table: 120..128 = 120 + 8 * extra;
    [fields,table] fields[0] = table;
    [fields,table] fields[1] = 512 + table;
    [fields,table] fields[2] = 592 + table;
    [fields,extra] fields[3] = 936 + 24 * extra;
    [fields,extra] fields[4] = 436 + 24 * extra;
    [directory,fields] directory[3] = 3584+fields[2];
    [directory] directory[4] = 4096;
    [directory,fields,mImportOffset,extra] directory[8] = 3584+fields[2]+mImportOffset(9+extra,extra);
    [directory,table] directory[9] = 4096+table-40;
    [directory] directory[13] = directory[3];
    [directory,table] directory[14] = 4096+table-24;
    [fields,mImportOffset,extra] assert fields[2]+mImportOffset(11+extra,extra)+32==fields[3] && fields[3]+12<=1024;
    [] return 0;
}

// The export directory starts at RVA 4096. Thirteen words precede
// the DLL name. Reserve another sixteen bytes before the public name.
// Names are limited to 63 bytes plus a NUL, before relocations at +144.
intent MachinePeExport<i64>(directory[16]:0..4294967295,fields[5]:0..1024) -> 0..0 {
    uses [];
    updates directory[3]=4096+52;
    updates directory[4]=1;
    updates directory[5]=1;
    updates directory[6]=1;
    updates directory[7]=4096+40;
    updates directory[8]=4096+44;
    updates directory[9]=4096+48;
    updates directory[10]=8192;
    updates directory[11]=4096+68;
    updates directory[12]=0;
    updates fields[3]=512+144;
    updates fields[4]=144+12;
    ensures result==0;
}
proc mPeExport implements MachinePeExport {
    [directory] directory[3]=4148;
    [directory] directory[4]=1;
    [directory] directory[5]=1;
    [directory] directory[6]=1;
    [directory] directory[7]=4136;
    [directory] directory[8]=4140;
    [directory] directory[9]=4144;
    [directory] directory[10]=8192;
    [directory] directory[11]=4164;
    [directory] directory[12]=0;
    [fields] fields[3]=656;
    [fields] fields[4]=156;
    [] return 0;
}

// DT_HASH, DT_STRTAB, DT_SYMTAB, DT_STRSZ, DT_SYMENT and DT_NULL
// precede one bucket, two chain entries and two 24-byte symbols.
intent MachineElfExport<i64>(words[16]:0..4294967295,page:4096..8396800,nameSize:1..63) -> 0..0 {
    uses [];
    updates words[0]=4;
    updates words[2]=page+6*16;
    updates words[4]=5;
    updates words[6]=page+6*16+24+2*24;
    updates words[8]=6;
    updates words[10]=page+6*16+24;
    updates words[12]=10;
    updates words[14]=nameSize+2;
    ensures result==0;
}
proc mElfExport implements MachineElfExport {
    [words] words[0]=4;
    [words,page] words[2]=page+96;
    [words] words[4]=5;
    [words,page] words[6]=page+168;
    [words] words[8]=6;
    [words,page] words[10]=page+120;
    [words] words[12]=10;
    [words,nameSize] words[14]=nameSize+2;
    [] return 0;
}

// Take one little-endian DWORD, preserving all four payload bytes, then
// clear the borrowed header cell for the next record.
intent MachineTakeWord<i64>(word[1]:0..4294967295) -> 4294967296..8589934591 {
    uses [];
    updates word[0] = 0;
    ensures result==4294967296+word[0] && result/4294967296==1;
}
proc mTakeWord implements MachineTakeWord {
    [word] var packet = 4294967296+word[0];
    [word] word[0] = 0;
    [packet] return packet;
}

// Write a little-endian packet directly from a string. PE/ELF data
// requires one NUL, while Metal and HLSL use just the source bytes.
// Check the whole remaining span before returning any payload. Packet
// zero signals failure and packet one has no payload, even at the limit.
// The raw loop starts at zero and advances by four. The only start
// above 4092 it can reach is the endpoint of a 4096-byte string.
intent MachineTextPacket<i64>(text:string, first:0..4096, platform:0..4,
        position[1]:0..8388608) -> 0..8589934591 {
    uses [];
    requires first<=#text && platform!=2 && (first==#text || first<=4092);
    ensures result==(position[0]+(#text-first)+(platform<2 ? 1 : 0)>8388608 ? 0 :
        first>=#text ? (platform<2 ? 256 : 1) :
        first+1>=#text ? ((platform<2 ? 256 : 1)*256+text[first]) :
        first+2>=#text ? (((platform<2 ? 256 : 1)*256+text[first+1])*256+text[first]) :
        first+3>=#text ? ((((platform<2 ? 256 : 1)*256+text[first+2])*256+text[first+1])*256+text[first]) :
        (((256+text[first+3])*256+text[first+2])*256+text[first+1])*256+text[first]);
}
fn mTextPacket implements MachineTextPacket {
    return [position,text,first,platform] = (position[0]+(#text-first)+(platform<2 ? 1 : 0)>8388608 ? 0 :
        first>=#text ? (platform<2 ? 256 : 1) :
        first+1>=#text ? ((platform<2 ? 256 : 1)*256+text[first]) :
        first+2>=#text ? (((platform<2 ? 256 : 1)*256+text[first+1])*256+text[first]) :
        first+3>=#text ? ((((platform<2 ? 256 : 1)*256+text[first+2])*256+text[first+1])*256+text[first]) :
        (((256+text[first+3])*256+text[first+2])*256+text[first+1])*256+text[first]);
    // Beyond 4092 the precondition permits only the end of the string.
    proof { split first at 4093; }
}

// An image owns a fresh label space. Refuse another start without
// changing any field. PE maps file offset 1024 at RVA 8192.
intent MachineInit(nextLabel[1]:0..2147483647, targetOS[1]:0..1, position[1]:0..8388608,
        bias[1]:0..7168, platform:-1..4) -> 0..1 {
    uses [];
    updates nextLabel[0]=nextLabel[0]==0 && platform>=0 && platform<=1 ? 80000 : nextLabel[0];
    updates targetOS[0]=nextLabel[0]==0 && platform>=0 && platform<=1 ? platform : targetOS[0];
    updates position[0]=nextLabel[0]==0 && platform>=0 && platform<=1 ? (platform==1 ? 1024 : 4096) : position[0];
    updates bias[0]=nextLabel[0]==0 && platform>=0 && platform<=1 ? 7168*platform : bias[0];
    ensures result==(nextLabel[0]==0 && platform>=0 && platform<=1 ? 0 : 1);
}
proc mInit implements MachineInit {
    [nextLabel,platform] if (nextLabel[0]!=0 || platform<0 || platform>1) {
        [targetOS] targetOS[0]=targetOS[0];
        [position] position[0]=position[0];
        [bias] bias[0]=bias[0];
        [nextLabel] nextLabel[0]=nextLabel[0];
        [] return 1;
    }
    [targetOS,platform] targetOS[0]=platform;
    [position,platform] position[0]=4096-3072*platform;
    [bias,platform] bias[0]=platform==1 ? 8192-1024 : 0;
    [nextLabel] nextLabel[0]=80000;
    [] return 0;
    proof { split platform at 1; }
}

// Finish the text section only once. Invalid input preserves the label
// cursor, the byte count and the page. The linker diagnoses a zero size.
intent MachineSeal<i64>(labels[1]:0..2147483647, data[1]:0..8388608, page[1]:0..4294975488,
        pos[1]:0..8388608, windows[1]:0..1) -> 0..8388608 {
    uses [DataPage];
    updates labels[0]=labels[0]<80000 || pos[0]<=(4096-3072*windows[0]) ? labels[0] : 1;
    updates data[0]=labels[0]<80000 || pos[0]<=(4096-3072*windows[0]) ? data[0] : (data[0]+7)/8*8;
    updates page[0]=labels[0]<80000 || pos[0]<=(4096-3072*windows[0]) ? page[0] :
        (pos[0]-(4096-3072*windows[0])+4095)/4096*4096+(1+windows[0])*4096;
    ensures result==(labels[0]<80000 || pos[0]<=(4096-3072*windows[0]) ? 0 :
        pos[0]-(4096-3072*windows[0]));
}
proc mSeal implements MachineSeal {
    [windows] var start=4096-3072*windows[0];
    [labels,pos,start] if (labels[0]<80000 || pos[0]<=start) {
        [labels] labels[0]=labels[0];
        [data] data[0]=data[0];
        [page] page[0]=page[0];
        [] return 0;
    }
    [pos,start] var bytes=pos[0]-start;
    [dataPage,page,bytes,windows] var ok=dataPage(page,bytes,windows[0]);
    [ok,page] assert ok==0 && page[0]<=8396800;
    [data] data[0]=(data[0]+7)/8*8;
    [labels] labels[0]=1;
    [bytes] return bytes;
}

// Encode one pair from the source map. Use the very same page for
// the line and the file. Only a function marker has a name and owner.
intent MachineMapEntry<i64>(words[2]:0..4294967295, point:0..1126862108565505,
        tag:0..65536, pageTag:0..65568) -> -1..1024 {
    uses [SourceMarker,SourceNumber,SourceOwner];
    requires point%134217728<=129048577;
    updates words[0]=point/134217728;
    updates words[1]=(pageTag==0 ? point%134217728%2000000 :
        pageTag%64*32768+point%134217728%32768+1)*4+(tag==0 ? 0 : tag==65536 ? 2 : 1);
    ensures result==(tag==0 || tag==65536 ? -1 :
        pageTag==0 ? point%134217728/2000000 : pageTag/64);
}
proc mMapEntry implements MachineMapEntry {
    [point] var site=point%134217728;
    [words,point] words[0]=point/134217728;
    [words,mSourceMarker,mSourceNumber,site,pageTag,tag] words[1]=mSourceMarker(mSourceNumber(site,pageTag),tag);
    [tag] if (tag==0 || tag==65536) { [] return -1; }
    [mSourceOwner,site,pageTag] return mSourceOwner(site,pageTag);
}

// One output image per round. Padding, unused fields and BSS start at
// zero. Each verified header writer receives a cleared array of DWORDs.
intent MachineError<i64>(msg: 0..65535) -> 0..0 {
    uses [];
    effects [failAt];
    ensures result == 0;
}
proc mError implements MachineError {
    [failAt, msg] return failAt(0, "amd64", msg);
}

buffer mWords[16]: 0..4294967295;

intent MachineRecord<i64>(n: 0..16) -> 0..0 {
    uses [MachineEmit, MachineTakeWord];
    effects [mWords, mPos, mImage, mImage2, failAt];
    ensures result == 0;
}
proc mRecord implements MachineRecord {
    [] var i: 0..16 = 0;
    [i, n] while (i < n)
        invariant [i, n] i >= 0 && i <= n;
        decreases [n, i] n - i;
    {
        [mTakeWord, mWords, i] var packet: 4294967296..8589934591 = mTakeWord(mWords[i, 1]);
        [mEmit, packet] mEmit(packet);
        [i] i = i + 1;
    }
    [] return 0;
}

buffer mSizes[7]: 0..8589934591;
buffer mImportSizes[5]: 0..1024;
buffer mWindows[1]: 0..1;

// In the final iteration the packet may include a terminator or be
// empty. Both cases are decided by the same checked format rule.
intent MachineCString<i64>(s: 0..65535) -> 0..0 {
    uses [MachineEmit, MachineTextPacket, MachineError];
    effects [mPos, mImage, mImage2, mFlags, len, failAt];
    ensures result == 0;
}
proc mCString implements MachineCString {
    [mFlags] var plat: -1..2147483647 = mFlags[4];
    [plat] if (plat < 0 || plat > 4 || plat == 2) {
        [mError] return mError("invalid platform");
    }
    [len, s] var n: 0..2147483647 = len(s);
    [n] if (n > 4096) {
        [mError] return mError("string too long");
    }
    [] var i: 0..4100 = 0;
    [i, n] while (i <= n)
        invariant [i, n] i >= 0 && i <= n + 4 && i <= 4100 && n <= 4096;
        decreases [n, i] n + 4 - i;
    {
        [mEmit, mTextPacket, s, i, plat, mPos] mEmit(mTextPacket(s, i, plat, mPos));
        [i] i = i + 4;
    }
    [] return 0;
}

intent MachinePE<i64>(codeSize: 1..8388608) -> 0..16778240 {
    uses [MachinePeExport, MachineCString, MachineRecord, MachineError, PeLayout, PeDos, PeCoff, PeOptional, PeWindows, PeDirectories, PeAddresses, PeSection];
    effects [mFlags, mImportSizes, mPos, mWords, mSizes, mNext, mDataBytes, mPage, mImage, mImage2, len, failAt];
    ensures result >= 0;
}
proc mPE implements MachinePE {
    [mFlags] var library: -1..2147483647 = mFlags[21];
    [library] if (library != 0) {
        [library] if (library < 0 || library > 65535) { [mError] return mError("invalid PE layout"); }
        [mPos] mPos[0] = 512;
        [mPeExport, mWords, mImportSizes] mPeExport(mWords, mImportSizes);
        [mRecord] mRecord(13);
        [mCString] mCString("codelang.dll");
        [mPos] mPos[0] = 580;
        [mCString, library] mCString(library);
        [mPos, mImportSizes] mPos[0] = mImportSizes[3];
        [mWords] mWords[0] = 8192;
        [mWords] mWords[1] = 12;
        [mRecord] mRecord(3);
    }
    [mImportSizes] var imp4: 0..1024 = mImportSizes[4];
    [mPage] var pg: 0..4294975488 = mPage[0];
    [imp4, pg] if (imp4 < 1 || pg < 8192 || pg > 2147491840) { [mError] return mError("invalid PE layout"); }
    [peLayout, mSizes, imp4, codeSize, mDataBytes, mNext, pg] peLayout(mSizes, imp4, codeSize, mDataBytes[0], mNext[1], pg);
    [mSizes] if (mSizes[5] < 1 || mSizes[5] > 2147483647 || mSizes[0] != 512 || mSizes[6] != 512 ||
            mSizes[1] < 1 || mSizes[1] > 8388608 || mSizes[2] > 8388608 ||
            mSizes[3] < 1 || mSizes[3] > 2147483647 || mSizes[4] > 2147483647) {
        [mError] return mError("invalid PE layout");
    }
    [mSizes] var s1: 1..8388608 = mSizes[1];
    [mSizes] var s2: 0..8388608 = mSizes[2];
    [mSizes] var s3: 1..2147483647 = mSizes[3];
    [mSizes] var s4: 0..2147483647 = mSizes[4];
    [mSizes] var s5: 1..2147483647 = mSizes[5];
    [mSizes] var s6: 1..2147483647 = mSizes[6];
    [mPos] mPos[0] = 0;
    [peDos, mWords] peDos(mWords);
    [mRecord] mRecord(16);
    [peCoff, mWords, s4] peCoff(mWords[0, 6], s4);
    [library] if (library != 0) {
        [mWords] if (mWords[5] > 3758096383) { [mError] return mError("invalid PE layout"); }
        [mWords] mWords[5] = mWords[5] + 536870912;
    }
    [mRecord] mRecord(6);
    [peOptional, mWords, s1, s3, mNext, s5, s6] peOptional(mWords, s1, s3, mNext[1], s5, s6);
    [library] if (library != 0) { [mWords] mWords[4] = 0; }
    [mRecord] mRecord(16);
    [peWindows, mWords] peWindows(mWords[0, 12]);
    [mRecord] mRecord(12);
    [library] if (library != 0) {
        [mWords] mWords[0] = 4096;
        [mWords] mWords[1] = 144;
        [mWords] mWords[10] = 4240;
        [mWords] mWords[11] = 12;
        [mRecord] mRecord(16);
    } else {
        [mImportSizes] var imp0: 0..1024 = mImportSizes[0];
        [mImportSizes] var imp1: 0..1024 = mImportSizes[1];
        [mImportSizes] var imp2: 0..1024 = mImportSizes[2];
        [mImportSizes] var imp3: 0..1024 = mImportSizes[3];
        [imp0, imp2, imp1] if (imp0 < 1 || imp2 <= imp1) { [mError] return mError("invalid PE layout"); }
        [peDirectories, mWords, imp1, imp2, imp3] peDirectories(mWords, 3584 + imp1, imp2 - imp1, 3584 + imp3, 12);
        [mRecord] mRecord(16);
        [peAddresses, mWords, imp0] peAddresses(mWords, 4096, imp0);
    }
    [mRecord] mRecord(16);
    [peSection, mWords, imp4] peSection(mWords[0, 10], 0, imp4, 4096, 512, 512);
    [mRecord] mRecord(10);
    [peSection, mWords, codeSize, s1] peSection(mWords[0, 10], 1, codeSize, 8192, s1, 1024);
    [mRecord] mRecord(10);
    [s4] if (s4 != 0) {
        [pg] if (pg > 2147483647) { [mError] return mError("invalid PE layout"); }
        [peSection, mWords, s4, pg, s2, s1] peSection(mWords[0, 10], 2, s4, pg, s2, 1024 + s1);
        [mRecord] mRecord(10);
    }
    [s1] var posEnd: 1025..8389632 = 1024 + s1;
    [posEnd] if (posEnd > 8388608) { [mError] return mError("image too large"); }
    [mPos, posEnd] mPos[0] = posEnd;
    [posEnd, s2] return posEnd + s2;
}

intent MachineELF<i64>(codeSize: 1..8388608) -> 0..16777216 {
    uses [MachineElfExport, MachineCString, MachineRecord, MachineError, ElfHeader, ElfHeaderLoad, ElfCode, ElfData, ElfStack];
    effects [mFlags, mPos, mWords, mNext, mDataBytes, mPage, mImage, mImage2, len, failAt];
    ensures result >= 0;
}
proc mELF implements MachineELF {
    [mDataBytes] var db: 0..8388608 = mDataBytes[0];
    [db, mNext] var memory: 0..2155872255 = db + mNext[1];
    [mFlags] var library: -1..2147483647 = mFlags[21];
    [mPage] var pg: 0..4294975488 = mPage[0];
    [library, memory] var n: 3..5 = library != 0 ? 5 : memory != 0 ? 4 : 3;
    [mPos] mPos[0] = 0;
    [elfHeader, mWords, n] elfHeader(mWords, n);
    [mRecord] mRecord(16);
    [elfHeaderLoad, mWords, n] elfHeaderLoad(mWords[0, 14], n);
    [mRecord] mRecord(14);
    [elfCode, mWords, codeSize] elfCode(mWords[0, 14], codeSize);
    [mRecord] mRecord(14);
    [memory] if (memory != 0) {
        [pg] if (pg > 4294967295) { [mError] return mError("image too large"); }
        [elfData, mWords, pg, db, memory] elfData(mWords[0, 14], pg, 0, db, memory, 0);
        [mRecord] mRecord(14);
    }
    [library] if (library != 0) {
        [pg] if (pg < 4096 || pg > 8388352) { [mError] return mError("library too large"); }
        [elfData, mWords, pg] elfData(mWords[0, 14], pg, 0, 256, 256, 0);
        [mRecord] mRecord(14);
        [elfData, mWords, pg] elfData(mWords[0, 14], pg, 0, 96, 96, 0);
        [mWords] mWords[0] = 2;
        [mWords] mWords[12] = 8;
        [mRecord] mRecord(14);
    }
    [elfStack, mWords] elfStack(mWords[0, 14]);
    [mRecord] mRecord(14);
    [library] if (library != 0) {
        [pg, library] if (pg < 4096 || pg > 8388352 || library < 0 || library > 65535) {
            [mError] return mError("library too large");
        }
        [len, library] var libLen: 0..2147483647 = len(library);
        [libLen] if (libLen < 1 || libLen > 63) { [mError] return mError("library name too long"); }
        [mPos, pg] mPos[0] = pg;
        [mElfExport, mWords, pg, libLen] mElfExport(mWords, pg, libLen);
        [mRecord] mRecord(16);
        [mWords] mWords[0] = 11;
        [mWords] mWords[2] = 24;
        [mRecord] mRecord(8);
        [mWords] mWords[0] = 1;
        [mWords] mWords[1] = 2;
        [mWords] mWords[2] = 1;
        [mRecord] mRecord(12);
        [mWords] mWords[0] = 1;
        [mWords] mWords[1] = 65554;
        [mWords] mWords[2] = 4096;
        [mRecord] mRecord(6);
        [mPos] if (mPos[0] >= 8388608) { [mError] return mError("image too large"); }
        [mPos] mPos[0] = mPos[0] + 1;
        [mCString, library] mCString(library);
        [pg] return pg + 256;
    }
    [memory, pg, codeSize] var endPos: 0..4294975488 = memory != 0 ? pg : 4096 + codeSize;
    [endPos] if (endPos > 8388608) { [mError] return mError("image too large"); }
    [mPos, endPos] mPos[0] = endPos;
    [endPos, db] return endPos + db;
}

intent MachineEmitHeap<i64>(extra: 0..1) -> 0..0 {
    uses [MachineHeap, MachineRaw, MachineHeapCall, MachineEmit, MachineRip, MachineError];
    effects [mPos, mSymbols, mWindows, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mEmitHeap implements MachineEmitHeap {
    [mPos] var start: 0..8388608 = mPos[0];
    [start] if (start < 1024 || start > 8388412) { [mError] return mError("image too large"); }
    [mWindows] if (mWindows[0] != 0) {
        [mHeap, mSymbols, mPos] var code: 0..65535 = mHeap(mSymbols["alloc", 1], mSymbols["try_heap", 1], mSymbols["free", 1], mPos, 1);
        [mRaw, code] mRaw(code);
        [] var step: 0..4 = 0;
        [step] while (step < 4)
            invariant [step] step >= 0 && step <= 4;
            decreases [step] 4 - step;
        {
            [mPos, start, step] if (mPos[0] != start + (step == 0 ? 191 : step == 1 ? 57 : step == 2 ? 132 : 155)) {
                [mError] return mError("invalid heap layout");
            }
            [mHeapCall, mPos, start, extra, step] var packet: 281474976710656..562949953421311 = mHeapCall(mPos, start, extra, step);
            [mEmit, packet] mEmit(packet);
            [step] step = step + 1;
        }
    } else {
        [mHeap, mSymbols, mPos] var code: 0..65535 = mHeap(mSymbols["alloc", 1], mSymbols["try_heap", 1], mSymbols["free", 1], mPos, 0);
        [mRaw, code] mRaw(code);
    }
    [mRip] return mRip("jmp", "bad");
}

// Install the optional allocator and the final import layout only
// after all bodies, including reused bodies, have declared their needs.
// Both targets reach this point. Libraries use their own export table.
intent MachineImportTable<i64>(heap: 0..1) -> 0..0 {
    uses [MachineEmitHeap, MachineRaw, MachineHeapImports, MachineImports, MachineRecord, MachineCString, MachineImportOffset, MachineHeapEntry, MachineImportEntry, MachineImportName, MachineRelocation, MachineError];
    effects [mWindows, mFlags, bufIndex, mSymbols, mPos, mImage, mImage2, mRefCount, mRefs, mImportSizes, mWords, mEventPolicy, byte, len, failAt];
    ensures result == 0;
}
proc mImports implements MachineImportTable {
    [mFlags, bufIndex] var extra: 0..1 = mFlags[9] != 0 || mFlags[3] != 0 && bufIndex["mNextOutput"] != 0 ? 1 : 0;
    [mEventPolicy] var fileSrc: 0..1 = mEventPolicy[10] != 0 ? 1 : 0;
    [heap] if (heap != 0) {
        [mEmitHeap, extra] mEmitHeap(extra);
    }
    [mWindows] if (mWindows[0] == 0) { [] return 0; }
    [mPos] var saved: 0..8388608 = mPos[0];
    [heap] if (heap != 0) {
        [mHeapImportLayout, mImportSizes, mWords, extra] mHeapImportLayout(mImportSizes, mWords[0, 15], extra);
    } else {
        [mImportLayout, mImportSizes, mWords, extra] mImportLayout(mImportSizes, mWords[0, 10], extra);
    }
    [mImportSizes] if (mImportSizes[1] > 8388608 || mImportSizes[2] > 8388608 || mImportSizes[3] > 8388608) {
        [mError] return mError("invalid import layout");
    }
    [mPos, mImportSizes] mPos[0] = mImportSizes[1];
    [mRecord, heap] mRecord(heap != 0 ? 15 : 10);
    [mPos, mImportSizes] mPos[0] = mImportSizes[2];
    [mCString] mCString("kernel32.dll");
    [] var i: 0..14 = 0;
    [extra, heap] var limit: 11..14 = 11 + extra + 2 * heap;
    [i, limit] while (i < limit)
        invariant [i, limit] i >= 0 && i <= limit && limit >= 11 && limit <= 14;
        decreases [i] 14 - i;
    {
        [mImportOffset, i, extra] var offset: 14..224 = mImportOffset(i, extra);
        [heap] if (heap != 0) {
            [mHeapEntry, mImage, i, extra, offset] var heapText: 726..960 = mHeapEntry(mImage[512, 128], i, extra, offset);
            [mPos, heapText] mPos[0] = heapText;
        } else {
            [i, extra, offset] if (i >= 11 + extra || offset > 186) { [mError] return mError("invalid import layout"); }
            [mImportEntry, mImage, i, extra, offset] var textOffset: 778..968 = mImportEntry(mImage[512, 208], i, extra, offset);
            [mPos, textOffset] mPos[0] = textOffset;
        }
        [mCString, mImportName, i, extra, fileSrc] mCString(mImportName(i, extra, fileSrc));
        [i] i = i + 1;
    }
    [mPos, mImportSizes] mPos[0] = mImportSizes[3];
    [mRaw, mRelocation] mRaw(mRelocation());
    [mPos, saved] mPos[0] = saved;
    [] return 0;
}

// Ordinary import slots are independent of the later heap decision.
intent MachineApi<i64>(name: 0..65535) -> 0..0 {
    uses [MachineApiSlot, MachineEmit, MachineApiCall, MachineError];
    effects [mFlags, bufIndex, mEventPolicy, mWindows, mPos, mImage, mImage2, failAt];
    ensures result == 0;
}
proc mApi implements MachineApi {
    [mFlags, bufIndex] var extra: 0..1 = mFlags[9] != 0 || mFlags[3] != 0 && bufIndex["mNextOutput"] != 0 ? 1 : 0;
    [mEventPolicy] var fileSrc: 0..1 = mEventPolicy[10] != 0 ? 1 : 0;
    [mApiSlot, name, extra, fileSrc] var i: -1..11 = mApiSlot(name, extra, fileSrc);
    [mWindows, i] if (mWindows[0] == 0 || i < 0) { [mError] return mError("invalid API"); }
    [mPos] if (mPos[0] < 1024 || mPos[0] > 8388602) { [mError] return mError("image too large"); }
    [mEmit, mApiCall, i, mPos] return mEmit(mApiCall(i, mPos[0]));
}

intent MachineEmitMap<i64>(total: 0..8388608, mapTop: 1..1048574) -> 0..8388608 {
    uses [MachineMapEntry, MachineRecord, MachineCString, MachineEmit, MachineWordPacket, MachineRaw, MachineError];
    effects [mPos, mHistory, mWords, mSourcePages, mImage, mImage2, files, mFileModule, mModuleName, mFlags, byte, len, failAt];
    ensures result >= 0 && result <= 8388608;
}
proc mEmitMap implements MachineEmitMap {
    [mPos, total] mPos[0] = total;
    [mapTop] var mapEnd: 0..1048573 = mapTop - 1;
    [] var mi: 0..1048574 = 0;
    [mi, mapEnd] while (mi < mapEnd)
        invariant [mi, mapEnd] mi >= 0 && mi <= 1048574 && mapEnd <= 1048573;
        decreases [mi] 1048574 - mi;
    {
        [mHistory, mi] var point: -9223372036854775808..9223372036854775807 = mHistory[mi];
        [mHistory, mi] var tag: -9223372036854775808..9223372036854775807 = mHistory[mi + 1];
        [point, tag] if (point < 0 || point > 1126862108565505 || point % 134217728 > 129048577 || tag < 0 || tag > 65536) {
            [mError] return mError("symbol table too large");
        }
        [mMapEntry, mWords, point, tag, mSourcePages] var owner: -1..1024 = mMapEntry(
            mWords[0, 2], point, tag, mSourcePages[point % 134217728 / 32768]);
        [mRecord] mRecord(2);
        [owner] if (owner >= 0) {
            [tag] if (tag > 65535) { [mError] return mError("symbol table too large"); }
            [mCString, tag] mCString(tag);
            [mCString, files, owner] mCString(files[owner]);
            [mFileModule, owner] var modId: 0..1024 = mFileModule[owner];
            [mCString, mModuleName, modId] mCString(modId != 0 ? mModuleName[modId] : "");
        }
        [mi] mi = mi + 2;
    }
    [mEmit, mWordPacket, total] mEmit(mWordPacket(total));
    [mRaw] mRaw("434c4d4150303031");
    [mPos] return mPos[0];
}

intent MachineLinkTail<i64>(total: 0..8388608) -> 0..8388608 {
    uses [MachineCString, MachineEmitMap, MachineError];
    effects [mValueCount, mValues, incremental, warn, warnNum, emitted, codeHits, mFlags, mPos, mHistory, mWords, mSourcePages, mImage, mImage2, files, mFileModule, mModuleName, byte, len, failAt];
    ensures result >= 0 && result <= 8388608;
}
proc mLinkTail implements MachineLinkTail {
    [] var i: 0..65536 = 0;
    [i, mValueCount] while (i < mValueCount[0])
        invariant [i, mValueCount] i >= 0 && i <= mValueCount[0];
        decreases [mValueCount, i] mValueCount[0] - i;
    {
        [mCString, mValues, i] mCString(mValues[i]);
        [i] i = i + 1;
    }
    [incremental] if (incremental[0] != 0) {
        [warn] warn("native compiled=");
        [warnNum, emitted] warnNum(emitted[0]);
        [warn] warn(" code_hits=");
        [warnNum, codeHits] warnNum(codeHits[0]);
        [warn] warn("\n");
    }
    // Append a non-loaded map only after completing the original image.
    // Keep the exact executable prefix. No source map can be detached
    // from the image that determined these RVAs by an incremental hit.
    [mFlags] var mapTop: -1..2147483647 = mFlags[20];
    [mapTop] if (mapTop != 0) {
        [mapTop] if (mapTop < 1 || mapTop >= 1048575) { [mError] return mError("symbol table too large"); }
        [mEmitMap, total, mapTop] return mEmitMap(total, mapTop);
    }
    [total] return total;
}

intent MachineLink<i64>() -> 0..8388608 {
    uses [MachineStrings, MachineRaw, MachineRip, MachineImportTable, MachineSeal, MachinePatch, MachinePE, MachineELF, MachineLinkTail, MachineError];
    effects [mFlags, mInteractive, mNext, mSymbols, mHeapUse, mDataBytes, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mWindows, bufIndex, mImportSizes, mWords, mEventPolicy, mPage, mSizes, mValueCount, mValues, incremental, warn, warnNum, emitted, codeHits, mHistory, mSourcePages, files, mFileModule, mModuleName, byte, len, failAt];
    ensures result >= 0 && result <= 8388608;
}
proc mLink implements MachineLink {
    // The shared assembly pass reserves a final scratch word to mark
    // the reset boundary. The original self ABI has no reset loop.
    [mFlags, mInteractive] if (mFlags[3] != 0 && mInteractive[0] == 0) {
        [mNext, mSymbols] mNext[1] = mSymbols["wipe_end"] / 4;
    }
    [mFlags, mHeapUse, mNext, mDataBytes] if (mFlags[21] != 0 && (mHeapUse[0] != 0 || mNext[1] != 0 || mDataBytes[0] != 0)) {
        [mError] return mError("library requires stack-only numeric code");
    }
    // Applications and the self compiler share the same text runtime.
    // Numeric libraries have neither these entries nor an exit handler.
    [mFlags] if (mFlags[21] == 0) {
        [mStrings, mSymbols, mPos, mBias] var text: 0..65535 = mStrings(mSymbols["compare", 1], mSymbols["copy", 1],
            mSymbols["join", 1], mSymbols["span", 1], mSymbols["length", 1], mPos, mBias);
        [mRaw, text] mRaw(text);
        [mRip] mRip("jmp", "bad");
        [mImports, mHeapUse] mImports(mHeapUse[0]);
    }
    [mSeal, mNext, mDataBytes, mPage, mPos, mWindows] var codeSize: 0..8388608 = mSeal(mNext[0, 1], mDataBytes, mPage, mPos, mWindows);
    [codeSize] if (codeSize == 0) { [mError] return mError("empty or already linked image"); }
    [mPatch] mPatch();
    [mWindows, mPE, mELF, codeSize] var total: 0..16778240 = mWindows[0] != 0 ? mPE(codeSize) : mELF(codeSize);
    [total] if (total > 8388608) { [mError] return mError("image too large"); }
    [mLinkTail, total] return mLinkTail(total);
}


