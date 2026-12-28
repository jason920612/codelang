// Only a self build with the two line counters can share its capture
// area with reads. Both read modes reserve an extra byte to detect
// truncation. Older frontends retain their independent input area.
intent MachineReadLimit(self:0..1, cells:0..1048576) -> -1..2097152 {
    uses [];
    ensures result==(self==0 || cells==0 ? 1048576 : cells==2 ? 2097152 : -1)
        && (result<=1048576 || result+1<=4194305);
}
proc mReadLimit implements MachineReadLimit {
    [self,cells] if (self==0 || cells==0) { [] return 1048576; }
    [cells] return cells==2 ? 2097152 : -1;
}

// Only this self frontend consumes a source completely inside lex.
// All previous compilers and ordinary raw programs keep interned reads.
intent MachineBorrowSource(self:0..1, counters:0..1048576, pages:0..1048576) -> 0..1 {
    uses [];
    ensures result==(self==1 && counters==2 && pages==4096 ? 1 : 0);
}
fn mBorrowSource implements MachineBorrowSource {
    return [self,counters,pages] = self==1 && counters==2 && pages==4096 ? 1 : 0;
}

// AMD64 runtime emitted by the compiler. Each mRaw group is one or more
// fixed instructions. Internal short branches are bound within checked
// blocks. External references are linked independently. mRip uses
// checked instruction names. The named register is the destination of
// a load or LEA, or the source of a store. A fused test or comparison
// precedes Jcc.
// Scratch arguments use RAX, RCX, RDX. RBP and RSP survive every call.

// Save the caller's variable stack depth. Windows requires a 16-byte
// boundary and 32 bytes of home space, plus four more stack arguments.
intent MachineFrameCode(windows: 0..1, returning: 0..1) -> string {
    uses [];
    ensures result == (returning == 1 ?
        (windows == 1 ? "4889ec 5d c3" : "c3") :
        (windows == 1 ? "55 4889e5 4883e4f0 4883ec40" : ""));
}
fn mFrameCode implements MachineFrameCode {
    return [returning,windows] = returning == 1 ?
        (windows == 1 ? "4889ec 5d c3" : "c3") :
        (windows == 1 ? "55 4889e5 4883e4f0 4883ec40" : "");
}
intent MachineCharacterWidth(fromLine:0..1, windows:0..1) -> 1..2 {
    uses [];
    ensures result==(fromLine==0 && windows==1 ? 2 : 1);
}
fn mCharacterWidth implements MachineCharacterWidth {
    return [fromLine,windows] = fromLine==0 ? 1+windows : 1;
}

// The caller subtracts the offset after the instruction from the target.
// Require a signed byte even in larger blocks, and check the round trip.
intent MachineRel8(displacement:-128..127, digits:string) -> string {
    uses [];
    requires #digits==16 && digits=="0123456789abcdef";
    ensures result==digits[(displacement<0 ? 256+displacement : displacement)/16:(displacement<0 ? 256+displacement : displacement)/16+1]+
        digits[(displacement<0 ? 256+displacement : displacement)%16:(displacement<0 ? 256+displacement : displacement)%16+1] && #result==2;
}
proc mRel8 implements MachineRel8 {
    [displacement] var bits=displacement<0 ? 256+displacement : displacement;
    [displacement,bits] assert (bits<128 ? bits : bits-256)==displacement;
    [digits,bits] return digits[bits/16:bits/16+1]+digits[bits%16:bits%16+1];
}

// Accept ASCII whitespace and an optional sign. Check the digit before
// multiplying, and keep the accumulator nonpositive so INT64_MIN fits.
// Only the three character reads differ between bytes and UTF-16.
// A successful parse returns directly. Every error jumps to the one
// external failure branch immediately following this block.
intent MachineParseNumber(wideInput:0..1) -> string {
    uses [MachineRel8];
    ensures result==(wideInput==1 ?
        "0fb70e4883c60283f92074f48d51f783fa0476ec4989c883f92b740583f92d75070fb70e4883c60231c083e93083f9097723486bc00a701d4829c870180fb70e4883c6024885c975e14183f82d740548f7d87001c3" :
        "0fb60e48ffc683f92074f58d51f783fa0476ed4989c883f92b740583f92d75060fb60e48ffc631c083e93083f9097722486bc00a701c4829c870170fb60e48ffc64885c975e24183f82d740548f7d87001c3") &&
        #result==2*(82+3*wideInput);
}
proc mParseNumber implements MachineParseNumber {
    [] var digits: string="0123456789abcdef";
    [wideInput] var loadChar: string=wideInput==1 ? "0fb70e4883c602" : "0fb60e48ffc6";
    [loadChar] var space: string=loadChar+"83f92074";
    [] var control: string="8d51f783fa0476";
    [] var plus: string="4989c883f92b74";
    [] var minus: string="83f92d75";
    [loadChar] var init: string=loadChar+"31c0";
    [] var checkDigit: string="83e93083f90977";
    [] var timesTen: string="486bc00a70";
    [] var subtract: string="4829c870";
    [loadChar] var nextChar: string=loadChar+"4885c975";
    [] var checkSign: string="4183f82d74";
    [] var negate: string="48f7d870";

    // Each branch ends with one displacement byte. A sign consumes
    // one more character. A digit goes straight to the XOR at clear.
    [space] var afterSpace=#space/2+1;
    [afterSpace,control] var afterControl=afterSpace+#control/2+1;
    [afterControl,plus] var afterPlus=afterControl+#plus/2+1;
    [afterPlus,minus] var consumeSign=afterPlus+#minus/2+1;
    [consumeSign,loadChar] var clear=consumeSign+#loadChar/2;
    [consumeSign,init] var firstDigit=consumeSign+#init/2;
    [firstDigit,checkDigit] var scale=firstDigit+#checkDigit/2+1;
    [scale,timesTen] var take=scale+#timesTen/2+1;
    [take,subtract] var more=take+#subtract/2+1;
    [more,nextChar] var applySign=more+#nextChar/2+1;
    [applySign,checkSign] var flip=applySign+#checkSign/2+1;
    [flip,negate] var success=flip+#negate/2+1;
    [success] var failure=success+1;
    [failure,wideInput] assert failure==82+3*wideInput;
    [mRel8,digits,space,afterSpace,control,afterControl,plus,afterPlus,consumeSign,minus,clear,init]
        var prefixCode: string=space+mRel8(-afterSpace,digits)+control+mRel8(-afterControl,digits)+
            plus+mRel8(consumeSign-afterPlus,digits)+minus+mRel8(clear-consumeSign,digits)+init;
    // JA rejects a non-digit. JO follows both IMUL and SUB.
    [mRel8,digits,checkDigit,scale,failure,timesTen,take,subtract,more,nextChar,applySign,firstDigit]
        var loopCode: string=checkDigit+mRel8(failure-scale,digits)+timesTen+mRel8(failure-take,digits)+
            subtract+mRel8(failure-more,digits)+nextChar+mRel8(firstDigit-applySign,digits);
    // Only a positive result needs NEG. Its overflow also rejects +2^63.
    [mRel8,digits,checkSign,flip,success,negate,failure]
        var endCode: string=checkSign+mRel8(success-flip,digits)+negate+mRel8(failure-success,digits)+"c3";
    [prefixCode,firstDigit,loopCode,applySign,endCode,failure] assert
        #prefixCode==firstDigit*2 && #loopCode==(applySign-firstDigit)*2 && #endCode==(failure-applySign)*2;
    [prefixCode,loopCode,endCode] return prefixCode+loopCode+endCode;
}

// Decode one escape after a backslash. CMP sets ZF only for a known
// escape. MOV and JMP preserve it until the caller's JNE. A literal
// quote or backslash goes straight to the end without changing AL.
intent MachineDecodeEscape() -> string {
    uses [MachineRel8];
    ensures result=="ac3c5c741a3c2274163c6e7504b00aeb0e3c727504b00deb063c747502b009";
}
proc mDecodeEscape implements MachineDecodeEscape {
    [] var digits: string="0123456789abcdef";
    [] var slash: string="ac3c5c74";
    [] var quoted: string="3c2274";
    [] var lf: string="3c6e75";
    [] var lineFeed: string="b00aeb";
    [] var cr: string="3c7275";
    [] var carriage: string="b00deb";
    [] var tab: string="3c7475";
    [] var horizontal: string="b009";
    [slash] var afterSlash=#slash/2+1;
    [afterSlash,quoted] var afterQuote=afterSlash+#quoted/2+1;
    [afterQuote,lf] var afterLF=afterQuote+#lf/2+1;
    [afterLF,lineFeed] var tryCR=afterLF+#lineFeed/2+1;
    [tryCR,cr] var afterCR=tryCR+#cr/2+1;
    [afterCR,carriage] var tryTab=afterCR+#carriage/2+1;
    [tryTab,tab] var afterTab=tryTab+#tab/2+1;
    [afterTab,horizontal] var done=afterTab+#horizontal/2;
    [mRel8,digits,slash,afterSlash,done,quoted,afterQuote,lf,afterLF,tryCR,lineFeed,
        cr,afterCR,tryTab,carriage,tab,afterTab,horizontal]
        return slash+mRel8(done-afterSlash,digits)+quoted+mRel8(done-afterQuote,digits)+
            lf+mRel8(tryCR-afterLF,digits)+lineFeed+mRel8(done-tryCR,digits)+
            cr+mRel8(tryTab-afterCR,digits)+carriage+mRel8(done-tryTab,digits)+
            tab+mRel8(done-afterTab,digits)+horizontal;
}

// Both converters have room for 4096 bytes plus NUL. On Linux save the
// destination in RDX. LOOPNE consumes RCX without changing ZF. The caller
// rejects a nonzero last byte, including in the last available position.
intent MachineArgumentSetup(windows:0..1) -> string {
    uses [MachineRel8,MachineWideArgs];
    ensures result==(windows==1 ?
        "55 4889e5 4883e4f0 4883ec40 4889c7 b9e9fd0000 ba80000000 4989f0 49c7c1ffffffff 4889442420 c744242801100000 31c0 4889442430 4889442438" :
        "4889c24889c7b901100000acaa84c0e0fa");
}
proc mArgumentSetup implements MachineArgumentSetup {
    [windows] if (windows==1) { [mWideArgs] return mWideArgs(); }
    [] var setup: string="4889c24889c7b901100000";
    [] var copyByte: string="acaa84c0e0";
    [setup] var start=#setup/2;
    [copyByte,start] var nextByte=start+#copyByte/2+1;
    [setup,copyByte,mRel8,nextByte,start] return setup+copyByte+mRel8(start-nextByte,"0123456789abcdef");
}

// The four ranges belong to the pool, stream, checked calls and
// incremental input respectively. Preserve the order of definitions
// and literals so that older compiler sources reproduce the same image.
intent MachineFaultStart(group:0..4) -> 0..26 {
    uses [];
    ensures result==(group==0 ? 0 : group==1 ? 8 : group==2 ? 13 : group==3 ? 24 : 26);
}
fn mFaultStart implements MachineFaultStart {
    return [group] = group==0 ? 0 : group==1 ? 8 : group==2 ? 13 : group==3 ? 24 : 26;
}

intent MachineFaultSymbol(index:0..25) -> string {
    uses [];
    ensures result==(index==0 ? "pool_invalid" :
        index==1 ? "pool_arg" :
        index==2 ? "pool_bounds" :
        index==3 ? "pool_nul" :
        index==4 ? "pool_full" :
        index==5 ? "pool_number" :
        index==6 ? "pool_literal" :
        index==7 ? "pool_escape" :
        index==8 ? "stream_nested" :
        index==9 ? "stream_no_capture" :
        index==10 ? "stream_capacity" :
        index==11 ? "stream_control" :
        index==12 ? "stream_source" :
        index==13 ? "fault:subtraction overflow" :
        index==14 ? "fault:addition overflow" :
        index==15 ? "fault:multiplication overflow" :
        index==16 ? "fault:invalid division" :
        index==17 ? "fault:invalid remainder" :
        index==18 ? "fault:call depth" :
        index==19 ? "fault:buffer bounds" :
        index==20 ? "fault:argument-range" :
        index==21 ? "fault:string-length" :
        index==22 ? "fault:precondition" :
        index==23 ? "fault:update-alias" :
        index==24 ? "proof_input_error" :
        "proof_input");
}
match mFaultSymbol implements MachineFaultSymbol {
    [index]
    0 { [] return "pool_invalid"; }
    1 { [] return "pool_arg"; }
    2 { [] return "pool_bounds"; }
    3 { [] return "pool_nul"; }
    4 { [] return "pool_full"; }
    5 { [] return "pool_number"; }
    6 { [] return "pool_literal"; }
    7 { [] return "pool_escape"; }
    8 { [] return "stream_nested"; }
    9 { [] return "stream_no_capture"; }
    10 { [] return "stream_capacity"; }
    11 { [] return "stream_control"; }
    12 { [] return "stream_source"; }
    13 { [] return "fault:subtraction overflow"; }
    14 { [] return "fault:addition overflow"; }
    15 { [] return "fault:multiplication overflow"; }
    16 { [] return "fault:invalid division"; }
    17 { [] return "fault:invalid remainder"; }
    18 { [] return "fault:call depth"; }
    19 { [] return "fault:buffer bounds"; }
    20 { [] return "fault:argument-range"; }
    21 { [] return "fault:string-length"; }
    22 { [] return "fault:precondition"; }
    23 { [] return "fault:update-alias"; }
    24 { [] return "proof_input_error"; }
    25 { [] return "proof_input"; }
}

intent MachineFaultText(index:0..25, shared:0..1) -> string {
    uses [];
    ensures result==(index==0 ? "runtime: invalid text\n" :
        index==1 ? "runtime: buffer bounds\n" :
        index==2 ? "runtime: substring bounds\n" :
        index==3 ? "runtime: NUL in text\n" :
        index==4 ? "runtime: text capacity\n" :
        index==5 ? "runtime: integer range or syntax\n" :
        index==6 ? "runtime: invalid string literal\n" :
        index==7 ? "runtime: invalid escape\n" :
        index==8 ? "runtime: nested capture\n" :
        index==9 ? "runtime: no active capture\n" :
        index==10 ? "runtime: capture capacity\n" :
        index==11 ? "runtime: invalid text character\n" :
        index==12 ? (shared==1 ? "runtime: expected text up to 2 MiB without NUL\n" : "runtime: expected text up to 1 MiB without NUL\n") :
        index==13 ? "runtime: subtraction overflow\n" :
        index==14 ? "runtime: addition overflow\n" :
        index==15 ? "runtime: multiplication overflow\n" :
        index==16 ? "runtime: invalid division\n" :
        index==17 ? "runtime: invalid remainder\n" :
        index==18 ? "runtime: call depth\n" :
        index==19 ? "runtime: buffer bounds\n" :
        index==20 ? "runtime: argument-range\n" :
        index==21 ? "runtime: string-length\n" :
        index==22 ? "runtime: precondition\n" :
        index==23 ? "runtime: update-alias\n" :
        index==24 ? "cannot read incremental requests\n" :
        "expected a complete incremental request line (up to 4096 bytes)\n");
}
match mFaultText implements MachineFaultText {
    [index]
    0 { [] return "runtime: invalid text\n"; }
    1 { [] return "runtime: buffer bounds\n"; }
    2 { [] return "runtime: substring bounds\n"; }
    3 { [] return "runtime: NUL in text\n"; }
    4 { [] return "runtime: text capacity\n"; }
    5 { [] return "runtime: integer range or syntax\n"; }
    6 { [] return "runtime: invalid string literal\n"; }
    7 { [] return "runtime: invalid escape\n"; }
    8 { [] return "runtime: nested capture\n"; }
    9 { [] return "runtime: no active capture\n"; }
    10 { [] return "runtime: capture capacity\n"; }
    11 { [] return "runtime: invalid text character\n"; }
    12 { [shared] return (shared==1 ? "runtime: expected text up to 2 MiB without NUL\n" : "runtime: expected text up to 1 MiB without NUL\n"); }
    13 { [] return "runtime: subtraction overflow\n"; }
    14 { [] return "runtime: addition overflow\n"; }
    15 { [] return "runtime: multiplication overflow\n"; }
    16 { [] return "runtime: invalid division\n"; }
    17 { [] return "runtime: invalid remainder\n"; }
    18 { [] return "runtime: call depth\n"; }
    19 { [] return "runtime: buffer bounds\n"; }
    20 { [] return "runtime: argument-range\n"; }
    21 { [] return "runtime: string-length\n"; }
    22 { [] return "runtime: precondition\n"; }
    23 { [] return "runtime: update-alias\n"; }
    24 { [] return "cannot read incremental requests\n"; }
    25 { [] return "expected a complete incremental request line (up to 4096 bytes)\n"; }
}

// The frame caches the most recent pointer at RBP-520 and its length at
// RBP-528. Only this invocation may use those slots. Invalidate a borrowed
// pointer before entering a guard or measuring a reused scratch address.
intent MachineForgetText() -> string {
    uses [];
    ensures result=="48c785f8fdffff00000000";
}
fn mForgetText implements MachineForgetText {
    return [] = "48c785f8fdffff00000000";
}

// Bind all five entries together. Include the five bytes for the external
// failure jump in the capacity check. "!" cannot be decoded by mRaw.
// All five cells are nonnegative and their sum fits in a signed word.
// A zero sum therefore means that every entry is still unbound.
intent MachineStrings<i64>(compareSlot[1]:0..8589934591, copySlot[1]:0..8589934591,
        joinSlot[1]:0..8589934591, spanSlot[1]:0..8589934591, lenSlot[1]:0..8589934591,
        pos[1]:0..8388608, bias[1]:0..7168) -> string {
    uses [MachineBindCode,MachineRel8];
    updates compareSlot[0]=compareSlot[0]+copySlot[0]+joinSlot[0]+spanSlot[0]+lenSlot[0]!=0 || pos[0]+207>8388608 ?
        compareSlot[0] : 4*(pos[0]+bias[0])+1;
    updates copySlot[0]=compareSlot[0]+copySlot[0]+joinSlot[0]+spanSlot[0]+lenSlot[0]!=0 || pos[0]+207>8388608 ?
        copySlot[0] : 4*(pos[0]+bias[0]+32)+1;
    updates joinSlot[0]=compareSlot[0]+copySlot[0]+joinSlot[0]+spanSlot[0]+lenSlot[0]!=0 || pos[0]+207>8388608 ?
        joinSlot[0] : 4*(pos[0]+bias[0]+39)+1;
    updates spanSlot[0]=compareSlot[0]+copySlot[0]+joinSlot[0]+spanSlot[0]+lenSlot[0]!=0 || pos[0]+207>8388608 ?
        spanSlot[0] : 4*(pos[0]+bias[0]+91)+1;
    updates lenSlot[0]=compareSlot[0]+copySlot[0]+joinSlot[0]+spanSlot[0]+lenSlot[0]!=0 || pos[0]+207>8388608 ?
        lenSlot[0] : 4*(pos[0]+bias[0]+152)+1;
    ensures result==(compareSlot[0]+copySlot[0]+joinSlot[0]+spanSlot[0]+lenSlot[0]!=0 || pos[0]+207>8388608 ?
        "!" : "4889c60fb6060fb6114829d0750d4885d2740848ffc648ffc1ebe84885c0c300488d0df8ffffff4889c64989f84989c9e8630000004889c24c89c8e85800000089d101c281fa00100000777e4c89c7f3a44c89ce8d4801f3a4eb2b4989f84989c94889c24889f0e82c0000004939c177594c89c74c89c94829d1724e4801d689caf3a4c607004c89c0488995f0fdffff488985f8fdffffc3483b85f8fdffff7508488b85f0fdffffc3488985f8fdffff4889c7b90110000031c0f2ae750cb41029c8488985f0fdffffc3");
}
proc mStrings implements MachineStrings {
    [compareSlot,copySlot,joinSlot,spanSlot,lenSlot,pos] if (compareSlot[0]+copySlot[0]+joinSlot[0]+spanSlot[0]+lenSlot[0]!=0 || pos[0]>8388401) {
        [compareSlot] compareSlot[0]=compareSlot[0];
        [copySlot] copySlot[0]=copySlot[0];
        [joinSlot] joinSlot[0]=joinSlot[0];
        [spanSlot] spanSlot[0]=spanSlot[0];
        [lenSlot] lenSlot[0]=lenSlot[0];
        [] return "!";
    }

    // The NUL between compare and copy is the right operand for copy.
    // All three CALLs go forward to length. Only bad is external.
    [] var digits: string="0123456789abcdef";
    [] var compareHead: string="4889c6";
    [] var difference: string="0fb6060fb6114829d075";
    [] var terminator: string="4885d274";
    [] var iterateCode: string="48ffc648ffc1eb";
    [] var compareEnd: string="4885c0c3";
    [compareHead] var again=#compareHead/2;
    [again,difference] var ifDifferent=again+#difference/2+1;
    [ifDifferent,terminator] var ifEnd=ifDifferent+#terminator/2+1;
    [ifEnd,iterateCode] var done=ifEnd+#iterateCode/2+1;
    [done,compareEnd] var empty=done+#compareEnd/2;
    [compareHead,difference,mRel8,ifDifferent,done,digits,terminator,ifEnd,iterateCode,again,compareEnd]
        var compareCode: string=compareHead+difference+mRel8(done-ifDifferent,digits)+
            terminator+mRel8(done-ifEnd,digits)+iterateCode+mRel8(again-done,digits)+compareEnd+"00";

    [] var copyHead: string="488d0d";
    [] var left: string="4889c64989f84989c9e8";
    [] var right: string="4889c24c89c8e8";
    // Both lengths are at most 4096. Their sum fits in EDX.
    [] var limit: string="89d101c281fa0010000077";
    [] var concatenate: string="4c89c7f3a44c89ce8d4801f3a4eb";
    [empty,copyHead] var joinAt=empty+1+#copyHead/2+4;
    [joinAt,left] var first=joinAt+#left/2+4;
    [first,right] var second=first+#right/2+4;
    [second,limit] var tooLong=second+#limit/2+1;
    [tooLong,concatenate] var spanAt=tooLong+#concatenate/2+1;

    // Check end <= length and start <= end at full register width.
    // Only then is it safe to save the byte count in EDX.
    [] var loadSource: string="4989f84989c94889c24889f0e8";
    [] var endCheck: string="4939c177";
    [] var distance: string="4c89c74c89c94829d172";
    [] var copyBytes: string="4801d689caf3a4c60700";
    [] var storeResult: string="4c89c0488995f0fdffff488985f8fdffffc3";
    [spanAt,loadSource] var third=spanAt+#loadSource/2+4;
    [third,endCheck] var pastEnd=third+#endCheck/2+1;
    [pastEnd,distance] var reversed=pastEnd+#distance/2+1;
    [reversed,copyBytes] var publishAt=reversed+#copyBytes/2;
    [publishAt,storeResult] var lengthAt=publishAt+#storeResult/2;

    // The scan includes the NUL. SCASB leaves EAX zero, so MOV AH,16
    // gives 4096. Subtract the remaining ECX to recover the length.
    [] var checkCache: string="483b85f8fdffff75";
    [] var hit: string="488b85f0fdffffc3";
    [] var scanBytes: string="488985f8fdffff4889c7b90110000031c0f2ae75";
    [] var measured: string="b41029c8488985f0fdffffc3";
    [lengthAt,checkCache] var miss=lengthAt+#checkCache/2+1;
    [miss,hit] var scanAt=miss+#hit/2;
    [scanAt,scanBytes] var missing=scanAt+#scanBytes/2+1;
    [missing,measured] var failure=missing+#measured/2;

    [empty,joinAt,first,second,third,lengthAt] assert
        empty<joinAt && first<lengthAt && second<lengthAt && third<lengthAt;
    [copyHead,mRel8,joinAt,empty,digits,left,first,lengthAt,right,second,limit,tooLong,failure,concatenate,spanAt,publishAt]
        var joinCode: string=copyHead+mRel8(empty-joinAt,digits)+"ffffff"+
            left+mRel8(lengthAt-first,digits)+"000000"+right+mRel8(lengthAt-second,digits)+"000000"+
            limit+mRel8(failure-tooLong,digits)+concatenate+mRel8(publishAt-spanAt,digits);
    [loadSource,mRel8,third,lengthAt,digits,endCheck,pastEnd,failure,distance,reversed,copyBytes,storeResult]
        var spanCode: string=loadSource+mRel8(lengthAt-third,digits)+"000000"+
            endCheck+mRel8(failure-pastEnd,digits)+distance+mRel8(failure-reversed,digits)+copyBytes+storeResult;
    [checkCache,mRel8,miss,scanAt,digits,hit,scanBytes,missing,failure,measured]
        var lengthCode: string=checkCache+mRel8(scanAt-miss,digits)+hit+scanBytes+mRel8(failure-missing,digits)+measured;
    [compareCode,empty,joinAt,joinCode,spanAt,spanCode,lengthAt,lengthCode,failure] assert
        #compareCode==2*(empty+1) && joinAt==empty+8 && #compareCode+#joinCode==2*spanAt &&
        #spanCode==2*(lengthAt-spanAt) && #lengthCode==2*(failure-lengthAt);
    [failure] assert failure+5==207;
    [mBindCode,compareSlot,pos,bias] var cmpStatus=mBindCode(compareSlot,pos[0],bias[0]);
    [mBindCode,copySlot,pos,bias,empty] var copyStatus=mBindCode(copySlot,pos[0]+empty+1,bias[0]);
    [mBindCode,joinSlot,pos,bias,joinAt] var joinStatus=mBindCode(joinSlot,pos[0]+joinAt,bias[0]);
    [mBindCode,spanSlot,pos,bias,spanAt] var spanStatus=mBindCode(spanSlot,pos[0]+spanAt,bias[0]);
    [mBindCode,lenSlot,pos,bias,lengthAt] var lengthStatus=mBindCode(lenSlot,pos[0]+lengthAt,bias[0]);
    [cmpStatus,copyStatus,joinStatus,spanStatus,lengthStatus] assert
        cmpStatus==0 && copyStatus==0 && joinStatus==0 && spanStatus==0 && lengthStatus==0;
    [compareCode,joinCode,spanCode,lengthCode] return compareCode+joinCode+spanCode+lengthCode;
}

// A separator precedes a numeric update without disturbing RAX.
// A string starts in a fresh window. Save the output cursor in RDX
// and the source in RSI, both preserved by length. Forget any old
// entry before measuring a returned line or reused scratch address.
intent MachineOutputSetup(window:0..65536) -> string {
    uses [MachineForgetText];
    requires window==0 || window>=4096;
    ensures result==(window==0 ? "c60720 48ffc7" : "48c785f8fdffff00000000 4889fa 4889c6");
}
proc mOutputSetup implements MachineOutputSetup {
    [window] if (window==0) { [] return "c60720 48ffc7"; }
    [window] assert window>=4096;
    [mForgetText] return mForgetText()+" 4889fa 4889c6";
}

// Only a successful bounded scan reaches this copy. Restore RDI,
// take the count from RAX, and leave the terminator out of stdout.
intent MachineOutputCopy() -> string {
    uses [];
    ensures result=="4889d7 4889c1 f3a4";
}
fn mOutputCopy implements MachineOutputCopy {
    return [] = "4889d7 4889c1 f3a4";
}

// CMP AL,byte then JNE rel32. Bundle the test with the branch.
// Only the address of the next probe remains for the linker.
intent MachineEscapeProbe<i64>(step:0..4) -> 4294967296..8589934591 {
    uses [MachineBranch];
    ensures result==(((256+133)*256+15)*256+
        (step==0 ? 13 : step==1 ? 10 : step==2 ? 9 : step==3 ? 34 : 92))*256+60;
}
proc mEscapeProbe implements MachineEscapeProbe {
    [step] var ch = step==0 ? 13 : step==1 ? 10 : step==2 ? 9 : step==3 ? 34 : 92;
    [mBranch,ch] return (mBranch(5)*256+ch)*256+60;
}

intent MachineEscapeText(step:0..4) -> string {
    uses [];
    ensures #result==2 && result==(step==0 ? "\\r" : step==1 ? "\\n" : step==2 ? "\\t" :
        step==3 ? "\\\"" : "\\\\");
}
proc mEscapeText implements MachineEscapeText {
    [step] if (step==0) { [] return "\\r"; }
    [step] if (step==1) { [] return "\\n"; }
    [step] if (step==2) { [] return "\\t"; }
    [step] return step==3 ? "\\\"" : "\\\\";
}

// The command already holds its status in RCX (Windows) or RDI
// (Linux). A raw program supplies RAX. Windows needs an aligned frame
// and shadow space before ExitProcess. Linux exits via syscall 60.
intent MachineOsExit(windows:0..1,fromAccumulator:0..1) -> string {
    uses [];
    ensures result==(windows==1 ?
        (fromAccumulator==1 ? "4889c1 4883e4f0 4883ec20" : "4883e4f0 4883ec20") :
        (fromAccumulator==1 ? "4889c7 48c7c03c000000 0f05" : "48c7c03c000000 0f05"));
}
fn mOsExit implements MachineOsExit {
    return [windows,fromAccumulator] = (fromAccumulator==0 ? "" : windows==1 ? "4889c1 " : "4889c7 ")+
        (windows==1 ? "4883e4f0 4883ec20" : "48c7c03c000000 0f05");
}

// sys_read returns R14. The argument converter returns the start of
// the destination, kept in RDI on Windows and RDX on Linux.
intent MachineIoReturn(windows:0..1,readingFile:0..1) -> string {
    uses [MachineFrameCode];
    ensures result==(windows==1 ?
        (readingFile==1 ? "4c89f0 4889ec 5d c3" : "4889f8 4889ec 5d c3") :
        (readingFile==1 ? "4c89f0 c3" : "4889d0 c3"));
}
fn mIoReturn implements MachineIoReturn {
    return [readingFile,windows,mFrameCode] = (readingFile==1 ? "4c89f0 " : windows==1 ? "4889f8 " : "4889d0 ")+
        mFrameCode(windows,1);
}

// WideCharToMultiByte with a UTF-8 destination (65001), invalid
// UTF-16 rejected (128) and room for 4096 bytes plus the terminator.
intent MachineWideArgs() -> string {
    uses [MachineFrameCode];
    ensures result=="55 4889e5 4883e4f0 4883ec40 4889c7 b9e9fd0000 ba80000000 4989f0 49c7c1ffffffff 4889442420 c744242801100000 31c0 4889442430 4889442438";
}
fn mWideArgs implements MachineWideArgs {
    return [mFrameCode] = mFrameCode(1,0)+" 4889c7 b9e9fd0000 ba80000000 4989f0 49c7c1ffffffff"+
        " 4889442420 c744242801100000 31c0 4889442430 4889442438";
}

// The local branches of the signed decimal writer never leave this
// block. Their rel32 displacements skip NEG, repeat one digit, and
// skip the minus sign. The capacity check still targets the host's
// external error label. All lengths below count pairs of hex digits.
intent MachineDecimalCode() -> string {
    uses [];
    ensures result=="4889e64883ec184989c0b90a0000004885c00f890300000048f7d8"+
        "31d248f7f180c23048ffce88164885c00f85eaffffff"+
        "4d85c00f890600000048ffcec6062d488d4c24184829f14c89fa4829fa4839d1";
}
proc mDecimalCode implements MachineDecimalCode {
    [] var negate: string="48f7d8";
    [] var digitLoop: string="31d248f7f180c23048ffce88164885c0";
    [] var minus: string="48ffcec6062d";
    [negate,digitLoop,minus] assert #negate==3*2 && #digitLoop+6*2==22*2 && #minus==6*2;
    [negate,digitLoop,minus] return "4889e64883ec184989c0b90a000000"+
        "4885c00f8903000000"+negate+digitLoop+"0f85eaffffff"+
        "4d85c00f8906000000"+minus+"488d4c24184829f14c89fa4829fa4839d1";
}

// The position-independent binary64 routines have no external fixups.
// Reserve the complete span before binding either entry. "!" cannot
// start a hex packet, so mRaw rejects a failure before writing any byte.
// The optional tools/real_io.sh audit compares the compiled result and
// both offsets with the reviewed assembly in real_io.s.
intent MachineRealText<i64>(reader[1]:0..8589934591, writer[1]:0..8589934591,
        pos[1]:0..8388608, bias[1]:0..7168) -> string {
    uses [MachineBindCode];
    updates reader[0]=reader[0]!=0 || writer[0]!=0 || pos[0]+1509>8388608 ?
        reader[0] : 4*(pos[0]+bias[0]+570)+1;
    updates writer[0]=reader[0]!=0 || writer[0]!=0 || pos[0]+1509>8388608 ?
        writer[0] : 4*(pos[0]+bias[0]+895)+1;
    ensures result==(reader[0]!=0 || writer[0]!=0 || pos[0]+1509>8388608 ? "!" :
        "bb0100000085c9740b488d1c9b4801dbffc975f5c34183f90274070fb60e48ffc6c30fb70e4883c602c35357554881ecc00000004889e54989c04989c931c04889e7b918000000fcf348ab4531d24531db4981f9360100000f8f720100004981f9a7feffff0f8c6e0100004d85c978474c8945004d85c90f84840000004c89c94883f9137605b9130000004929c9e86dffffff31f631ff488b44fd0048f7e34801f04883d200488944fd004889d6ffc783ff1872e2ebbd4c8985a000000041bb0005000049f7d94d85c974354c89c94883f9137605b9130000004929c9e81effffff31d2bf18000000ffcf488b44fd0048f7f3488944fd0085ff75ed4909d2ebc6bf1700000048837cfd00007509ffcf79f4e9c2000000488b44fd0031d285ff7405488b54fdf8480fbdc889fec1e60601ce4429de4989d083f13f480fa5d049d3e04d09c283ef0278094c0b54fd00ffcf79f781feff0300007f75b90b00000081fe02fcffff7d11b90dfcffff29f183f9407765be02fcffff4889c24531c083f940740e4989c049d3e8f7d983c14048d3e248b800000000000000804839c27210770b4d85d2750641f6c001740349ffc04863c64805fe03000048c1e0344c01c048ba000000000000f07f4839d0720b48c7c0ffffffffeb0231c04881c4c00000005d5f5bc34489f1ffc9e810feffff488d2c9b4801ed4839eb73294889d84801e848d1e8504c89e94c29f148ffc1e816feffff5a4c39e07306488d5a01ebd74889d5ebd24889d84c89e94c29f148ffc1e8f4fdffff4c39e0c353574189d14531c031ff31db4531d2e8c7fdffff83f92074f68d41f783f80476ee83f92b740983f92d75094183ca01e8a7fdffff8d41d083f809772b4183ca0283ff1273114f8d04804e8d04404d85c0740effc7eb0a85c00f85e3000000ffc3e876fdffffebcd41f7c2020000000f84cd00000083f92e7540e85dfdffff8d41d083f8090f87b70000008d41d083f809772783ff1273134f8d04804e8d0440ffcb4d85c0740cffc7eb0885c00f858f000000e824fdffffebd189c883c82083f865754ae813fdffff4531db83f92b740883f92d750841ffc3e8fefcffff8d41d083f809775c31d28d41d083f809771581fa8096980073068d14928d1450e8d9fcffffebe34585db7402f7da01d385c9753031c04d85c074264c89c04863cb4152e8cbfcffff415a4885c074154883f8ff740f41f7c201000000740348f7d8f8eb01f95f5bc3535541544155415641574883ec584989c44989e74d85e4751041c707302e30004983c703e90d020000790a49f7dc41c6072d49ffc74c89e048c1e8342dff03000069c0d1040000c1f80c4c63e8b8010000004c89e9e851fcffff4c39e0760549ffcdebe9b801000000498d4d01e839fcffff4c39e0770549ffc5ebe848c74424280100000048c744243011000000488b442428483b4424307324480344243048d1e84989c6e8bdfdffff75074c89742430ebdb498d46014889442428ebd04c8b742428e89ffdffff48895c24384489f1e8acfbffff488d6bff488b5c24384839eb732c4889d84801e848ffc048d1e8504c89e94c29f148ffc1e8adfbffff5a4c39e077054889d3ebd5488d6affebcf48035c243848d1eb4889d84489f1be0a00000031d248f7f680c23088540c3fffc975f0488d7424404983fd0f7f744983fdfb7c6e4d85ed784631c9b0304439f173038a040e41880749ffc7ffc14c39e97ee941c6072e49ffc74439f1720c41c6073049ffc7e9bd0000008a040e41880749ffc7ffc14439f172f0e9a80000006641c707302e4983c7024c89e948f7d185c9740b41c6073049ffc7ffc9ebf131c9ebc88a0641880741c647012e4983c702b9010000004183fe01770941c6073049ffc7eb108a040e41880749ffc7ffc14439f172f041c6076549ffc74c89e84885c0790a48f7d841c6072d49ffc783f8647215b96400000031d2f7f1043041880749ffc789d0eb0583f80a7213b90a00000031d2f7f1043041880749ffc789d0043041880749ffc74c89f94829e14c8b7c24584c89fa4829fa4839d177094889e6fcf3a4f8eb01f9488d642458415f415e415d415c5d5bc3");
}
proc mRealText implements MachineRealText {
    [reader,writer,pos] if (reader[0]!=0 || writer[0]!=0 || pos[0]>8387099) {
        [reader] reader[0]=reader[0];
        [writer] writer[0]=writer[0];
        [] return "!";
    }
    [] var common: string="bb0100000085c9740b488d1c9b4801dbffc975f5c34183f90274070fb60e48ffc6c30fb70e4883c602c35357554881ecc00000004889e54989c04989c931c04889e7b918000000fcf348ab4531d24531db4981f9360100000f8f720100004981f9a7feffff0f8c6e0100004d85c978474c8945004d85c90f84840000004c89c94883f9137605b9130000004929c9e86dffffff31f631ff488b44fd0048f7e34801f04883d200488944fd004889d6ffc783ff1872e2ebbd4c8985a000000041bb0005000049f7d94d85c974354c89c94883f9137605b9130000004929c9e81effffff31d2bf18000000ffcf488b44fd0048f7f3488944fd0085ff75ed4909d2ebc6bf1700000048837cfd00007509ffcf79f4e9c2000000488b44fd0031d285ff7405488b54fdf8480fbdc889fec1e60601ce4429de4989d083f13f480fa5d049d3e04d09c283ef0278094c0b54fd00ffcf79f781feff0300007f75b90b00000081fe02fcffff7d11b90dfcffff29f183f9407765be02fcffff4889c24531c083f940740e4989c049d3e8f7d983c14048d3e248b800000000000000804839c27210770b4d85d2750641f6c001740349ffc04863c64805fe03000048c1e0344c01c048ba000000000000f07f4839d0720b48c7c0ffffffffeb0231c04881c4c00000005d5f5bc34489f1ffc9e810feffff488d2c9b4801ed4839eb73294889d84801e848d1e8504c89e94c29f148ffc1e816feffff5a4c39e07306488d5a01ebd74889d5ebd24889d84c89e94c29f148ffc1e8f4fdffff4c39e0c3";
    [] var parseCode: string="53574189d14531c031ff31db4531d2e8c7fdffff83f92074f68d41f783f80476ee83f92b740983f92d75094183ca01e8a7fdffff8d41d083f809772b4183ca0283ff1273114f8d04804e8d04404d85c0740effc7eb0a85c00f85e3000000ffc3e876fdffffebcd41f7c2020000000f84cd00000083f92e7540e85dfdffff8d41d083f8090f87b70000008d41d083f809772783ff1273134f8d04804e8d0440ffcb4d85c0740cffc7eb0885c00f858f000000e824fdffffebd189c883c82083f865754ae813fdffff4531db83f92b740883f92d750841ffc3e8fefcffff8d41d083f809775c31d28d41d083f809771581fa8096980073068d14928d1450e8d9fcffffebe34585db7402f7da01d385c9753031c04d85c074264c89c04863cb4152e8cbfcffff415a4885c074154883f8ff740f41f7c201000000740348f7d8f8eb01f95f5bc3";
    [] var printCode: string="535541544155415641574883ec584989c44989e74d85e4751041c707302e30004983c703e90d020000790a49f7dc41c6072d49ffc74c89e048c1e8342dff03000069c0d1040000c1f80c4c63e8b8010000004c89e9e851fcffff4c39e0760549ffcdebe9b801000000498d4d01e839fcffff4c39e0770549ffc5ebe848c74424280100000048c744243011000000488b442428483b4424307324480344243048d1e84989c6e8bdfdffff75074c89742430ebdb498d46014889442428ebd04c8b742428e89ffdffff48895c24384489f1e8acfbffff488d6bff488b5c24384839eb732c4889d84801e848ffc048d1e8504c89e94c29f148ffc1e8adfbffff5a4c39e077054889d3ebd5488d6affebcf48035c243848d1eb4889d84489f1be0a00000031d248f7f680c23088540c3fffc975f0488d7424404983fd0f7f744983fdfb7c6e4d85ed784631c9b0304439f173038a040e41880749ffc7ffc14c39e97ee941c6072e49ffc74439f1720c41c6073049ffc7e9bd0000008a040e41880749ffc7ffc14439f172f0e9a80000006641c707302e4983c7024c89e948f7d185c9740b41c6073049ffc7ffc9ebf131c9ebc88a0641880741c647012e4983c702b9010000004183fe01770941c6073049ffc7eb108a040e41880749ffc7ffc14439f172f041c6076549ffc74c89e84885c0790a48f7d841c6072d49ffc783f8647215b96400000031d2f7f1043041880749ffc789d0eb0583f80a7213b90a00000031d2f7f1043041880749ffc789d0043041880749ffc74c89f94829e14c8b7c24584c89fa4829fa4839d177094889e6fcf3a4f8eb01f9488d642458415f415e415d415c5d5bc3";
    [common,parseCode,printCode] assert #common==2*570 && #common+#parseCode==2*895 &&
        #common+#parseCode+#printCode==2*1509;
    [mBindCode,reader,pos,bias,common] var readerStatus=mBindCode(reader,pos[0]+#common/2,bias[0]);
    [mBindCode,writer,pos,bias,common,parseCode] var writerStatus=mBindCode(writer,pos[0]+(#common+#parseCode)/2,bias[0]);
    [readerStatus,writerStatus] assert readerStatus==0 && writerStatus==0;
    [common,parseCode,printCode] return common+parseCode+printCode;
}

// RCX holds the cell count. The system gets 8*cells+8 bytes so even
// an empty array has storage. A failed try returns zero. A failed alloc or
// release writes to stderr and jumps to the program's failure exit.
// Reserve the five final JMP bytes and all bindings before committing.
intent MachineHeap<i64>(allocSlot[1]:0..8589934591, trySlot[1]:0..8589934591,
        freeSlot[1]:0..8589934591, pos[1]:0..8388608, windows:0..1) -> string {
    uses [MachineBindCode,MachineRel8];
    updates allocSlot[0]=allocSlot[0]+trySlot[0]+freeSlot[0]!=0 || pos[0]<4096-3072*windows || pos[0]+166+30*windows>8388608 ?
        allocSlot[0] : 4*(pos[0]+7168*windows)+1;
    updates trySlot[0]=allocSlot[0]+trySlot[0]+freeSlot[0]!=0 || pos[0]<4096-3072*windows || pos[0]+166+30*windows>8388608 ?
        trySlot[0] : 4*(pos[0]+7168*windows+11)+1;
    updates freeSlot[0]=allocSlot[0]+trySlot[0]+freeSlot[0]!=0 || pos[0]<4096-3072*windows || pos[0]+166+30*windows>8388608 ?
        freeSlot[0] : 4*(pos[0]+7168*windows+(windows==1 ? 90 : 100))+1;
    ensures result==(allocSlot[0]+trySlot[0]+freeSlot[0]!=0 || pos[0]<4096-3072*windows || pos[0]+166+30*windows>8388608 ?
        "!" : windows==1 ?
        "e8060000004885c0747ec34150415141524153554889e54883e4f04883ec20488d14cd0800000031c941b8003000006a044159000000000000c9415b415a41594158c372756e74696d653a206f7574206f66206d656d6f72790a4885c074e34150415141524153554889e54883e4f04883ec204889c131d241b80080000000000000000085c075b14883e4f04883ec40b9f4ffffff0000000000004889c1488d159effffff41b8170000004c8d4c242848c744242000000000000000000000" :
        "e8060000004885c0747fc356574150415141524153488d34cd0800000031ffba0300000041ba220000004983c8ff4531c9b8090000000f05483d00f0ffff760231c0415b415a415941585f5ec372756e74696d653a206f7574206f66206d656d6f72790a4885c074e3565741534889c7488d34cd08000000b80b0000000f054885c07505415b5f5ec3b801000000bf02000000488d35b3ffffffba170000000f05");
}
proc mHeap implements MachineHeap {
    [allocSlot,trySlot,freeSlot,pos,windows] if (allocSlot[0]+trySlot[0]+freeSlot[0]!=0 ||
            pos[0]<4096-3072*windows || pos[0]>8388442-30*windows) {
        [allocSlot] allocSlot[0]=allocSlot[0];
        [trySlot] trySlot[0]=trySlot[0];
        [freeSlot] freeSlot[0]=freeSlot[0];
        [] return "!";
    }
    [] var digits: string="0123456789abcdef";
    // The CALL skips TEST, JZ and RET. Error text is read-only and
    // cannot be reached by fallthrough. The null free goes to RET.
    [] var callTry: string="e8060000004885c074";
    [] var message: string="72756e74696d653a206f7574206f66206d656d6f72790a";
    [callTry] var afterTest=#callTry/2+1;
    [afterTest] var tryAt=afterTest+1;
    [tryAt,message] assert tryAt==5+6 && #message==2*23;
    [] var skipNull: string="4885c074";
    [] var frame: string="4150415141524153554889e54883e4f04883ec20";
    // Windows reserves six bytes per indirect call. The free path
    // shares the LEAVE and saved-register pops with VirtualAlloc.
    // Linux keeps mmap errors in [-4095,-1] out of the success path.
    [windows,frame] var acquire: string=windows==1 ?
        frame+"488d14cd0800000031c941b8003000006a044159"+"000000000000" :
        "56574150415141524153488d34cd0800000031ffba0300000041ba220000004983c8ff4531c9b8090000000f05483d00f0ffff760231c0";
    [windows] var restoreCode: string=windows==1 ? "c9415b415a41594158" : "415b415a415941585f5e";
    [tryAt,acquire] var restoreAt=tryAt+#acquire/2;
    [restoreAt,restoreCode] var done=restoreAt+#restoreCode/2;
    [done] var messageAt=done+1;
    [messageAt,message] var freeAt=messageAt+#message/2;
    [freeAt,windows] assert freeAt==100-10*windows;
    [freeAt,skipNull] var afterNull=freeAt+#skipNull/2+1;
    [windows,frame] var releaseCode: string=windows==1 ?
        frame+"4889c131d241b800800000"+"000000000000"+"85c075" :
        "565741534889c7488d34cd08000000b80b0000000f054885c075";
    [afterNull,releaseCode] var afterFree=afterNull+#releaseCode/2+1;
    [windows] var success: string=windows==1 ? "" : "415b5f5ec3";
    [afterFree,success] var failure=afterFree+#success/2;
    [windows] var report: string=windows==1 ? "4883e4f04883ec40b9f4ffffff"+"000000000000"+"4889c1488d15" :
        "b801000000bf02000000488d35";
    [failure,report] var afterLea=failure+#report/2+4;
    [windows] var writeCode: string=windows==1 ?
        "41b8170000004c8d4c242848c744242000000000"+"000000000000" : "ba170000000f05";
    [afterLea,writeCode,windows,messageAt] assert
        afterLea+#writeCode/2+5==166+30*windows && messageAt<afterLea;
    [windows] if (windows==1) {
        [restoreAt,afterFree,failure,afterLea] assert restoreAt-6==51 && afterFree-10==126 &&
            failure+13==149 && afterLea+20==185;
    }
    [callTry,mRel8,failure,afterTest,digits,acquire,restoreCode,message,skipNull,done,afterNull]
        var prefixCode: string=callTry+mRel8(failure-afterTest,digits)+"c3"+acquire+restoreCode+"c3"+
            message+skipNull+mRel8(done-afterNull,digits);
    [windows,restoreAt,failure] var targetAt=windows==1 ? restoreAt : failure;
    [releaseCode,mRel8,targetAt,afterFree,digits,success,report,messageAt,afterLea,writeCode]
        var suffixCode: string=releaseCode+mRel8(targetAt-afterFree,digits)+success+
            report+mRel8(messageAt-afterLea,digits)+"ffffff"+writeCode;
    [prefixCode,suffixCode,windows] assert #prefixCode+#suffixCode==2*(161+30*windows);
    [windows] var bias=7168*windows;
    [mBindCode,allocSlot,pos,bias] var allocStatus=mBindCode(allocSlot,pos[0],bias);
    [mBindCode,trySlot,pos,tryAt,bias] var tryStatus=mBindCode(trySlot,pos[0]+tryAt,bias);
    [mBindCode,freeSlot,pos,freeAt,bias] var freeStatus=mBindCode(freeSlot,pos[0]+freeAt,bias);
    [allocStatus,tryStatus,freeStatus] assert allocStatus==0 && tryStatus==0 && freeStatus==0;
    [prefixCode,suffixCode] return prefixCode+suffixCode;
}

// Linux emits empty packets until step 8. PE locates both imports
// relative to each CALL, including when a module precedes the entry.
// A null argv skips LEA and the count load, leaving zero in RAX.
// Restore RSP before subtracting the nonzero prefix and testing JB.
intent MachineConsoleStart<i64>(step:0..10, windows:0..1, events:0..1,
        position:0..8388608, expectedArgs:1..8196) -> 0..144115188075855871 {
    uses [MachineApiCall,MachineRegisters];
    ensures result==(position<4096-3072*windows || position+13>8388608 ? 0 :
        step>=10 ? 32473417+(4294967295+expectedArgs)*16777216 :
        windows==0 ? (step<8 ? 1 : step<9 ? 1255146212604 : 1168841674060) :
        step==0 ? 2134137587964 : step==1 ? 5115773768 :
        step==2 ? (8589934592+4096+8*3-(position+7168+6))*65536+5631 :
        step==3 ? 29460808 : step==4 ? 1237560102216 :
        step==5 ? (8589934592+4096+8*(10+events)-(position+7168+6))*65536+5631 :
        step==6 ? 1135830140232 : step==7 ? 4435512652 : step==8 ? 4834215051 : 128222061847151432);
}
proc mConsoleStart implements MachineConsoleStart {
    // Keep space for at least SUB R15,imm32 and the near JB.
    [position,windows] if (position<4096-3072*windows || position+13>8388608) { [] return 0; }
    [step] if (step>=10) {
        [mRR,expectedArgs] return mRR(129,15,5)+(4294967295+expectedArgs)*16777216;
    }
    [windows] if (windows==0) {
        [step] if (step<8) { [] return 1; }
        [step] return step<9 ? 1255146212604 : 1168841674060; // CLD, argc, argv+8
    }
    [step] if (step==0) { [] return 2134137587964; } // CLD, align RSP
    [step] if (step==1) { [] return 5115773768; } // Reserve 48 bytes
    [step] if (step==2) { [mApiCall,position] return mApiCall(3,position); }
    [step] if (step==3) { [mRR] return mRR(137,1,0); } // MOV RCX,RAX
    [step] if (step==4) { [] return 1237560102216; } // LEA RDX,[RSP+32]
    [step] if (step==5) { [mApiCall,events,position] return mApiCall(10+events,position); }
    [step] if (step==6) {
        // TEST RAX,RAX then JZ over the two four-byte packets.
        [mRR] return mRR(133,0,0)+((256+4+4)*256+116-1)*16777216;
    }
    [step] if (step==7) { [] return 4435512652; } // LEA R12,[RAX+8]
    [step] if (step==8) { [] return 4834215051; } // MOV EAX,[RSP+32]
    [] return 128222061847151432; // ADD RSP,48 then MOV R15,RAX
    proof { split step at 5; }
}

// Map transfer mode to the target error label.
intent MachineTransferFault(mode:0..2) -> string {
    uses [];
    ensures result==(mode==1 ? "sys_file_error" : mode==2 ? "file_write_failed" : "bad");
}
fn mTransferFault implements MachineTransferFault {
    return [mode] = mode==1 ? "sys_file_error" : mode==2 ? "file_write_failed" : "bad";
}

// Synchronous read/write preamble. Linux encodes the EINTR retry loop
// inline with a short JE displacement.
intent MachineTransferCode(windows:0..1, mode:0..2) -> string {
    uses [MachineRel8];
    ensures result==(windows==1 ? "4889d94889f24989f84c8d4c242848c744242000000000" :
        mode==1 ? "4889fa4889dfb8000000000f054883f8fc74f34889d74885c0" :
        "4889fa4889dfb8010000000f054883f8fc74f34889d74885c0");
}
proc mTransferCode implements MachineTransferCode {
    [windows] if (windows==1) {
        [] return "4889d94889f24989f84c8d4c242848c744242000000000";
    }
    [] var setup: string="4889fa4889df";
    [setup] var retry=#setup/2;
    [mode] var transferBody: string=(mode==1 ? "b800000000" : "b801000000")+"0f054883f8fc74";
    [retry,transferBody] var afterRetry=retry+#transferBody/2+1;
    [setup,transferBody,mRel8,retry,afterRetry] return setup+transferBody+mRel8(retry-afterRetry,"0123456789abcdef")+"4889d74885c0";
}

// Linux open(path, O_RDONLY) with EINTR retry loop.
intent MachineLinuxOpen() -> string {
    uses [MachineRel8];
    ensures result=="4c89e731f6b8020000000f054883f8fc74f3";
}
proc mLinuxOpen implements MachineLinuxOpen {
    [] var setup: string="4c89e731f6";
    [setup] var openAt=#setup/2;
    [] var loop: string="b8020000000f054883f8fc74";
    [openAt,loop] var afterOpen=openAt+#loop/2+1;
    [setup,loop,mRel8,openAt,afterOpen] return setup+loop+mRel8(openAt-afterOpen,"0123456789abcdef");
}

// Scan NUL-terminated path in R12 into length RDX, then select stderr (2).
intent MachineFileErrorCode() -> string {
    uses [MachineRel8];
    ensures result=="4c89e131d2803c1100740548ffc2ebf5b802000000";
}
proc mFileErrorCode implements MachineFileErrorCode {
    [] var setup: string="4c89e131d2";
    [setup] var countAt=#setup/2;
    [] var check: string="803c110074";
    [countAt,check] var afterCheck=countAt+#check/2+1;
    [] var step: string="48ffc2eb";
    [afterCheck,step] var reportAt=afterCheck+#step/2+1;
    [setup,check,mRel8,reportAt,afterCheck,step,countAt] return setup+check+mRel8(reportAt-afterCheck,"0123456789abcdef")+step+mRel8(countAt-reportAt,"0123456789abcdef")+"b802000000";
}

// Format signed 64-bit decimal backwards into the 24-byte buffer at RDI.
intent MachineStreamDecimal() -> string {
    uses [MachineRel8];
    ensures result=="4883c7184889f941b80a0000004885c0790348f7d831d249f7f080c23048ffcf88174885c075ee4885f6790648ffcfc6072d4829f94889f8c3";
}
proc mStreamDecimal implements MachineStreamDecimal {
    [] var digits: string="0123456789abcdef";
    [] var prep: string="4883c7184889f941b80a0000004885c079";
    [prep] var afterSign=#prep/2+1;
    [] var negate: string="48f7d8";
    [afterSign,negate] var digitAt=afterSign+#negate/2;
    [] var digitBody: string="31d249f7f080c23048ffcf88174885c075";
    [digitAt,digitBody] var afterDigit=digitAt+#digitBody/2+1;
    [] var checkNeg: string="4885f679";
    [afterDigit,checkNeg] var afterNeg=afterDigit+#checkNeg/2+1;
    [] var minus: string="48ffcfc6072d";
    [afterNeg,minus] var digitsAt=afterNeg+#minus/2;
    [prep,mRel8,digitAt,afterSign,digits,negate,digitBody,afterDigit,checkNeg,digitsAt,afterNeg,minus] return prep+mRel8(digitAt-afterSign,digits)+negate+digitBody+mRel8(digitAt-afterDigit,digits)+checkNeg+mRel8(digitsAt-afterNeg,digits)+minus+"4829f94889f8c3";
}

// Advance RSI across ordinary bytes until a control byte, quote, or backslash.
intent MachineStreamScan() -> string {
    uses [MachineRel8];
    ensures result=="4889f28a063c20720d3c2274093c5c740548ffc6ebed4839d6";
}
proc mStreamScan implements MachineStreamScan {
    [] var digits: string="0123456789abcdef";
    [] var start: string="4889f2";
    [start] var scanAt=#start/2;
    [] var lowTest: string="8a063c2072";
    [scanAt,lowTest] var afterLow=scanAt+#lowTest/2+1;
    [] var quoteTest: string="3c2274";
    [afterLow,quoteTest] var afterQuote=afterLow+#quoteTest/2+1;
    [] var slash: string="3c5c74";
    [afterQuote,slash] var afterSlash=afterQuote+#slash/2+1;
    [] var step: string="48ffc6eb";
    [afterSlash,step] var escapeAt=afterSlash+#step/2+1;
    [start,lowTest,mRel8,escapeAt,afterLow,digits,quoteTest,afterQuote,slash,afterSlash,step,scanAt] return start+lowTest+mRel8(escapeAt-afterLow,digits)+quoteTest+mRel8(escapeAt-afterQuote,digits)+slash+mRel8(escapeAt-afterSlash,digits)+step+mRel8(scanAt-escapeAt,digits)+"4839d6";
}

// Fixed argument setup for Windows conversion/file APIs, Linux close(2),
// and the fixed-length stderr error message write.
intent MachineSystemCallPrep(kind:0..4) -> string {
    uses [];
    ensures result==(kind==0 ? "b9e9fd0000ba800000004d8b042449c7c1ffffffff4c897424204c897c242831c048894424304889442438" :
        kind==1 ? "b9e9fd0000ba080000004d89e049c7c1ffffffff48895c2420c744242800800000" :
        kind==2 ? "4889d9ba0000008041b8030000004531c9c744242003000000c74424288000000048c744243000000000" :
        kind==3 ? "4889dfb8030000000f054885c0" :
        "ba13000000b802000000");
}
fn mSystemCallPrep implements MachineSystemCallPrep {
    return [kind] = kind==0 ? "b9e9fd0000ba800000004d8b042449c7c1ffffffff4c897424204c897c242831c048894424304889442438" :
        kind==1 ? "b9e9fd0000ba080000004d89e049c7c1ffffffff48895c2420c744242800800000" :
        kind==2 ? "4889d9ba0000008041b8030000004531c9c744242003000000c74424288000000048c744243000000000" :
        kind==3 ? "4889dfb8030000000f054885c0" :
        "ba13000000b802000000";
}

// One synchronous transfer. RBX = file, RSI = address, RDI = remaining.
// Linux may interrupt a syscall before transferring a single byte.
intent MachineTransfer<i64>(mode: 0..2) -> 0..0 {
    uses [MachineRaw, MachineApi, MachineRip, MachineTransferCode, MachineTransferFault];
    effects [mWindows, mFlags, bufIndex, mEventPolicy, mPos, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mTransfer implements MachineTransfer {
    [mWindows] var win: 0..1 = mWindows[0];
    [mRaw, mTransferCode, win, mode] mRaw(mTransferCode(win, mode));
    [win] if (win != 0) {
        [mApi, mode] mApi(mode == 1 ? "ReadFile" : "WriteFile");
        [mRip, mTransferFault, mode] mRip("test eax je", mTransferFault(mode));
        [mRaw] return mRaw("8b442428");
    }
    [mRip, mTransferFault, mode] return mRip("js", mTransferFault(mode));
}

// sys_init is the first call on the process stack. Linux already provides
// byte strings. Convert the Windows UTF-16 vector once, rejecting bad UTF-16.
intent MachineSystem<i64>() -> 0..0 {
    uses [MachineSystemCallPrep, MachineEmit, MachineMark, MachineRaw, MachineFrameCode, MachineApi, MachineRip, MachineBss, MachineImm, MachineTransfer, MachineBoolean, MachineLit, MachineOsExit, MachineIoReturn, MachineLinuxOpen, MachineFileErrorCode];
    effects [mWindows, mFlags, bufIndex, mEventPolicy, mSymbols, mNext, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mLiteral, mValues, mValueCount, mDataBytes, byte, len, failAt];
    ensures result == 0;
}
proc mSystem implements MachineSystem {
    [mWindows] var win: 0..1 = mWindows[0];
    [mMark] mMark("sys_init"); [mRaw] mRaw("fc");
    [win] if (win != 0) {
        [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 0));
        [mApi] mApi("GetCommandLineW");
        [mRaw] mRaw("4889c1 488d542420");
        [mApi] mApi("CommandLineToArgvW");
        [mRip] mRip("test rax je", "bad");
        [mRip] mRip("store rax", "argv"); [mRaw] mRaw("4989c4 8b442420");
        [mRip] mRip("store rax", "argc"); [mRaw] mRaw("4989c5");
        // Three bytes per UTF-16 command unit, including terminators.
        [mSymbols, mBss] var argvLbl: 0..262143 = mSymbols["argvText"] != 0 ? "argvText" : mBss(98304);
        [mRip, argvLbl] mRip("lea r14", argvLbl); [mImm] mImm(15, 98304);
        [mMark] mMark("sys_arg"); [mRip] mRip("test r15 je", "bad");
        [mRaw, mSystemCallPrep] mRaw(mSystemCallPrep(0));
        [mApi] mApi("WideCharToMultiByte");
        [mRaw] mRaw("89c0 85c0"); [mRip] mRip("je", "bad");
        [mRaw] mRaw("4d893424 4983c408 4901c6 4929c7 49ffcd"); [mRip] mRip("jne", "sys_arg");
    } else {
        [mRaw] mRaw("488b442408"); [mRip] mRip("store rax", "argc");
        [mRaw] mRaw("488d442410"); [mRip] mRip("store rax", "argv");
    }
    [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 1));

    // sys_write takes RAX = 1 for stdout or 2 for stderr. Complete every
    // partial transfer. Zero progress or an OS error terminates the process.
    [mMark] mMark("sys_write"); [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 0));
    [mRaw] mRaw("4889ce 4889d7");
    [win] if (win != 0) {
        [mImm] mImm(1, -10); [mRaw] mRaw("4829c1"); [mApi] mApi("GetStdHandle");
    }
    [mRaw] mRaw("4889c3 4885ff"); [mRip] mRip("je", "sys_written");
    [mMark] mMark("sys_more"); [mTransfer] mTransfer(0);
    [mRip] mRip("test rax je", "bad");
    [mRaw] mRaw("4801c6 4829c7"); [mRip] mRip("jne", "sys_more");
    [mMark] mMark("sys_written"); [mImm] mImm(0, 0); [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 1));

    // sys_read and sys_baseline take RAX = path, RCX = bytes, RDX = size.
    // R15 is zero for reads and holds a comparison buffer for baselines.
    [mMark] mMark("sys_read"); [mImm] mImm(15, 0); [mRip] mRip("jmp", "sys_file");
    [mMark] mMark("sys_baseline"); [mRip, mBss] mRip("lea r15", mBss(4096));
    [mMark] mMark("sys_file"); [mRaw, mFrameCode, win] mRaw(mFrameCode(win, 0)); [mRaw] mRaw("4989c4 4989cd 4989d6");
    [win] if (win != 0) {
        [mRip, mBss] mRip("lea rbx", mBss(65536)); [mRaw, mSystemCallPrep] mRaw(mSystemCallPrep(1));
        [mApi] mApi("MultiByteToWideChar"); [mRip] mRip("test eax je", "sys_file_error");
        // GENERIC_READ, share read/write, OPEN_EXISTING.
        [mRaw, mSystemCallPrep] mRaw(mSystemCallPrep(2));
        [mApi] mApi("CreateFileW"); [mRaw] mRaw("4883f8ff"); [mRip] mRip("je", "sys_file_error");
    } else {
        [mRaw, mLinuxOpen] mRaw(mLinuxOpen());
        [mRip] mRip("test rax js", "sys_file_error");
    }
    [mRaw] mRaw("4889c3 4d85ff"); [mRip] mRip("jne", "sys_compare");
    [mRaw] mRaw("4c89ee 4c89f7");
    [mMark] mMark("sys_chunk"); [mRip] mRip("test rdi je", "sys_done");
    [mTransfer] mTransfer(1); [mRip] mRip("test rax je", "sys_done");
    [mRaw] mRaw("4801c6 4829c7"); [mRip] mRip("jmp", "sys_chunk");
    [mMark] mMark("sys_done"); [mRaw] mRaw("4929fe"); [mRip] mRip("jmp", "sys_close");

    // Compare the complete expected prefix. Permit only trailing CR/LF,
    // including tails that span more than one block. R14 counts bytes left.
    [mMark] mMark("sys_compare"); [mRaw] mRaw("4d85ed"); [mRip] mRip("je", "stream_no_capture");
    [mMark] mMark("sys_block"); [mRaw] mRaw("4c89fe"); [mImm] mImm(7, 4096);
    [mTransfer] mTransfer(1); [mRip] mRip("test rax je", "sys_eof");
    [mRaw] mRaw("4889c1 4c39f1"); [mRip] mRip("jbe", "sys_prefix"); [mRaw] mRaw("4c89f1");
    [mMark] mMark("sys_prefix"); [mRaw] mRaw("4929ce 4829c8 4c89ef 4885c9"); [mRip] mRip("je", "sys_tail");
    [mRaw] mRaw("fc f3a6"); [mRip] mRip("jne", "sys_mismatch"); [mRaw] mRaw("4989fd");
    [mMark] mMark("sys_tail"); [mRip] mRip("test rax je", "sys_block");
    [mRaw] mRaw("8a16 80fa0d"); [mRip] mRip("je", "sys_next"); [mRaw] mRaw("80fa0a"); [mRip] mRip("jne", "sys_mismatch");
    [mMark] mMark("sys_next"); [mRaw] mRaw("48ffc6 48ffc8"); [mRip] mRip("jmp", "sys_tail");
    [mMark] mMark("sys_mismatch"); [mImm] mImm(14, 0); [mRip] mRip("jmp", "sys_close");
    [mMark] mMark("sys_eof"); [mRaw] mRaw("4d85f6"); [mEmit, mBool] mEmit(mBool(4)); [mRaw] mRaw("4989c6");
    [mMark] mMark("sys_close");
    [win] if (win != 0) {
        [mRaw] mRaw("4889d9"); [mApi] mApi("CloseHandle"); [mRip] mRip("test eax je", "sys_file_error");
    } else {
        [mRaw, mSystemCallPrep] mRaw(mSystemCallPrep(3)); [mRip] mRip("js", "sys_file_error");
    }
    [mRaw, mIoReturn, win] mRaw(mIoReturn(win, 1));

    // R12 retains the original UTF-8 path, even after conversion.
    [mMark] mMark("sys_file_error"); [mRaw, mFileErrorCode] mRaw(mFileErrorCode());
    [mRip] mRip("call", "sys_write");
    [mRip, mLit] mRip("lea rcx", mLit(": cannot read file\n"));
    [mRaw, mSystemCallPrep] mRaw(mSystemCallPrep(4)); [mRip] mRip("call", "sys_write");
    [mRip] mRip("call", "flush"); [mImm] mImm(0, 2); [mRip] mRip("jmp", "sys_exit");
    [mMark] mMark("sys_exit");
    [mRaw, mOsExit, win] mRaw(mOsExit(win, 1));
    [win, mApi] return win != 0 ? mApi("ExitProcess") : 0;
}

intent MachineFault<i64>(group: 0..3, shared: 0..1) -> 0..0 {
    uses [MachineFaultStart, MachineFaultSymbol, MachineFaultText, MachineMark, MachineRip, MachineLit];
    effects [mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mLiteral, mValues, mValueCount, mDataBytes, mNext, len, failAt];
    ensures result == 0;
}
proc mFault implements MachineFault {
    [mFaultStart, group] var index: 0..26 = mFaultStart(group);
    [mFaultStart, group] var stop: 0..26 = mFaultStart(group + 1);
    [index, stop] while (index < stop)
        invariant [index, stop] index >= 0 && index <= 26 && stop <= 26;
        decreases [index] 26 - index;
    {
        [index] if (index >= 26) { [] return 0; }
        [mMark, mFaultSymbol, index] mMark(mFaultSymbol(index));
        [mRip, mLit, mFaultText, index, shared] mRip("lea rax", mLit(mFaultText(index, shared)));
        [mRip] mRip("jmp", "panic");
        [index] index = index + 1;
    }
    [] return 0;
}

// Pool handle zero is the empty string. Each record is a 32-bit offset
// and 32-bit length. The tail is the offset of the last terminating NUL.
intent MachinePool<i64>(borrowed: 0..1) -> 0..0 {
    uses [MachineBss, MachineMark, MachineRip, MachineRaw, MachineImm, MachineParseNumber, MachineDecodeEscape, MachineFault];
    effects [mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mLiteral, mValues, mValueCount, mDataBytes, byte, len, failAt];
    ensures result == 0;
}
proc mPool implements MachinePool {
    [mBss] var bytesArea: 0..262143 = mBss(4194304);
    [mBss] var recordsArea: 0..262143 = mBss(524288);
    [mBss] var bucketsArea: 0..262143 = mBss(524284);
    [mBss] var lastHandle: 0..262143 = mBss(8);
    [mBss] var lastNul: 0..262143 = mBss(8);
    [mMark] mMark("ptr");
    [borrowed] if (borrowed != 0) { [mRip] mRip("test rax js", "source_ptr"); }
    [mRip, lastHandle] mRip("load rcx", lastHandle); [mRip] mRip("cmp rax rcx ja", "pool_invalid");
    [mRip, recordsArea] mRip("lea r8", recordsArea); [mRaw] mRaw("418b4cc004 418b04c0");
    [mRip, bytesArea] mRip("lea r8", bytesArea); [mRaw] mRaw("4c01c0 c3");

    [mMark] mMark("rt_len"); [mRip] mRip("call", "ptr"); [mRaw] mRaw("4889c8 c3");
    [mMark] mMark("rt_byte"); [mRaw] mRaw("4889ca"); [mRip] mRip("call", "ptr");
    [mRip] mRip("cmp rdx rcx jae", "pool_zero"); [mRaw] mRaw("0fb60410 c3");
    [mMark] mMark("rt_part"); [mRaw] mRaw("4889ce"); [mRip] mRip("call", "ptr");
    [mRaw] mRaw("4839ce"); [mRip] mRip("ja", "pool_bounds");
    [mRaw] mRaw("4829f1 4839ca"); [mRip] mRip("ja", "pool_bounds");
    [mRaw] mRaw("4801f0 4889d1"); [mRip] mRip("jmp", "intern");
    [mMark] mMark("rt_arg"); [mRip] mRip("load rcx", "argc"); [mRip] mRip("cmp rax rcx jae", "pool_arg");
    [mRip] mRip("load rcx", "argv"); [mRaw] mRaw("488b04c1");
    [mMark] mMark("cstr"); [mRaw] mRaw("4889c7 4989c0 48c7c1ffffffff fc 31c0 f2ae 48f7d1 48ffc9 4c89c0");

    // R8 and R9 keep the input span. Reject NUL, then probe the 131071
    // buckets with the 32-bit recurrence hash = hash * 31 + byte.
    [mMark] mMark("intern"); [mRip] mRip("test rcx je", "pool_zero");
    [mRaw] mRaw("4989c0 4989c9 fc 31c0 31d2");
    [mMark] mMark("pool_hash"); [mRaw] mRaw("410fb60c10 4885c9"); [mRip] mRip("je", "pool_nul");
    [mRaw] mRaw("6bc01f 01c8 48ffc2 4c39ca"); [mRip] mRip("jb", "pool_hash");
    [mImm] mImm(1, 131071); [mRaw] mRaw("31d2 f7f1");
    [mRip, bucketsArea] mRip("lea r10", bucketsArea); [mRip, recordsArea] mRip("lea r11", recordsArea);
    [mRip, bytesArea] mRip("lea rbx", bytesArea);
    [mMark] mMark("pool_probe"); [mRaw] mRaw("418b0492 4885c0"); [mRip] mRip("je", "pool_insert");
    [mRaw] mRaw("418b4cc304 4c39c9"); [mRip] mRip("jne", "pool_next");
    [mRaw] mRaw("418b3cc3 4801df 4c89c6 f3a6"); [mRip] mRip("je", "pool_found");
    [mMark] mMark("pool_next"); [mRaw] mRaw("ffc2"); [mImm] mImm(1, 131071);
    [mRip] mRip("cmp rdx rcx jb", "pool_probe"); [mRaw] mRaw("31d2"); [mRip] mRip("jmp", "pool_probe");

    // Full tables still answer lookups. Reserve space for the terminator
    // and publish the handle only after copying the complete text.
    [mMark] mMark("pool_insert"); [mRip, lastHandle] mRip("load rax", lastHandle); [mRaw] mRaw("48ffc0");
    [mImm] mImm(1, 65536); [mRip] mRip("cmp rax rcx jae", "pool_full");
    [mRip, lastNul] mRip("load r12", lastNul); [mRaw] mRaw("49ffc4"); [mImm] mImm(1, 4194304);
    [mRaw] mRaw("4c29e1 4939c9"); [mRip] mRip("jae", "pool_full");
    [mRaw] mRaw("4c89c6 4889df 4c01e7 4c89c9 f3a4 c60700");
    [mRaw] mRaw("458924c3 45894cc304 4d01cc"); [mRip, lastNul] mRip("store r12", lastNul);
    [mRaw] mRaw("41890492"); [mRip, lastHandle] mRip("store rax", lastHandle);
    [mMark] mMark("pool_found"); [mRaw] mRaw("c3");
    [mMark] mMark("pool_zero"); [mRaw] mRaw("31c0 c3");

    [mMark] mMark("rt_number"); [mRip] mRip("call", "ptr"); [mRaw] mRaw("4889c6");
    [mRaw, mParseNumber] mRaw(mParseNumber(0));
    [mRip] mRip("jmp", "pool_number");
    // Decode up to 4096 bytes. The intern entry takes an explicit length.
    [mBss] var decoded: 0..262143 = mBss(4096);
    [mMark] mMark("rt_decode"); [mRip] mRip("call", "ptr"); [mRaw] mRaw("4889c6");
    [mRip, decoded] mRip("lea rdi", decoded); [mRaw] mRaw("fc 31c9");
    [mMark] mMark("pool_decode"); [mRaw] mRaw("ac 84c0"); [mRip] mRip("je", "pool_decoded");
    [mRaw] mRaw("3c20"); [mRip] mRip("jb", "pool_literal");
    [mRaw] mRaw("81f900100000"); [mRip] mRip("jae", "pool_literal");
    [mRaw] mRaw("3c5c"); [mRip] mRip("jne", "pool_put");
    [mRaw, mDecodeEscape] mRaw(mDecodeEscape());
    [mRip] mRip("jne", "pool_escape");
    [mMark] mMark("pool_put"); [mRaw] mRaw("aa ffc1"); [mRip] mRip("jmp", "pool_decode");
    [mMark] mMark("pool_decoded"); [mRip, decoded] mRip("lea rax", decoded); [mRip] mRip("jmp", "intern");

    [mFault] return mFault(0, 0);
}

intent MachineMessage<i64>(message: 0..65535) -> 0..0 {
    uses [MachineRip, MachineLit];
    effects [mLiteral, mValues, mValueCount, mDataBytes, mNext, mSymbols, mPos, mImage, mImage2, mRefCount, mRefs, len, failAt];
    ensures result == 0;
}
proc mMessage implements MachineMessage {
    [mRip, mLit, message] mRip("lea rax", mLit(message)); [mRip] return mRip("call", "stream_message");
}

intent MachineStream<i64>(borrowed: 0..1) -> 0..0 {
    uses [MachineReadLimit, MachineError, MachineBss, MachineMark, MachineRip, MachineRaw, MachineImm, MachineLit, MachineFresh, MachineEmit, MachineEscapeProbe, MachineRelative, MachineEscapeText, MachineMessage, MachineFault, MachineStreamDecimal, MachineStreamScan];
    effects [mFlags, size, bufIndex, mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mLiteral, mValues, mValueCount, mDataBytes, byte, len, failAt];
    ensures result == 0;
}
proc mStream implements MachineStream {
    // A null cursor selects stdout. Captured bytes reserve one extra
    // byte for the terminating NUL. Only finish allocates a text handle.
    [mBss] var captured: 0..262143 = mBss(4194305);
    [mBss] var current: 0..262143 = mBss(8);
    [mBss] var written: 0..262143 = mBss(16384);
    [mBss] var pendingBytes: 0..262143 = mBss(8);
    [borrowed, mBss] var generation: 0..262143 = borrowed != 0 ? mBss(8) : 0;
    [borrowed, mBss] var length: 0..262143 = borrowed != 0 ? mBss(8) : 0;
    // Negative handles are valid only until the next read or capture.
    // Ordinary pool handles retain their previous bounds and semantics.
    [borrowed] if (borrowed != 0) {
        [mMark] mMark("source_ptr");
        [mRip, generation] mRip("load rcx", generation); [mRip] mRip("cmp rax rcx jne", "pool_invalid");
        [mRip, length] mRip("load rcx", length); [mRip] mRip("test rcx je", "pool_invalid");
        [mRip, captured] mRip("lea rax", captured); [mRaw] mRaw("c3");
    }
    [mMark] mMark("rt_capture"); [mRip, current] mRip("load rax", current); [mRip] mRip("test rax jne", "stream_nested");
    [borrowed] if (borrowed != 0) { [mRip, length] mRip("store rax", length); }
    [mRip, captured] mRip("lea rax", captured); [mRip, current] mRip("store rax", current); [mRip] mRip("jmp", "stream_zero");
    [mMark] mMark("rt_matchFile"); [mRip] mRip("call", "ptr"); [mRip] mRip("call", "stream_take");
    [mRip] mRip("jmp", "sys_baseline");
    [mMark] mMark("rt_finish"); [mRip] mRip("call", "stream_take"); [mRip] mRip("test rcx je", "stream_no_capture");
    [mRaw] mRaw("4889c8 4889d1"); [mRip] mRip("jmp", "intern");
    [mMark] mMark("stream_take"); [mRip, current] mRip("load rdx", current); [mImm] mImm(1, 0);
    [mRip] mRip("test rdx je", "stream_taken");
    [mRaw] mRaw("c60200"); [mRip, current] mRip("store rcx", current); [mRip, captured] mRip("lea rcx", captured);
    [mRaw] mRaw("4829ca");
    [mMark] mMark("stream_taken"); [mRaw] mRaw("c3");

    [mMark] mMark("stream_length");
    [mRaw] mRaw("4889c6 4889c7 48c7c1ffffffff 31c0 fc f2ae 48f7d1 48ffc9 4889f0 c3");
    [mMark] mMark("rt_put"); [mRip] mRip("call", "ptr"); [mRip] mRip("jmp", "stream_write");
    [mMark] mMark("rt_num"); [mRip] mRip("call", "stream_decimal"); [mRip] mRip("jmp", "stream_write");
    [mMark] mMark("stream"); [mRip] mRip("call", "stream_length");
    [mMark] mMark("stream_write"); [mRaw] mRaw("4889c6"); [mRip, current] mRip("load rdi", current);
    [mRip] mRip("test rdi je", "stream_stdout");
    [mRip, captured] mRip("lea rdx", captured); [mImm] mImm(8, 4194304);
    [mRaw] mRaw("4c01c2 4829fa 4839d1"); [mRip] mRip("ja", "stream_capacity");
    [mRaw] mRaw("fc f3a4"); [mRip, current] mRip("store rdi", current); [mRip] mRip("jmp", "stream_zero");

    // Buffer 16 KiB of small writes. If a span will not fit, flush
    // the older prefix before sending that span straight to stdout.
    [mMark] mMark("stream_stdout"); [mRip, pendingBytes] mRip("load rdx", pendingBytes);
    [mRaw] mRaw("4889d0 4801c8"); [mImm] mImm(8, 16384);
    [mRaw] mRaw("4c39c0"); [mRip] mRip("ja", "stream_direct");
    [mRip, written] mRip("lea rdi", written); [mRaw] mRaw("4801d7 fc f3a4");
    [mRip, pendingBytes] mRip("store rax", pendingBytes);
    [mMark] mMark("stream_zero"); [mRaw] mRaw("31c0 c3");
    [mMark] mMark("stream_direct"); [mRaw] mRaw("56 51"); [mRip] mRip("call", "flush"); [mRaw] mRaw("5a 59");
    [mRip] mRip("jmp", "stream_send");
    [mMark] mMark("flush"); [mRip, pendingBytes] mRip("load rdx", pendingBytes); [mRip] mRip("test rdx je", "stream_zero");
    [mRip, written] mRip("lea rcx", written); [mRaw] mRaw("31c0"); [mRip, pendingBytes] mRip("store rax", pendingBytes);
    [mMark] mMark("stream_send"); [mImm] mImm(0, 1); [mRip] mRip("jmp", "sys_write");

    // At most 19 digits and a sign, generated backwards by unsigned div.
    [mMark] mMark("stream_decimal"); [mRaw] mRaw("4889c6"); [mRip, mBss] mRip("lea rdi", mBss(24));
    [mRaw, mStreamDecimal] mRaw(mStreamDecimal());

    // Quote runs of ordinary bytes in one write. RSI resumes at the next
    // byte of the immutable input even if the current span caused a flush.
    [mMark] mMark("rt_quote"); [mRip] mRip("call", "ptr"); [mRaw] mRaw("50");
    [mRip, mLit] mRip("lea rax", mLit("\"")); [mRip] mRip("call", "stream"); [mRaw] mRaw("5e");
    [mMark] mMark("stream_run"); [mRaw, mStreamScan] mRaw(mStreamScan());
    [mRip] mRip("je", "stream_special");
    [mRaw] mRaw("56 4889d0 4889f1 4829d1"); [mRip] mRip("call", "stream_write"); [mRaw] mRaw("5e");
    [mMark] mMark("stream_special"); [mRaw] mRaw("0fb606 4885c0"); [mRip] mRip("je", "stream_close");
    [mRaw] mRaw("48ffc6");
    [] var step: 0..5 = 0;
    [step] while (step < 5)
        invariant [step] step >= 0 && step <= 5;
        decreases [step] 5 - step;
    {
        [mNext] if (mNext[0] < 80000 || mNext[0] >= 262144) { [mError] return mError("relocation limit"); }
        [mFresh, mNext] var nextTest: 80000..262143 = mFresh(mNext);
        [mEmit, mEscapeProbe, step] mEmit(mEscapeProbe(step));
        [mPos, mRefCount] if (mPos[0] > 8388604 || mRefCount[0] >= 524288) { [mError] return mError("relocation limit"); }
        [mRefCount] var rc: 0..524287 = mRefCount[0];
        [mRefs, rc] if (mRefs[rc] != 0) { [mError] return mError("relocation limit"); }
        [mRel, mPos, mRefCount, mRefs, rc, nextTest] mRel(mPos, mRefCount, mRefs[rc, 1], nextTest);
        [mRip, mLit, mEscapeText, step] mRip("lea rax", mLit(mEscapeText(step)));
        [mRip] mRip("jmp", "stream_escaped");
        [mMark, nextTest] mMark(nextTest);
        [step] step = step + 1;
    }
    [mRip] mRip("jmp", "stream_control");
    [mMark] mMark("stream_escaped"); [mRaw] mRaw("56"); [mImm] mImm(1, 2); [mRip] mRip("call", "stream_write");
    [mRaw] mRaw("5e"); [mRip] mRip("jmp", "stream_run");
    [mMark] mMark("stream_close"); [mRip, mLit] mRip("lea rax", mLit("\"")); [mRip] mRip("jmp", "stream");

    // Diagnostics always go to stderr. Panic preserves preceding stdout.
    [mMark] mMark("rt_warn"); [mRip] mRip("call", "ptr"); [mRip] mRip("jmp", "stream_stderr");
    [mMark] mMark("rt_warnNum"); [mRip] mRip("call", "stream_decimal"); [mRip] mRip("jmp", "stream_stderr");
    [mMark] mMark("stream_message"); [mRip] mRip("call", "stream_length");
    [mMark] mMark("stream_stderr"); [mRaw] mRaw("4889ca 4889c1"); [mImm] mImm(0, 2);
    [mRip] mRip("jmp", "sys_write");
    [mMark] mMark("rt_failAt"); [mRaw] mRaw("52 51 4885c0"); [mRip] mRip("je", "stream_detail");
    [mRaw] mRaw("50"); [mRip] mRip("load rax", "argc"); [mImm] mImm(1, 2);
    [mRip] mRip("cmp rax rcx jle", "stream_input");
    [mRip] mRip("load rax", "argv"); [mRaw] mRaw("488b4010"); [mRip] mRip("jmp", "stream_path");
    [mMark] mMark("stream_input"); [mRip, mLit] mRip("lea rax", mLit("input"));
    [mMark] mMark("stream_path"); [mRip] mRip("call", "stream_message"); [mMessage] mMessage(":");
    [mRaw] mRaw("58"); [mRip] mRip("call", "rt_warnNum"); [mMessage] mMessage(": ");
    [mMark] mMark("stream_detail"); [mRaw] mRaw("58"); [mRip] mRip("call", "rt_warn"); [mMessage] mMessage(" ");
    [mRaw] mRaw("58"); [mRip] mRip("call", "rt_warn"); [mRip, mLit] mRip("lea rax", mLit("\n"));
    [mMark] mMark("panic"); [mRip] mRip("call", "stream_message"); [mRip] mRip("call", "flush"); [mImm] mImm(0, 1);
    [mRip] mRip("jmp", "sys_exit");

    // The new self frontend never reads inside a capture. Check this
    // before writing any bytes. The next read invalidates even an empty span.
    [mFlags] var selfMode: 0..1 = mFlags[3] != 0 ? 1 : 0;
    [mReadLimit, selfMode, size, bufIndex] var limit: -1..2097152 = mReadLimit(selfMode, size[bufIndex["mSourceWindow"]]);
    [limit] if (limit < 0) { [mError] return mError("invalid source window"); }
    [limit] var shared: 0..1 = limit > 1048576 ? 1 : 0;
    [shared, captured, mBss, limit] var sourceBytes: 0..262143 = shared != 0 ? captured : mBss(limit + 1);
    [mMark] mMark("rt_read");
    [shared] if (shared != 0) {
        [mRip, current] mRip("load rcx", current);
        [mRip] mRip("test rcx jne", "stream_nested");
    }
    [mRip] mRip("call", "ptr");
    [borrowed] if (borrowed != 0) { [mImm] mImm(1, 0); [mRip, length] mRip("store rcx", length); }
    [mRip, sourceBytes] mRip("lea rcx", sourceBytes);
    [mImm, limit] mImm(2, limit + 1); [mRip] mRip("call", "sys_read"); [mImm, limit] mImm(1, limit);
    [mRip] mRip("cmp rax rcx ja", "stream_source"); [mRaw] mRaw("4889c2 4885c0");
    [mRip] mRip("je", "stream_intern");
    [mRaw] mRaw("4889c1"); [mRip, sourceBytes] mRip("lea rdi", sourceBytes); [mRaw] mRaw("31c0 fc f2ae");
    [mRip] mRip("je", "stream_source");
    [borrowed] if (borrowed != 0) {
        // RDI points one past the checked input after REPNE SCASB.
        // Publish the length and a fresh negative generation. Reject wrap.
        [mRaw] mRaw("c60700 4889d1"); [mRip, length] mRip("store rcx", length);
        [mRip, generation] mRip("load rax", generation); [mRaw] mRaw("48ffc8");
        [mRip] mRip("test rax jns", "pool_invalid"); [mRip, generation] mRip("store rax", generation);
        [mRaw] mRaw("c3");
    }
    [mMark] mMark("stream_intern"); [mRip, sourceBytes] mRip("lea rax", sourceBytes); [mRaw] mRaw("4889d1");
    [mRip] mRip("jmp", "intern");
    [mFault, shared] return mFault(1, shared);
}

// Insert immediately after calling the raw entry. Preserve its return
// value across flush. A failed final flush exits 2, other faults exit 1.
intent MachineRuntime<i64>() -> 0..0 {
    uses [MachineBss, MachineRaw, MachineRip, MachineMark, MachineFault, MachineSystem, MachinePool, MachineStream, MachineBorrowSource];
    effects [mNext, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, mLiteral, mValues, mValueCount, mDataBytes, mWindows, mFlags, mEventPolicy, mInteractive, size, bufIndex, byte, len, failAt];
    ensures result == 0;
}
proc mRuntime implements MachineRuntime {
    [mBss] var finishing: 0..262143 = mBss(8);
    // Save the result and set EAX to 1 for the final-flush flag.
    [mRaw] mRaw("50 b801000000"); [mRip, finishing] mRip("store rax", finishing); [mRip] mRip("call", "flush");
    [mRaw] mRaw("58"); [mRip] mRip("jmp", "sys_exit");
    [mMark] mMark("bad"); [mRip, finishing] mRip("load rax", finishing); [mRaw] mRaw("48ffc0");
    [mRip] mRip("jmp", "sys_exit");
    [mFault] mFault(2, 0);
    // No application receives access to the proof store.
    [mInteractive] if (mInteractive[0] == 0) {
        [mMark] mMark("rt_cacheOpen"); [mMark] mMark("rt_cacheGet"); [mMark] mMark("rt_cachePut");
    }
    [mMark] mMark("rt_cacheCommit");
    [mRaw] mRaw("31c0 c3");
    [mMark] mMark("rt_nargs"); [mRip] mRip("load rax", "argc"); [mRaw] mRaw("c3");
    [mFlags] var selfMode: 0..1 = mFlags[3] != 0 ? 1 : 0;
    [mBorrowSource, selfMode, size, bufIndex] var borrowed: 0..1 =
        mBorrowSource(selfMode, size[bufIndex["mSourceWindow"]], size[bufIndex["mSourcePages"]]);
    [mSystem] mSystem(); [mPool, borrowed] mPool(borrowed);
    [mStream, borrowed] return mStream(borrowed);
}

// A line already has a byte pointer. A command-line argument comes
// from the next slot and uses two-byte characters only on Windows.
buffer mReal[1]: 0..1;

intent MachineArgument<i64>(asText: 0..1, asReal: 0..1, fromLine: 0..1) -> 0..0 {
    uses [MachineRaw, MachineRip, MachineBss, MachineImm, MachineCharacterWidth];
    effects [mWindows, mReal, mNext, mSymbols, mPos, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mArgument implements MachineArgument {
    [mRaw, fromLine] mRaw(fromLine != 0 ? "4889c6" : "498b3424 4983c408");
    [asText] if (asText != 0) {
        [mRip, mBss] mRip("lea rax", mBss(4097));
        [mRip] return mRip("call", "io_string");
    }
    [mCharacterWidth, fromLine, mWindows] var width: 1..2 = mCharacterWidth(fromLine, mWindows[0]);
    [asReal] if (asReal != 0) {
        [mReal] mReal[0] = 1;
        [mImm, width] mImm(2, width);
        [mRip] mRip("call", "real_read");
        [mRip] return mRip("jb", "bad");
    }
    [mRip, width] return mRip("call", width == 2 ? "wide_integer" : "io_integer");
}

// A nonzero window starts the result. Later cells reuse the same
// allocation, flushing before each separator if necessary.
intent MachineAppend<i64>(asText: 0..1, window: 0..65536, asReal: 0..1) -> 0..0 {
    uses [MachineRip, MachineRaw, MachineBegin, MachineEmit, MachineError, MachineOutputSetup, MachineOutputCopy];
    effects [mReal, mNext, mSymbols, mPos, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mAppend implements MachineAppend {
    [window] if (window != 0) {
        [window] if (window < 20) { [mError] return mError("invalid BSS reservation"); }
        [mBegin, mNext, mSymbols, window] var limit: 0..144115188075855871 = mBegin(mNext[1, 1], mSymbols["io_buffer", 1], window);
        [limit] if (limit == 0) { [mError] return mError("invalid BSS reservation"); }
        [mRip] mRip("lea rdi", "io_buffer");
        [mEmit, limit] mEmit(limit);
        [asText] if (asText != 0) {
            [window] if (window < 4096) { [mError] return mError("invalid BSS reservation"); }
            [mRaw, mOutputSetup, window] mRaw(mOutputSetup(window));
            [mRip] mRip("call", "length");
            [mRaw, mOutputCopy] return mRaw(mOutputCopy());
        }
    } else {
        [mRip] mRip("call", "io_room");
        [mRaw, mOutputSetup] mRaw(mOutputSetup(0));
    }
    [asReal] if (asReal != 0) {
        [mReal] mReal[0] = 1;
        [mRip] mRip("call", "real_write");
        [mRip] return mRip("jb", "bad");
    }
    [mRip] return mRip("call", "io_decimal");
}

intent MachineFinish<i64>(terminalSlot: 0..63) -> 0..0 {
    uses [MachineRealText, MachineDecimalCode, MachineEmit, MachineLocal, MachineRaw, MachineRip, MachineImm, MachineApi, MachineMark, MachineTransfer, MachineOsExit, MachineIoReturn, MachineArgumentSetup, MachineParseNumber];
    effects [mWindows, mFlags, mEventPolicy, bufIndex, mReal, mSymbols, mPos, mBias, mImage, mImage2, mRefCount, mRefs, byte, len, failAt];
    ensures result == 0;
}
proc mFinish implements MachineFinish {
    [mWindows] var win: 0..1 = mWindows[0];
    [mFlags] var ev: 0..1 = mFlags[9] != 0 ? 1 : 0;
    [mEventPolicy] var fsrc: 0..1 = mEventPolicy[10] != 0 ? 1 : 0;
    // The newline has its own reserved slot.
    [mRaw] mRaw("c6070a 48ffc7"); [mRip] mRip("call", "io_flush");
    [ev] if (ev != 0) {
        // A status slot always follows a payload, so zero means the
        // legacy interface. The handler cannot change scalar arguments.
        [terminalSlot] if (terminalSlot != 0) {
            [mEmit, mLocal, terminalSlot] mEmit(mLocal(terminalSlot, 0));
            [fsrc] if (fsrc != 0) {
                [mRip] mRip("test rax je", "event_end");
                [mRip] mRip("js", "file_failure");
            } else {
                [mRaw] mRaw("4883f801");
                [mRip] mRip("je", "event_end");
                [mRip] mRip("ja", "bad");
            }
        }
        [mRip] mRip("jmp", "event_next");
        [mMark] mMark("event_end");
    }
    [win] var statusReg: 1..7 = win != 0 ? 1 : 7;
    [mImm, statusReg] mImm(statusReg, 0); [mRip] mRip("jmp", "io_exit");
    [fsrc] if (fsrc != 0) {
        [mMark] mMark("file_failure");
        [mImm, statusReg] mImm(statusReg, 1);
        [mRip] mRip("jmp", "io_exit");
    }
    [mMark] mMark("bad"); [mImm, statusReg] mImm(statusReg, 2);
    [mMark] mMark("io_exit");
    [mRaw, mOsExit, win] mRaw(mOsExit(win, 0));
    [win] if (win != 0) { [mApi] mApi("ExitProcess"); }

    // Reserve one separator and the longest signed binary64 spelling.
    // Preserve the pending value, string cursor and outer call frame.
    // A full chunk ends between cells. Only the final flush adds LF.
    [mMark] mMark("io_room");
    [mRaw] mRaw("488d4f19 4c39f9 7701 c3");
    [mMark] mMark("io_flush");
    [mRaw] mRaw("50 56 55 4889e5 4883e4f0 4883ec30");
    [mRip] mRip("lea rsi", "io_buffer");
    [mRaw] mRaw("4829f7");
    [win] if (win != 0) {
        [mImm] mImm(1, -11);
        [mApi] mApi("GetStdHandle"); [mRaw] mRaw("4889c3");
    } else { [mImm] mImm(3, 1); }
    [mMark] mMark("io_write"); [mTransfer] mTransfer(0);
    [mRip] mRip("test rax jle", "bad");
    [mRaw] mRaw("4801c6 4829c7"); [mRip] mRip("jne", "io_write");
    [mRip] mRip("lea rdi", "io_buffer");
    [mRaw] mRaw("c9 5e 58 c3");

    // Keep each decoded argument independent. Include the terminator
    // in the conversion limit on both operating systems.
    [mMark] mMark("io_string");
    [mRaw, mArgumentSetup, win] mRaw(mArgumentSetup(win));
    [win] if (win != 0) {
        [mApi] mApi("WideCharToMultiByte"); [mRip] mRip("test eax je", "bad");
    } else {
        [mRip] mRip("jne", "bad");
    }
    [mRaw, mIoReturn, win] mRaw(mIoReturn(win, 0));
    // Windows event programs also read narrow text from the stream.
    [mMark, win] mMark(win != 0 ? "wide_integer" : "io_integer");
    [mRaw, mParseNumber, win] mRaw(mParseNumber(win));
    [mRip] mRip("jmp", "bad");
    [win, ev] if (win != 0 && ev != 0) {
        [mMark] mMark("io_integer");
        [mRaw, mParseNumber] mRaw(mParseNumber(0));
        [mRip] mRip("jmp", "bad");
    }

    // Print signed results from 24 bytes of temporary stack space.
    [mMark] mMark("io_decimal"); [mRaw, mDecimalCode] mRaw(mDecimalCode());
    [mRip] mRip("ja", "bad");
    [mRaw] mRaw("f3a4 4883c418 c3");
    [mReal] if (mReal[0] != 0) {
        [mRealText, mSymbols, mPos, mBias] var realCode: 0..65535 = mRealText(
            mSymbols["real_read", 1], mSymbols["real_write", 1], mPos, mBias);
        [mRaw, realCode] mRaw(realCode);
    }
    [] return 0;
}
