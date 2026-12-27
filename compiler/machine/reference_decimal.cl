// Exact decimal endpoints for a positive finite binary64 key. Both
// midpoints have the form n * 2^(expField-1077). At a power of two
// above the smallest normal the preceding spacing is half as large.
intent RefEndpoint<i64>(mantissa:1..9007199254740991, expField:1..2046,
                        rightSide:0..1) -> 2..36028797018963966 {
    uses [];
    ensures result==(rightSide==1 ? 4*mantissa+2 :
        4*mantissa-(mantissa==4503599627370496 && expField>1 ? 1 : 2));
}
proc refEndpoint implements RefEndpoint {
    [rightSide] if (rightSide==1) { [mantissa] return 4*mantissa+2; }
    [mantissa,expField] return 4*mantissa-(mantissa==4503599627370496 && expField>1 ? 1 : 2);
}

// Decimal limbs are little endian in base 10^9. Multiplication by
// 2^29 or 5^12 with a carry stays below 2^59.
intent RefProduct<i64>(limb[1]:0..999999999, factor:1..536870912,
                       incoming:0..536870911) -> 0..536870911 {
    uses [];
    updates limb[0]=(limb[0]*factor+incoming)%1000000000;
    ensures result==(limb[0]*factor+incoming)/1000000000;
}
proc refProduct implements RefProduct {
    [limb,factor,incoming] var wideProduct=limb[0]*factor+incoming;
    [limb,wideProduct] limb[0]=wideProduct%1000000000;
    [wideProduct] return wideProduct/1000000000;
}

// After keeping 17 digits the remaining fraction is either zero or
// positive. An odd key loses both midpoint ties to its even neighbours.
intent RefEndpointDigits<i64>(prefix:10000000000000000..99999999999999999,
        tailNonzero:0..1, oddKey:0..1, rightSide:0..1) -> 9999999999999999..100000000000000000 {
    uses [];
    ensures result==(rightSide==1 ? prefix-(tailNonzero==0 && oddKey==1 ? 1 : 0) :
        prefix+(tailNonzero==1 || oddKey==1 ? 1 : 0));
}
proc refEndpointDigits implements RefEndpointDigits {
    [rightSide] if (rightSide==1) {
        [prefix,tailNonzero,oddKey] return prefix-(tailNonzero==0 && oddKey==1 ? 1 : 0);
    }
    [prefix,tailNonzero,oddKey] return prefix+(tailNonzero==1 || oddKey==1 ? 1 : 0);
}

// A shorter decimal exists exactly when the current interval contains
// a multiple of ten. Retain the interval on that coarser grid. At the
// last successful width use the lower middle, as in AMD64 real_write.
intent RefShorten<i64>(first[1]:1..100000000000000000, last[1]:1..100000000000000000) -> 0..100000000000000000 {
    uses [];
    requires first[0]<=last[0];
    updates first[0]=(first[0]+9)/10<=last[0]/10 ? (first[0]+9)/10 : first[0];
    updates last[0]=(first[0]+9)/10<=last[0]/10 ? last[0]/10 : last[0];
    ensures result==((first[0]+9)/10<=last[0]/10 ? 0 : (first[0]+last[0])/2);
}
proc refShorten implements RefShorten {
    [first] var a=(first[0]+9)/10;
    [last] var b=last[0]/10;
    [first,last] var middle=(first[0]+last[0])/2;
    [first,a,b] first[0]=a<=b ? a : first[0];
    [last,a,b] last[0]=a<=b ? b : last[0];
    [a,b,middle] return a<=b ? 0 : middle;
}

// Decimal exponents below -5 or above 15 use scientific notation.
// A non-empty significand has at most 17 digits. The returned mantissa
// has digits on both sides of the point, including integral values.
intent RefMantissa(digits:string, point:-4..16, zeros:string, small:string) -> string {
    uses [];
    requires #digits>=1 && #digits<=17 && zeros=="000000000000000" && small=="0.0000";
    ensures result==(point<=0 ? small[0:2-point]+digits :
        point>=#digits ? digits+zeros[0:point-#digits]+".0" :
        digits[0:point]+"."+digits[point:#digits]);
}
proc refMantissa implements RefMantissa {
    [point] if (point<=0) { [small,point,digits] return small[0:2-point]+digits; }
    [point,digits] if (point>=#digits) { [digits,zeros,point] return digits+zeros[0:point-#digits]+".0"; }
    [digits,point] return digits[0:point]+"."+digits[point:#digits];
}

intent RefPoint(decade:-324..308) -> -4..16 {
    uses [];
    ensures result==(decade< -5 || decade>15 ? 1 : decade+1);
}
fn refPoint implements RefPoint {
    return [decade] = decade< -5 || decade>15 ? 1 : decade+1;
}

// Scale one exact midpoint toward a decimal integer. Each iteration
// consumes at least one bit of the remaining power. 2^-k = 5^k * 10^-k.
intent RefFactor<i64>(power[1]:-1076..969) -> 2..536870912 {
    uses [];
    requires power[0]!=0;
    updates power[0]=power[0]>=29 ? power[0]-29 : power[0]<= -12 ? power[0]+12 :
        power[0]>0 ? power[0]-1 : power[0]+1;
    ensures result==(power[0]>=29 ? 536870912 : power[0]<= -12 ? 244140625 : power[0]>0 ? 2 : 5);
}
proc refFactor implements RefFactor {
    [power] var left=power[0];
    [power,left] power[0]=left>=29 ? left-29 : left<= -12 ? left+12 : left>0 ? left-1 : left+1;
    [left] return left>=29 ? 536870912 : left<= -12 ? 244140625 : left>0 ? 2 : 5;
}

// Count decimal places past the units digit of the leading base-10^9 limb.
intent RefPlaces(leadingWord:1..999999999) -> 0..8 {
    uses [];
    ensures result==(leadingWord<10 ? 0 : leadingWord<100 ? 1 : leadingWord<1000 ? 2 : leadingWord<10000 ? 3 :
        leadingWord<100000 ? 4 : leadingWord<1000000 ? 5 : leadingWord<10000000 ? 6 : leadingWord<100000000 ? 7 : 8);
}
proc refPlaces implements RefPlaces {
    [leadingWord] if (leadingWord<10000) { [leadingWord] return leadingWord<10 ? 0 : leadingWord<100 ? 1 : leadingWord<1000 ? 2 : 3; }
    [leadingWord] return leadingWord<100000 ? 4 : leadingWord<1000000 ? 5 : leadingWord<10000000 ? 6 : leadingWord<100000000 ? 7 : 8;
}

// The first two limbs hold 10..18 digits. Keep exactly 17. If there
// are fewer than 17, the third limb supplies the remaining 1..7.
intent RefWindow<i64>(head:1000000000..999999999999999999, next:0..999999999,
        tail[1]:0..1) -> 10000000000000000..99999999999999999 {
    uses [];
    updates tail[0]=tail[0]==1 || (head>=100000000000000000 ? head%10!=0 || next!=0 :
        next%(head>=10000000000000000 ? 1000000000 : head>=1000000000000000 ? 100000000 :
            head>=100000000000000 ? 10000000 : head>=10000000000000 ? 1000000 :
            head>=1000000000000 ? 100000 : head>=100000000000 ? 10000 : head>=10000000000 ? 1000 : 100)!=0) ? 1 : 0;
    ensures result==(head>=100000000000000000 ? head/10 :
        head>=10000000000000000 ? head :
        head>=1000000000000000 ? head*10+next/100000000 :
        head>=100000000000000 ? head*100+next/10000000 :
        head>=10000000000000 ? head*1000+next/1000000 :
        head>=1000000000000 ? head*10000+next/100000 :
        head>=100000000000 ? head*100000+next/10000 :
        head>=10000000000 ? head*1000000+next/1000 : head*10000000+next/100);
}
proc refWindow implements RefWindow {
    [head] if (head>=100000000000000000) {
        [tail,head,next] tail[0]=tail[0]==1 || head%10!=0 || next!=0 ? 1 : 0;
        [head] return head/10;
    }
    [head] var divisor=head>=10000000000000000 ? 1000000000 : head>=1000000000000000 ? 100000000 :
        head>=100000000000000 ? 10000000 : head>=10000000000000 ? 1000000 :
        head>=1000000000000 ? 100000 : head>=100000000000 ? 10000 : head>=10000000000 ? 1000 : 100;
    [tail,next,divisor] tail[0]=tail[0]==1 || next%divisor!=0 ? 1 : 0;
    [head,next,divisor] return head*(1000000000/divisor)+next/divisor;
}

// Both endpoints initially use their own decade. If a power of ten
// lies inside the rounding interval the shortest candidate starts at
// that power, unless the upper tie itself belongs to the next key.
intent RefAlign<i64>(windowEnds[2]:9999999999999999..100000000000000000,
        lowerOrder:-324..308, upperOrder:-324..308) -> -324..308 {
    uses [];
    requires lowerOrder<=upperOrder && upperOrder<=lowerOrder+1 &&
        (windowEnds[1]<10000000000000000 ? lowerOrder<upperOrder && windowEnds[0]<100000000000000000 :
            lowerOrder<upperOrder || windowEnds[0]<=windowEnds[1]) && windowEnds[0]>=10000000000000000 &&
        windowEnds[1]<100000000000000000;
    updates windowEnds[0]=lowerOrder<upperOrder && windowEnds[1]>=10000000000000000 ? 10000000000000000 : windowEnds[0];
    updates windowEnds[1]=windowEnds[1]<10000000000000000 ? 99999999999999999 : windowEnds[1];
    ensures result==(windowEnds[1]<10000000000000000 ? upperOrder-1 : upperOrder);
}
proc refAlign implements RefAlign {
    [windowEnds] var openEnd=windowEnds[1]<10000000000000000 ? 1 : 0;
    [windowEnds,lowerOrder,upperOrder,openEnd] windowEnds[0]=lowerOrder<upperOrder && openEnd==0 ? 10000000000000000 : windowEnds[0];
    [windowEnds,openEnd] windowEnds[1]=openEnd==1 ? 99999999999999999 : windowEnds[1];
    [upperOrder,openEnd] return openEnd==1 ? upperOrder-1 : upperOrder;
}

// The exact coefficient uses fewer than 17 + 1076*0.7 < 771 digits.
// The two endpoints reuse the same 86 limbs, without allocating files.
buffer refDecimal[86];
buffer refEnds[2];
buffer refTail[1];
buffer refPower[1];
unverified proc refWrite(key) uses [put,realExponent,realSignificand,refEndpoint,refDecimal,refProduct,error,refEnds,refEndpointDigits,refShorten,capture,num,finish,refPoint,refMantissa,refPower,refFactor,refTail,refWindow,refPlaces,refAlign] {
    [key] if (!key) { [put] return put("0.0"); }
    [key] if (key<0) { [put] put("-"); [key] key= -key; }
    [realExponent,key] var expField=realExponent(key);
    [realSignificand,key] var mantissa=realSignificand(key);
    [expField] var power=expField-1077;
    [] var edge10=0;
    [] var side=0;
    [side] while (side<=1) {
        [refEndpoint,mantissa,expField,side] var n=refEndpoint(mantissa,expField,side);
        [refDecimal,n] refDecimal[0]=n%1000000000;
        [refDecimal,n] refDecimal[1]=n/1000000000;
        [refDecimal] var used=1+(refDecimal[1]!=0);
        [refPower,power] refPower[0]=power;
        [refPower] while (refPower[0]) {
            [refFactor,refPower] var factor=refFactor(refPower);
            [] var carry=0;
            [] var block=0;
            [block,used] while (block<used) {
                [refProduct,refDecimal,block,factor,carry] carry=refProduct(refDecimal[block,1],factor,carry);
                [block] block=block+1;
            }
            [carry] if (carry) {
                [used] if (used>=86) { [error] error("decimal-width"); }
                [refDecimal,used,carry] refDecimal[used]=carry;
                [used] used=used+1;
            }
        }
        [refDecimal,used] var leading=refDecimal[used-1];
        [used,power,refPlaces,leading] var decimalOrder=(used-1)*9+(power<0 ? power : 0)+refPlaces(leading);
        [leading,used,refDecimal] var firstPair=leading*1000000000+(used>=2 ? refDecimal[used-2] : 0);
        [used,refDecimal] var third=used>=3 ? refDecimal[used-3] : 0;
        [refTail] refTail[0]=0;
        [used,refTail] while (used>3 && !refTail[0]) {
            [used] used=used-1;
            [refTail,refDecimal,used] refTail[0]=refDecimal[used-3]!=0;
        }
        [refWindow,firstPair,third,refTail] var head=refWindow(firstPair,third,refTail);
        [refEnds,side,refEndpointDigits,head,refTail,key] refEnds[side]=refEndpointDigits(head,refTail[0],key%2,side);
        [side] if (!side) { [decimalOrder] edge10=decimalOrder; }
        else { [refAlign,refEnds,edge10,decimalOrder] edge10=refAlign(refEnds,edge10,decimalOrder); }
        [side] side=side+1;
    }
    [] var middle=0;
    [middle] while (!middle) {
        [refShorten,refEnds] middle=refShorten(refEnds[0,1],refEnds[1,1]);
    }
    [capture] capture();
    [num,middle] num(middle);
    [finish] var significant=finish();
    [refPoint,edge10] var point=refPoint(edge10);
    [put,refMantissa,significant,point] stream put(refMantissa(significant,point,"000000000000000","0.0000"));
    [point,edge10] if (point!=edge10+1) { [put] put("e"); [num,edge10] num(edge10); }
    [] return 0;
}
