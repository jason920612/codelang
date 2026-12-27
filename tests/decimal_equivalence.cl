// Independent model of the signed arithmetic in mParseNumber. SUB ECX,48
// wraps at 32 bits before JA. Each JO checks the signed overflow flag.
// A positive magnitude of 2^63 fails either at NEG or at the next IMUL.
intent DecimalAgreement<i64>(x:-9223372036854775808..0, c:0..65535, neg:0..1) -> 1..1 {
    uses [DecimalStep,DecimalValue,ProductFits,SubtractionFits];
    ensures result==1;
}
proc decimalAgreement implements DecimalAgreement {
    [c] var d=c<48 ? 4294967296+c-48 : c-48;
    [d] if (d>9) {
        [c] assert c<48 || c>57;
        [c] if (c<=255) {
            [decimalStep,x,c,neg] assert decimalStep(x,c,neg)==1;
        }
        [] return 1;
    }
    [c] assert c>=48 && c<=57;
    [x] if (x< -922337203685477580) {
        [productFits,x] assert productFits(x,10)==0;
        [decimalStep,x,c,neg] assert decimalStep(x,c,neg)==1;
        [] return 1;
    }
    [productFits,x] assert productFits(x,10)==1;
    [x] var scaled=x*10;
    [x,c] if (x== -922337203685477580 && c>=56) {
        [c] if (c==57) {
            [subtractionFits,scaled,d] assert subtractionFits(scaled,d)==0;
            [decimalStep,x,c,neg] assert decimalStep(x,c,neg)==1;
            [] return 1;
        }
        [subtractionFits,scaled,d] assert subtractionFits(scaled,d)==1;
        [scaled,d] var edge=scaled-d;
        [edge] assert edge== -9223372036854775808;
        [productFits,edge] assert productFits(edge,10)==0;
        [neg] if (neg==0) {
            [subtractionFits,edge] assert subtractionFits(0,edge)==0;
            [decimalStep,x,c,neg] assert decimalStep(x,c,neg)==1;
        } else {
            [decimalStep,x,c,neg,edge] assert decimalStep(x,c,neg)==edge;
            [decimalValue,edge,neg] assert decimalValue(edge,neg)==edge;
        }
        [] return 1;
    }
    [subtractionFits,scaled,d] assert subtractionFits(scaled,d)==1;
    [scaled,d] var acc=scaled-d;
    [acc] assert acc> -9223372036854775808;
    [decimalStep,x,c,neg,acc] assert decimalStep(x,c,neg)==acc;
    [subtractionFits,acc] assert subtractionFits(0,acc)==1;
    [decimalValue,acc,neg] assert decimalValue(acc,neg)==(neg==1 ? acc : -acc);
    [] return 1;
}
