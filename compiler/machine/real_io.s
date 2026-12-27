# Binary64 text conversion for the AMD64 entry of a compiled program.
# The compiler emits these bytes from machine/runtime.cl. The optional
# tools/real_io.sh audit compares both entry offsets and every byte.
#
# A value is an ordered key: the IEEE 754 magnitude bits with the sign
# of the integer. Every conversion is exact: decimal text is rounded
# once, to nearest with ties to even, and a written value is the
# shortest decimal that reads back as the same key.
#
# No routine touches memory outside its own stack frame, the input text
# and the output span. RBX, RBP, RDI and R12..R15 survive real_scale
# and real_read. real_write advances RDI.

        .intel_syntax noprefix
        .text

# RBX = 10^RCX for RCX in 0..19.
real_pow10:
        mov     ebx, 1
        test    ecx, ecx
        jz      2f
1:      lea     rbx, [rbx+rbx*4]
        add     rbx, rbx
        dec     ecx
        jnz     1b
2:      ret

# ECX = next character of the text at RSI. R9D is its width in bytes.
real_getc:
        cmp     r9d, 2
        je      1f
        movzx   ecx, byte ptr [rsi]
        inc     rsi
        ret
1:      movzx   ecx, word ptr [rsi]
        add     rsi, 2
        ret

# RAX = magnitude of RAX * 10^RCX, for 0 < RAX < 2^63. Zero when the
# product is below half of the smallest value, -1 when it is not finite.
# The product is held exactly in 24 limbs. A negative exponent divides
# the significand shifted left by 1280 bits, keeping a nonzero remainder
# as a sticky flag. Sixty-four leading bits and the flag decide rounding.
real_scale:
        push    rbx
        push    rdi
        push    rbp
        sub     rsp, 192
        mov     rbp, rsp
        mov     r8, rax
        mov     r9, rcx
        xor     eax, eax
        mov     rdi, rsp
        mov     ecx, 24
        cld
        rep stosq
        xor     r10d, r10d
        xor     r11d, r11d
        cmp     r9, 310
        jg      scale_overflow
        cmp     r9, -345
        jl      scale_zero
        test    r9, r9
        js      scale_divide
        mov     [rbp], r8
scale_multiply:
        test    r9, r9
        jz      scale_normalize
        mov     rcx, r9
        cmp     rcx, 19
        jbe     1f
        mov     ecx, 19
1:      sub     r9, rcx
        call    real_pow10
        xor     esi, esi
        xor     edi, edi
2:      mov     rax, [rbp+rdi*8]
        mul     rbx
        add     rax, rsi
        adc     rdx, 0
        mov     [rbp+rdi*8], rax
        mov     rsi, rdx
        inc     edi
        cmp     edi, 24
        jb      2b
        jmp     scale_multiply
scale_divide:
        mov     [rbp+160], r8
        mov     r11d, 1280
        neg     r9
scale_quotient:
        test    r9, r9
        jz      scale_normalize
        mov     rcx, r9
        cmp     rcx, 19
        jbe     1f
        mov     ecx, 19
1:      sub     r9, rcx
        call    real_pow10
        xor     edx, edx
        mov     edi, 24
2:      dec     edi
        mov     rax, [rbp+rdi*8]
        div     rbx
        mov     [rbp+rdi*8], rax
        test    edi, edi
        jnz     2b
        or      r10, rdx
        jmp     scale_quotient
scale_normalize:
        mov     edi, 23
1:      cmp     qword ptr [rbp+rdi*8], 0
        jne     2f
        dec     edi
        jns     1b
        jmp     scale_zero
2:      mov     rax, [rbp+rdi*8]
        xor     edx, edx
        test    edi, edi
        jz      3f
        mov     rdx, [rbp+rdi*8-8]
3:      bsr     rcx, rax
        mov     esi, edi
        shl     esi, 6
        add     esi, ecx
        sub     esi, r11d
        mov     r8, rdx
        xor     ecx, 63
        shld    rax, rdx, cl
        shl     r8, cl
        or      r10, r8
        sub     edi, 2
        js      5f
4:      or      r10, [rbp+rdi*8]
        dec     edi
        jns     4b
# RAX holds 64 significant bits, ESI the exponent of the leading one.
5:      cmp     esi, 1023
        jg      scale_overflow
        mov     ecx, 11
        cmp     esi, -1022
        jge     6f
        mov     ecx, -1011
        sub     ecx, esi
        cmp     ecx, 64
        ja      scale_zero
        mov     esi, -1022
6:      mov     rdx, rax
        xor     r8d, r8d
        cmp     ecx, 64
        je      7f
        mov     r8, rax
        shr     r8, cl
        neg     ecx
        add     ecx, 64
        shl     rdx, cl
7:      movabs  rax, 0x8000000000000000
        cmp     rdx, rax
        jb      9f
        ja      8f
        test    r10, r10
        jnz     8f
        test    r8b, 1
        jz      9f
8:      inc     r8
# The quotient carries its leading bit into the exponent field.
9:      movsxd  rax, esi
        add     rax, 1022
        shl     rax, 52
        add     rax, r8
        movabs  rdx, 0x7ff0000000000000
        cmp     rax, rdx
        jb      scale_done
scale_overflow:
        mov     rax, -1
        jmp     scale_done
scale_zero:
        xor     eax, eax
scale_done:
        add     rsp, 192
        pop     rbp
        pop     rdi
        pop     rbx
        ret

# RBX = least significand of R14 digits whose value at exponent R13 is
# not below the key in R12, or 10^R14 when there is none. ZF is set iff
# that value is the key itself.
real_probe:
        mov     ecx, r14d
        dec     ecx
        call    real_pow10
        lea     rbp, [rbx+rbx*4]
        add     rbp, rbp
1:      cmp     rbx, rbp
        jae     2f
        mov     rax, rbx
        add     rax, rbp
        shr     rax, 1
        push    rax
        mov     rcx, r13
        sub     rcx, r14
        inc     rcx
        call    real_scale
        pop     rdx
        cmp     rax, r12
        jae     3f
        lea     rbx, [rdx+1]
        jmp     1b
3:      mov     rbp, rdx
        jmp     1b
2:      mov     rax, rbx
        mov     rcx, r13
        sub     rcx, r14
        inc     rcx
        call    real_scale
        cmp     rax, r12
        ret

# RAX = key of the text at RSI, whose characters are EDX bytes wide.
# CF rejects it. Accepted: blanks, a sign, digits, an optional point
# with digits, an optional exponent, then the terminator. At most 18
# significant digits. A nonzero value must stay finite and nonzero.
        .globl  real_read
real_read:
        push    rbx
        push    rdi
        mov     r9d, edx
        xor     r8d, r8d
        xor     edi, edi
        xor     ebx, ebx
        xor     r10d, r10d
read_blank:
        call    real_getc
        cmp     ecx, 32
        je      read_blank
        lea     eax, [rcx-9]
        cmp     eax, 4
        jbe     read_blank
        cmp     ecx, 43
        je      read_sign
        cmp     ecx, 45
        jne     read_whole
        or      r10d, 1
read_sign:
        call    real_getc
read_whole:
        lea     eax, [rcx-48]
        cmp     eax, 9
        ja      read_point
        or      r10d, 2
        cmp     edi, 18
        jae     1f
        lea     r8, [r8+r8*4]
        lea     r8, [rax+r8*2]
        test    r8, r8
        jz      2f
        inc     edi
        jmp     2f
1:      test    eax, eax
        jnz     read_fail
        inc     ebx
2:      call    real_getc
        jmp     read_whole
read_point:
        test    r10d, 2
        jz      read_fail
        cmp     ecx, 46
        jne     read_exponent
        call    real_getc
        lea     eax, [rcx-48]
        cmp     eax, 9
        ja      read_fail
read_fraction:
        lea     eax, [rcx-48]
        cmp     eax, 9
        ja      read_exponent
        cmp     edi, 18
        jae     1f
        lea     r8, [r8+r8*4]
        lea     r8, [rax+r8*2]
        dec     ebx
        test    r8, r8
        jz      2f
        inc     edi
        jmp     2f
1:      test    eax, eax
        jnz     read_fail
2:      call    real_getc
        jmp     read_fraction
read_exponent:
        mov     eax, ecx
        or      eax, 32
        cmp     eax, 101
        jne     read_end
        call    real_getc
        xor     r11d, r11d
        cmp     ecx, 43
        je      1f
        cmp     ecx, 45
        jne     2f
        inc     r11d
1:      call    real_getc
2:      lea     eax, [rcx-48]
        cmp     eax, 9
        ja      read_fail
        xor     edx, edx
3:      lea     eax, [rcx-48]
        cmp     eax, 9
        ja      4f
        # Keep the exponent beyond the largest command line or line
        # payload, so a long fractional prefix cannot cancel a truncated
        # exponent. One more digit still fits in a signed 32-bit register.
        cmp     edx, 10000000
        jae     5f
        lea     edx, [rdx+rdx*4]
        lea     edx, [rax+rdx*2]
5:      call    real_getc
        jmp     3b
4:      test    r11d, r11d
        jz      6f
        neg     edx
6:      add     ebx, edx
read_end:
        test    ecx, ecx
        jnz     read_fail
        xor     eax, eax
        test    r8, r8
        jz      read_done
        mov     rax, r8
        movsxd  rcx, ebx
        push    r10
        call    real_scale
        pop     r10
        test    rax, rax
        jz      read_fail
        cmp     rax, -1
        je      read_fail
        test    r10d, 1
        jz      read_done
        neg     rax
read_done:
        clc
        jmp     1f
read_fail:
        stc
1:      pop     rdi
        pop     rbx
        ret

# Write the key in RAX at RDI, which may advance up to R15. CF reports
# a full span. The text is a source literal: digits around a point, or
# one leading digit with an exponent outside 1.0e-5 .. 1.0e16.
# Frame: 0..39 text, 40 and 48 digit-count bounds, 56 least significand,
# 64..87 digits, 88 the saved limit.
        .globl  real_write
real_write:
        push    rbx
        push    rbp
        push    r12
        push    r13
        push    r14
        push    r15
        sub     rsp, 88
        mov     r12, rax
        mov     r15, rsp
        test    r12, r12
        jnz     1f
        mov     dword ptr [r15], 0x302e30
        add     r15, 3
        jmp     write_copy
1:      jns     2f
        neg     r12
        mov     byte ptr [r15], 45
        inc     r15
# Decimal exponent of the leading digit: an estimate from the binary
# exponent, corrected against exact powers of ten.
2:      mov     rax, r12
        shr     rax, 52
        sub     eax, 1023
        imul    eax, eax, 1233
        sar     eax, 12
        movsxd  r13, eax
3:      mov     eax, 1
        mov     rcx, r13
        call    real_scale
        cmp     rax, r12
        jbe     4f
        dec     r13
        jmp     3b
4:      mov     eax, 1
        lea     rcx, [r13+1]
        call    real_scale
        cmp     rax, r12
        ja      5f
        inc     r13
        jmp     4b
# A longer significand can only add solutions, so bisect the length.
5:      mov     qword ptr [rsp+40], 1
        mov     qword ptr [rsp+48], 17
6:      mov     rax, [rsp+40]
        cmp     rax, [rsp+48]
        jae     8f
        add     rax, [rsp+48]
        shr     rax, 1
        mov     r14, rax
        call    real_probe
        jne     7f
        mov     [rsp+48], r14
        jmp     6b
7:      lea     rax, [r14+1]
        mov     [rsp+40], rax
        jmp     6b
8:      mov     r14, [rsp+40]
        call    real_probe
        mov     [rsp+56], rbx
# Greatest significand of that length with the same key, then the middle.
        mov     ecx, r14d
        call    real_pow10
        lea     rbp, [rbx-1]
        mov     rbx, [rsp+56]
1:      cmp     rbx, rbp
        jae     3f
        mov     rax, rbx
        add     rax, rbp
        inc     rax
        shr     rax, 1
        push    rax
        mov     rcx, r13
        sub     rcx, r14
        inc     rcx
        call    real_scale
        pop     rdx
        cmp     rax, r12
        ja      2f
        mov     rbx, rdx
        jmp     1b
2:      lea     rbp, [rdx-1]
        jmp     1b
3:      add     rbx, [rsp+56]
        shr     rbx, 1
        mov     rax, rbx
        mov     ecx, r14d
        mov     esi, 10
4:      xor     edx, edx
        div     rsi
        add     dl, 48
        mov     [rsp+rcx+63], dl
        dec     ecx
        jnz     4b
        lea     rsi, [rsp+64]
        cmp     r13, 15
        jg      write_exponent
        cmp     r13, -5
        jl      write_exponent
        test    r13, r13
        js      write_small
        xor     ecx, ecx
1:      mov     al, 48
        cmp     ecx, r14d
        jae     2f
        mov     al, [rsi+rcx]
2:      mov     [r15], al
        inc     r15
        inc     ecx
        cmp     rcx, r13
        jle     1b
        mov     byte ptr [r15], 46
        inc     r15
        cmp     ecx, r14d
        jb      write_tail
        mov     byte ptr [r15], 48
        inc     r15
        jmp     write_copy
write_tail:
        mov     al, [rsi+rcx]
        mov     [r15], al
        inc     r15
        inc     ecx
        cmp     ecx, r14d
        jb      write_tail
        jmp     write_copy
write_small:
        mov     word ptr [r15], 0x2e30
        add     r15, 2
        mov     rcx, r13
        not     rcx
1:      test    ecx, ecx
        jz      2f
        mov     byte ptr [r15], 48
        inc     r15
        dec     ecx
        jmp     1b
2:      xor     ecx, ecx
        jmp     write_tail
write_exponent:
        mov     al, [rsi]
        mov     [r15], al
        mov     byte ptr [r15+1], 46
        add     r15, 2
        mov     ecx, 1
        cmp     r14d, 1
        ja      1f
        mov     byte ptr [r15], 48
        inc     r15
        jmp     2f
1:      mov     al, [rsi+rcx]
        mov     [r15], al
        inc     r15
        inc     ecx
        cmp     ecx, r14d
        jb      1b
2:      mov     byte ptr [r15], 101
        inc     r15
        mov     rax, r13
        test    rax, rax
        jns     3f
        neg     rax
        mov     byte ptr [r15], 45
        inc     r15
3:      cmp     eax, 100
        jb      4f
        mov     ecx, 100
        xor     edx, edx
        div     ecx
        add     al, 48
        mov     [r15], al
        inc     r15
        mov     eax, edx
        jmp     5f
4:      cmp     eax, 10
        jb      6f
5:      mov     ecx, 10
        xor     edx, edx
        div     ecx
        add     al, 48
        mov     [r15], al
        inc     r15
        mov     eax, edx
6:      add     al, 48
        mov     [r15], al
        inc     r15
write_copy:
        mov     rcx, r15
        sub     rcx, rsp
        mov     r15, [rsp+88]
        mov     rdx, r15
        sub     rdx, rdi
        cmp     rcx, rdx
        ja      1f
        mov     rsi, rsp
        cld
        rep movsb
        clc
        jmp     2f
1:      stc
2:      lea     rsp, [rsp+88]
        pop     r15
        pop     r14
        pop     r13
        pop     r12
        pop     rbp
        pop     rbx
        ret
