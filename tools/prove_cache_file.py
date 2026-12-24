"""Check the Windows cache file boundaries on the preprocessed C AST.

The OS supplies synchronous file operations. A successful publication means
both byte counts, handle close and rename succeeded. A failed deletion can
leave a sibling file behind. No durability or filesystem isolation is proved.
"""
from prove_capture_cache import body, check, require


FILE_ASSUMPTIONS = {
    "cache_image": [
        "single initialization after cache_close registration",
        "Windows module filename contract and standard binary I/O on a stable executable",
        "32-bit DWORD, 16-bit wchar_t and enough stack for the module path",
    ],
    "cache_replace": [
        "immutable terminated store.path in the string pool and eight readable cache_tag bytes",
        "sealed.pbData readable for 0 < sealed.cbData < CACHE_BYTES + 4096",
        "32-bit DWORD, standard snprintf and synchronous Windows file operations",
        "distinct stable paths under exclusive ownership from successful creation to rename or deletion",
    ],
    "cache_close": [
        "single exit callback with no later cache use",
        "each non-null owned allocation is live, distinct and from its matching allocator",
    ],
}


def check_image(functions):
    image = body(functions, "cache_image", "int cache_image(void)")
    # A truncated module path need not contain a NUL. Only a nonempty
    # result strictly within the buffer can reach the binary open.
    check(image[:5], """
        wchar_t file[32768];
        DWORD len=GetModuleFileNameW(NULL,file,32768);
        if (!len || len>=32768) return 0;
        FILE *exe=_wfopen(file,L"rb");
        if (!exe) return 0;
    """, "executable path and open")
    check(image[5:7], """
        long n=fseek(exe,0,SEEK_END) ? -1 : ftell(exe);
        int ok=0;
    """, "executable size acquisition")
    # No partially read image can succeed. Even on short read or close
    # failure the allocation remains reachable by the exit callback.
    check(image[7:8], """
        if (n>0 && n<=16*1024*1024 && !fseek(exe,0,SEEK_SET)) {
            store.image.pbData=malloc((size_t)n);
            store.image.cbData=(DWORD)n;
            ok=store.image.pbData && fread(store.image.pbData,1,(size_t)n,exe)==(size_t)n;
        }
    """, "executable allocation and complete read")
    check(image[8:], "if (fclose(exe)) ok=0; return ok;", "executable close status")


def check_replace(functions):
    replace = body(functions, "cache_replace", "int cache_replace(DATA_BLOB sealed)")
    check(replace[:5], """
        size_t n=strlen(store.path);
        char *pending=malloc(n+24);
        if (!pending) return 0;
        memcpy(pending,store.path,n);
        memcpy(pending+n,".tmp",5);
    """, "sibling path allocation and terminator")
    # Never acquire an existing sibling. A collision permits one retry,
    # only after formatting a complete process-specific suffix.
    create = "CreateFileA(pending,GENERIC_WRITE,0,NULL,CREATE_NEW,FILE_ATTRIBUTE_NORMAL,NULL)"
    check(replace[5:8], f"""
        HANDLE out={create};
        if (out==INVALID_HANDLE_VALUE && GetLastError()==ERROR_FILE_EXISTS) {{
            int len=snprintf(pending+n,24,".tmp.%lu",(unsigned long)GetCurrentProcessId());
            if (len>0 && len<24) out={create};
        }}
        int ok=0;
    """, "exclusive sibling creation")
    # The short-circuit chain tests each byte count before reusing written.
    # Close exactly once regardless of the result. The caller reserves 2
    # for an unchanged snapshot, so normalize a successful Windows BOOL.
    check(replace[8:9], """
        if (out!=INVALID_HANDLE_VALUE) {
            DWORD written=0;
            ok=WriteFile(out,cache_tag,8,&written,NULL) && written==8 &&
               WriteFile(out,sealed.pbData,sealed.cbData,&written,NULL) && written==sealed.cbData;
            if (!CloseHandle(out)) ok=0;
            if (ok) ok=MoveFileExA(pending,store.path,MOVEFILE_REPLACE_EXISTING)!=0;
            if (!ok) DeleteFileA(pending);
        }
    """, "complete writes, close, rename and owned cleanup")
    check(replace[9:], "free(pending); return ok;", "release sibling path and return status")


def check_bounds(capacity):
    from prove_runtime import ONE, OFF, LEN, N, entails
    require(isinstance(capacity, int) and capacity >= 2, "string pool extent")
    zero, word = ONE.times(0), ONE.times(2**32 - 1)
    signed = ONE.times(2**31 - 1)
    # Lengths returned by GetModuleFileNameW exclude the terminator on
    # success. fread uses one-byte items, so no size multiplication wraps.
    path = ONE.times(32768)
    entails((ONE-LEN, LEN+ONE-path), ((LEN+ONE).times(2)-word, (LEN+ONE).times(2)-path.times(2)),
            "wide module path including terminator")
    maximum = ONE.times(16*1024*1024)
    entails((ONE-N, N-maximum), (maximum-signed, N-signed, N-word),
            "executable size as long, size_t and DWORD")

    # The path terminator is in the private pool. Allocate room for either
    # suffix, including its NUL, and bound even a failed formatting attempt.
    source = (zero-OFF, zero-LEN, OFF+LEN+ONE-ONE.times(capacity))
    extra = ONE.times(24)
    end = LEN + extra
    longest = ONE.times(len(".tmp.") + len(str(2**32 - 1)) + 1)
    entails(source, (end-word, LEN+ONE.times(5)-end, LEN+longest-end, LEN+ONE-end),
            "cache sibling name and process ID")
    entails(source + (ONE-N, N+ONE-extra), (LEN+N+ONE-end, LEN+N+ONE-word),
            "formatted path including terminator")
    # The caller passes a nonempty, bounded byte span. Each transfer fits
    # DWORD and the entire file fits the reader's tag plus payload budget.
    limit = ONE.times(2*1024*1024 + 4096)
    tag = ONE.times(8)
    entails((ONE-N, N+ONE-limit), (N-word, tag+N-word, tag+N+ONE-(tag+limit)),
            "cache file output extent")


def prove_files(functions, capacity):
    check_image(functions)
    check_replace(functions)
    # No borrowed strings, aliases into old data or already-published
    # payloads are released here. The old buffer uses a separate allocator.
    check(body(functions, "cache_close", "void cache_close(void)"), """
        free(store.pending_key);
        free(store.image.pbData);
        free(store.next);
        if (store.old.pbData) LocalFree(store.old.pbData);
    """, "exit allocation ownership")
    check_bounds(capacity)
