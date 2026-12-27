# 堆積陣列、浮點和向量的後端差異

Windows、Linux AMD64 和 macOS ARM64 皆可執行同一份 [Codelang 參考前端](../compiler/reference.clproj)。`clref` 共用 AMD64 編譯器的單檔解析、驗證和向量展開。下表分開列出原生產碼與直譯能力，Mac 欄已在 Apple A18 Pro 實機核對。

參考前端可以直接檢查和執行單檔整數 `match`，也可讀取 `clself` 的程式圖與展開後的 `proc`。三種輸入共用分支斷言與依賴檢查，以下三次執行都會輸出 `partial`。

```sh
./clref run examples/input_result.cl inputResult data 2 --strict
./clself graph examples/input_result.cl > input.graph
./clref run input.graph inputResult data 2 --strict
./clself source input.graph > expanded.cl
./clref run expanded.cl inputResult data 2 --strict
```

| 輸入 | AMD64 原生 | Mac ARM64 原生 | `clref emit-c` | `clref run` |
| --- | --- | --- | --- | --- |
| [heap.cl](../examples/heap.cl) 的堆積陣列 | 已執行 | 直接執行 `heapBack` 和 `churn` | 已在 Windows 與 Linux 執行，核對配置及回收次數 | 已執行 `heapBack` 和 `churn` |
| [heap_regions.cl](../examples/heap_regions.cl) 的高位索引 | 已執行 | 已執行 | 未單獨驗收 | 已執行 `across` |
| [區域整數陣列移交](../examples/heap_move.cl) | 已執行 | 可直接編譯 `transfer` 和 `preserve` | 已在 Windows 與 Linux 執行 | 已執行 `transfer` |
| [變長借用](../examples/dynamic_views.cl)與[堆積回傳](../examples/heap_return.cl) | 可直接執行 `reflect`、`create` | `clarm` 可編譯 `reflect` 與 `create` | 已在 Windows 與 Linux 執行，包含容量不足和配置失敗 | 已驗收直接入口與受檢呼叫端 |
| [f64.cl](../examples/f64.cl) 的 binary64 | 已執行 | `clarm` 通過捨入、次正規數與十進位讀回 | 已在 Windows 與 Linux 執行，含次正規數與同值取偶 | 已執行 `tenths`、`mix` 與 `speed` |
| [f32.cl](../examples/f32.cl) 的 binary32 | 已執行 | `clarm` 通過轉型、位元與陣列寫回 | 已在 Windows 與 Linux 執行，含轉型、位元與寫回 | 已執行轉換、除法和陣列寫回 |
| [vectors.cl](../examples/vectors.cl) 的混合型別向量 | 已執行 | `clarm` 已執行四個入口及重疊寫入 | 四個入口均在 Windows 與 Linux 執行 | 四個入口均已執行 |
| [浮點堆積切片](../examples/simd_slice.cl) 的 `probe` | 已執行 | `clarm` 通過空切片與非零偏移量 | 在 Windows 與 Linux 執行，核對空切片與非零偏移量 | 已執行 |
| [integer_lanes.cl](../examples/integer_lanes.cl) 的整數向量原始碼 | 已執行 | 直接編譯並執行 | 已產生 C，在 Windows 與 Linux 執行 | 已執行 |
| 上列整數向量及單獨的 `halve` 展開為程式圖 | 已執行 | 兩者已在 Mac 原生執行 | 已產生 C | 已執行 |

## 在 Apple Silicon 執行

在 [Mac 離線套件](https://github.com/jason920612/codelang/releases/download/v1.404/codelang-1.404-macos-arm64.tar.gz)根目錄直接執行下列指令。

```sh
./clref run examples/heap_return.cl create 4 73 --strict
./clref run examples/dynamic_views.cl reflect 4 1 2 3 4 --strict
./clref run examples/f64.cl tenths --strict
./clref run examples/vectors.cl halve 9 -7 1000 -1000 --strict
./clref context examples/integer_lanes.cl prefixSum v --links
```

前四行依序輸出 `4 0 0 0 73`、`4 99 98 97 96`、`0.30000000000000004`、`0 4 -3 500 -500`。最後一行列出區域陣列 `v` 的依賴和讀寫位置。`clref` 會先驗證再直譯，使用稀疏儲存模擬堆積陣列，假定合法配置成功。它接受單檔來源和相容程式圖。整份輸入需符合參考前端的限制。

固定長度整數向量可以直接編成 ARM64 執行檔。`prefixSum` 的寫入與下一次讀取重疊，逐道執行後總和為 `26`。

```sh
./clself build examples/integer_lanes.cl prefixSum --strict -o lanes
./lanes 5
```

如需交叉核對兩個前端，可以用 `sh tools/arm64-graph.sh ./clref ./clself examples/integer_lanes.cl prefixSum checked`，再執行 `cmp lanes checked`。[建置腳本](../tools/arm64-graph.sh)使用 `clref` 展開向量，交由 `clself` 讀回純量程式圖。兩端都用 `--strict` 檢查依賴、契約與效果。產物會自行簽章，直接執行可得 `26`。若已有獨立核對的契約及效果基準，可依序把兩個路徑加在輸出檔名後。省略時從來源建立兩份臨時基準，只保證兩端一致。腳本結束時清掉程式圖和臨時基準。

Mac 也能直接編譯區域整數堆積陣列。以下兩個程式依序輸出 `42` 和 `1000`。後者每一輪都會明確釋放第一個陣列，並在離開迴圈本體時歸還第二個陣列。

```sh
./clself build examples/heap.cl heapBack --strict -o back
./back 1000000 999999 42
./clself build examples/heap.cl churn --strict -o churn
./churn 500000 1000
```

`transfer` 連續移交兩次，第二次保留唯讀狀態。下例以最大長度執行，輸出 `73`。`preserve` 另驗證移交前讀取的值與移交後一致，即使編譯時無法判斷兩個索引是否相同。

```sh
./clself build examples/heap_move.cl transfer --strict -o transfer
./transfer 1048576 73
```

在 Mac 編譯變長整數借用，請用套件中的 `clarm`。它和 `clref` 共用單檔驗證器，可從原始碼或第一版程式圖產生相同的獨立執行檔。下例依序輸出 `4 99 98 97 96`、`0`、`42`。前兩次呼叫會把所有可寫參數的元素依序接在回傳值之後。最後一次在同一塊堆積陣列上借用兩段相鄰區域，只有第一段可以寫入。

```sh
./clarm build examples/dynamic_views.cl reflect --strict -o reflect
./reflect 4 1 2 3 4
./reflect 0
./clarm build examples/dynamic_views.cl adjacent --strict -o adjacent
./adjacent 100000 200000
```

[堆積陣列驗收](macos_owned.sh)涵蓋直接建構、具名回傳、移交、預留與擴容。執行 `sh tests/macos_owned.sh ./clarm` 可核對全部 1,048,576 個回傳元素、容量不足時的原值，以及重複釋放與越界的編譯診斷。[建置範例](../bootstrap/SELF.md#mac-變長整數切片)也示範如何選擇 `ensures` 或 `allows` 的驗證模式。

`clarm check` 驗證程式的契約與依賴，`build` 另外檢查整份檔案是否能產生機器碼。在 [Mac 浮點與向量範例](../bootstrap/SELF.md#mac-浮點與向量)中，`clarm` 能直接編譯整份 `vectors.cl` 的任何入口。`clself` 的自舉子集仍會拒絕浮點宣告。若要獨立重建直譯器，參照[Mac 參考直譯器](../bootstrap/SELF.md#mac-參考直譯器)。

## 直接執行堆積陣列、浮點和向量

在儲存庫根目錄執行。套件已附 `clref`。若在 Git 工作目錄從 AMD64 種子重建，可先執行 `./clself build compiler/reference.clproj main --allow-procedures -o clref`。Windows PowerShell 7 使用 `.exe` 副檔名。

```sh
./clref check examples/integer_lanes.cl --strict
./clref run examples/integer_lanes.cl prefixSum 5 --strict
./clref run examples/vectors.cl halve 9 -7 1000 -1000 --strict
./clref run examples/f64.cl tenths --strict
./clref run examples/vectors.cl dot 1 1e-20 -1 1e-20 1 1 1 1 --strict
./clref emit-c examples/integer_lanes.cl prefixSum --strict > lanes.c
```

四個結果依序為 `26`、`0 4 -3 500 -500`、`0.30000000000000004` 和 `1.0e-20`。最後一例先將 1 與第一個微小值相加，捨入後仍是 1。再加上 −1 得到 0，最後才加上第二個微小值。只有另外編譯輸出的 C 才需要 C 工具鏈。

`clref` 接受單一受檢來源或第 1 版程式圖。可直接檢查表中各類程式及匯出契約、效果與程式圖。專案清單、原始豁免程序與第 2 版圖請使用原本的前端。原生參考版的檔案快取目前無法開啟，指定 `--incremental PATH` 時會提示並執行完整驗證。

整份輸入都要通過驗證。`run` 從選定的入口執行，支援整數、字串、有限浮點與定長、變長、堆積陣列。浮點數值採用與驗證器相同的有序整數表示，按運算順序個別捨入。輸出採用可讀回相同數值的最短有效位數，並沿用原生版固定小數和科學記號的切換規則。

下列三個範例依序輸出 `93`、`42` 和 `48`。最後一個例子要求把容量從 8 縮到 7，`reserve` 失敗後可繼續讀取原資料。

```sh
./clref run examples/heap_return.cl take 1048576 93 --strict
./clref run examples/dynamic_views.cl adjacent 100000 200000 --strict
./clref run examples/heap_capacity.cl resize 2 8 4 7 48
```

`resize` 的 `allows` 容許不同配置結果，故省略 `--strict`。直譯器按長度及容量判定 `reserve`。符合限制的請求一律成功，不模擬作業系統配置失敗。未寫入的格子讀為零。移動保留原資料，`release`、離開區塊與提前返回均回收原有儲存格。

直譯器每次執行最多求值一百萬次，超限報 `runtime-budget`。例如 `heap_builder.cl` 的 `last 100000` 逐格填值會超限，這類工作可改用 `clself build`。

### 命令列的變長陣列與具名堆積回傳

AMD64 的 `clself build` 產物、`clref run` 和 `clref emit-c` 產生的命令程式都按宣告順序讀取參數。先給長度，再在每個陣列的位置依序給出該長度的元素。長度為零時直接接下一個參數。若有具名回傳，最後的輸出陣列由程式配置並清零，不要在命令列傳入初值。缺少或多出參數、元素超出範圍及不符合前置條件都會被拒絕。

```sh
./clself build examples/dynamic_views.cl reflect --strict -o reflect
./reflect 3 0 27 100
./clself build examples/heap_return.cl create --strict -o create
./create 4 73
./clref run examples/dynamic_views.cl reflect 3 0 27 100 --strict
./clref run examples/simd_slice.cl shift 3 -2 0.25 2 --strict
./clref run examples/heap_return.cl create 4 73 --strict
./clref emit-c examples/heap_return.cl create --strict > create-command.c
```

| 入口 | 標準輸出 |
| --- | --- |
| [reflect](../examples/dynamic_views.cl) | `3 100 73 0` |
| [shift](../examples/simd_slice.cl) | `3 0.0 1.125 2.0` |
| [create](../examples/heap_return.cl) | `4 0 0 0 73` |

第一個值是函數結果，後面依參數順序列出更新後的可寫陣列。具名堆積回傳的第一個值為長度，接著是所有元素。若選擇編譯 `create-command.c`，用 `4 73` 執行便可得到同一行輸出。產生的程式自行管理陣列，無須提供獨立模組的配置回呼。Windows 上這些入口使用 LF 結尾。

每個陣列仍須符合契約，且最多 1,048,576 格。命令列輸入還受作業系統的引數大小限制。直譯器共用 524,287 筆稀疏儲存列，首次寫入非零值才需要一列，釋放整個陣列後可再用。列數或求值預算耗盡時報 `runtime-budget`。AMD64 原生命令程式每個參數各有獨立的配置，寫回輸出採用 64 KiB 緩衝區。`--events` 仍接收一個初始填充值，`--library` 仍需固定的參數佈局。

## 產生可獨立執行的 C11 程式

```sh
./clref emit-c examples/heap_return.cl take --strict > take.c
```

這個指令只輸出原始碼。若選擇用本機的 C11 編譯器建置 `take.c`，以 `1048576 93` 作為參數執行會輸出 `93`。產生的程式使用標準函式庫的 `calloc` 與 `free`，支援整數堆積陣列、變長借用、移動與具名回傳。一般配置失敗會輸出 `runtime: out of memory` 並以狀態碼 2 結束。`reserve` 失敗會保留原陣列，依程式指定的分支繼續。容量相同時直接移動，擴容時只複製可見的資料。

浮點運算和向量可從同一條命令輸出。下面以 Linux 和 Clang 示範如何另行執行 C 產物，預期輸出 `1.0e-20`。自舉、直譯和輸出 C 原始碼都不需要外部 C 編譯器。

```sh
./clref emit-c examples/vectors.cl dot --strict > dot.c
clang -std=c11 -O2 dot.c -lm -o dot
./dot 1 1e-20 -1 1e-20 1 1 1 1
```

Windows 上可選用本機 LLVM 和 Windows C 執行期執行同一個範例。使用原生 Windows 目標時，數學函數由 C 執行期提供。

```powershell
.\clref.exe emit-c examples/vectors.cl dot --strict > dot.c
clang -std=c11 -O2 -fuse-ld=lld dot.c -o dot.exe
.\dot.exe 1 1e-20 -1 1e-20 1 1 1 1
```

浮點 C 產物使用 IEEE 754 binary32 與 binary64、最近偶數捨入和 C 標準數學函式庫。它保留已驗證常值的位元，每次運算後先捨入再傳給下一步。標準輸出採用與直譯器相同的最短有效位數規則。請停用快速數學最佳化。產物會拒絕定義了 `__FAST_MATH__` 或使用額外求值精度的平台。每個受檢函數的數值參數在產生的 C 內部以整數傳遞，請透過產物的命令列指定一般十進位值。

所有 C 輸出命令都會驗證整份來源。指定的契約與效果基準也要與整份檔案相符。產碼時，編譯器從入口沿明列的依賴找到所有直接或間接呼叫的函數，只輸出這些函數的本體。其他函數用到的堆積陣列、變長參數或浮點型別不會阻止獨立模組輸出。

例如，`vectors.cl` 同時定義浮點內積和整數向量除法。以下指令可以直接匯出整數入口，無須複製宣告或刪掉浮點函數。

```sh
./clref emit-header examples/vectors.cl halve --strict > halve.h
./clref emit-module examples/vectors.cl halve --strict > halve.c
```

C 呼叫端可用 `struct cl_arg_halve_0 input = {{9, -7, 1000, -1000}};` 建立參數。呼叫 `cl_api_halve(input)` 後，結果的 `status` 和 `value` 都為 0，`updated.data` 依序是 4、−3、500、−500。原參數保持不變。

## 在獨立 C 模組借用變長切片

[reflectLocal](../examples/dynamic_views.cl) 的入口接收長度和一個整數，將六格區域陣列中的一段借給 `reflect`。兩端保留的格子不在借用範圍內。編譯器在產碼前檢查切片長度、寫入權限和整段更新。提供給 C 呼叫端的參數與回傳結構仍是固定大小。

```sh
./clref emit-header examples/dynamic_views.cl reflectLocal --strict > reflect.h
./clref emit-module examples/dynamic_views.cl reflectLocal --strict > reflect.c
```

在 C 端引入 `reflect.h` 後呼叫 `cl_api_reflectLocal(0,27)`，結果的 `status` 為 0，`value` 為 27。把長度改成 4，`value` 為 73。長度 5 超出契約範圍，`status` 為 1，`value` 為 0。相同的標頭也能搭配 `emit-parallel`。這個範例不需要堆積配置器。

### 直接借用 C 呼叫端的整數陣列

`emit-header`、`emit-module` 和 `emit-parallel` 也可直接匯出 [reflect](../examples/dynamic_views.cl)。在 C 端用 `data` 指向第一個借出的元素，用 `length` 傳入元素個數。下面的程式只更新中間兩格。

```sh
./clref emit-header examples/dynamic_views.cl reflect --strict > reflect.h
./clref emit-module examples/dynamic_views.cl reflect --strict > reflect.c
```

```c
#include "reflect.h"

int main(void) {
    long long data[] = {-1, 27, 90, -2};
    struct cl_arg_reflect_1 span = {data + 1, 2};
    struct cl_result_reflect r = cl_api_reflect(2, span);
    return r.status || r.value != 2 || data[0] != -1 || data[1] != 73 ||
           data[2] != 10 || data[3] != -2;
}
```

- `length` 的型別是 `unsigned long long`，須與契約指定的整數參數相等。長度為零可用空指標。其他情況須提供整段有效且對齊的 `long long` 陣列，在呼叫期間保持存活，並避免其他執行緒同時修改。C 模組無法從指標判斷實際容量。
- 唯讀借用使用 `const long long *`。兩段唯讀借用可重疊。若任一段可寫，非空範圍須分離，相鄰範圍可以共用同一個底層陣列。模組不持有借用的記憶體，也不會為借用呼叫配置器。
- 長度、空指標、元素範圍或重疊檢查失敗時，`status` 為 1。前置條件不成立時為 2。上述拒絕都發生在第一筆寫入之前。`status` 為 0 時，變長陣列直接原地更新，固定長度陣列的更新仍放在結果結構中。可寫參數有多個時，固定陣列欄位按原參數位置編號。參見[混合參數範例](amd64_module_views.cl)和 [C 呼叫端](amd64_module_views.c)。

### 借用變長浮點陣列與取得堆積回傳

`emit-header`、`emit-module` 和 `emit-parallel` 都支援 [shift](../examples/simd_slice.cl) 的變長浮點陣列與 [create](../examples/heap_return.cl) 的具名堆積回傳。兩種入口都需要下節的宿主配置介面。[完整 C 呼叫端](amd64_module_storage.c)示範了轉換、失敗及所有權移交。

```sh
./clref emit-header examples/simd_slice.cl shift --strict > shift.h
./clref emit-module examples/simd_slice.cl shift --strict > shift.c
./clref emit-header examples/heap_return.cl create --strict > create.h
./clref emit-module examples/heap_return.cl create --strict > create.c
```

```c
#include "shift.h"
#include "create.h"

int example(void) {
    double a[] = {-2.0, 0.25, 2.0};
    struct cl_arg_shift_1 span = {a, 3};
    struct cl_result_shift s = cl_api_shift(3, span);
    if (s.status || s.value != 3 || a[1] != 1.125) return 1;

    struct cl_result_create r = cl_api_create(4, 73);
    if (r.status) return 2;
    int invalid = r.value != 4 || r.data[0] != 0 || r.data[3] != 73;
    cl_heap_release(r.data);
    return invalid;
}
```

- 變長參數的 `data` 指向對應的 `double` 或 `float` 陣列，唯讀借用加上 `const`。`length` 是元素個數。空借用允許空指標且不配置空間。每份非空浮點借用需要一個等長的轉換區塊，成功後才寫回可寫陣列。所有借用均按 AMD64 的平面位址檢查位元組範圍，包含不同元素寬度的部分重疊。
- 在 `-> heap data` 的入口，最後一個具名陣列由模組配置並清零。C 端呼叫時省略該參數。成功後 `value` 為邏輯長度，`data` 是呼叫端擁有的陣列。長度為零仍持有一格，須按下表釋放一次。複製回傳結構不會複製陣列。
- `status` 為 1 表示輸入或浮點環境不合規，2 表示前置條件失敗，3 表示公開介面的轉換或回傳空間配置失敗。這些情況都會保留呼叫端輸入，回收已配置的暫存區塊，具名結果的 `data` 為空指標。程序本體內一般堆積配置失敗仍呼叫 `cl_heap_failure`。
- 宿主須讓借用的輸入在整次呼叫期間保持有效、對齊、可按宣告型別存取，配置回呼也不得修改輸入。所有配置區塊須與借用及其餘存活的區塊分離。陣列實際容量及釋放責任由宿主保證。

| 具名結果元素 | 產生結果的宿主配置函數 | 呼叫端釋放方式 |
| --- | --- | --- |
| `long long` | `cl_heap_acquire` | `cl_heap_release(r.data)` |
| `double` | `double *cl_heap_acquire_f64(unsigned long long cells)` | `cl_heap_release_f64(r.data)` |
| `float` | `float *cl_heap_acquire_f32(unsigned long long cells)` | `cl_heap_release_f32(r.data)` |

浮點結果需要額外一個符合元素型別的回傳區塊。只需實作標頭中宣告的介面，配置失敗回傳空指標。在命令列也可[直接傳入陣列或取得回傳結果](#命令列的變長陣列與具名堆積回傳)。進度見 [#27](https://github.com/jason920612/codelang/issues/27)。

## 在獨立 C 模組配置堆積陣列

```sh
./clref emit-header examples/heap.cl heapBack --strict > heap.h
./clref emit-module examples/heap.cl heapBack --strict > heap.c
```

呼叫端引入 `heap.h`，另行編譯 `heap.c`，並在連結時提供下列三個 C11 函數。當入口需要浮點切片轉換、具名堆積回傳，或可達的程序配置堆積陣列時，標頭會宣告這些函數。單純借用整數陣列不需要配置器。完整的驗收宿主見 [amd64_module_heap.c](amd64_module_heap.c)，其中的 `heap_api.h` 由[驗收腳本](backend_parity.sh)合併多個入口的標頭產生。

| 宿主函數 | 宿主須保證的行為 |
| --- | --- |
| `long long *cl_heap_acquire(unsigned long long cells)` | 取得 1 至 1,048,576 格可讀寫、依 `long long` 對齊且與其他存活區塊不重疊的空間。單位是元素。失敗時回傳空指標。 |
| `void cl_heap_release(long long *data)` | 收回一個仍有效的區塊。模組不會傳入空指標。 |
| `_Noreturn void cl_heap_failure(void)` | 一般配置失敗時終止執行，不可返回。模組不會自動展開呼叫堆疊。若宿主另行恢復執行，須自行清理所有中斷的呼叫仍持有的區塊。 |

模組會將取得的空間清零，邏輯長度為零時只要一格。呼叫 `cl_api_heapBack(4,2,42)` 會取得四格並在返回前釋放，結果為 `status == 0`、`value == 42`。輸入範圍和前置條件在配置前檢查。

[resize](../examples/heap_capacity.cl) 使用 `reserve`，允許多種結果，匯出時請省略 `--strict`。容量相同可以沿用原區塊。擴容失敗時保留原資料，執行程式明列的備援分支，不呼叫 `cl_heap_failure`。例如 `cl_api_resize(3,4,4,8,40)` 成功回傳 42，第二次配置失敗回傳 40，第一次配置失敗回傳 −1。

`emit-parallel` 沿用同一份標頭。需要管理陣列生命週期的程序按原順序執行。若多個執行緒同時呼叫配置器，宿主須確保上述介面可並行使用。

## 在獨立 C 模組使用浮點數

`clref` 可把 [vectors.cl](../examples/vectors.cl) 的 `dot` 匯出給 C 呼叫端。產生標頭和模組只需要 Codelang，兩個命令使用相同的來源和入口。

```sh
./clref emit-header examples/vectors.cl dot --strict > dot.h
./clref emit-module examples/vectors.cl dot --strict > dot.c
```

把以下內容存為 `use.c`，與 `dot.c` 分別編譯後連結。以 Clang 為例，可執行 `clang -std=c11 -O2 -ffreestanding -nostdinc -fno-builtin -c dot.c -o dot.o`，再執行 `clang -std=c11 use.c dot.o -o use`。範例依序累加，成功時結束碼為 0。

```c
#include "dot.h"

int main(void) {
    struct cl_arg_dot_0 x = {{1, 1e-20, -1, 1e-20}};
    struct cl_arg_dot_1 y = {{1, 1, 1, 1}};
    struct cl_result_dot r = cl_api_dot(x, y);
    return r.status || r.value != 1e-20;
}
```

- `f64` 對應 C 的 `double`，`f32` 對應 `float`，整數仍用 `long long`。陣列按值傳入。`vertexScale` 的結果為 `double`，寫回的兩個 `float` 放在 `r.updated.data`。多個可寫陣列使用原始參數編號，例如 `updated0` 與 `updated2`。
- `status` 為 1 表示參數或浮點環境檢查失敗，2 表示前置條件不成立。NaN、無窮大和超出參數範圍的值都會被拒絕。失敗時結果和寫回值均為零。呼叫端須使用 IEEE 754 binary32 與 binary64、同值取偶、保留次正規數及預設的浮點例外設定。請停用快速數學最佳化。
- 模組不引入標準標頭，平方根以整數逐位求出。連結名稱 `cl_entry_v4_…` 包含結果型別、參數數量、讀寫方向、精度與寬度。換用 `emit-parallel` 時沿用相同標頭。原有純整數入口的連結名稱不變。
- 無論是否加上 `--strict`，模組都拒絕直接或間接呼叫豁免實作。`--strict` 另拒絕檔內其他豁免和多解契約。

## 用原版前端讀取已展開的程式圖

[原版參考前端](../compiler/compiler.cl)仍使用原來的 C 自舉語法。直接讀取上述三類來源時會在解析階段停止。

在儲存庫根目錄以 AMD64 的 `clself` 產生程式圖。每個切片會依索引從小到大逐項展開，原契約與每條敘述的依賴都保留。下例只需要 Codelang。Windows PowerShell 7 請將可執行檔名稱加上 `.exe`。

```sh
./clself build compiler/compiler.cl main --allow-procedures -o reference
./clself graph examples/integer_lanes.cl --strict > lanes.json
./clself contracts examples/integer_lanes.cl --strict > contracts.json
./clself effects examples/integer_lanes.cl --strict > effects.json
./reference run lanes.json prefixSum 5 --strict --require-contracts contracts.json --require-effects effects.json
./reference emit-c lanes.json prefixSum --strict --require-contracts contracts.json --require-effects effects.json > lanes.c
```

第一道寫入 6，下一道讀取剛寫入的 6 並寫入 7，最後一道寫入 8。加上起點 5，結果是 **26**。若所有來源同時讀取，結果會不同。這條路徑要求整個輸入僅使用兩端都理解的型別和操作。浮點與堆積陣列不能藉由程式圖降為整數或固定陣列。

`--allow-procedures` 只用來建置含有豁免的參考前端。使用者程式在兩端都要通過 `--strict`。這裡取自同一原始碼的契約和效果用來檢查轉換一致性。若專案已有獨立審核的基準，請沿用該基準。

## 跨後端驗收

從儲存庫根目錄執行 [backend_parity.sh](backend_parity.sh)。只有驗收腳本使用 shell 工具，編譯器和產物一律以空白 `PATH` 執行。

| 指令 | 核對範圍 |
| --- | --- |
| `sh tests/backend_parity.sh native ./clself` | 在目前平台建置並執行原始語法，含零長度、最後一格、反覆配置、同值取偶、重疊寫入及左折疊。拒絕釋放後讀取、除數可能為零、切片寬度不符。 |
| `sh tests/backend_parity.sh reference ./clself` | 自行建置 `clref`，核對豁免清單、單檔驗證結果、堆積陣列與浮點的直譯和原生結果、浮點、向量及堆積陣列的 C 輸出、相依函數和不支援的功能診斷。 |
| `sh tests/amd64_reference_match.sh ./clself ./clref` | 比對原始 `match`、程式圖及展開來源的直譯結果，核對明確依賴、覆蓋、分支斷言、前向宣告、堆積配置及四種 C 輸出。 |
| `sh tests/backend_parity.sh portable ./clself` | 從 AMD64 產生整數程式圖，核對參考版讀回的圖、直譯結果和 C 輸出。刪除依賴、錯置契約或效果時必須拒絕。 |
| `sh tests/backend_parity.sh cross ./clself` | 在上述程式圖驗收外，使用現有交叉編譯器產生兩個 ARM64 Mach-O，核對格式和處理器標記。 |
| `sh tests/backend_parity.sh run ./clref` | 直接直譯原始語法，與 native 共用堆積陣列、浮點及向量的結果和拒絕案例。換成原版 `./clc` 時仍會在整數切片賦值停止。 |
| `sh tests/reference_pack.sh ./clself` | 在 AMD64 比對完整專案與單檔的程式圖、契約、效果、豁免及產物，並沿 `uses` 檢查每個豁免程序都能從 `main` 到達。 |
| `sh tests/macos_reference.sh ./clself ./clref` | 在 Mac 重建參考前端、比對摘要、執行共用數值案例、區域整數堆積陣列及兩份已簽章的整數向量程式。 |
| `sh tests/macos_numbers.sh ./clarm ./clref` | 比對原始碼與程式圖產物，執行共用浮點和逐道案例，逐字核對 1,896 個十進位值、浮點堆積回傳及位元表示。 |

選用本機 C 編譯器時，驗收還會另外編譯獨立模組和呼叫端。Linux 已實際核對寫回、越界拒絕及原參數不變。Windows 上這個額外的 Clang 呼叫端遭安全防護攔截，尚未完成執行驗收。請保留防護設定。省略第三個參數可單獨核對原生編譯器、參考前端及 C 文字。

已在 Windows 的 Git Bash 和 Linux 的 POSIX shell 執行共用驗收。Windows 可將以下指令的最後一項換成本機 Clang 的完整路徑。

```sh
sh tests/backend_parity.sh native ./clself.exe
sh tests/backend_parity.sh reference ./clself.exe '/c/Program Files/LLVM/bin/clang.exe'
```

兩端均核對浮點切片重疊寫入，要求每一格讀到前一格更新後的數值，並拒絕不等寬切片。Windows 和 Linux 原生自舉與直譯均不需要 C 編譯器。

如要另外執行輸出的 C，可在 `reference`、`portable` 或 `cross` 指令末尾加上本機 C 編譯器路徑。未指定時不呼叫外部編譯器。`reference` 指定 C 編譯器時另會核對十進位讀寫、平方根、單精度轉換與向量運算，計算配置次數、同時存活份數和回收餘額，並讓指定配置失敗以驗收回復行為。也會從獨立的 C 呼叫端核對固定入口的範圍檢查，以及模組內部借用空切片和非空切片的結果。直接公開的變長整數參數另核對長度、值域、寫入前拒絕、重疊、相鄰與最大長度。變長浮點參數和具名回傳另核對不同元素寬度的重疊、逐次配置失敗、釋放與所有權移交。浮點模組另核對跨型別寫回、平方根、標頭不相容、快速數學選項與範圍拒絕。原生記憶體回收另見 [AMD64 堆積驗收](amd64_heap.sh)。
