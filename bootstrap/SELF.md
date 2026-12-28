# Codelang 原生自舉套件

解壓後，在套件根目錄操作。每個平台只需一個已編好的 Codelang 種子。Windows 使用 `clself.exe`，Linux 和 macOS 使用 `clself`。Mac 套件另附單檔應用程式編譯器 `clarm`。建置應用程式只需對應的編譯器與應用程式來源。重建編譯器時還要保留 `compiler/` 內的來源和基準。

## 用編譯器驗證容量計算

在套件根目錄執行 `./clself check tests/guarded_affine.cl --strict`。其中的 `guardedExtent` 先限制容量，再計算位元組數。試著把回傳式的 `8*room+8` 改成 `8*room+7`，編譯器會在建置前拒絕。若有 POSIX shell，可用 `sh tests/guarded_affine.sh ./clself` 在暫存目錄驗收這項改動及其他錯誤範例，保留原檔。

再用 `./clself check tests/quotient_shift.cl --strict` 驗證有號整除。第一個例子允許正負輸入，要求 `n*8+24` 除以八後商為 `n+3`、餘數為零。把 24 改成 23 就會違反餘數斷言。有 POSIX shell 時可用 `sh tests/quotient_shift.sh ./clself` 一併檢查除數為零與溢位等反例。

執行 `./clself check tests/order_bounds.cl --strict`，可驗證多個比較共同限制區域變數的範圍。例如當 `x<=y`、`y<=z` 且 `z<=60`，就能把非負的 `x` 存入範圍為 `0..60` 的變數。可用 `sh tests/order_bounds.sh ./clself` 檢查顛倒順序的反例。AMD64 的 `clself` 另支援 `sh tests/order_bounds.sh ./clself --budget`，會核對驗證步數上限。

## Apple Silicon Mac

先在可信任的來源核對 `bootstrap/macos-arm64.sha256` 中的摘要。在套件根目錄可用 `shasum -a 256 -c SHA256SUMS` 核對三個執行檔。套件已把 `clself-macos-arm64` 命名為 `clself`。以下的 `codesign` 指令只用於核對成品。重建編譯器、編譯應用程式和寫入 ad hoc 簽章均由 Codelang 完成。

```sh
shasum -a 256 clself
codesign --verify --strict ./clself
./clself check examples/strings.cl --strict
./clself build examples/checkout.cl checkout --strict -o checkout
./checkout 80 30
./clself build compiler/macos.clproj machine --allow-procedures --self -o next
./next build compiler/macos.clproj machine --allow-procedures --self -o third
cmp clself next && cmp next third
```

`checkout` 應印出 `50`。三代 SHA-256 應一致。執行 `sh tests/macos_arm64.sh ./clself` 可另行驗證簽章、重建、基準拒絕、增量會話和執行期。

若使用舊版 Mac 種子搭配新版來源，請先用舊套件的摘要驗證種子。照上方指令建置 `next` 和 `third` 後，改用 `shasum -a 256 third` 比對新版的 `bootstrap/macos-arm64.sha256`。新舊產碼方式不同，從 `third` 起再自舉才會得到逐位元組相同的結果。

### Mac 變長整數切片

`clarm` 與 `clref` 共用單檔驗證器，與 `clself` 共用 ARM64 產碼器。輸入可以是受檢單檔或第一版程式圖。用 `--strict` 禁止豁免與多解。以下程式印出 `73`，相鄰的兩個元素保留原值。

```sh
./clarm build examples/dynamic_views.cl window --strict -o window
./window 100000 100002
```

套件已附上單檔重建來源與三份基準。從 Git 工作目錄重建時，先執行 `sh bootstrap/pack-arm64.sh compiler/arm64-packed`。這一步只整理來源，平日開發應用程式不需要執行。以下重建流程只使用套件內的編譯器，最後兩行核對結果。

```sh
./clself build compiler/arm64-packed/arm64.clproj machine --allow-procedures --self -o clarm-macos-arm64
shasum -a 256 -c bootstrap/application-arm64.sha256
cmp clarm clarm-macos-arm64
```

執行 `sh tests/macos_views.sh ./clself ./clarm` 可比對原始碼、程式圖和增量建置的機器碼，並檢查空切片、邊界、別名、寫回與受拒絕的輸入。
具名回傳由呼叫端配置記憶體。以下 `create` 輸出 `4 0 0 0 73`。`resize` 先為兩個元素保留四格，成功擴容時輸出 `82`，要求縮小容量時保留原陣列並輸出 `80`。它的 `allows` 契約也涵蓋配置失敗，因此使用一般驗證模式。

```sh
./clarm build examples/heap_return.cl create --strict -o create
./create 4 73
./clarm build examples/heap_capacity.cl resize -o resize
./resize 2 4 3 7 80
./resize 2 4 3 3 80
```

執行 `sh tests/macos_owned.sh ./clarm` 可核對零長度、最大長度、容量、移交、失敗分支與違規診斷。
### Mac 浮點與向量

用 `clarm` 把含有 `f64`、`f32` 或向量敘述的受檢單檔編成獨立的 ARM64 執行檔。支援十進位參數、轉型、平方根、浮點切片及具名回傳。以下程式依序印出 `10.438413361169102` 和 `9.375`。

```sh
./clarm build examples/f64.cl speed --strict -o speed
./speed 100 9.58
./clarm build examples/vectors.cl dot --strict -o dot
./dot 1 2 3 4 0.5 0.25 0.125 2
```

執行 `sh tests/macos_numbers.sh ./clarm ./clref` 可核對共用運算案例、十進位讀回、重疊寫入及無效輸入。浮點指令採用最接近值與同值取偶。向量依序執行各道，重疊的下一道可讀到先前寫入的值。Mac 的自舉與專案入口仍為 `clself`，只接受其整數和字串子集。

### Mac 參考直譯器

套件中的 `clref` 是 Apple Silicon 執行檔。它能讀取[堆積陣列、浮點和向量](tests/BACKENDS.md#在-apple-silicon-執行)的單檔來源。驗證後直接直譯，不需要安裝 C 工具鏈。以下各行依序輸出 `42`、`0.30000000000000004` 和 `1.0e-20`。

```sh
./clref run examples/heap.cl heapBack 1000000 999999 42 --strict
./clref run examples/f64.cl tenths --strict
./clref run examples/vectors.cl dot 1 1e-20 -1 1e-20 1 1 1 1 --strict
```

若要重建 `clref`，套件已提供 `compiler/reference-packed.cl`。在 Git 工作目錄才需要先執行 `LC_ALL=C awk -f bootstrap/pack-reference.awk compiler/reference.clproj > compiler/reference-packed.cl` 準備這份檔案。另可執行 `sh tests/macos_reference.sh ./clself`，讓腳本在暫存目錄完成同一流程和驗收。

```sh
./clself exemptions compiler/reference-packed.cl > ref-limits.json
cmp ref-limits.json compiler/reference.clproj.limits.json
./clself build compiler/reference-packed.cl main --allow-procedures \
    --require-contracts compiler/reference_contracts.json \
    --require-effects compiler/reference_effects.json -o clref-macos-arm64
shasum -a 256 -c bootstrap/reference-arm64.sha256
cmp clref clref-macos-arm64
```

`--allow-procedures` 允許重建參考直譯器本身的豁免部分。應用程式請用 `--strict`。Mac 的 `clself` 可直接讀取固定長度的整數向量原始碼，逐道驗證後產生 ARM64 執行檔。下例輸出 `26`。

```sh
./clself build examples/integer_lanes.cl prefixSum --strict -o lanes
./lanes 5
```

### 從 AMD64 產生第一顆 Mac 種子

若已有 Mac 種子，請直接使用上一節。首次移植可從 [1.331 的 Linux AMD64 種子](https://github.com/jason920612/codelang/releases/tag/v1.331)開始，在本版儲存庫根目錄執行下列指令。先核對儲存庫中 `bootstrap/amd64-stage2.sha256` 的 Linux 摘要。第一步產生在 Linux 執行的交叉編譯器，第二步直接產生已簽章的 ARM64 Mach-O。

```sh
./clself build compiler/macos.clproj machine --allow-procedures --self -o cross
./cross build compiler/macos.clproj machine --allow-procedures --self --target macos-arm64 -o clself-macos-arm64
sha256sum -c bootstrap/macos-arm64.sha256
```

將檔案以二進位方式複製到 Mac，命名為 `clself`，視需要執行 `chmod +x clself`。Mac 目標專案只輸出 ARM64 Mach-O。從 AMD64 執行交叉編譯器時須明列 `--target macos-arm64`。從 Mac 執行時可省略。

## Windows AMD64

```powershell
.\clself.exe check examples/strings.cl --strict
.\clself.exe build examples/checkout.cl checkout --strict -o checkout.exe
.\checkout.exe 80 30
.\clself.exe build compiler/self.clproj machine --allow-procedures --self -o next.exe
.\next.exe build compiler/self.clproj machine --allow-procedures --self -o third.exe
Get-FileHash clself.exe,next.exe,third.exe
```

## Linux AMD64

```sh
./clself check examples/strings.cl --strict
./clself build examples/checkout.cl checkout --strict -o checkout
./checkout 80 30
./clself build compiler/self.clproj machine --allow-procedures --self -o next
./next build compiler/self.clproj machine --allow-procedures --self -o third
sha256sum clself next third
```

`checkout` 應輸出 `50`。若來源與套件相同，三個同平台編譯器的 SHA-256 應一致。可以另行比對儲存庫中的 `bootstrap/rebuilt.sha256`。第一次執行請先確認種子的來源可信。

**AMD64 自舉來源已超過 1 MiB 和 1,024 個實作。** 可直接使用本版種子。持有 1.331 種子者可從第 4 步開始。更早的種子請從適用的步驟開始，每一步都使用該版本對應的完整來源。

1. 若只有 1.244.1，先用 1.248 的來源自舉兩代，核對 `bootstrap/amd64-stage0.sha256`。
2. 從 1.248 升級時，先用 [1.262 的來源](https://github.com/jason920612/codelang/releases/tag/v1.262)執行上方兩次建置。第一代仍有 1 MiB 限制。第二代可讀取 2 MiB，摘要應符合 `bootstrap/amd64-stage1.sha256`。
3. 從 1.262 升級時，使用 [1.331 的來源](https://github.com/jason920612/codelang/releases/tag/v1.331)連續建置兩次。第二代支援超過 1,024 個實作的混合專案，摘要應符合 `bootstrap/amd64-stage2.sha256`。
4. 核對 1.331 種子的摘要後，切換到本版來源。用新的輸出檔名再建置兩次，將第二代與 `bootstrap/rebuilt.sha256` 比對。

AMD64 `clself` 的單檔與 JSON 程式圖各以 2 MiB 為限。一般專案和模組專案每輪最多選取 1,024 份來源，預設合計最多 2 MiB 和 1,024 個有契約的實作。`--separate` 的限制見下方分批建置說明。每份輸入最多 1,048,576 個 LF。詞元表、運算式表和文字池仍有各自的上限。Linux 可用 `sh tests/amd64_input.sh ./clself` 核對讀入大小、行號與記憶體共用規則，用 `sh tests/amd64_capacity.sh ./clself` 核對運算式容量。

一般專案、單檔和第 2 版程式圖可在有契約的實作之後加上最多 1,024 個 `unverified proc`，兩類合計最多 1,408 個。`--strict` 仍會拒絕所有豁免。建置超過 1,024 個實作的混合專案前，請先用上述步驟取得 [1.331 種子](https://github.com/jason920612/codelang/releases/tag/v1.331)，可用 `bootstrap/amd64-stage2.sha256` 核對。Linux 可執行 `sh tests/amd64_procedures.sh ./clself` 核對數量限制、增量建置、自舉及豁免基準。

- `-o` 只建立新檔。重跑時請指定新名稱。編譯失敗不會先截斷舊檔。輸出階段若磁碟發生錯誤，請捨棄未完成的新檔。`-o -` 會把二進位資料寫到標準輸出，只適合能保留原始位元組的接收端。
- 在 AMD64 版 `build` 後面的選項加上 `--target windows-amd64` 或 `--target linux-amd64` 就能交叉編譯。從 Windows 複製到 Linux 後可能要補執行權限。
- `--allow-procedures` 只適用於明確豁免、沒有參數的程序入口。`--self` 另外啟用編譯器的檔案輸出介面，並逐項比對自舉專案的豁免清單。一般程式請省略這兩個選項。
- 重建其他版本的編譯器時，`--self` 會按目標來源選用介面。沒有宣告 `mNextOutput` 的舊專案只啟用基本輸出功能。宣告這個緩衝區的專案還需具備完整的增量驗證欄位。
- `clself` 內建檢查、診斷、程式圖、原始碼、契約和副作用輸出。執行單檔來源或在 Mac 使用 `context` 時，請使用套件中的 `clref`。Windows 請使用 `clref.exe`。

- 單一執行檔上限 2 MiB。編譯器和執行期仍有未證明的部分，不適合直接用於金融實盤。

## 在 AMD64 查詢函數與變數

Windows 使用 `.\clself.exe`，Linux 使用 `./clself`。先查詢直接呼叫者，再依變數名稱找讀寫和每次呼叫傳遞的參數。

```sh
./clself context examples/shop/shop.clproj netPrice --module Checkout
./clself context examples/inventory.cl twoOrders stock --links --strict
./clself context compiler/self.clproj showSource --locals
```

最後一條若只查同名變數 `j`，可用 `./clself context compiler/self.clproj showSource j`。全專案的 `--locals` 與 `--links` 都逐一輸出各函數的資料，不寫入索引。查詢支援契約、副作用、模組及事件基準。請不要搭配 `--separate` 或 `--incremental`。Linux 可用 `sh tests/amd64_context.sh ./clself` 比對前端並檢查模組與事件範圍。

## 在同一個程序重用證明

執行 `./clself check examples/checkout.cl --strict --incremental`。Windows 使用 `.\clself.exe`。第一輪立即檢查，之後每按一次 Enter 就重讀原始碼和基準。沒有修改時，第二輪會顯示 `incremental verified=0 proof_hits=2 bytes=0`。結束輸入即釋放快取。

若只調整某個函數的 `proof { split ... }`，編譯器仍會重驗它。驗證成功後，AMD64 可重用該函數已保存的機器碼。因此同一輪可以同時看到 `verified=1` 和 `compiled=0`。切點不合法時，這輪建置失敗。

`build` 也支援 `--incremental`。第一輪使用 `-o` 指定的路徑，後續每行輸入一個新的輸出檔名。路徑用 UTF-8，空白會保留，不加引號。若使用 `-o -`，傳入空行會再次輸出二進位資料。成功後標準錯誤的 `bytes` 會列出這次執行檔的長度。工具需同時讀取兩個輸出串流。任何一輪失敗都會結束程序。

AMD64 版建置時另列出重新產碼的函數數量 `compiled` 及重用數量 `code_hits`。未修改折抵範例時，第二輪應顯示 `native compiled=0 code_hits=2`。使用 `examples/delivery.clproj` 和入口 `delivery` 時，第二輪應顯示 `native compiled=0 code_hits=1`。前後兩輪共用 8 MiB 的機器碼快取。片段裝不下時，下一輪會重新產碼。若開啟 `--symbols`，這塊記憶體用於記錄符號，只重用證明。Linux 可執行 `sh tests/amd64_session.sh ./clself` 比對函數呼叫，再以 `sh tests/amd64_resources.sh ./clself` 檢查字串、區域陣列及事件處理。Mac 版只重用證明。每輪都會連結，快取不寫入磁碟。

Linux 可另以 `sh tests/amd64_encoding.sh ./clself` 核對暫存器、條件碼、區域變數位移、指令寫入、字串跨區與容量邊界、64 位元立即數、十進位讀寫與跳脫字元的編碼，以及 PE 和 ELF 的浮點數入口位置。腳本還會解讀普通命令、事件與分模組程式的入口，核對必填參數數量和 Windows 匯入位移。`sh tests/amd64_imports.sh ./clself` 另檢查 PE 與 ELF 的起始位置、重複初始化的處理與 Windows 匯入表。兩者使用套件內的自舉編譯器與來源，無須外部組譯器。

同一支腳本會將 `tests/decimal_equivalence.cl` 和 `compiler/numbers.cl` 的運算規則合在一起驗證，並核對位元組及 UTF-16 兩種十進位讀取器的跳轉。若要檢查編譯器內部的數字、跳脫字元處理和錯誤回傳，可執行 `sh tests/amd64_procedures.sh ./clself`。

字串部分會在 PE 和 ELF 核對比較、複製、串接、切片與長度五個入口。另可單獨執行 `./clself check tests/string_bounds.cl --strict`，檢查長度掃描、串接容量和切片範圍的算術證明。這些額外的驗收不會在自舉時執行。

若要獨立比對嵌入的浮點數讀寫程式與 `compiler/machine/real_io.s`，可在有 GNU binutils 的 Linux AMD64 主機執行 `sh tools/real_io.sh ./clself`。這是選用的開發者檢查。腳本比對所有位元組和兩個符號的位置，不會修改契約。編譯器和產生的程式都無須安裝這套工具。

執行 `sh tests/amd64_scale.sh ./clself` 可核對整數乘法證明。這個腳本會直接編譯共用的縮放契約，檢查正負倍率、整列十六個係數、超限時保留完整數值，以及編譯器能否拒絕錯誤的寫入。

Linux 和 macOS 可執行 `sh tests/match_rows.sh ./clself`，核對運算式的綁定來源、子節點順序和掃描範圍。腳本也會修改實作並確認原契約能拒絕這些改動。

## AMD64 帶資料的列舉

直接回傳可用 `./clself build examples/handle.clproj handle --strict --separate --require-records examples/handle.records.json -o handle`。執行 `./handle 8 1 42` 輸出 `42`，執行 `./handle 7 1 42` 輸出 `-8`。Linux 可用 `sh tests/amd64_variant_return.sh ./clself` 驗收。

用 `./clself build examples/import_result.clproj decode --strict --separate --require-records examples/import_result.records.json -o decode` 建置匯入範例。執行 `./decode 1 17` 應輸出 `-18`。Linux 可用 `sh tests/amd64_variant.sh ./clself` 驗收。

## AMD64 本地記錄

用 `./clself build examples/vertex_map.clproj edit --strict --separate --require-records examples/vertex_map.records.json -o translate` 建置單欄轉換範例。執行 `./translate 2 -10 -8 -0.5 0.75 168` 應輸出 `-18`。Linux 可用 `sh tests/amd64_record_map.sh ./clself` 驗收。

用 `./clself build examples/vertex_copy.clproj edit --strict --separate -o snapshot` 建置逐欄初始化與整筆複製範例。執行 `./snapshot 2 -18 -0.5 0.75 168` 應輸出 `-18`。範例會覆寫原本的陣列元素，並證明保存的值仍保有更新後的座標。Linux 可用 `sh tests/amd64_record_copy.sh ./clself` 驗收。

用 `./clself build examples/vertex.clproj edit --strict --separate -o edit` 建置 12 欄頂點範例。執行 `./edit 2 -18 -0.5 0.75 168` 應輸出 `-18`。可用 `./clself context examples/vertex.clproj edit mesh.normal.z --links` 查看欄位和索引，Linux 可用 `sh tests/amd64_local_records.sh ./clself` 驗收。

## AMD64 堆積陣列

用 `./clself build tests/heap_scope.cl repeat --strict -o scopes` 建置巢狀回傳範例。執行 `./scopes 1048576` 會得到 `36`。Linux 的 `sh tests/amd64_heap_capacity.sh ./clself` 會限制可用記憶體，檢查提前回傳和正常離開區塊時有沒有漏掉配置。

`[n] var data[heap n]: 0..9 = 0;` 的長度來自唯讀參數，上限 1,048,576 個元素。空間在宣告時向作業系統取得，在 `release`、區塊結束和 `return` 歸還。Linux 可執行 `sh tests/amd64_heap.sh ./clself` 驗收。Mac 可用 `./clself build examples/heap.cl heapBack --strict -o back` 直接建置。`./back 1000000 999999 42` 會輸出 `42`。以下擴容、堆積回傳及變長檢視範例的原生產碼限於 AMD64。

堆積驗收會將 `tests/heap_equivalence.cl` 與參考直譯器的容量規則合併驗證，並在同一個增量工作階段切換是否需要配置器。另可用 `sh tests/amd64_imports.sh ./clself` 核對 Windows 匯入表和系統呼叫位移。

同一個程序裡可寫 `[data,n] var next[move n]: 0..9 = data;` 把原配置移交給新名稱，舊名稱隨即失效。Mac 和 Linux 可用 `sh tests/heap_transfer.sh ./clself` 核對整數陣列移交、程式圖往返及增量編譯。Linux 可用 `sh tests/amd64_move.sh ./clself` 驗收唯讀權限、生命週期與受限記憶體下的移交。

要在配置失敗時保留舊資料，可用 `./clself build examples/heap_reserve.cl append -o append` 建置範例。配置成功時 `./append 2 3 52` 回傳 `54`，要求過大的 `./append 2 1048577 52` 則在原陣列修改舊值並回傳 `53`。Linux 可用 `sh tests/amd64_reserve.sh ./clself` 驗收初次配置與擴容失敗。

若要預留空間，可用 `./clself build examples/heap_capacity.cl batch -o batch` 建置，再執行 `./batch 1 1024 1048576 29`。首次配置成功時回傳 `31`，失敗時回傳 `-1`。Linux 可用 `sh tests/amd64_heap_capacity.sh ./clself` 驗收可見範圍、原地增加長度與釋放完整容量。

用 `./clself build examples/heap_builder.cl make --strict -o make` 建置堆積陣列的建構函數範例。執行 `./make 1000000 71` 會回傳 `71`。Linux 可用 `sh tests/amd64_heap_builder.sh ./clself` 驗收建構、移交及釋放。

用 `./clself build examples/heap_return.cl take --strict -o take` 建置傳回堆積陣列的範例。執行 `./take 1048576 87` 會回傳 `87`。Linux 可用 `sh tests/amd64_heap_return.sh ./clself` 驗收跨函數移交、預留容量和失敗分支。

動態切片可用 `./clself build examples/dynamic_views.cl window --strict -o window` 建置。`./window 100000 100002` 應回傳 `73`。Linux 可用 `sh tests/amd64_views.sh ./clself` 驗收整段更新、借用權限、區間外保留及修改匯入契約後的增量驗證。

也可以直接建置變長陣列入口。執行 `./clself build examples/dynamic_views.cl reflect --strict -o reflect` 後，`./reflect 3 0 27 100` 會輸出 `3 100 73 0`。具名回傳的輸出陣列由程式自行配置。執行 `./clself build examples/heap_return.cl create --strict -o create` 後，`./create 4 73` 會輸出 `4 0 0 0 73`。Windows 請使用 `.exe` 副檔名。

`./clself build examples/scene.clproj scene --separate -o scene` 建置可跨事件保存資料的範例。執行 `./scene 3 0 0` 後逐行輸入 `42`、`16`、`-1`，會依序收到 `1`、`2`、`42`。Linux 可用 `sh tests/amd64_event_views.sh ./clself` 驗收。

用 `./clself build examples/grow_scene.clproj scene --strict --separate -o growing` 建置可擴容的場景。執行 `./growing 1 0 0` 後依序輸入 `-42`、`2`、`-71`、`-1000001`，輸出應為 `1`、`2`、`2`、`42`。Linux 可用 `sh tests/amd64_event_reserve.sh ./clself` 驗收多次擴容、配置失敗與資料保存。

Linux 可用 `sh tests/amd64_simd.sh ./clself` 核對 Windows 和 Linux 產物的動態切片 SSE2 指令、增量重定位、奇數尾端與依序求值。

## 在 AMD64 按模組建置

泛型模組可用 `./clself build examples/slots_demo.clproj lookup --strict --separate --require-modules examples/slots_demo.modules.json -o lookup` 建置。執行 `./lookup 8123 21 100 98` 應輸出 `8123`。Linux 可用 `sh tests/amd64_generic.sh ./clself` 核對型別、切片及快取隔離。

用 `./clself build stdlib/mesh.clproj split --strict --separate -o split` 建置物件池範例。執行 `./split 0 1` 和 `./split 0 2` 應輸出 `132` 和 `231`。Linux 可用 `sh tests/amd64_pool.sh ./clself` 檢查刪除重用、跨池參照、版本耗盡和分割失敗。

用 `./clself build examples/project_pixel.cl pixel --strict -o pixel` 建置整數和浮點數轉換範例。執行 `./pixel 1920 1080 0.5` 應輸出 `540`。Linux 可用 `sh tests/amd64_convert.sh ./clself` 核對正負邊界、捨入及超出範圍的處理。這項驗收也會從 `compiler/machine/real.cl` 取出嚴格驗證的整數運算，直接核對 63 種非零有效位數、次正規值的捨入中點和溢位。

要直接核對帶符號的整數轉換與加減時的指數對齊，在 Linux 執行 `sh tests/real_integral.sh ./clself --all`，在 Apple Silicon 執行 `sh tests/real_integral.sh ./clarm --run`。`--all` 涵蓋每個有限指數欄位，`--run` 選取所有會改變位移的指數及兩端邊界。只檢查契約和反例可執行 `sh tests/real_integral.sh ./clref`。

用 `./clself build examples/f32.cl address32 --strict -o address32` 建置單精度投影。執行 `./address32 1920 1080 0.5` 應輸出 `540`。Linux 可用 `sh tests/amd64_f32.sh ./clself` 核對單精度陣列、次正規數和跨精度轉換。

用 `./clself build examples/root.cl normalX --strict -o normalX` 建置向量範例。執行 `./normalX 3 4` 應輸出 `0.6`。Linux 可用 `sh tests/amd64_sqrt.sh ./clself` 核對平方根的捨入、單位和負數分支。

用 `./clself build stdlib/trig.clproj atan2 --strict --separate -o heading` 建置方向角範例。執行 `./heading 1 1` 應輸出約 `0.7853981633974484`。Linux 可用 `sh tests/amd64_trig.sh ./clself` 核對三角函數、象限和跨模組增量重用。

用 `./clself build stdlib/vector.cl normalize2 --strict -o unit` 建置正規化範例。執行 `./unit 3 4 0 0` 應輸出 `1 0.6 0.8`。Linux 可用 `sh tests/amd64_vector.sh ./clself` 核對向量運算、下溢界線與驗證拒絕案例。

用 `./clself build stdlib/geometry.clproj frameExample --strict --separate -o scene` 建置物件變換。執行 `./scene` 應輸出 `1`。Linux 可用 `sh tests/amd64_geometry.sh ./clself` 核對矩陣、四元數、投影、逆變換和快取分配。

用 `./clself build examples/word.cl encode --strict -o encode` 建置單精度編碼器。執行 `./encode -1` 應輸出 `3212836864`。Linux 可用 `sh tests/amd64_word.sh ./clself` 核對無號範圍、次正規數、負零和非法編碼。

用 `./clself build stdlib/binary.clproj triangleLE --strict --separate -o triangle` 建置二進位頂點範例。執行 `./triangle` 應輸出 `1`。Linux 可用 `sh tests/amd64_binary.sh ./clself` 核對大小端序、位元遮罩、移位、錯誤輸入及增量重用。

用 `./clself build stdlib/text.clproj readNames --strict --separate -o names` 建置 UTF-8 名稱清單。執行 `./names 1` 應輸出 `20013`。Linux 可用 `sh tests/amd64_text.sh ./clself` 核對字元邊界、錯誤位置、跨區塊續讀、長文字擴容和增量重用。

用 `./clself build stdlib/collections.clproj material --strict --separate -o material` 建置材質映射。執行 `./material 4` 應輸出 `29`。Linux 可用 `sh tests/amd64_collections.sh ./clself` 核對插入、覆寫、刪除、重複鍵、游標失效、成長及配置失敗。

在建置命令加入 `--symbols` 可附加原生來源位置。Linux 使用 `sh tools/claddr.sh 執行檔`，Windows 使用 `.\tools\Resolve-Codelang.ps1 執行檔`。Linux 可用 `sh tests/amd64_symbols.sh ./clself` 檢查兩種目標的行號、增量更新和錯版拒絕。自舉比對重建摘要時請省略符號選項。

[本機套件](../tools/PACKAGES.md)沿用自舉編譯器的模組驗證。執行 `./clself check examples/packages/app.clproj --separate` 可直接核對隨附的來源與版本。Linux 可用 `sh tests/amd64_packages.sh ./clself` 驗收兩個共用套件的專案、版本衝突和增量升級。編譯器自舉仍只使用本機來源和種子。

執行 `./clself check examples/vertex_return.clproj --strict --separate` 可驗證一般函數回傳 12 欄頂點、寫進陣列並讀回後的保留性質。Linux 可用 `sh tests/amd64_record_return.sh ./clself` 一併驗收型別、依賴和暖建置。

用 `./clself check stdlib/files.clproj --strict --separate` 驗證分段檔案傳輸的狀態契約。Linux 可用 `sh tests/amd64_files.sh ./clself` 驗收位置上限、錯誤回報與重試路徑。範例以已知的回報模擬主機，不會讀寫使用者的資料檔案。

用 `./clself build examples/inspect.clproj inspect --strict --separate -o inspect` 建置實際讀取二進位檔案的程式，再用 `./inspect 0 examples/inspect.cl` 讀取範例來源。Linux 可用 `sh tests/amd64_file_input.sh ./clself` 驗收檔案定位、短讀清零、失敗終止與事件基準。

用 `./clself build examples/copy.clproj copyFile --strict --separate -o copy` 建置分段複製程式，再用 `./copy 0 examples/copy.cl candidate.bin` 寫入尚不存在的新檔。Linux 可用 `sh tests/amd64_file_output.sh ./clself` 驗收短寫、取消、截斷及重試。

用 `./clself build examples/abi.clproj movePoint --library --separate -o point.so` 產生 Linux AMD64 共享函式庫。在 Windows 執行 `.\clself.exe build examples/abi.clproj movePoint --library --separate -o point.dll`。兩者皆可用 `--target` 交叉建置。詳見[宿主介面](tools/ABI.md)。

用 `./clself build examples/foreign.clproj weightedPoint --library --separate -o weighted.so` 建置需要宿主提供 `readWeights` 的入口。使用 `events examples/foreign.clproj` 核對[外部來源及借用約定](tools/ABI.md#匯入一個具名的-c-回呼)。

用 `./clself build examples/window_replay.clproj windowStep --strict --separate -o replay` 重播相機輸入。Windows AMD64 可用 PowerShell 7 執行 `pwsh -File tools/Window.ps1 -Compiler .\clself.exe` 開啟[互動視窗](tools/WINDOW.md)。

用 `./clself check stdlib/gpu.clproj --strict --separate` 檢查繪圖契約。Windows AMD64 可用 `pwsh -File tools/Gpu.ps1 -Compiler .\clself.exe -Png cube.png` 產生[離屏畫格](stdlib/GPU.md)。

[緩衝區傳輸](stdlib/TRANSFERS.md)可用 `./clself build stdlib/gpu.clproj gpuSequence --strict --separate -o sequence` 建置，`./sequence 25165824 2` 回傳 1。若已安裝 PowerShell 7.4 或更新版本，可執行 `pwsh -File tests/amd64_transfers.ps1 -Compiler ./clself -Backend Replay`。有 Vulkan 驅動時可改用 `-Backend Vulkan`。

用 `./clself build examples/compute.cl luminance --target spirv-compute -o luminance.spv` 直接產生 [SPIR-V](stdlib/COMPUTE.md)。用 `pwsh -File tests/amd64_compute.ps1 -Compiler ./clself -Backend Vulkan` 在選定裝置比對 CPU 與 GPU 結果。也可以指定 `-Backend OpenGL` 或 `-Backend Replay`。兩種圖形介面都可用時，以 `pwsh -File tests/amd64_gpu_backends.ps1 -Compiler ./clself` 逐位元組比對同一組操作。

用 `./clself build examples/compute.cl gridCell --target spirv-compute -o grid.spv` 編譯[可變網格寬度](stdlib/COMPUTE.md#每筆資料使用不同的除數)的範例。用 `./clself context examples/compute.cl gridCell width --links` 查看除數的來源及使用位置。

用 `./clself build examples/compute_calls.cl toneMap --target spirv-compute -o tone.spv` 編譯[共用純函數的灰階範例](../stdlib/COMPUTE.md#共用純函數)。需要[元素索引](../stdlib/COMPUTE.md#依元素位置運算)時可改用 `examples/compute_index.cl` 和 `checkerTint`。`examples/compute_share.cl` 的 `share` 可同時使用索引和[派送長度](../stdlib/COMPUTE.md#依派送長度運算)。以 `pwsh -File tests/amd64_compute_calls.ps1 -Compiler ./clself -Backend Vulkan` 比對三個範例的 CPU 與 GPU 輸出及未使用的尾端。

用 `./clself build examples/compute.cl luminance --target hlsl-compute -o luminance.hlsl` 在兩個 AMD64 平台產生 [HLSL](stdlib/COMPUTE.md#directx-12)。Windows AMD64 可執行 `pwsh -File tests/amd64_compute.ps1 -Compiler ./clself.exe -Backend DirectX12`，或在上述跨後端比對指令加上 `-DirectXDevice 0`。

用 `./clself build examples/compute.cl luminance --target metal-compute -o luminance.metal` 在 AMD64 產生 [Metal 原始碼](stdlib/METAL.md)。在 Mac 使用隨附的 `tools/MetalHost.swift` 執行。若要讓 AMD64 程式控制 Mac 上的配置、傳輸與派送，參照[共用佇列](stdlib/METAL.md#從-amd64-使用同一套佇列)設定 `-MetalCommand`。詳見[各平台實測](stdlib/GPU.md#相容性實測)。

用 `pwsh -File tests/amd64_gpu_parallel.ps1 -Compiler ./clself` 在 CPU 上重播[雙佇列排程](stdlib/TRANSFERS.md#雙佇列排程)，Windows 使用 `./clself.exe`。透過 `tools/Buffers.ps1` 送出複製和運算時可加上 `-Parallel`。支援具備時間軸信號量及同族雙佇列的 Vulkan 1.2、DirectX 12 和使用本版 Mac 宿主的 Metal。預設為單佇列。若接受在同一裝置上降成單佇列，可改用 [`-PreferParallel`](stdlib/TRANSFERS.md#選擇佇列數)，透過 `QueueCount` 和 `QueueFallback` 確認結果。

用 `pwsh -File tests/amd64_staging.ps1 -Compiler ./clself` 重播[非同步上傳與讀回](stdlib/TRANSFERS.md#非同步上傳與讀回)。支援各個緩衝區後端。遠端 Metal 的資料傳送仍會等候網路。

用 `pwsh -File tests/amd64_gpu_budget.ps1 -Compiler ./clself` 重播[緩衝區容量預算](stdlib/TRANSFERS.md#緩衝區容量預算)的驗收。可另指定與傳輸相同的後端、裝置及 Metal 命令。

`tools/Buffers.ps1` 在同一 PowerShell 程序內自動[重用著色器與函式庫](stdlib/COMPUTE.md#著色器快取)。用 `pwsh -File tests/amd64_gpu_cache.ps1 -Compiler ./clself` 可在無 GPU 的主機驗收。升級後請重新啟動已載入舊宿主的 PowerShell。

[動態網格場景](stdlib/SCENE.md)支援 Vulkan 和桌面 OpenGL 4.3，Windows AMD64 另支援 [DirectX 12](stdlib/SCENE.md#directx-12-繪圖)。執行 `pwsh -File tools/Scene.ps1 -Compiler ./clself -Backend Vulkan -Png scene.png` 可輸出一張圖。省略 `-Backend` 時場景使用 OpenGL。加上 `-Million` 可量測百萬頂點。執行 `pwsh -File tests/amd64_mesh.ps1 -Compiler ./clself` 可驗收修改、遮蔽與三個畫格的生命週期。執行 `pwsh -File tests/amd64_texture.ps1 -Compiler ./clself` 可驗收貼圖的局部更新、讀回、取樣器與畫格容量預算。兩項驗收均可指定 `-Backend Vulkan` 或 `-Backend DirectX12`。若同一台機器也有 OpenGL，可用 `pwsh -File tests/amd64_graphics.ps1 -Compiler ./clself -Backend Vulkan` 比對兩個視角的完整畫面。Windows 可改用 `-Compiler ./clself.exe -Backend DirectX12`。 要在具統一記憶體的 Mac 上執行，先更新 [Mac 宿主](stdlib/METAL.md#從-amd64-使用同一套佇列)，再於 PowerShell 工作階段用 `-Backend Metal -MetalCommand $mac` 執行[場景與三項驗收](stdlib/SCENE.md#metal-繪圖)。

Vulkan 繪圖需要保留 `compiler/machine/` 中的 `mesh.clproj`、`spirv.cl` 和 `mesh.cl`。可先用 `./clself check compiler/machine/mesh.clproj --strict` 核對編碼契約，不需要顯示卡或 Vulkan SDK。

Windows AMD64 可用 `pwsh -File tools/Inspector.ps1 -Compiler .\clself.exe` 開啟[場景與屬性欄](tools/INSPECTOR.md)。兩平台可用 `examples/inspector_replay.clproj` 重播相同的事件。

用 `./clself check stdlib/jobs.clproj --strict --separate` 驗證[分區工作與匯合](stdlib/JOBS.md)。Windows AMD64 可用 `pwsh -File tools/Jobs.ps1 -Compiler .\clself.exe` 執行批次頂點變換。

用 `./clself events stdlib/network.clproj --separate` 查詢 [TCP 串流事件](stdlib/NETWORK.md)。Windows AMD64 可用 `pwsh -File tests/amd64_network.ps1 -Compiler .\clself.exe` 驗收本機回送連線。

```sh
./clself modules examples/shop/shop.clproj --module Checkout
./clself build examples/shop/shop.clproj payable --module Checkout -o shop
./shop 80 30 6
```

Windows 請使用 `.\clself.exe`、`-o shop.exe` 和 `.\shop.exe 80 30 6`。只讀取 Pricing 與 Checkout，輸出 56。省略 `--module Checkout` 可檢查整份專案。Linux 可用 `sh tests/amd64_modules.sh ./clself` 驗收模組範圍和增量更新。

若模組合計超出運算式上限，執行 `./clself build examples/shop/shop.clproj payable --module Checkout --separate -o shop2` 可逐模組驗證和產碼。每批的本體及契約最多占 131,071 個運算式位置。選取超過 1,024 個實作時，每批最多載入 1,024 個本地定義與直接匯入的公開契約，全案最多 4,096 個實作。可搭配 `--incremental`。機器碼在記憶體內連結，不會寫出物件檔。Linux 可用 `sh tests/amd64_modules.sh ./clself --separate` 和 `sh tests/amd64_separate.sh ./clself` 驗收。

Linux 可用 `sh tests/amd64_schedule.sh ./clself` 核對批次界限、宣告順序與證明順序不同的情況，以及跨模組的 1,024 個函數能否全部重用。 另可用 `sh tests/amd64_catalog.sh ./clself` 驗收 4,096 個函數的跨模組呼叫、快取重用及介面變更。由舊種子升級時，請使用第二代自舉成品進行大型增量建置。

## 在 AMD64 查詢巢狀欄位

```sh
./clself context examples/shipment.clproj unload job.cargo.box.units --links
./clself build examples/shipment.clproj unload --separate --require-records examples/shipment.records.json -o unload
./unload box 6 7 8
```

查詢應找到第 2 個綁定。執行結果為 `6 13 8`，前排增加 6 件，後排維持 8。

## 在 AMD64 持續處理事件

Windows 使用以下指令。

```powershell
.\clself.exe build examples/delivery.clproj delivery -o delivery.exe
@('start','retry','ack','ack') | .\delivery.exe 0 0
```

Linux 使用以下指令。

```sh
./clself events examples/delivery.clproj > delivery.json
./clself build examples/delivery.clproj delivery --require-events delivery.json -o delivery
printf 'start\nretry\nack\nack\n' | ./delivery 0 0
```

應依序輸出 0、0、1、1，每個數字一行。最後一個參數接收每行資料，其他參數只在啟動時讀取。每行最多 4,096 位元組，須以 LF 或 CRLF 結束。

專案的 `events` 宣告強制嚴格驗證並要求證明每次回傳都保有可繼續的狀態。初始狀態在第一次讀取前檢查。`--require-events` 核對已審查的事件基準。單獨建置 `.cl` 並指定 `--events` 則逐次檢查前置條件。Linux 可用 `sh tests/amd64_event_invariants.sh ./clself` 和 `sh tests/amd64_events.sh ./clself` 分別核對這兩種方式。

若要用記錄分開保存場地狀態和單筆輸入，可試用 `examples/admission.clproj`。以下指令會輸出 2、3、3、3。最後一行為正常結束時的總人數。Linux 可用 `sh tests/amd64_records.sh ./clself` 核對欄位、事件邊界與增量重建。

```sh
./clself build examples/admission.clproj admit --separate -o admit
printf 'enter\nenter\nenter\n' | ./admit 1 3
```

要檢查處理函數是否涵蓋每種狀態，請參閱 `examples/input_result.cl` 的 `match` 實作。下例逐行印出 `apple`、`empty`、`end`。Linux 可用 `sh tests/amd64_match.sh ./clself` 核對分支覆蓋、程式圖和增量驗證。

```sh
./clself build examples/input_result.clproj inputResult -o inputs
printf 'apple\n\n' | ./inputs
```

若只想驗證並執行單檔的整數分支，直接使用套件中的 `clref`。若要在 AMD64 重建它，先執行 `./clself build compiler/reference.clproj main --allow-procedures -o clref-rebuilt`。下例會輸出 `partial`。Windows 請為執行檔加上 `.exe`。

```sh
./clref check examples/input_result.cl --strict
./clref run examples/input_result.cl inputResult data 2 --strict
```

Linux 可用 `sh tests/amd64_reference_match.sh ./clself ./clref` 比對原始分支、程式圖與展開來源。

若曾在 1.259 的同一次增量建置中把帶字串的 `match` 與展開的程序互換，請啟動新版編譯器重新建置該專案。舊產物可能取錯字串。

可在專案清單宣告列舉並鎖定成員順序。下例檢查三個階段的名稱及依賴圖，再將狀態 1 推進至 2。Linux 可用 `sh tests/amd64_enums.sh ./clself` 核對名稱、增量快取與基準。

```sh
./clself enums examples/phase.clproj
./clself context examples/phase.clproj advance phase --links
./clself build examples/phase.clproj advance --require-enums examples/phase.enums.json -o advance
./advance 1
```

在契約及運算式裡可直接使用 `Phase.Running` 等名稱。工作看板範例會回傳舊主欄狀態並列出兩欄的新值，下例輸出 `0 1 2`。完整圖的 `enumConstants` 用運算式編號指向各個名稱。Linux 可用 `sh tests/amd64_enum_values.sh ./clself` 核對名義型別、寫回與增量重建。

```sh
./clself context examples/task_board.clproj --links
./clself build examples/task_board.clproj dispatch --separate -o dispatch
./dispatch 0 2 0
```

若要明確接收正常結束、不完整行或讀取錯誤，可以試用 `examples/line_summary.clproj`。最後兩個參數接收當行字串和 `0..5 @InputStatus`，只需從命令列指定初值。下例應輸出 1、1、2、2，最後一行是結束時的總數。Linux 可執行 `sh tests/amd64_outcomes.sh ./clself` 核對讀取邊界與事件基準。

```sh
./clself build examples/line_summary.clproj summarize -o summary
printf 'a\n\nb\n' | ./summary 0
```
