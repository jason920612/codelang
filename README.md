# Codelang

Codelang 是一門以 AI 為主要程式碼作者的語言，編譯器可自舉。編譯器預設驗證函數契約，並要求每條敘述明列依賴。AI 可以直接查詢一個變數在哪裡被讀取、改寫，以及傳給了哪些函數。

[設計方向](DESIGN.md) · [模組](#按模組驗證與建置) · [泛型模組](#以同一份泛型模組操作不同型別) · [物件池](#以物件池檢查跨物件參照) · [持續處理事件](#持續處理事件) · [完整分支](#用-match-檢查分支是否完整) · [具名列舉](#用列舉名稱描述狀態) · [帶資料的列舉](#帶資料的列舉) · [記錄](#具名記錄與欄位依賴) · [Apple Silicon Mac](#在-apple-silicon-mac-上編譯) · [直接產生 AMD64 執行檔](#直接產生-amd64-執行檔) · [本機試用](#在本機試用) · [字串](#字串) · [浮點數與向量](#浮點數與向量運算) · [查詢依賴](#從變數查到相關程式碼) · [增量建置](#日常增量建置) · [驗證範圍](AUDIT.md) · [版本紀錄](CHANGELOG.md)

自舉編譯器 `clself` 以 Codelang 撰寫。[Apple Silicon Mac](compiler/macos.clproj) 和 [Windows、Linux AMD64](compiler/self.clproj) 都能從一顆可信任的同平台種子直接驗證、產生機器碼、連結和重建編譯器。Mac 版還會自行簽署 Mach-O。整個流程無須 MSVC、GCC、Clang、CMake 或 Python。編譯器仍有豁免程序，尚不適合用於金融實盤。

**若契約與實作使用同名分支、不同型別的 `variant`，請用 1.380 或更新版本從原始碼重新驗證和建置。** 舊版可能漏掉契約中較窄的資料範圍。詳見[重現條件](AUDIT.md#1380-運算式身分與變體範圍)。

**若在 1.259 的同一次 AMD64 增量建置中，曾將含字串的 `match` 與展開的 `proc` 或程式圖互換，請升級至 1.260 或更新版本，開新程序從原始碼重新建置。** 舊版可能取錯字串。詳見[重現條件與處理方式](CHANGELOG.md#1260)。

**使用 1.95 至 1.153 驗證過字串排序迴圈的專案，請升級至 1.154 或更新版本，從原始碼重新驗證、產生程式並建置。** 舊版可能把會執行的迴圈判定為零次。詳見[受影響條件與處理方式](CHANGELOG.md#1154)。

**曾用 1.45 建置的專案請先[查看驗證修正說明](CHANGELOG.md#146)，再用新版從原始碼重新驗證和建置。**

## 編譯時證明意圖

設計目標是讓應用作者寫清楚預期行為後，無須再為已證明的性質另寫逐筆測試。每個 `fn` 或有契約的 `proc` 預設須證明合法輸入存在、每個合法輸入都會得到符合意圖的結果，且同一輸入只能有一個合格的回傳值。編譯器也檢查運算範圍、陣列邊界、資源存取、終止與明列的依賴。無法證明時拒絕產生程式。

例如折抵金額不得低於零，單寫 `ensures result >= 0;` 仍容許任何非負金額。當回傳範圍包含多個非負整數時，編譯器會報 `intent-uniqueness-unproved`。[checkout.cl](examples/checkout.cl) 用 `ensures result == (price > voucher ? price - voucher : 0);` 完整描述行為。

如果 `proc` 只有一條 `return`、沒有寫入契約，且回傳算式與 `ensures result == 算式` 中的算式逐項相同，編譯器可以直接證明等式與唯一性。等式左右互換也適用。算式中的索引、除數、溢位和回傳範圍仍須證明安全。含有函數呼叫或先執行其他敘述時，會走一般驗證流程。

- `ensures` 預設要求唯一。若回傳範圍只有一個值，或等式直接指定答案，唯一性直接成立。編譯器也能從可逆的運算證明等式最多有一個解。其他情況會引入同一輸入下的另一個任意回傳值，證明所有也滿足後置條件的值都等於已驗證的實作結果。[guarantees.cl](examples/guarantees.cl) 的 `larger` 只用大小關係與二選一條件就能證明最大值唯一。
- 如果需求刻意允許多個正確答案，可以用 `allows` 表達。編譯器對所有合法輸入證明該關係，檢查時列為 `RELATION`，診斷的 `relations` 會列出這些函數。`--strict` 限定所有實作都經過驗證且結果唯一。改變這個選擇會使契約基準和增量證明失效。
- `empty-domain` 表示前置條件排除了所有輸入。`domain-unproved` 表示無法建立一組符合條件的輸入。編譯器用仿射條件、比較、和差界限及商餘關係推導並重新核對候選值，不會拿這個輸入取代全域證明。若試算時兩個陣列索引碰巧相同，導致短路條件改走另一支，試算遇到越界、除零或溢位就會放棄這組候選值。可達的錯誤由符號驗證報告，`diagnose` 會保留錯誤碼與原始位置。

唯一性只保證規格足以決定答案。若規格本身把金額寫成固定零，也會有唯一答案。請先核對意圖，再用 `--require-contracts` 固定基準。外部 I/O、明確豁免的實作與原生工具鏈仍有各自的信任範圍。倉庫中的驗收程式用來檢查編譯器本身，不是應用專案的必要組成。

### 如何從兩條等式證明箱數的上下限

[包裝範例](examples/kits.cl) 需要同時用完面板與扣件。小套件用 2 片面板和 5 個扣件，大套件用 3 片面板和 7 個扣件。規格要求消耗 13 兆片面板、31 兆個扣件。每個套件用一個箱子，另備 0 到 100 個空箱。

```powershell
.\build\clc.exe check examples/kits.cl --strict
.\build\clc.exe run examples/kits.cl cartons 2000000000000 3000000000000 7 --strict
```

第二條得到 `5000000000007`。編譯器先把小套件 2 兆份、大套件 3 兆份代回原始前提，確認有合法輸入。接著用兩條獨立等式證明所有合法組合都必須有這個數量。備用箱數可取 0 到 100，所以總箱數的範圍是 `5000000000000..5000000000100`。把規格上限減一就會被拒絕。生成的 C 在命令列入口檢查實際引數與前提，`cartons` 本體只做兩次加法。

如果消元時無法安全表示中間結果、除不盡或解超出範圍，編譯器會放棄該候選。若其他推導也無法找到合法輸入，就會拒絕編譯。

證明固定值時，編譯器只使用目前分支已成立的等式。單一等式只能鎖定一個座標。兩條等式只在合計恰有兩個非零座標、行列式非零且能精確還原兩個整數時鎖定這兩個值。若有其他自由座標，原有驗證規則仍會繼續檢查。已證明的索引也可用來判斷兩次陣列讀取是否指向同一格，並保留寫入版本的區別。

### 從總量推出每一份的數量

[batches.cl](examples/batches.cl) 用整批總量規定每箱的件數。`base` 與 `bonus` 的單位都是 `@Item`。

```text
requires boxes > 0;
ensures result * boxes == boxes * (base + bonus);
```

每箱必須裝 `base + bonus` 件。若把前提改為 `boxes >= 0`，零箱時等式兩邊都等於零，任何每箱件數都滿足，編譯器會拒絕。即使能消去箱數，原等式中的加法和乘法仍須證明不會溢位。

```powershell
.\build\clc.exe check examples/batches.cl --strict
.\build\clc.exe run examples/batches.cl batch 12 3 4 --strict
.\build\clc.exe context examples/batches.cl perBox --locals
```

第二條得到 `60`。第三條可以看到 `boxes` 出現在前提和結果規格中，計算每箱數量的回傳式只讀取 `base` 和 `bonus`。呼叫端可直接用驗證過的等式，不需要展開 `perBox` 的實作。

[容量計算範例](tests/guarded_affine.cl)的 `room` 可以是任意非負 `i64`。先排除大於 1,048,576 的輸入後，編譯器能證明 `8*room+8` 與契約中的 `(room+1)*8` 相等，也會檢查中間運算是否溢位。可用 `./clself check tests/guarded_affine.cl --strict` 一次驗證五個範例。

要從位元組數算回格數，可參考[有號整除範例](tests/quotient_shift.cl)。對 `mapping=8*room+8`，編譯器可證明 `mapping/8==room+1` 與 `mapping%8==0`。若乘積與餘數符號相反，則須按向零截斷的規則另算。

範圍檢查可沿同一條執行路徑上的比較傳遞上下界。例如先排除 `wanted>room`，再排除 `room>1048576`，就能將非負的 `wanted` 存入範圍為 `0..1048576` 的區域變數。[完整範例](tests/order_bounds.cl)也展示負下界和嚴格不等式。

[net_change.cl](examples/net_change.cl) 處理箱數增加和減少兩個方向。契約寫明 `after != before`，所以可消去兩側相同的 `after - before`。每箱 15 件，從 9 箱減到 5 箱，以下指令會得到 `-60`。

```powershell
.\build\clc.exe run examples/net_change.cl netChange 12 3 9 5 --strict
```

- 可消去兩側相同的加數、同一位置的減數或被減數、負號，以及可確定非零的相同乘數。整數除法與取餘數不能任意消去。
- 若乘數為零會讓整個前提必定為假，就能排除零。例如 `k < 0 || k > 0` 和 `!(k == 0)` 都能排除零。`k != 0 || x == 0` 仍允許兩者同時為零。若條件運算式的分支未定，兩邊都須支持同一結論。
- 除了非零常數和範圍排除零的輸入，也能用前提約束相同的輸入運算式。例如 `2 <= data[i]` 保證 `data[i]` 非零，`data[i] != data[j]` 保證它們的差非零。兩處的陣列和索引運算式都須相符，索引不可引用 `result`。只在判斷是否為零時略去最外層的負號。原始算式的溢位和索引檢查仍然有效。
- `result * result == x * x` 在回傳範圍限定非負或非正時最多有一個解。當 `x` 是輸入、輸入陣列的元素或整數常值，且與回傳值在同一半軸上，呼叫端可代入 `x`。例如 `0..9` 內的 `result * result == 4 * 4` 可以代入 `4`。若回傳範圍是 `-9..9`，正負 4 都符合，不能確認唯一性。`result * result == 0` 在兩個半軸上都只能得到零。編譯器不會把 `result` 的正負範圍套在 `result - 1` 上。
- 「答案唯一」與「已知可代入的式子」分開記錄。以 `2*(7-result) == 0` 為例，編譯器可以確認唯一性，卻不會將右邊的 `0` 當成回傳值。若呼叫端需要直接代入答案，可明寫 `ensures result == 7;`。

## 在 Apple Silicon Mac 上編譯

下載並解開 [macOS ARM64 離線套件](https://github.com/jason920612/codelang/releases/download/v1.420/codelang-1.420-macos-arm64.tar.gz)。以下三代比對請使用套件隨附的原始碼。執行前比對[該套件的種子摘要](https://github.com/jason920612/codelang/blob/v1.420/bootstrap/macos-arm64.sha256)。也可以[從既有的 AMD64 種子產生 Mac 種子](bootstrap/SELF.md#從-amd64-產生第一顆-mac-種子)。

```sh
shasum -a 256 clself
./clself build examples/checkout.cl checkout --strict -o checkout
./checkout 80 30
./clself build compiler/macos.clproj machine --allow-procedures --self -o next
./next build compiler/macos.clproj machine --allow-procedures --self -o third
cmp clself next && cmp next third
```

折抵範例應印出 `50`。相同版本的來源和種子會產生逐位元組一致的三代編譯器。`-o` 只建立新檔。Mac 版預設目標為 `macos-arm64`。`--self` 會逐一核對契約、副作用及豁免程序的基準。一般程式請使用 `--strict`，需要重複驗證時可加上 `--incremental`。

在 Mac 編譯[變長整數切片](examples/dynamic_views.cl)與[具名堆積回傳](examples/heap_return.cl)時，使用套件中的 `clarm`。下例的 `reflect` 逐格寫回，`create` 自行配置陣列並設定最後一格。兩者先印出長度，再列出元素。

```sh
./clarm build examples/dynamic_views.cl reflect --strict -o reflect
./reflect 4 1 2 3 4
# 4 99 98 97 96
./clarm build examples/heap_return.cl create --strict -o create
./create 4 73
# 4 0 0 0 73
```

在 Mac 編譯浮點程式也用 `clarm`。加法與乘法各自捨入，向量各道按來源順序更新。

```sh
./clarm build examples/f64.cl tenths --strict -o tenths
./tenths
# 0.30000000000000004
./clarm build examples/vectors.cl decay --strict -o decay
./decay 1 2.5 -3 1024 0.1
# 0 0.1 0.25 -0.30000000000000004 102.4
```

`clarm` 接受單檔受檢程式或第一版程式圖，直接產出有簽章的 ARM64 執行檔。整數陣列可以[預留容量與擴容](examples/heap_capacity.cl)。專案、自舉與含豁免程序的程式請使用 `clself`。[使用範圍與重建方式](bootstrap/SELF.md#mac-變長整數切片)

套件內的 `clref` 可在 Mac [直接驗證和直譯堆積陣列、浮點與向量](tests/BACKENDS.md#在-apple-silicon-執行)。用 `./clref run examples/f64.cl tenths --strict` 可取得 `0.30000000000000004`。用 `./clself build examples/heap.cl heapBack --strict -o back` 直接編譯區域整數堆積陣列，執行 `./back 1000000 999999 42` 可取得 `42`。固定長度的整數向量可直接用 `./clself build examples/integer_lanes.cl prefixSum --strict -o lanes` 編成獨立的 ARM64 程式。執行 `./lanes 5` 可取得 `26`。每一道都會讀到前一道已寫入的值。

**從舊版升級工作目錄中的 Mac 編譯器**　使用本版來源執行上方兩條自舉指令。第一代 `next` 仍由舊版產碼，第二代 `third` 才採用本版的機器碼生成方式。請用 `shasum -a 256 third` 比對[本版摘要](bootstrap/macos-arm64.sha256)，再用 `third` 重建一次核對產物。

產碼器完成重定位後，會在記憶體內為每個 Mach-O 寫入 SHA-256 ad hoc 簽章，包含應用程式、編譯器和 `-o -` 的輸出。這種簽章供本機驗證內容完整性，沒有 Developer ID 身分或 Apple 公證。可選用 `codesign --verify --strict ./checkout` 獨立驗證，或執行 `sh tests/macos_arm64.sh ./clself` 做[完整驗收](AUDIT.md#1245-macos-arm64-自舉驗收)。編譯本身不呼叫外部簽章工具。

在 Git 工作目錄中，執行 `sh tests/macos_exemptions.sh ./clself origin/main` [核對 Mac 豁免](AUDIT.md#1374-mac-arm64-豁免縮減)。原生編譯器會重建契約和豁免清單，腳本核對每個程序的敘述、運算式和依賴位置，拒絕新增豁免或提高任何一項上限。

## 直接產生 AMD64 執行檔

### 只用 Codelang 重建編譯器

下載 [Windows AMD64](https://github.com/jason920612/codelang/releases/download/v1.420/codelang-1.420-windows-amd64.zip) 或 [Linux AMD64](https://github.com/jason920612/codelang/releases/download/v1.420/codelang-1.420-linux-amd64.tar.gz) 離線套件，解壓後在根目錄執行。若已有 Git 工作目錄，只要把套件中的 `clself.exe` 或 `clself` 放在根目錄，就能用目前的原始碼編譯。自舉來源已超過 1,024 個實作。從舊版重建可先核對 [1.331 種子](https://github.com/jason920612/codelang/releases/tag/v1.331)的[摘要](bootstrap/amd64-stage2.sha256)，用本版來源連續建置兩次，再比對[重建摘要](bootstrap/rebuilt.sha256)。若只有 1.262 或更早版本，請按[自舉步驟](bootstrap/SELF.md)分段升級。

Windows PowerShell

```powershell
.\clself.exe build examples/checkout.cl checkout --strict -o checkout.exe
.\checkout.exe 80 30
.\clself.exe build compiler/self.clproj machine --allow-procedures --self -o next.exe
.\next.exe build examples/checkout.cl checkout --target linux-amd64 -o checkout
```

Linux

```sh
./clself build examples/checkout.cl checkout --strict -o checkout
./checkout 80 30
./clself build compiler/self.clproj machine --allow-procedures --self -o next
./next build examples/checkout.cl checkout --target windows-amd64 -o checkout.exe
```

第二行會輸出 `50`，第三行重建整個編譯器，第四行用新一代做交叉編譯。[套件說明](bootstrap/SELF.md) 包含三代比對方式。

- 預設目標是執行編譯器的系統。Windows 執行檔為 PE32+，Linux 執行檔為靜態 ELF64。每次建置先檢查完整專案，再沿著入口的明列依賴產碼。組譯、連結都在記憶體內完成。每個 AMD64 輸出上限為 8 MiB，不寫入中間檔或磁碟快取。
- `-o` 只建立新檔，已存在的路徑會被拒絕。也可用 `-o -` 將原始位元組交給支援二進位的管線。編譯或驗證失敗時不建立檔案。寫入發生 I/O 錯誤時，新檔可能不完整。
- 預設拒絕豁免及原始緩衝區。`--strict` 另要求結果唯一。`--allow-procedures` 允許零參數的豁免程序入口，仍拒絕 `unverified fn`，也不能與 `--strict` 並用。`--self` 只用於建置編譯器，會核對契約、副作用及[逐程序豁免基準](compiler/self.clproj.limits.json)。
- AMD64 的 `clself` 另支援 `context`、`check`、`diagnose`、`graph`、`source`、`contracts`、`effects`、`modules`、`events`、`exemptions` 和基準預覽。需要 `run` 時可執行 `./clself build compiler/compiler.cl main --allow-procedures -o clc`。Windows 使用 `.\clself.exe`，輸出取名為 `clc.exe`。
- 主程式引數依形參順序傳入，陣列每個元素占一個引數。檢查失敗以狀態 2 結束。成功時先輸出結果，再按形參順序輸出受更新陣列的完整終值。

### 匯出給 C 或 C++ 宿主

`--library` 要求嚴格驗證並直接產生單一具名匯出的 Windows DLL 或 Linux 共享函式庫。宿主以 [C 標頭](tools/codelang.h) 傳入版本、格數和借用的數值陣列。記錄與固定陣列按契約順序展開，成功後才寫回可修改的陣列與結果。

```sh
./clself build examples/abi.clproj movePoint --library --separate -o point.so
./clself build examples/abi.clproj movePoint --library --separate --target windows-amd64 -o point.dll
```

[呼叫方式與限制](tools/ABI.md)說明浮點格式、錯誤碼、有效指標和宿主責任。

### 從 Codelang 呼叫宿主提供的函數

[外部讀取範例](examples/foreign.clproj)宣告 `reads [foreign(readWeights)]`。宿主綁定同名回呼。程式取得兩個權重後，會先檢查實際格數、數值格式及上下限，再套用[加權計算](examples/foreign.cl)。

```sh
./clself events examples/foreign.clproj
./clself context examples/foreign.clproj --links
./clself build examples/foreign.clproj weightedPoint --library --separate -o weighted.so
```

每個專案支援一個具名同步讀取回呼。宿主負責載入函式庫及管理借用期間，外部程式仍未經證明。[雙向呼叫與信任範圍](tools/ABI.md#匯入一個具名的-c-回呼)

### 使用桌面視窗或重播事件

Windows AMD64 可用 PowerShell 7 執行 `pwsh -File tools/Window.ps1 -Compiler .\clself.exe`。用滑鼠拖曳或按住左右鍵轉動相機。兩平台皆可用 `window_replay.clproj` 重播相同的[受檢處理函數](examples/window.cl)。[事件格式與宿主責任](tools/WINDOW.md)

### 繪製帶深度測試的立方體

[GPU 標準庫](stdlib/GPU.md)提供資源階段、緩衝區界限及相機矩陣檢查。Windows AMD64 可用 `pwsh -File tools/Gpu.ps1 -Compiler .\clself.exe` 啟動旋轉立方體，加入 `-Png cube.png` 可離屏輸出。用 `./clself context stdlib/gpu.clproj gpuStep --links` 查詢受檢參數的讀寫。

[Vulkan 和 OpenGL 緩衝區](stdlib/TRANSFERS.md)支援 Windows 和 Linux AMD64。Windows 也能以 `-Backend DirectX12` 使用[同一套佇列](stdlib/COMPUTE.md#directx-12)。兩個平台都可以用 `-Backend Metal -MetalCommand $mac` 將運算送往[具統一記憶體的 Mac](stdlib/METAL.md#從-amd64-使用同一套佇列)。用 `./clself context stdlib/gpu.clproj gpuSequence ready --links` 追蹤寫入與讀取的依賴。用 `pwsh -File tools/Buffers.ps1 -List` 列出 Vulkan 裝置，或加上 `-Backend OpenGL` 查詢預設 OpenGL 裝置。沒有 GPU 時可執行 `pwsh -File tests/amd64_transfers.ps1 -Compiler ./clself -Backend Replay`。

用 [`UploadAsync` 和 `ReadAsync`](stdlib/TRANSFERS.md#非同步上傳與讀回) 可連續排入上傳、運算和讀回。後續覆寫不會改變已排入的讀回快照。完成後用 `Receive` 取回，或用 `Discard` 放棄。用 `-BufferBudgetBytes` 設定[緩衝區容量預算](stdlib/TRANSFERS.md#緩衝區容量預算)，可限制同時存活的緩衝區、非同步暫存、貼圖和畫格附件，並查詢峰值。

`tools/Buffers.ps1` 預設在同一 PowerShell 程序內[快取著色器與契約函式庫](stdlib/COMPUTE.md#著色器快取)。變更原始碼、入口或編譯器會重新建置相關產物。用 `-NoCache` 略過，或用 `-ClearCache` 釋放快取。升級 GPU 宿主後請重新啟動 PowerShell。

在具備兩條可用佇列的 Vulkan 1.2、DirectX 12 或 Metal 上，`tools/Buffers.ps1 -Parallel` 可把複製和運算分送到[兩條佇列](stdlib/TRANSFERS.md#雙佇列排程)。若可接受降為單佇列，改用 [`-PreferParallel`](stdlib/TRANSFERS.md#選擇佇列數)，用 `QueueCount` 和 `QueueFallback` 讀取實際配置與原因。讀取同一來源的兩筆工作可以獨立提交。改寫該來源前，排程器會等到兩邊都讀完。沒有 GPU 時可用 `pwsh -File tests/amd64_gpu_parallel.ps1 -Compiler ./clself` 重播。

用 `./clself build examples/compute.cl luminance --target spirv-compute -o luminance.spv` 直接產生 [Vulkan 和 OpenGL 共用的 SPIR-V 運算著色器](stdlib/COMPUTE.md)。改用 `--target hlsl-compute -o luminance.hlsl` 可產生 DirectX 12 使用的 HLSL。用 `--target metal-compute -o luminance.metal` 可在 AMD64 主機產生 [Apple GPU 用的 Metal 原始碼](stdlib/METAL.md)。三個運算目標都強制嚴格驗證。同一個函數也能編譯為 CPU 程式。各平台支援程度見[相容性實測](stdlib/GPU.md#相容性實測)。

要在多個運算核心共用邏輯，可將計算拆成[有獨立契約的純函數](stdlib/COMPUTE.md#共用純函數)。[灰階範例](examples/compute_calls.cl)用同一個 `channel` 取出三個色彩分量。編譯器依照 `uses` 決定輸出順序，每個函數只產生一份。

需要按位置運算時，可以在輸入值之後宣告[第二個參數](stdlib/COMPUTE.md#依元素位置運算)。[棋盤格範例](examples/compute_index.cl)直接使用 GPU 提供的索引，不必上傳座標陣列。

要取得這次派送的[有效筆數](stdlib/COMPUTE.md#依派送長度運算)，在索引後加上 `lanes:1..4294967295`。[整數均分範例](examples/compute_share.cl)用它當除數，將 101 單位分為 26、25、25、25。

[`gridCell` 範例](stdlib/COMPUTE.md#每筆資料使用不同的除數)用整數商和餘數將索引轉成列、欄。每筆資料可以有不同的網格寬度。編譯器須能證明除數大於零，而且兩個運算元都能以無號 32 位元完整表示。

[`chromaKey` 範例](stdlib/COMPUTE.md#逐像素條件選值)用比較、邏輯運算和 `?:` 逐像素去除綠幕。三個著色器目標都會檢查比較是否能保留原值，並要求兩個分支的除法和取餘數都安全。

用 `pwsh -File tools/Scene.ps1 -Compiler ./clself -Backend Vulkan -Million -Png ceramics.png` 繪製[百萬頂點的陶器場景](stdlib/SCENE.md)。在 Windows AMD64 可指定 [`-Backend DirectX12`](stdlib/SCENE.md#directx-12-繪圖)。Windows 和 Linux AMD64 都支援 Vulkan 和 OpenGL，也能透過 [`-Backend Metal -MetalCommand $mac`](stdlib/SCENE.md#metal-繪圖) 在 Mac 上繪圖。四個繪圖後端共用同一套 API，支援動態網格、[局部更新貼圖和選擇取樣器](stdlib/SCENE.md#局部更新貼圖和選擇取樣器)、多物件和多畫格。省略 `-Backend` 時場景使用 OpenGL。修改頂點、索引或貼圖前必須明列最近的使用序號。

### 選取物件與編輯屬性

Windows AMD64 執行 `pwsh -File tools/Inspector.ps1 -Compiler .\clself.exe`。選取物件、拖曳旋轉，或在屬性欄更改名稱與角度後按 Enter。兩平台都能重播相同的[編輯器事件](tools/INSPECTOR.md)。

### 將頂點工作分區

[工作群組](stdlib/JOBS.md)在匯合後才允許讀取完整結果。用 `./clself context stdlib/jobs.clproj jobGate done --links` 查看完成依賴。PowerShell 7 可用 `pwsh -File tools/Jobs.ps1 -Compiler .\clself.exe -Plan` 列出實際分區與同步點，移除 `-Plan` 會量測單工作者與四個工作者。

### 接收網路事件

[非阻塞 TCP 串流](stdlib/NETWORK.md)區分部分傳輸、暫無資料、正常結束、期限到期、取消及錯誤。用 `./clself context stdlib/network.clproj --links` 查看 `tcpStream` 與處理函數的依賴。兩平台皆可用 `stdlib/network_replay.clproj` 離線重播。

### 將原生位址對回原始碼

建置 AMD64 程式時可用 `--symbols` 把函數和行號附在同一個執行檔末端。一般建置不產生符號表。Linux 可直接列出位置。

```sh
./clself build stdlib/collections.clproj material --strict --separate --symbols -o material
sh tools/claddr.sh ./material
```

Windows 使用 `.\tools\Resolve-Codelang.ps1 .\material.exe`。[查詢說明](tools/SYMBOLS.md)包含載入基址、返回位址、取樣統計和如何拒絕錯版映像。符號模式保留增量驗證，每輪重新產生機器碼以取得目前的來源位置。工具顯示除錯器提供的呼叫位置，行號精度為敘述或節點。

### 持續處理事件

在 Windows 或 Linux AMD64 上，可以讓編譯器證明每次處理完事件後，狀態仍允許下一次呼叫。[通知專案](examples/delivery.clproj)明列入口、輸入輸出及狀態不變式的直接依賴。

```text
project ["delivery.cl"];
events delivery(event) reads [stdin] writes [stdout] invariant [pending,completed];
```

程式啟動時從命令列讀取初值，檢查型別範圍和處理函數的 `requires`，再開始等待輸入。最後一個參數 `event` 接收每一行的整數、浮點數或字串。`updates` 明列的陣列變更保留到下一筆。

[delivery.cl](examples/delivery.cl) 用兩個陣列元素保存已完成的工作數和是否有工作待確認。初始值都是 0。開始工作後可以重試，只有第一次確認才會增加總數。取消後的確認不會增加總數。

```powershell
.\clself.exe build examples/delivery.clproj delivery -o delivery.exe
@('start','retry','ack','ack','start','cancel','ack') | .\delivery.exe 0 0
```

```sh
./clself build examples/delivery.clproj delivery -o delivery
printf 'start\nretry\nack\nack\nstart\ncancel\nack\n' | ./delivery 0 0
```

兩段指令都會依序輸出 `0 0 1 1 1 1 1`，每個數字占一行。也可以直接執行程式，手動輸入事件。每次回傳值後附加 LF，陣列內容不會自動輸出。字串依原始位元組輸出，內含的換行也會保留。

- `events` 專案強制嚴格驗證。`invariant` 必須列出 `requires` 讀取的每個參數，禁止漏列、多列、重複或依賴當次事件。沒有前置條件時寫 `invariant []`。每條正常回傳路徑都必須維持不變式，包含由其他函數代為寫回的路徑。範例若以 `1000000 1` 啟動，容量已滿卻仍有工作待確認，程式會在讀取輸入前退出。
- 如果要讓前置條件檢查每筆事件，可以直接建置 `.cl` 並加上 `--events`。這個模式逐次檢查，僅保證通過檢查的單次呼叫。兩種模式都可搭配 `--incremental`。
- 每筆最多 4,096 位元組，以 LF 或 CRLF 結束。空行代表空字串。整數沿用命令列的十進位解析規則。最後一筆完整結束後收到 EOF，程序正常退出。
- 遇到未結束的行、內嵌零位元組、單獨的 CR、過長的行、無效整數或前置條件失敗時，程式以狀態 2 結束。先前的輸出會保留。需要自行處理格式錯誤並繼續時，可以讓最後一個參數接收字串，在受檢函數內分支。
- 等待輸入、寫出結果及外部工作是否真正完成仍在[形式化證明範圍](AUDIT.md#1252-amd64-事件狀態歸納)之外。

用 `events` 匯出 JSON，審查入口契約、外部資源、依賴和寫入後，可用 `--require-events` 固定這份基準。即使證明已快取，也會重新核對。模組專案可搭配 `--separate`，入口須由所選模組公開。平面的 `source` 和 `graph` 格式無法保留事件宣告，編譯器會拒絕直接展平事件專案。如需查看函數本體的程式圖，可對個別獨立來源執行 `graph`。

```sh
./clself events examples/delivery.clproj > delivery.json
./clself check examples/delivery.clproj --require-events delivery.json
```

#### 跨事件保存堆積陣列

[場景範例](examples/scene.clproj)用 `capacity` 決定堆積陣列的長度，`cells[capacity]` 保存資料，`used[1]` 記錄有效筆數。[事件函數](examples/scene.cl)會維持 `used[0]<=capacity`。正整數會追加一筆，滿了就保留現有資料。輸入 `0` 查詢筆數，輸入 `-1` 讀第一筆、`-2` 讀第二筆。查詢超出有效筆數時回傳 `-1`。

```sh
./clself build examples/scene.clproj scene --separate -o scene
printf '%s\n' 42 16 -2 -1 -3 0 | ./scene 3 0 0
```

依序輸出 `1 2 16 42 -1 2`，每個數字占一行。三個啟動引數分別代表容量、填入所有格子的初值，以及目前的有效筆數。Windows 可使用 `@('42','16','-2','-1','-3','0') | .\scene.exe 3 0 0`。

事件入口每個動態陣列接收一個初值，即使長度為零也會檢查。陣列長度由前面的唯讀整數參數決定。啟動時只配置一次，每次處理事件都會借用同一份資料。啟動時若無法配置，程式會在讀取事件前結束。預設可更新內容，容量固定。程式結束時由作業系統回收。

#### 在事件之間擴容

若載入資料時還不知道最終筆數，可在[專案](examples/grow_scene.clproj)裡宣告 `invariant [used,capacity] reserve cells(capacity,event)`。每次執行[處理函數](examples/grow_scene.cl)前，程式會比較整數事件值與目前容量。值較大且未超過容量參數的上限時，才嘗試配置。成功會保留舊資料、新增部分清零，然後更新容量。失敗、超限或請求較小時都保留原陣列。處理函數讀到的是實際容量，可以決定下一步。

```sh
./clself build examples/grow_scene.clproj scene --strict --separate -o scene
printf '%s\n' -42 2 -71 1048577 -1000001 -3000099 -1000001 -1000002 0 | ./scene 1 0 0
```

依序輸出 `1 2 2 2 42 99 99 71 2`。範例用負數 `-1` 到 `-1000000` 追加正整數，正數要求容量，`0` 讀取筆數。`-1000001` 和 `-1000002` 讀取前兩筆，`-3000099` 將第一筆改成 99。超限請求 `1048577` 回傳舊容量 2。逐筆讀回時可以將標準輸出存檔。

每個事件專案可指定一個陣列。容量參數須由它單獨使用，元素範圍必須包含零。請求須為與容量同單位的整數事件。入口不變式不得讀取這個陣列，若使用容量，只能將它放在最外層 `<` 或 `<=` 的直接右側，例如 `used[0]<=capacity`。擴容只會提高這個上界，因此保留原有不變式。`events` 報告會列出 `reserve` 的三個名稱，`--require-events` 也檢查這項宣告。

#### 讓事件函數處理輸入結束與錯誤

[逐行統計](examples/line_summary.cl)只計入非空的完整行，正常結束時回傳總數，讀取失敗或資料不完整時回傳負值。要讓函數收到這些結果，在[專案](examples/line_summary.clproj)明列最後兩個參數。

```text
events summarize(line, status) reads [stdin] writes [stdout] invariant [];
```

`line` 必須是 `string`，`status` 必須是 `0..5 @InputStatus`。兩者由標準輸入提供，都不能出現在 `requires` 或 `invariant`，其餘參數仍由命令列提供。參數名稱可自訂，須與宣告順序相符。`events` 報告的 `input.outcomes` 按下表順序列出，會納入 `--require-events` 核對。

| 狀態 | 意義 | 傳給函數的字串 |
| --- | --- | --- |
| 0 `line` | 完整一行，包含空行 | 去除 LF 或 CRLF 的內容 |
| 1 `end` | 正常結束，含完全沒有資料的情況 | 空字串 |
| 2 `partial` | 資料或單獨的 CR 後直接結束 | 已接收內容，排除末尾 CR |
| 3 `invalid` | 零位元組或 CR 後接非 LF 的位元組 | 非法位置之前的內容 |
| 4 `too-long` | 內容超過 4,096 位元組 | 前 4,096 位元組 |
| 5 `read-error` | 系統讀取失敗 | 當行已接收的內容 |

狀態 0 會繼續讀取。其他狀態只會觸發一次最後呼叫，寫出結果後結束。正常結束的退出碼為 0，輸入錯誤為 2。若初始狀態不合法，程式在第一次讀取前就退出。輸出失敗也可能令程式提早結束。

```sh
./clself build examples/line_summary.clproj summarize -o summary
printf 'a\n\nb\n' | ./summary 0
```

上例逐行輸出 `1`、`1`、`2`、`2`。最後一個 `2` 是正常結束時的總數。如果最後一個 `b` 後沒有換行，輸出會改為 `1`、`1`、`-2`，退出碼為 2。

### 用 match 檢查分支是否完整

Windows 和 Linux AMD64 的 `clself` 可以用 `match` 實作一個意圖。[輸入結果範例](examples/input_result.cl)把六個狀態逐一寫出。移除狀態 2 後，編譯器會在下一段回報 `match-gap status expected 2`。

```text
intent Group(value:-10..10) -> -1..1 {
    uses [];
    ensures result==(value<0 ? -1 : value>0 ? 1 : 0);
}
match group implements Group {
    [value]
    -10..-1 { [] return -1; }
    0       { [] return 0; }
    1..10   { [] return 1; }
}
```

- 方括號明列一個整數形參。可以使用帶單位的整數或 `i64`，不可選擇字串、陣列或區域變數。
- 按數值遞增列出單值或含兩端的區間。每個合法值必須剛好落入一個分支。即使 `requires` 有其他限制，也須完整覆蓋形參的宣告範圍。沒有預設分支。
- 每個區塊都要回傳，並照一般受檢程序的規則明列各敘述的依賴、證明寫回和回傳契約。各分支的區域名稱各自獨立。
- 編譯器將分支組成平衡的比較樹。每個分支都會驗證對應的值域斷言。一般的驗證步數、運算式和敘述容量仍適用。`source` 與 `graph` 輸出等價的 `proc`、`if` 和 `assert`。可用 `context --links` 依原始行號追查判斷和讀取。

```sh
./clself build examples/input_result.clproj inputResult -o inputs
printf 'apple\n\n' | ./inputs
./clself context examples/input_result.clproj inputResult status --links
```

前兩行指令會建立程式並逐行印出 `apple`、`empty` 和 `end`。最後一行會列出狀態參數的依賴圖。需要以既有工具讀取程式時，可對單一來源執行 `./clself source examples/input_result.cl` 取得展開後的程式。

### 用列舉名稱描述狀態

在 AMD64 [專案清單](examples/phase.clproj)中宣告 `enum Phase [Waiting, Running, Finished];`，三個名稱依序對應 0、1、2。這會啟用嚴格驗證。每個使用單位 `@Phase` 的意圖輸入和回傳值都須寫出完整範圍 `0..2 @Phase`。

```text
intent Advance(phase:0..2 @Phase) -> 0..2 @Phase {
    uses [];
    ensures result==(phase<2 ? phase+1 : phase);
}
match advance implements Advance {
    [phase]
    Phase.Waiting  { [phase] return phase+1; }
    Phase.Running  { [phase] return phase+1; }
    Phase.Finished { [phase] return phase; }
}
```

移除中間一行會得到 `match-gap phase expected Running`。也可省略型別前綴，或以 `Waiting..Running` 合併相鄰且處理方式相同的狀態。宣告過的列舉只能用成員名稱當標籤。每個列舉至少要有一個成員，名稱不能重複，成員名 `proof` 保留給證明區塊。

```sh
./clself enums examples/phase.clproj
./clself context examples/phase.clproj advance phase --links
./clself build examples/phase.clproj advance --require-enums examples/phase.enums.json -o advance
./advance 1
```

最後一行輸出 `2`，代表 `Finished`。命令列仍使用數值。契約和運算式可直接寫 `Phase.Finished`，編譯器會保留它的 `@Phase` 單位，執行時只需比較整數。

### 在契約和運算式中使用列舉

[工作看板](examples/task_board.clproj)有主欄和備用欄。每欄的值是 `Phase`，收到的命令是 `Command`，索引是 `Lane`。[狀態規則](examples/task_rules.cl)明列每個命令如何影響階段。[看板操作](examples/task_board.cl)只允許主欄被改寫，並回傳原有階段。

```text
[board] var previous:0..2 @Phase = board[Lane.Primary];
[nextPhase,previous,command] var next:0..2 @Phase = nextPhase(previous,command);
[board,next] board[Lane.Primary] = next;
[previous] return previous;
```

`Lane.Primary` 和 `Command.Start` 的編號都是 0。把主欄索引換成 `Command.Start` 會得到 `unit-mismatch`。同樣的檢查適用於 `requires`、`updates`、`ensures`、引數、回傳值和三元運算。裸整數仍可依既有規則適配單位。切片長度仍須使用整數字面值。

```sh
./clself context examples/task_board.clproj --links
./clself build examples/task_board.clproj dispatch --separate -o dispatch
./dispatch 0 2 0
```

輸出 `0 1 2`。回傳值為原有階段 0，主欄進入執行中 1，備用欄維持已完成 2。

- 運算式要寫完整名稱。常數不列入變數或函數依賴。對整個專案查詢 `context --links` 時，`enumConstants` 依 `id` 連到同一份報告裡的運算式節點，包含 `match` 展開的比較與斷言。節點的 `value` 是編號，`name` 保留完整名稱。`contracts` 報告維持正規化後的數值。

- `enums` 按宣告順序列出全部名稱。換序會改變數值含義，即使某些區間仍完整也可能影響外部資料。用專案的 `enums "phase.enums.json";` 或 `--require-enums` 固定已審查的對應。兩者同時使用時都要符合。[範例基準](examples/phase.enums.json)也適用於增量和分模組建置。
- `preview-enums` 供審查候選清單，會跳過專案內的基準，仍核對命令列指定的基準。選擇單一模組時也會保留整份列舉清單。平面 `source` 和 `graph` 無法保存專案宣告，因此拒絕展平含列舉的專案。請搭配 `contracts`、`enums` 和 `context --links` 查閱。
- 使用雙參數輸入的事件專案若要替狀態命名，必須按既有順序宣告 `enum InputStatus [Line, End, Partial, Invalid, TooLong, ReadError];`。

### 帶資料的列舉

[匯入範例](examples/import_result.clproj)讓三個結果共用一個 `0..65535` 的整數位置。成功時是網格識別碼，資料截斷時是位移，格式不支援時是格式代號。

```text
enum Outcome [Loaded, Truncated, Unsupported];
variant ImportResult(tag:0..2 @Outcome, value:0..65535)
    [Loaded(mesh), Truncated(offset), Unsupported(format)];
```

[呼叫端](examples/decode.cl)用 `[importResult,data] return importResult(ImportResult{Truncated:data});` 建構並交給處理函數。[處理函數](examples/import_result.cl)的契約可使用 `item.tag` 和 `item.value`，實作逐一處理所有分支。

```text
match importResult implements Import {
    [item.tag] payload [item.value]
    Loaded { [item.Loaded.mesh] return item.Loaded.mesh; }
    Truncated { [item.Truncated.offset] return -1-item.Truncated.offset; }
    Unsupported { [item.Unsupported.format] return -65537-item.Unsupported.format; }
}
```

每個分支取得一份具名的區域值。若在 `Truncated` 讀 `item.Loaded.mesh`，會收到 `unknown-value`。直接在分支內讀 `item.value` 會收到 `variant-access`。新增結果時，必須同步更新標籤範圍、欄位清單與每個 `match`。漏寫最後一支會收到 `match-gap item.tag expected Unsupported`。

```sh
./clself build examples/import_result.clproj decode --strict --separate --require-records examples/import_result.records.json -o decode
./decode 1 17
./clself contracts examples/import_result.clproj
./clself context examples/import_result.clproj importResult item.Truncated.offset --links
```

範例把錯誤原因和資料編成兩段互不重疊的負數，輸入 `1 17` 會輸出 `-18`。這是範例的輸出約定。編譯器將 `variant` 當成兩個連續的參數位置。`contracts` 和 `records` 會列出分支名稱、欄位及綁定編號。查詢整個專案的 `context --links` 可同時看到列舉常數與對應的參數。

Windows 和 Linux AMD64 每個函數可以接收一個這類參數，所有分支共用同一個整數範圍及單位。尚不支援巢狀使用或讓不同分支攜帶不同型別。

#### 從函數回傳匯入結果

[讀取函數](examples/read_mesh.cl)示範如何檢查已讀取的標頭。這個範例假設標頭需要八個位元組，支援的格式代號是 1。`-> ImportResult` 讓處理者保留原始的網格識別碼、截斷位移或格式代號。

```text
intent ReadMesh(available:0..65535, format:0..65535, mesh:0..65535) -> ImportResult {
    uses [];
    ensures result==(available<8 ? ImportResult{Truncated:available} :
        format!=1 ? ImportResult{Unsupported:format} : ImportResult{Loaded:mesh});
}
```

[呼叫端](examples/handle.cl)取得結果後，下一條敘述必須用 `return` 把它交給只接收這個型別的完整 `match`。讀取函數執行一次，呼叫端不能直接取出標籤或共用的整數，也不能把結果丟掉。

```text
[readMesh,available,format,mesh] var reply:ImportResult=readMesh(available,format,mesh);
[importResult,reply] return importResult(reply);
```

```sh
./clself build examples/handle.clproj handle --strict --separate --require-records examples/handle.records.json -o handle
./handle 8 1 42
./handle 7 1 42
./handle 8 17 42
./clself context examples/handle.clproj handle reply --links
```

三次輸出依序為 `42`、`-8`、`-65554`。回傳型別最多有 32,768 個標籤，資料須為不帶單位、從零開始且上限不超過 65,535 的整數。請把消費結果的函數選作執行檔入口。可用 `--require-records` 鎖定回傳型別和分支欄位，即使生產端和處理端分屬不同模組。

### 具名記錄與欄位依賴

Windows 和 Linux AMD64 的[收貨範例](examples/parcel.clproj)把包裹和貨架分成兩種記錄。包裹有文字標籤和數量，貨架有一個包含前後兩排數值的庫存陣列。專案清單中的宣告如下。

```text
enum Bin [Front, Back];
record Parcel(label:string, units:0..50 @Pieces);
record Shelf(stock[2 @Bin]:0..100 @Pieces);
```

[入庫程序](examples/parcel.cl)的形參為 `item:Parcel, shelf:Shelf`。呼叫[驗收規則](examples/parcel_rules.cl)時，用 `Parcel{item}` 傳遞整筆記錄。來源、投影及接收參數都必須是同一種記錄。即使兩種記錄的欄位名稱及數值範圍相同，也不能互換。

```text
[available,item.label,item.units] var accepted:0..50 @Pieces = available(Parcel{item});
[shelf.stock,accepted] shelf.stock[Bin.Front] = shelf.stock[Bin.Front]+accepted;
[accepted] return accepted;
```

每個欄位有獨立的依賴。漏掉 `item.units` 或只列 `item` 都會拒絕。標量和字串按值傳遞。陣列欄位沿用借用規則，只有契約的 `updates` 指定的位置可以改寫。

```sh
./clself records examples/parcel.clproj
./clself context examples/parcel.clproj receive item.label --links
./clself build examples/parcel.clproj receive --separate --require-records examples/parcel.records.json -o receive
./receive carton 7 20 9
./receive "" 7 20 9
```

第一筆輸出 `7 27 9`，表示接受 7 件，前排庫存從 20 增為 27，後排維持 9。第二筆沒有標籤，輸出 `0 20 9`。

- `records` 按函數及參數順序列出選取範圍內實際使用的記錄欄位。全專案的 `context --links` 在 `recordFields` 提供相同清單。以 `function` 和 `binding` 連回函數內的讀寫及呼叫節點。`position` 從 0 起算。
- `--require-records` 核對[欄位基準](examples/parcel.records.json)中的記錄名、型別名、欄位和順序。要固定數值範圍、單位及行為，另用 `--require-contracts`。涉及列舉順序時再用 `--require-enums`。
- 一般函數以記錄作為輸入參數時，欄位可以是其他具名記錄、具範圍與單位的整數、浮點數、字串或固定長度的整數陣列。依宣告順序逐層展開，每個末端欄位占一個參數位置，陣列也只占一個。整個函數最多八個位置。完整欄位名含根參數及點號最多 63 個位元組。
- 含記錄宣告的專案啟用嚴格驗證。記錄可以先使用後宣告。未定義的型別、重複欄位和循環引用都會被拒絕，即使沒有函數使用這筆記錄。可用 `fn`、`proc` 和 `map` 回傳單欄變更後的整筆數值記錄。尚未支援透過 `source`、`graph` 匯出平面檔案。

#### 建立本地記錄和記錄陣列

[頂點型別](examples/vertex.clproj)由位置、法線、UV 和顏色組成，共 12 個數值欄位。[編輯範例](examples/vertex.cl)宣告 `[] var source:Vertex=0;` 和 `[] var mesh[3]:Vertex=0;`。每個欄位都以其型別的零初始化。下列敘述寫入指定頂點的 X 座標，並檢查法線的 Z 分量。

```cl
[mesh.position.x,index,next] mesh[index].position.x=next;
[mesh.normal.z,index,light] assert mesh[index].normal.z==light;
```

```sh
./clself build examples/vertex.clproj edit --strict --separate -o edit
./edit 2 -18 -0.5 0.75 168
./clself context examples/vertex.clproj edit mesh.normal.z --links
```

程式輸出 `-18`。每個末端欄位都有自己的綁定和型別，`context` 的 `at` 節點把欄位連到索引運算式。`records` 基準涵蓋記錄參數、`map` 宣告和 `variant` 回傳型別。本地數值記錄可有 1 至 15 個末端欄位，每個欄位占用一個本地位置。記錄陣列以固定長度宣告，每個欄位各占一個同長的陣列，合計仍受 1,024 格的本地限制。以零初始化時，各欄位範圍都必須包含零。本地記錄尚不支援字串或陣列欄位。一般函數傳參仍限共八個位置。

#### 逐欄建構記錄

可用具名初值建立單筆記錄，每個欄位都有自己的依賴。即使欄位範圍不含零，也可以直接建構。例如專案宣告 `record Interval(start:1..10, stop:2..11);`，而 `n` 的範圍是 `1..10`，則以下程式能證明 `stop` 恰好比 `start` 多一。

```cl
[] var span:Interval={
    [n] start=n;
    [span.start] stop=span.start+1;
};
```

外層的 `[]` 保持空白。依型別宣告的順序列出所有末端欄位，每個欄位恰好一次。可以讀取較早建立的欄位，不能提前讀取後面的欄位。[頂點範例](examples/vertex_copy.cl)用 `[light] normal.z=light;` 設定巢狀欄位。執行 `./clself context examples/vertex_copy.clproj edit source.normal.z --links` 可看到該初值的來源行、讀取和寫入。

#### 複製整筆記錄

[整筆複製範例](examples/vertex_copy.cl)把頂點寫進陣列、修改位置，然後保存一份獨立的值。再覆寫同一格，已保存的座標仍是 `next`。

```cl
[mesh,index,source] mesh[index]=Vertex{source};
[mesh.position.x,index,next] mesh[index].position.x=next;
[mesh,index] var saved:Vertex=Vertex{mesh[index]};
[mesh,index,source] mesh[index]=Vertex{source};
[saved.position.x] return saved.position.x;
```

來源、明列的型別與目的地必須是同一個具名數值記錄。可從本地記錄、記錄陣列元素或數值記錄參數複製，也能用 `[source] saved=Vertex{source};` 覆寫現有本地值。整筆複製的索引可用整數常值或獨立純量名稱。先將計算結果或記錄欄位存入獨立純量，再拿來當索引。記錄陣列本身仍以零初始化。

相依清單列出來源、索引和被寫入的陣列。整筆複製會展開為每個末端欄位各自的讀寫。用 `./clself context examples/vertex_copy.clproj edit mesh.normal.z --links` 可追到 `source.normal.z`、`index` 和 `saved.normal.z`。

#### 函數回傳整筆具名記錄

[整筆回傳範例](examples/vertex_return.clproj)沿用[頂點編輯器](examples/vertex_map.cl)的 12 欄記錄。它呼叫一般的 [`fn translate`](examples/translate_value.cl)，取得新的 `Vertex`，寫入陣列再按索引讀回。輸入頂點維持原值。

```cl
intent Translate(vertex:Vertex with position.x, delta:-50..50 @Metre) -> Vertex {
    uses [];
    requires vertex.position.x+delta>= -100 && vertex.position.x+delta<=100;
    ensures result.position.x==vertex.position.x+delta;
}
fn translate implements Translate {
    let next [vertex.position.x,delta] = vertex.position.x+delta;
    return [next] = vertex with position.x=next;
}
```

第一個參數的 `with position.x` 指定唯一可改的欄位。回傳型別必須與此參數同名。每個回傳點都要寫出相同的來源和欄位。其餘欄位依型別宣告順序從來源逐欄複製，法線與 UV 各有獨立的讀寫依賴。換成一般的 `proc` 時可以這樣寫。

```cl
proc translate implements Translate {
    [vertex.position.x,delta] return vertex with position.x=vertex.position.x+delta;
}
```

在呼叫端用 `[translate,source,delta] var moved:Vertex=translate(source,delta);` 接收結果。可用以下命令檢查完整依賴與建置結果。

```sh
./clself contracts examples/vertex_return.clproj
./clself records examples/vertex_return.clproj
./clself context examples/vertex_return.clproj edit moved.position.x --links
./clself context examples/vertex_return.clproj edit mesh.normal.z --links
./clself build examples/vertex_return.clproj edit --strict --separate -o edit
./edit 2 -10 -8 -0.5 0.75 168
```

輸出 `-18`。契約的 `recordResult` 給出完整型別、來源、指定欄位與其餘欄位保留規則。`inputs` 的第一項和 `output` 記錄指定欄位的值域及單位。`records` 中的 `record` 與 `returns` 固定整筆型別，每個欄位另有 `preserved`。

這個形式限 1 至 15 個數值欄位，第一個參數為記錄，另可有最多七個純量參數。一次只能更新一個欄位，多次修改可將回傳值交給下一次呼叫。輸入需是具名記錄，結果須由同型的單筆本地記錄接收。編譯器拒絕字串或借用欄位、同形異型、純量接收，及直接作為命令列或事件入口。需提供純量呼叫的轉換可用下面的 `map`。

#### 以整筆記錄呼叫單欄轉換

[頂點平移範例](examples/vertex_map.clproj)把 12 欄的 `Vertex` 交給 [`translate`](examples/translate.cl)，取得同型別的新頂點。宣告以 `on Vertex(position.x)` 指定唯一可以改變的欄位。第一個純量參數對應舊的 X 座標，純量回傳值決定新的 X 座標。

```cl
intent Translate(x:-100..100 @Metre, delta:-50..50 @Metre) -> -100..100 @Metre {
    uses [];
    requires x+delta>= -100 && x+delta<=100;
    ensures result==x+delta;
}
map translate implements Translate on Vertex(position.x) {
    [x,delta] return x+delta;
}
```

呼叫端在契約的 `uses` 列出 `Translate`，用 `[translate,source,delta] var moved:Vertex=translate(source,delta);` 建立結果。其他 11 欄直接複製，原頂點維持不變。[呼叫端](examples/vertex_map.cl)再將結果寫入陣列並讀回，證明新的 X 座標等於原值加上位移量，三個法線分量和兩個 UV 分量都不變。

```sh
./clself build examples/vertex_map.clproj edit --strict --separate --require-records examples/vertex_map.records.json -o edit
./edit 2 -10 -8 -0.5 0.75 168
./clself context examples/vertex_map.clproj edit moved.position.x --links
./clself context examples/vertex_map.clproj edit moved.normal.z --links
```

輸出 `-18`。第一個查詢列出 `translate`、`source.position.x` 和 `delta`。第二個只讀取 `source.normal.z`。如果額外參數也讀取同一個來源欄位，呼叫端仍須分別列出記錄和該欄位。編譯器核對後才合併同一欄位的讀取。

- `map` 同時提供原有的純量呼叫和上面的整筆轉換。整筆形式只用於初始化單筆本地記錄，第一個實參須為同型的具名記錄，其他實參限數值常值或純量名稱。要傳入陣列中的頂點，先將該元素取出到本地記錄。
- 轉換只支援數值記錄。每次指定一個末端欄位，該欄位與第一個參數、輸出必須有相同的數值種類及單位。呼叫處還要證明範圍和前置條件。可把結果交給另一個轉換。
- `contracts` 記錄純量行為。`records` 和全專案 `context --links` 的 `recordFields` 列出記錄輸入、輸出、所選欄位，以及依宣告順序排列的欄位、巢狀型別與保留狀態。用 [`--require-records`](examples/vertex_map.records.json) 固定這些對應。

#### 將巢狀記錄交給現有函數

[倉庫模組](examples/shipment.cl)的 `unload(job:Shipment)` 接收一張送貨單。它把其中的包裹與目標貨架交給原來的 `receive`。在[專案清單](examples/shipment.clproj)中，`Shipment` 和 `Cargo` 共用前面的 `Parcel` 和 `Shelf` 定義。

```text
record Shipment(cargo:Cargo, target:Shelf);
record Cargo(box:Parcel);
```

```text
[receive,job.cargo.box.label,job.cargo.box.units,job.target.stock]
    return receive(Parcel{job.cargo.box},Shelf{job.target});
```

`Parcel{job.cargo.box}` 選取一整筆包裹。依賴清單仍要列出標籤和數量，`updates` 仍要指明可寫的庫存格。編譯器在編譯時展開這些路徑，執行時不配置記錄物件。

```sh
./clself context examples/shipment.clproj unload job.cargo.box.units --links
./clself build examples/shipment.clproj unload --separate --require-records examples/shipment.records.json -o unload
./unload box 6 7 8
```

輸出 `6 13 8`。查詢結果中的第 2 個綁定是包裹數量。[欄位清單](examples/shipment.records.json)以 `type` 標出最外層的 `Shipment`，以 `"nested":["Cargo","Parcel"]` 依序列出中間型別。只改中間型別的名字也會觸發 `--require-records`。沒有中間型別的欄位省略 `nested`。

#### 在事件處理函數中使用記錄

[入場計數器](examples/admission.cl)將持續保存的人數與容量放在 `state`，將每次讀到的文字與結果放在 `input`。[專案宣告](examples/admission.clproj)逐一列出欄位。

```text
events admit(input.line, input.status) reads [stdin] writes [stdout]
    invariant [state.count, state.capacity];
record GateState(count[1]:0..1000000, capacity:0..1000000);
record Request(line:string, status:0..5 @InputStatus);
```

```sh
./clself events examples/admission.clproj
./clself context examples/admission.clproj admit state.count --links
./clself build examples/admission.clproj admit --separate -o admit
printf 'enter\nskip\nenter\nenter\n' | ./admit 1 3
```

初始人數為 1，容量為 3。輸出依序為 `2`、`2`、`3`、`3`、`3`。最後一行是正常結束時的人數。若以 `4 3` 啟動，程式在讀取輸入前以狀態碼 2 退出。

- `invariant` 只列出前置條件實際讀取的持久欄位。即使多個欄位屬於同一筆記錄，仍須分開列名。
- 事件輸入占用簽章末端的一或兩個位置，必須從最外層參數的開頭開始。可以用一筆雙欄記錄，也可以用兩個各占一格的參數。編譯器會拒絕把同一筆記錄拆成啟動引數和逐行輸入，單用 `--events` 也遵守這條規則。
- `--require-events` 核對事件介面、依賴和處理契約。若還要固定記錄的型別名與欄位次序，可同時使用 `--require-records`。

### 選用的 C11 建置工具

[clbuild](native/) 為保留物件快取的獨立工具，有自己的[離線說明](native/START.md)。以下的 C11 建置方式僅適用於它。使用 `clself` 可直接跳過此節和後面的 Python 核對工具。

從原始碼重建這個選用工具，需要 CMake 3.16 以上及一套 C11 工具鏈來建置 `clbuild`。以下指令在儲存庫根目錄執行，只設定 [native](native/CMakeLists.txt) 子目錄。

Windows AMD64 可使用 Visual Studio 2022 的 C++ 建置工具與 Windows SDK。

```powershell
cmake -S native -B build/driver -G "Visual Studio 17 2022" -A x64
cmake --build build/driver --config Release
.\build\driver\Release\clbuild.exe examples/checkout.cl checkout --strict -o build/checkout.exe
.\build\checkout.exe 80 30
```

Linux AMD64 可使用 Clang 和系統的 C 函式庫。

```sh
cmake -S native -B build/driver -DCMAKE_C_COMPILER=clang -DCMAKE_BUILD_TYPE=Release
cmake --build build/driver
./build/driver/clbuild examples/checkout.cl checkout --strict -o build/checkout
./build/checkout 80 30
```

兩者都應得到 `50`。第一次編譯時，工具從[文字種子](bootstrap/seed.json)產生本機前端，要求它從[編譯器原始碼](compiler/compiler.cl)和種子分別產生相同的程式圖，並檢查兩個嚴格的後端契約專案。之後使用 `build/clc-native.exe` 或 `build/clc-native`，每次都先核對其摘要。也可用 `--clc 路徑` 指定其他可信任的前端。

執行 `cmake --install build/driver --config Release --prefix build/portable` 可以製作同平台的離線套件。將整個目錄複製到另一台同平台電腦，它就能從文字種子啟動。Linux 主機須提供與建置工具相容的 C 函式庫。使用 `ctest --test-dir build/driver -C Release --output-on-failure` 可在清空 `PATH` 的環境驗收建置流程。

### clbuild 的交叉建置與自舉

以下使用 Linux 的路徑。Windows 可將 `./build/driver/clbuild` 換成 `.\build\driver\Release\clbuild.exe`，本機的前端檔名加上 `.exe`。

```sh
./build/driver/clbuild examples/checkout.cl checkout --strict --target windows-amd64 -o build/checkout.exe
./build/driver/clbuild examples/checkout.cl checkout --strict --target linux-amd64 -o build/checkout
./build/driver/clbuild bootstrap
./build/driver/clbuild compiler/compiler.cl main --allow-procedures -o build/clc-next
./build/clc-next check examples/strings.cl --strict
```

- 可省略 `--target` 以選用本機格式。Windows 使用 PE32+，Linux 使用靜態 ELF64。從 Windows 複製到 Linux 後若沒有執行權限，先執行 `chmod +x build/checkout`。執行產物本身不需要編譯器或開發工具。
- `clc graph` 每次驗證完整的原始碼、專案或 JSON 程式圖，支援 `--require-contracts` 和 `--require-effects`。產碼只沿著入口的明列依賴走訪，直接在記憶體中編碼和連結。每個輸出最多保留一份 [機器碼快取](#原生增量編譯)。原生前端目前每次重做證明。
- 支援 `fn`、有契約的 `proc`、i32、i64、字串、條件、迴圈、陣列、切片與更新。預設拒絕豁免及原始緩衝區。`--strict` 另要求結果唯一。明確選用 `--allow-procedures` 可編譯以零參數 `unverified proc` 為入口的程式，仍然拒絕 `unverified fn`。兩個選項互斥。
- 命令列參數按形參順序傳入，陣列每個元素占一個參數。數量、範圍或前置條件不符時，程式以狀態 2 結束，沒有標準輸出。成功時先輸出結果，再按形參順序輸出每個受更新陣列的完整終值。字串保留原始位元組，兩平台均在整筆結果後附加 LF。
- 自舉編譯器仍含豁免程序。建置時核對已審查版本的程式圖、契約、副作用、豁免清單和兩平台映像摘要。`clbuild` 本身由 C11 撰寫，目前仍須信任它的產碼、連結、檔案操作及啟動程式。詳見[編譯器審查](AUDIT.md)。
- 以下的 Python 工具保留給開發者做獨立交叉比對與額外稽核，也可[選用 C 後端](#選用-c-後端)。一般原生建置可以跳過這些步驟。

### 核對執行檔格式

[格式專案](compiler/images.clproj)用嚴格契約定義 [PE32+](compiler/pe64.cl)、[ELF64](compiler/elf64.cl) 的標頭與[對齊規則](compiler/image_layout.cl)。`clbuild` 在 C 內實作這些欄位。另有獨立的 Python 工具從[固定的契約](compiler/image_contracts.json)讀取欄位算式，直接在記憶體中建立標頭。下列命令核對契約、反解實際檔案格式，並比對欄位算式、直譯和原生執行結果。在 Linux 上將 `build/clc-native.exe` 改成 `build/clc-native`。

```sh
build/clc-native.exe check compiler/images.clproj --strict
python -B tests/amd64_images.py build/clc-native.exe
```

修改格式時先核對來源與契約差異，再更新 [欄位計算工具](tools/amd64_images.py)的 `DIGEST`。這個摘要涵蓋專案清單、三份原始碼與契約基準。格式來源未通過核對時，建置工具也會拒絕重用已存在的執行檔。

### 重建 AMD64 指令欄位

使用 `clself` 時，編碼規則隨自舉來源一同驗證。Linux 可執行 `sh tests/amd64_encoding.sh ./clself`。這會將[指令編碼](compiler/machine/assembler.cl)和[區域變數存取](compiler/machine/entry.cl)的契約編成獨立入口，檢查位元組與整數邊界，並確認對調讀寫指令時編譯失敗。驗收只會在暫存目錄寫入檔案，結束時清除。

Linux 上也可執行 `sh tests/amd64_imports.sh ./clself`，直接核對編譯器產生的 Windows 執行檔。這項驗收會分別讀取一般程式與事件程式的系統函數匯入表，並核對呼叫位移的邊界。

`clbuild` 實作相同的欄位算式。Python 比對工具使用已核對的[欄位表](bootstrap/amd64.json)。表格由[四個 Codelang 函數](compiler/amd64.cl)產生，涵蓋暫存器配對、RIP 相對存取、立即數指令的暫存器欄位、堆疊前綴及條件碼。它們有[獨立的嚴格專案和契約基準](compiler/amd64.clproj)。

```sh
python -B tools/bootstrap_amd64.py
python -B tests/amd64_fields.py
```

第一條指令用直譯器產生表格。在 AMD64 Windows 或 Linux 上，接著使用該表編譯四個函數，執行它們重新產表，再次編譯並比對兩種格式的執行檔。第二條指令會從兩種執行檔反解編碼。修改欄位來源後，確認契約與欄位定義，再用 `python -B tools/bootstrap_amd64.py --refresh` 或 `cmake --build build --target refresh-amd64` 更新表格。這兩個步驟只涉及編碼欄位。重建整個編譯器請用上面的自舉指令。

## 在本機試用

以下是選用的 C 參考版與完整開發者驗收流程。日常原生建置見[直接產生 AMD64 執行檔](#直接產生-amd64-執行檔)。以下指令適用於本機的 PowerShell 7、MSYS2 UCRT64 GCC、CMake 和 Ninja。工作目錄為 `E:\codelang`。

```powershell
$env:PATH = "C:\msys64\ucrt64\bin;" + $env:PATH
cmake -S . -B build -G Ninja -DCMAKE_C_COMPILER=gcc -DCMAKE_BUILD_TYPE=Release
cmake --build build
ctest --test-dir build --output-on-failure
cmake --build build --target check-reference

.\build\clc.exe check compiler/compiler.cl
.\build\clc.exe check examples/checkout.cl
.\build\clc.exe run examples/checkout.cl checkout 80 30
.\build\clc.exe run examples/checkout.cl checkout 20 30
```

兩次執行應分別輸出 `50` 和 `0`。折抵超過原價時，條件式不會呼叫要求被減數較大的 `sub`。

## 字串

Windows 和 Linux AMD64 的[UTF-8 函式庫](stdlib/TEXT.md)支援逐字走訪、跨區塊驗證、長文字擴容和名稱清單。原有 `string` 維持位元組索引。長文字以 `u8` 堆積陣列保存，每個陣列最多容納 1,048,576 個文字位元組。切片前先驗證內容，端點以 Unicode 純量邊界判定。

```sh
./clself build stdlib/text.clproj readNames --strict --separate -o names
./names 1
./clself build stdlib/text.clproj editDocument --strict --separate -o edit
./edit 4096 8192
```

第一個範例從名稱「A中」讀出「中」的值 `20013`。第二個範例將文字擴充至 4,100 位元組，改寫並讀回最後一個字元，輸出 `128578`。

### 基本位元組字串

[字串範例](examples/strings.cl) 讓未填姓名的使用者顯示為 `Guest`。`ensures` 要求所有非空姓名保持原樣。漏列 `[name]`、把姓名當成整數，或只在其中一條路徑回傳錯誤內容，都會在編譯時遭到拒絕。

```codelang
intent Welcome(name: string) -> string {
    uses [];
    ensures result == (name == "" ? "Guest" : name);
}

fn welcome implements Welcome {
    return [name] = name == "" ? "Guest" : name;
}
```

```powershell
.\build\clc.exe check examples/strings.cl --strict
.\build\clc.exe run examples/strings.cl welcome 小林 --strict
.\build\clc.exe run examples/strings.cl matches "42" "042" --strict
.\build\clc.exe context examples/strings.cl display label --links
```

兩次執行分別輸出 `小林` 和 `0`。`run` 從右側解析選項。若輸入值本身是 `--strict`，可寫成 `welcome "--strict" -- --strict`，中間的 `--` 標示資料結束。

- `string` 是不可變的位元組序列，長度為 0 到 4,096 位元組，不含內嵌零值。原始碼使用 UTF-8。常值支援 `\n`、`\r`、`\t`、`\"` 和 `\\`，上限以解碼後的位元組數計算。
- 可宣告字串參數、回傳值和 `proc` 的區域變數，例如 `[name] var label: string = name;`。區域變數可重新指派。`fn` 的 `let` 從右側推導型別。
- `==`、`!=`、`<`、`<=`、`>` 和 `>=` 逐一比較無號位元組。第一個不同的位元組決定順序。若一方是另一方的前綴，較短者在前。比較時不轉換大小寫或正規化 Unicode。
- 可以用 `?:` 在兩個字串間選擇，用 `a + b` 依序串接。兩側必須同為字串，整數不會自動轉成文字。字串不能直接當成布林條件。目前沒有字串陣列。
- `#text` 取得位元組數。`text[i]` 從零開始讀取單一位元組，結果為 `1..255`。以 UTF-8 的「訪客」為例，長度是 6，第一個位元組是 232。字串內容不可寫入。
- 程式圖以 `["string"]` 表示參數和回傳型別，以 `["text","42"]` 表示字串常值，與名稱及整數分開。長度與索引分別表示為 `["#","text"]` 和 `["at","text","i"]`。契約、依賴與增量驗證使用相同的型別資訊。

[切片範例](examples/excerpt.cl) 用 `text[begin:end]` 取得第 `begin` 個位元組到第 `end` 個位元組之前的內容。兩端都要寫出。`text[0:#text]` 取得完整字串，`text[#text:#text]` 取得空字串。切片會複製出獨立的字串值，切在 UTF-8 字元中間時可能得到無法單獨解碼的位元組。

```codelang
intent Excerpt(text: string, begin: 0..4096, end: 0..4096) -> string {
    uses [];
    requires begin <= end && end <= #text;
    ensures result == text[begin:end] && #result == end - begin;
}

fn excerpt implements Excerpt {
    return [text,begin,end] = text[begin:end];
}
```

```powershell
.\build\clc.exe run examples/excerpt.cl excerpt A訪客B 1 7 --strict
.\build\clc.exe run examples/excerpt.cl firstIn A訪客B 1 7 --strict
.\build\clc.exe context examples/excerpt.cl excerpt end --links --strict
```

前兩條指令分別輸出「訪客」和 `232`。`firstIn` 會讀取切片的第一個位元組，所以要求 `begin < end`。程式圖用 `["span","text","begin","end"]` 保留來源和兩端的位置。少列任一直接依賴、無法證明兩端有序或終點超出字串時，編譯器會拒絕。陣列借用仍寫成 `data[start,length]`，逗號後是長度。

[標記資料範例](examples/tagged.cl) 的前置條件是 `#text >= 4 && text[0:4] == "TXT:"`。先檢查長度才能安全地讀取前四個位元組。`payload` 回傳 `text[4:#text]`，所以輸入 `TXT:訪客` 會得到「訪客」，輸入 `TXT:` 會得到空字串。

```powershell
.\build\clc.exe run examples/tagged.cl payload "TXT:訪客" --strict
```

[重組範例](examples/reassemble.cl) 把文字切成三段再接回去。只要 `0 <= i && i <= j && j <= k && k <= #text`，就能證明 `text[i:j] + text[j:k] == text[i:k]`。每一段都要先通過界限檢查。下列指令在 UTF-8 字元內部切開，重新串接後仍輸出「訪客」。

```powershell
.\build\clc.exe run examples/reassemble.cl reassemble "訪客" 1 4 --strict
```

前置條件也可以寫成 `#text >= 4 && text[0:2] + text[2:4] == "TXT:"`。驗證器會依切片的已知內容建立候選輸入，再用同一份輸入檢查整條前置條件。如果兩段中間有空隙，或只知道來源等長，驗證器不能直接將它們視為一段，仍可能回報 `domain-unproved`。

[串接範例](examples/join.cl) 以 `requires` 限制兩個輸入的總長，讓編譯器能證明結果放得下。`ensures` 同時指定內容和長度。把實作中的 `a + b` 換成 `b + a` 會被拒絕，即使總長相同。

```codelang
intent Join(a: string, b: string) -> string {
    uses [];
    requires #a + #b <= 4096;
    ensures result == a + b && #result == #a + #b &&
        result[0:#a] == a && result[#a:#result] == b;
}

fn join implements Join {
    return [a,b] = a + b;
}
```

```powershell
.\build\clc.exe check examples/join.cl --strict
.\build\clc.exe run examples/join.cl join 早安 訪客 --strict
.\build\clc.exe run examples/join.cl atBoundary 早安 訪客 --strict
```

`join` 會輸出「早安訪客」。`atBoundary` 呼叫 `join` 後讀取 `text[#a]`，輸出 232。它還要求 `#b > 0`，因為右側為空時，該位置正好超出字串末端。字串運算以位元組為單位，每個中間結果也須符合 4,096 位元組的上限。

字串的後置條件可以直接讀取 `result[i]` 和 `result[begin:end]`。上例的 `result[0:#a] == a` 和 `result[#a:#result] == b` 要求按照原來的分界切開後，兩段內容都能完整取回。任一段都可以為空。讀取單一位元組仍須先證明索引小於長度。只檢查輸出的一部分，通常無法滿足 `ensures` 的唯一性要求。

[訊息片段範例](examples/message_segment.cl) 把標記加在訊息前面，再按訊息本身的位元組位置取出一段。只要能證明 `#tag + #message <= 4096` 和 `0 <= begin <= end <= #message`，就能證明 `joined[#tag+begin:#tag+end]` 與 `message[begin:end]` 的內容相同，長度都是 `end - begin`。`plainSegment` 把標記放在訊息後方，此時可直接用 `joined[begin:end]`。

```powershell
.\build\clc.exe check examples/message_segment.cl --strict
.\build\clc.exe run examples/message_segment.cl segment "TXT:" "甲訪客乙" 3 9 --strict
.\build\clc.exe context examples/message_segment.cl segment tag --links --strict
```

這裡的 `3` 和 `9` 是 UTF-8 位元組位置，輸出為「訪客」。`tag` 既是串接的輸入，也用來計算兩個端點，所以回傳式的依賴清單須列出 `tag`。相對位置的推導只處理最外層串接中可證明落在同一側的片段。若要換算右側位置，編譯器必須能消去實際的左側長度。

[標籤範例](examples/label.cl) 在名稱兩端加上方括號。`label` 的契約除了要求 `#result == #name + 2`，還要證明首尾位元組分別為 91 和 93、`result[1:#result-1] == name`。`roundTrip` 呼叫 `label` 後取出中間一段，藉由公開契約證明能取回原名。名稱本身也可以含有括號。

```powershell
.\build\clc.exe check examples/label.cl --strict
.\build\clc.exe run examples/label.cl label 訪客 --strict
.\build\clc.exe run examples/label.cl roundTrip 訪客 --strict
.\build\clc.exe context examples/label.cl label result --links --strict
```

[前綴範例](examples/prefix.cl) 說明串接後的順序。`a + b` 的開頭就是 `a`，因此 `a + b >= a` 一定成立。若 `#b > 0`，可以進一步證明 `a + b > a`。當 `b` 可能為空時，必須保留相等的可能。這條規則只適用於前段，例如 `"a" + "z"` 排在 `"z"` 之前。

```powershell
.\build\clc.exe check examples/prefix.cl --strict
.\build\clc.exe run examples/prefix.cl extend 訂單 甲 --strict
```

[字串比較範例](examples/text_order.cl) 中的 `compareText` 依左側字串排在右側之前、相同或之後，分別回傳 `-1`、`0` 或 `1`。`earlier` 回傳較前面的字串。下列命令依序輸出 `1` 和 `aa`，因為第一個位元組 `z` 大於 `a`。

```powershell
.\build\clc.exe run examples/text_order.cl compareText z aa --strict
.\build\clc.exe run examples/text_order.cl earlier z aa --strict
```

[讀取首位元組](examples/first_byte.cl) 時，`text > ""` 和 `#text > 0` 都能保證字串非空。若先保存 `n = #text`，再進入 `text > ""` 的分支，也能證明 `n > 0`。改成 `text >= ""` 就會允許空字串，讀取 `text[0]` 前還得排除這種情況。

```powershell
.\build\clc.exe check examples/first_byte.cl --strict
.\build\clc.exe run examples/first_byte.cl firstOrZero 訪客 --strict
```

`firstOrZero` 遇到空字串會回傳 0，輸入「訪客」則回傳 232。若兩個字串滿足 `a < b`，可以推得 `b` 非空，但不能推得 `a` 非空或 `#a < #b`。

[讀取位元組](examples/bytes.cl) 時，編譯器必須能證明 `0 <= index` 且 `index < #text`。以下用參數範圍保證下界，用前置條件保證上界。改成 `index <= #text` 會允許讀取末端以外的位置，編譯器會回報 `index-range`。

```codelang
intent ByteAt(text: string, index: 0..4095) -> 1..255 {
    uses [];
    requires index < #text;
    ensures result == text[index];
}

fn byteAt implements ByteAt {
    return [text, index] = text[index];
}
```

```powershell
.\build\clc.exe run examples/bytes.cl byteCount 訪客 --strict
.\build\clc.exe run examples/bytes.cl byteAt 訪客 0 --strict
```

範例中的 `lastByte` 遇到空字串會回傳 0。只有在已知字串非空的分支，才會用 `#text - 1` 讀取最後一個位元組。

[逐位元組走訪](examples/scan.cl) 展示如何用迴圈證明相同的結果。計數器 `i` 記錄已讀取的位元組數。不變式規定，當 `i > 0` 時，暫存值等於 `text[i - 1]`。迴圈結束時，`i == #text`，因此 `text[i - 1]` 與 `text[#text - 1]` 是同一個位元組。只知道 `i <= #text` 還不足以證明這點。

```powershell
.\build\clc.exe check examples/scan.cl --strict
.\build\clc.exe run examples/scan.cl scanLast 訪客A --strict
```

第二條命令會輸出 `65`，即字母 A 的位元組值。

編譯器能在證明索引時合併連續加減的常數。例如已知 `#text >= 2`，就能證明 `text[(#text - 2) + 1]` 讀到最後一個位元組。改成 `text[(#text - 2) + 2]` 會碰到長度上界，編譯器會拒絕。每個中間值仍須符合原本的整數範圍。

### 直接寫出字串

只需要把字串寫到標準輸出或目前的擷取區時，可在 `unverified proc` 中使用 `stream put(...)`。下列[範例](examples/stream.cl)把文字組合交給有契約的 `fieldLine`，由入口負責讀取參數和輸出。

```codelang
intent FieldLine(key: string, value: string) -> string {
    uses [];
    requires #key + #value <= 4094;
    ensures result == key + "=" + value + "\n" && #result == #key + #value + 2;
}

fn fieldLine implements FieldLine {
    return [key,value] = key + "=" + value + "\n";
}

unverified proc main() uses [put,fieldLine,nargs,arg] {
    [put,fieldLine,nargs,arg] stream put(fieldLine("name",nargs()>1 ? arg(1) : ""));
    [] return 0;
}
```

```powershell
python tools/build.py examples/stream.cl main --cc gcc -o build/stream.exe
.\build\stream.exe 小林
.\build\clc.exe context examples/stream.cl main --links
```

有參數時輸出 `name=小林` 和換行，省略時輸出 `name=` 和換行。等號和換行各占一個位元組，所以鍵名和值可合用 4,094 位元組。`name` 占 4 個位元組，值最多可用 4,090 個。編譯器也能驗證 `#key + #value + 2 <= 4096` 這種寫法。調整長度加法的順序不會改變實際串接順序。

- `stream put(f(...));` 要求 `f` 回傳 `string`，有唯一結果的 `ensures` 並通過驗證。不能用 `allows`、豁免函數或需要改寫借入陣列的程序。入口本身有 I/O，專案加上 `--strict` 仍會被拒絕。
- 引數從左到右各求值一次，入口照常檢查範圍和前置條件。直接寫出的回傳值不會加入永久文字池。需要保存文字代號時，仍可用 `var` 或普通的 `put(f(...))`。引數和 `finish()` 所建立的文字照常管理。
- 程式圖以 `stream` 標記敘述，保留 `put` 和 `f` 兩個呼叫。切換普通輸出和直接輸出會使呼叫端的 C 本體失效。編譯器只為實際用到的呼叫方式產生內部 C 入口。`stream put(f(g(x)))` 中，`f` 直接寫出結果，`g` 仍經由一般入口回傳值。

## 給 AI 使用的診斷

```powershell
.\build\clc.exe diagnose examples/wrong.cl
.\build\clc.exe diagnose examples/units.cl --strict
```

`diagnose` 在標準輸出寫入一個 JSON 物件。成功時回傳退出碼 0，列出有契約的實作數量及豁免名單。遇到語言錯誤時回傳 1，列出第一個錯誤的檔案、行號、錯誤碼和細節，能定位時附上函數及意圖名稱。只有已確認的反例才有 `counterexample`。上例的錯誤是 `absolute` 在 `x = -2` 時違反後置條件。供人閱讀的訊息另寫至標準錯誤。命令列使用錯誤、檔案無法開啟等執行期錯誤仍可能只有文字訊息。

## 檢查編譯器本身

[審查紀錄](AUDIT.md) 整理了本版逐行檢查範圍、重現過的缺陷、驗收方式與尚未證明的部分。

```powershell
.\build\clc.exe check compiler/core.cl --strict --require-contracts compiler/contracts.json
.\build\clc.exe check compiler/compiler.cl --require-contracts compiler/contracts.json --require-effects compiler/effects.json
.\build\clc.exe context compiler/compiler.cl canReuse
python -B tools/audit_native.py --compiler .\build\clc.exe
python -B tools/audit_native.py --cc gcc
```

第一條命令要求 133 個純函數和 413 個有契約的程序全部通過證明。第二條會另外列出全專案的豁免數量。第三條可以定位快取重用判斷的宣告與直接呼叫者。第四條檢查指定的呼叫與資料傳遞，並列出嚴格實作、允許多解的實作、豁免實作和豁免本體中的敘述數。最後一條檢查手寫 C 的依賴和數學防護，需要 Python 3.9 以上、`pycparser` 和 GCC 或 Clang。

自舉稽核依[豁免清單](bootstrap/exemptions.json)逐一核對 141 個程序，合計 4,990 條敘述、24,755 個運算式節點與 21,148 個依賴位置。每個程序的三項上限都不得增加。刪減時須同步縮小清單。新增豁免、在程序間轉移額度或把嚴格契約改成 `allows` 都會遭拒。這項檢查適用於啟用稽核的 CMake 建置與 `tools/build.py` 編譯本專案的自舉來源，C 後端按應用程式宣告和 `--strict` 設定檢查。原生後端預設要求全圖無豁免，程序入口另須明列 `--allow-procedures`。

直接讀取清單的工具請改讀 `procedures` 內每個名稱下的 `statements`、`expressions` 和 `dependencySlots`，將各欄加總即可取得全體數量。兩種舊格式只供[歷史比對](AUDIT.md#跨版本豁免比對)。

在有 Git 歷史的專案根目錄，`--compiler` 執行稽核時會把工作目錄與 `HEAD` 比對。每個程序的豁免上限只能維持或降低，手寫 C 的豁免按檔案和宣告名稱逐一核對。發版前可執行 `python -B tools/audit_native.py --exemptions-since origin/main`，用本機保存的遠端追蹤分支當基準。也可指定先前的提交編號。這條命令只比較兩份清單，仍應執行上面的程式圖和 C 稽核。原始碼壓縮檔沒有 Git 歷史時只執行本版稽核。

| 範圍 | 目前檢查方式 |
|---|---|
| [核心函數](compiler/contracts.cl) | 十六個函數均有契約，涵蓋識別字的首位、後續位元組與長度、詞元分類、文件類型、運算子寬度、字串跳脫與解碼長度、運算優先順序、右運算元的最低優先級、回傳位置、暫存峰值、來源位置、證明重用和步數預算 |
| [核心程序](compiler/checked.cl) | `nextIndex` 限定表格分配範圍。`declareWidth` 證明參數陣列的總容量和失敗時不改寫的條件。`windowSource`、`windowPrefix`、`windowNeed` 和 `windowRoom` 檢查動態陣列的長度與起點、位移上界、需要的格數及剩餘空間。`cellAddress` 與 `viewAddress` 驗證直譯器的區域陣列與借入陣列位址，防止跨越呼叫框或輸入區。`setExtent` 驗證長度參數的位置、類別、界限和索引單位，查無名稱時不讀取參數表。`prepareLocal` 驗證預設整數範圍、宣告界限、保留名稱與可用位置的處理順序。`accessRow`、`saveAccess`、`changeAccess` 和 `mergeAccess` 驗證分支狀態的儲存位置、保存、還原、封存、釋放與合流，並核對逐格前進的範圍和衝突時的名稱位置。`beginBinding` 與 `writeGate` 檢查可見範圍、執行順序及可寫呼叫的位置。`transition` 與 `bindingFault` 檢查賦值、封存、釋放的目標、權限與診斷代碼。`publishLocal` 與 `reserveCells` 檢查位置重用、空間分配與用量峰值。`pushFrame` 與 `nextOperand` 分別驗證呼叫框位置與運算元的求值次序，包含 `&&`、`||` 的短路及條件式的分支選擇。`choiceSite`、`recordChoice` 和 `advance` 證明呼叫位置與運算式的編碼、重播條件、可繼續的最右分支與下一個選項。重播不完整時，`advance` 回報失敗並保留原狀態。`resetPath` 清空每條路徑獨有的計數。`affineFact` 排除不能作為仿射前提的分支編號。`requireWrite` 驗證寫入權限並記下外借陣列的寫入次數，`classifyOffset` 判斷索引差值。`fullWindow` 證明動態陣列的長度符合形參。`symbolicView`、`viewOwner` 和 `viewOffset` 證明借用的陣列來源與切片起點可以完整還原。`sliceLimit` 驗證切片起點的上限。`sliceGap` 依兩個起點的差值範圍判斷區段是否相交。`storeRow` 為每次寫入與每次迴圈歸納分配新版本，容量已滿時保留原有紀錄。`moveCoordinate` 和 `sameSnapshot` 檢查候選值調整與陣列版本。`sampleAddress`、`firstSample`、`sampleAxis` 和 `sampleCell` 驗證前提重播時的位址、有效座標和同一格的讀值一致性。`mergeUse` 證明合併記錄時，回傳值和寫回的欄位都保留各自的讀、寫權限資訊 |
| [數值核心](compiler/numbers.cl) | 二十一項契約涵蓋極值、呼叫時的輸入範圍檢查、比較、符號、絕對值、餘數界、仿射區間、JSON 精確整數範圍、原始碼與程式圖和 C 的整數格式選擇、加減乘的可表示條件、整數詞元與前置零檢查、十進位數字的逐位累積與正負號還原、消元時的乘積與差、整數偏移和候選座標寫入 |
| [比較核心](compiler/order.cl) 與 [區間收窄](compiler/projection.cl) | 73 項契約涵蓋不同字串的嚴格順序、前提的短路條件與比較端點選擇、線性算式的常數差、運算元與結果的大小關係、整數單位步長、搜尋起點與端點比對、方向選擇、區間相接、反向搜尋條件、相等比較的分支合併、不等值的成對登記、比對次序與短路條件、固定端點選擇與排除、入口的非嚴格比較、空區間判斷、候選座標的推導與調整、整數步進的方向、移動後的仿射殘差、單變數下界、除數配對、有號進位方向、回填時的位置遞減、商的起點、乘積與拆位、餘數選取與試算位移重設、排除衝突位置、等式篩選、有效座標計數、整數係數、固定值與索引比對，以及比較真值、共用運算元與方向、運算元的選擇與替換時的遞減限制、常數位移的選取與符號、位移合計、探查扣費和嚴格上界、帶符號的基底選擇與不同位移的排除、跨呼叫的嚴格及非嚴格大小關係、雙向走訪的結果合併及佇列寫入、區間收窄、算式登記與共用、加倍判斷及額外查詢的步數預算 |
| [仿射運算](compiler/affine.cl) | 十一項契約涵蓋係數歸零、常數與區間初始化、獨立座標配置、入口座標登記、精確表示與常數項篩選、16 個係數的逐項比對、倍率限制、超限計數、常數項縮放和每組四個係數的安全寫入 |
| [驗證器的資料傳遞](compiler/transfers.cl) | 七個程序證明如何預留複製位置、初始化新值的識別碼、清除舊運算資料、複製 16 個係數、區間與原點、識別碼與標記，以及取區間交集 |
| [仿射殘差](compiler/residuals.cl) | 十六項契約涵蓋單一係數及整列的範圍檢查、前提方向、常數及 16 個座標的殘差、負值貢獻與上下界推導、區間判斷、首個非零係數、整數倍數的方向與反向取整、兩個前提的權重順序及端點更新 |
| [整數端點](compiler/extrema.cl) | 二十二項契約涵蓋乘積證明方式的選擇、加減法的零值簡化與仿射表示選擇、四個端點的極值、從和差反推輸入界限、加減法的比較移項與資料列選取、和差與乘積的界限初始化、上下界合併與溢位、除法比較方向、最大餘數、平方下界、固定和差的絕對值、整數乘積極值、餘數等於被除數的條件、餘數上下界及整數係數的連續取負 |
| [唯一性與消項](compiler/uniqueness.cl) | 三十二項契約涵蓋回傳式選取、整數倍數的逐項核對、運算元交換與消去、乘數為零時的比較、分支選取與子節點順序、輸入範圍與非零條件、合取條件、平方符號、直接等式、乘數方向、可採用的呼叫結果、候選集合的展開、儲存、共同運算元選擇與有效範圍內的寫回、共同運算元的保留與淘汰、成員比對、極值證據的初始化、索引轉換及唯一性判定 |
| [寫入紀錄](compiler/history.cl) | 十四項契約核對首個缺寫參數的位置、更新宣告的檢查順序、寫入紀錄的列號、查找步驟與命中值、所屬形參、切片轉交時的陣列與索引、每條路徑的寫入配額、版本分配及寫入失敗時的狀態、版本與兩個欄位的編碼和還原，以及入口狀態的還原 |
| [迴圈寫入](compiler/loops.cl) | 八項契約驗證迴圈入口的比較方式與運算元、迴圈證明方式、結束條件、索引上下界的合併、可能寫入的範圍、區段表已滿或範圍未知時的陣列版本，以及讀寫範圍不相交的判斷 |
| [運算式](compiler/frames.cl)、[流程](compiler/bookkeeping.cl)、[參數起點](compiler/frame_offsets.cl)、[呼叫](compiler/interpreter_stack.cl)、[實際長度](compiler/logical_width.cl) | 二十九項契約驗證程序邊界搜尋的每一步、節點配置、運算元順序、結構比對時排除呼叫與超過三個運算元的節點、逐項比對與兩側的剩餘列數上限、樹高與過深時的寫入拒絕、回傳值引用、節點欄位與子邊、執行入口、分支後繼、暫存格的登記與清除、命令列參數數量與起點、參數傳遞與純量範圍、節點計費、純量與資料流節點的槽位、節點結果寫入和下一筆排程的函數歸屬、運算元位置、返回位置的登記及清除、完整的 64 位元回傳值，以及陣列實際長度 |
| [詞元、依賴與快取](compiler/bookkeeping.cl) | 四十一項契約驗證字串型別與具名長度的詞元判定、嚴格模式的拒絕順序、專案與命令列基準的選擇、宣告範圍與單位的同步寫入、專案成員的副檔名與路徑分段、三個詞元欄位的整體編碼與還原、引號內文字與語法符號的區別、比對或名稱檢查失敗時保持原位、游標更新、預讀界限、來源位置與字串識別、緩衝區讀寫分類、查詢篩選後清除讀寫標記、依賴與診斷清單的範圍及 JSON 格式、豁免與多解篩選、待處理佇列的去重、依賴走訪時名稱與編號的雙向核對、巢狀呼叫的區域陣列用量、直接引入的契約、命中次數、步數扣除、證明成本的記錄與還原、驗證狀態初始化、輸入區間複製與切分，以及檔案編號和行號的編碼與還原 |
| [除法](compiler/division.cl) 與 [商餘關係](compiler/radix.cl) | 二十四項契約涵蓋有號商的端點選擇、常數餘數、同值算式的取用、因子與商的配對、商乘回除數及餘數的上下界、倍數再除與加減消項的運算元選擇、除零和溢位、相等加數的商餘結果、簡化條件、整倍數和部分份數的範圍、餘數的正負與大小、運算元紀錄、陣列舊值的直接索引、讀取快照的提示、版本上界與發布、寫入版本的有效範圍和縮小讀值範圍前的複製條件 |
| [陣列位址](compiler/addresses.cl) | 十九項契約涵蓋文字編號的儲存位置、有效字面值、可寫切片重疊、切片合法起點、同一變數的相對位移、動態檢查的選擇、登記與位元順序、運算元的保存條件與暫存容量、C 暫存位置與切片端點比較式的格式、入口陣列界限與實體索引，以及本地或借入陣列位址 |
| [名稱](compiler/symbols.cl)、[依賴](compiler/edge_rules.cl)、[呼叫記錄與追蹤](compiler/trace_bindings.cl) | 契約驗證形參描述列與位置的對應、算式綁定時的 i32 字面值範圍、比較順序需求與字串登記、取詞錯誤分類、參數配置、陣列所屬意圖、參數與區域宣告的編號分隔、程式圖的運算式標籤、前綴和中綴運算子分類、運算元數量與型別、子節點順序及切片長度、名稱可見範圍、依賴標記、陣列宣告選擇、內建名稱表初始化、依名稱查詢參數個數、區域名稱與緩衝區、函數及內建操作的衝突判斷、算術運算子對應的 C 函數選擇、區域名稱的登記與查找、陣列參數的界限與單位、資料流節點的配置與行號、前置節點與執行層級、名稱、編號與來源位置的一致登記、意圖與實作的唯一連結、重複依賴的目標一致性、唯讀查詢不改變標記、依賴錯誤的分類、依賴清單的登記、結尾檢查、逐項查找與轉用索引的條件、索引區間、回傳位置與失敗時的標記保留，以及變數圖的計數器重設、宣告編號與來源位置的登記、類別名稱、重複引用的讀寫合併、呼叫去重、父子位置、名稱篩選、參數對應、區域宣告編號、讀寫權限及運算元位置 |
| [型別與單位規則](compiler/unit_rules.cl) | 三十四項契約涵蓋從固定編碼取回字串編號、字串長度與固定位移的辨識、串接後的相對位置與分界、取回各段內容、單位字串的乘除方向、因子起點、名稱掃描及按順序插入、字串的指派與比較、切片端點與內容、切片重組後還原原文、入口切片位置的選擇、產生 C 切片函數、串接容量與索引分界、字串與其前綴的順序、兩段和三段串接的內容與長度、產生 C 字串複製函數、名稱的位元組順序、長度與符號值的對應、非空推導、相等條件對順序的影響、入口字串下界及可列印位元組的選取、字串與整數常值的型別判定順序、單位相容性、乘除與相消、指數更新、約分後的因子數量及乘除符號 |
| [指令與輸出格式](compiler/format.cl) | 四十八項契約驗證命令與報告模式、排程順序與欄位分隔、參數和區域宣告的型別範圍、前提與更新子句、敘述和迴圈證明子句的開頭、契約標頭、豁免程序標頭、參數名稱與分隔符號、原始碼和程式圖的實作開頭、節點名稱與單位、分割證明的變數、C 函數與程序的開頭、形參型別及唯讀限定、區域綁定與回傳、暫存和常值陣列的大小、模組參數型別與位置、命令列和模組及執行期入口的字串與數值引數、呼叫格式、區域變數圖的函數標頭、綁定名稱與類別欄位、命令列選項與引數數量、符號查詢和區域變數圖的選擇、驗證狀態標籤、符號路徑數、豁免摘要、緩衝區名稱格式、敘述開頭的名稱是否需要括號、原始碼與程式圖中的單位格式、陣列寬度的十進位表示、陣列形參在原始碼、契約及快取鍵的表示、直接輸出的函數資格、產生 C 名稱時的內容與順序、原始碼縮排寬度、C 模組的陣列型別名稱、字串常值中須跳脫的位元組、原文切片、三位八進位跳脫與結尾引號、呼叫開頭和運算子格式 |
| 自舉編譯器其餘部分 | 141 個程序均明列 `unverified proc`。仍檢查參數、作用域、每句依賴、直接存取、回傳和執行期邊界 |
| [C 啟動編譯器](bootstrap/seed.c) | 由相同的 Codelang 來源生成。測試逐位元組比對重建結果，允許換行格式差異。另以 C 語法樹核對陳述式、函數呼叫、暫存索引、文字位置與緩衝區。核對範圍與數量見[編譯器審查](AUDIT.md) |
| [C 執行期](bootstrap/cl_runtime.h) 與 [快取](bootstrap/local_cache.h) | 48 個函數定義均通過指定規則檢查。包含 32 個共用函數、停用快取時的 4 個替代函數，以及啟用 Windows 快取時的 12 個實作。各自的假設列在 [原生依賴圖](bootstrap/native.json) |
| [早期手寫 C 純函數編譯器](src/) | 僅供獨立交叉比對。62 個函數均有[局部檢查](tools/prove_reference.py)，涵蓋輸入、剖析、依賴排序、整數與區間運算、契約引用、候選輸入、分支重播、求值及輸出。沒有明列的 C 豁免。`REFERENCE-RELATION` 表示只驗證關係，不判定結果唯一性。執行 `check-reference` 時才建置 |

[原生檢查器](tools/audit_native.py) 讀取 C 語法樹，對照函數、參數、直接呼叫、外部名稱、區域變數和陳述式的讀寫及控制關係。本專案手寫 C 的新增函數必須有對應規則，僅在清單標記豁免仍會被拒絕。這項限制不影響應用程式的 `unverified` 語法。`--preview` 只輸出候選依賴圖，更新基準前須審查變更。CMake 設定時會核對手寫 C 內容並在工具可用時重做稽核。只有 C 工具鏈時，僅能重用已核對過且原始檔與依賴圖均吻合的版本。

[數學檢查器](tools/prove_runtime.py) 直接讀取 64 位元加減乘除、餘數和索引檢查的 C 形式。加減乘以符號區間和極值驗證溢位條件。除法及餘數另外區分零和最小整數除以負一。索引檢查會核對非負、長度上界和取得陣列長度的巨集。推導假設標準 C11 語義、靜態陣列及標準函式庫的 `exit` 終止語義。這些檢查未證明任意 C 指標別名、系統呼叫、全部程序的正確性或機器碼等價性。

文字讀取的證明涵蓋 `cl_ptr`、`z_len`、`z_byte` 和 `z_part`。檢查器依 C 的短路求值順序，逐條路徑驗證文字編號、讀取位置、子字串起點和長度。例如長度為零的子字串可以從結尾開始，讀取單一位元組則須落在字串內容之內。

[文字表寫入檢查器](tools/prove_intern.py) 直接分析 C 的 `cl_intern`、`cl_s` 和 `cl_literal`。相同內容必須得到相同編號。不同內容即使落在同一格，也要比較完整長度與位元組才能判定相等。容量耗盡時仍能取回既有編號。新增文字前必須留出結尾零值的空間，並保留既有文字。空字串的編號為零，含內嵌零值的非空區段會被拒絕。

程序中的每個非空文字常值在第一次執行時取得編號，之後直接讀取相同的編號。例如 `if` 未走到的分支不會提前占用編號。每處常值在所屬函數內使用一個 8 位元組的靜態儲存格，空字串直接使用零。這項優化依賴循序執行且文字表只追加的語義。儲存格不寫入磁碟，不影響其他函數的編號配置。

[輸出緩衝區](tools/prove_capture.py) 每次擷取最多 4 MiB，配置時另外保留結尾零值的位置。寫入前檢查剩餘容量，擴充不得造成整數溢位。取出內容時會移交所有權，原指標隨即清空。[快取介面](tools/prove_capture_cache.py) 另核對原生 C 本體超過 2 MiB 時的串流順序和記憶體釋放責任。

自舉編譯器以嚴格契約指定兩種 C 目標的字串串接函數。[字串證明](tools/prove_strings.py)核對產生的複製迴圈，並在輸入總長不超過 4,096 位元組的前提下，證明每次讀寫和最後的零值都落在合法位置。C 的字串值佔用固定空間，仍須考慮平台的堆疊容量。

[字串轉換](tools/prove_strings.py) 核對跳脫規則、讀取位置和解碼後 4,096 位元組的上限。[檔案與數字](tools/prove_stream.py) 核對來源大小、內嵌零值、十進位轉換與契約檔比對。讀取或關閉來源檔案時遇到錯誤會中止。這些規則依賴 ASCII 相容字元、至少 32 位元的 `size_t` 和標準 C 函式庫的行為。

命令列參數的讀取也納入檢查。`z_arg` 先檢查索引才取出字串，負值或等於參數個數的索引會停止執行。這些原生保證的前提包括單執行緒、有效的輸入記憶體與命令列、標準 C 函式庫語義，以及外部程式不改動文字表。完整建置時，檢查器會比對單檔和分組編譯下的資料宣告與已驗證函數。

編譯器在嚴格核心中驗證名稱表的逐格寫入、21 個內建函數的參數個數、5 個算術運算子的函數選擇，以及查無對應項目時的回傳值。契約中的文字編號是整數。自舉建置在原生稽核工具可用時，會另從執行期定義核對實際名稱、長度分組、C 函數及各處的呼叫引數。含 `unverified proc` 的專案可使用原生內建操作，編譯器會額外檢查區域名稱衝突。名稱判定契約檢查緩衝區編號、函數編號和內建函數查詢結果。稽核核對三處呼叫，確認各處用同一個名稱取得長度、參數個數與兩個索引，且遇到衝突就拒絕宣告。停用快取時，四個替代函數只能忽略輸入並回傳零。另外核對八個程序使用的呼叫框位置及陣列存取，檢查直譯器的引數來源、區域與借入陣列的選擇、入口游標和無效位址拒絕。四個入口相關程序會核對引數起點、數值讀取、範圍與前提檢查和呼叫後的陣列輸出，其中一個也受呼叫框稽核。

從豁免程序呼叫有契約的實作時，C 執行期的整數型別 `V` 已保證涵蓋且只涵蓋完整的有號 64 位元範圍。參數若允許整個 i64，產生的程式就能省去重複比較。只要排除其中一個值，仍會檢查純量或陣列的每個元素。前置條件一律保留。

另有二十二個程序接受契約稽核，核對運算式結構、回傳式的選取、輸出範圍、回傳值引用、呼叫前提、豁免狀態、大小關係的方向、候選集合的完整性、分支重播、消去乘數所用的非零條件、極值條件及快取重用。變數圖與可達性稽核也會核對表格寫入位置、名稱、呼叫去重、讀寫合併、每個位置的狀態清理、運算元順序、呼叫參數對應、豁免篩選與嚴格模式的拒絕條件。另核對八個符號運算程序中的區間初始化、複製、運算元比對、算式共用、加減消項與除法化簡。建立區間時，稽核器會核對呼叫位置、參數順序與資料來源，區分固定值、獨立輸入與運算推導出的界限。稽核逐一核對 `copyVal` 的來源及目的位置，避免新增副本時覆蓋已有條件。直接比較經過 `sameTermOperand`，稽核核對左右值、比較模式以及傳給 `initialOrder` 的識別碼與上下界。陣列索引比較共用 `rootMatch` 契約，先排除不相交的區間，再判斷是否為同一個值。對 `knownOrder` 另核對加減法的運算元、查詢方向及整個走訪流程，包括使用哪條邊、何時可停止、如何合併兩個方向的證據和計算步數。範圍和唯一性檢查共用整數倍數推導。`pivotScale` 的契約指定被除數、除數及兩列的起始位置。只有非零整數比才會繼續核對整列。`projectionPair` 的契約規定兩個前提應檢查的權重組合與剩餘次數。`lowerEnvelope` 的契約指定 16 個殘差係數中所有負值的總和。`projectFact` 要求這個總和與係數相符，再由兩個前提的方向決定能收緊哪一端。`refine` 和 `inRange` 仍屬豁免，另由稽核核對前提、係數位置、常數項、方向與步數。

[算術界限的數學檢查](tools/prove_products.py) 核對比較式移項、整數恆等式、正負與奇偶、極值、四個端點及單側溢位。另核對 23 個嚴格契約，以及三個豁免程序如何查找已知關係、比對運算元、核對商與除數、確認溢位條件和合併上下界。除法也使用同一個四端點契約，另核對四組被除數和除數。

直接使用詞元表、游標、目前詞元或檔案尾端位置的 31 個豁免程序接受表格存取檢查。解析器以一格緩衝區保留目前詞元。`nextToken` 的契約規定預讀在檔案結尾或表格最後一格時停住。`setToken` 保證同時更新位置與詞元，回傳原詞元的文字編號。`row` 取得來源位置，`peek` 以專用標記區分字串和語法。原始碼與程式圖共用 `node` 配置資料流節點，額滿時保留行號表及節點數量，兩條路徑都會回報 `limit`。十三個程序接受運算式檢查，涵蓋節點的建立順序、運算元、樹高、整數及程式圖的輸出順序。這些檢查涵蓋的程序部分重疊。

依賴與控制流程稽核會核對登記位置、清單範圍、使用標記、直接依賴上的讀寫記錄、讀寫清單的輸出次序、可達程序的讀寫彙總、未用項目的檢查、區域名稱的作用域、切分參數、前置節點與排程、分支入口和執行順序。七個涉及入口見證的程序會核對座標初始化、消元公式、候選值調整、具體引數與陣列讀值、前提求值及拒絕分支，其中三個也受呼叫框稽核。另核對入口比較的走訪、運算元來源與反推方向。另核對各路徑的等式來源、16 欄係數、固定值的寫入和舊索引的原始值。借用檢查會核對每一對涉及寫入的陣列引數、兩段切片的來源、起點與寬度。另檢查十四個與迴圈和陣列寫入有關的程序，涵蓋更新宣告、每條路徑的初值、直接與轉交寫入、迴圈入口與證明方式、寫入範圍的來源、舊值查找、索引不等的依據和回傳時的索引與值。另核對四個程序中的文字常值配置、陣列大小、引數暫存位置與寫入範圍的重疊檢查。這些規則只約束指定行為，受檢的豁免程序仍須列入 `unverified`。

使用 `tools/build.py` 增量建置編譯器本身時，`.clpack` 會一起保存物件和上述檢查所用的 C 函數指紋，其中包含三個分派程序的實作和各自的入口檢查。受檢函數的 C 本體、契約與副作用基準、相關工具及建置設定都相同時可以重用。若核對失敗，建置工具會保留先前的執行檔和物件包，並還原有效的證明快取。這項復原以單一建置程序正常收到錯誤為前提。

## 名稱與依賴

識別字長度為 1 到 63 個位元組。首字元可以是英文字母或底線，後續可以加上數字。原始碼、程式圖和單位中的每個名稱都遵守這條規則。例如 `@Items/Day` 包含兩個合法名稱，程式圖中的單一函數名稱 `"Items/Day"` 則會被拒絕。字串內容不受這條命名規則限制。

意圖、實作與共享緩衝區各有獨立的名稱索引。同一個名字可以同時指意圖和它的實作。實作與全域緩衝區若重名，編譯器仍會拒絕，以免一條依賴有兩種解釋。登記成功時，名稱對應的編號、編號對應的名稱、來源位置與登記總數一併更新。同一張表內重名時，這四項都保持原樣。編譯器會指出重複宣告所在的檔案與行號。名稱的內部編號只在一次編譯中有效。匯出的程式圖、契約基準和快取鍵均保留原始名稱。

純函數的 `let` 可以引用稍後宣告的節點，循環依賴會被拒絕。前置條件和後置條件都看不到 `let`。後置條件可用 `result` 指定回傳值。純函數只能透過陣列參數存取元素，程序則可另用作用域內的區域陣列。

假設 `fn identity implements Copy`，且另一個函數要呼叫兩次 `identity(x)`。呼叫者的意圖列出一次 `uses [Copy]`，使用這兩個呼叫的同一個回傳節點列出一次 `[identity,x]`。改用實作名宣告意圖依賴、重複列出名稱、漏列或多列，都會被拒絕。若同一清單多列幾個名稱，編譯器會依宣告順序指出第一個未用名稱。即使已有可重用的證明和 C 程式碼，每次編譯都會先檢查依賴。

編譯器依名稱編號直接檢查重複宣告，匯出的清單保留原順序。查詢反向依賴不會改變已使用標記。清單尚無索引時先比對前八項，需要搜尋更後面的項目時才建立整份清單的索引。檢查未使用的依賴時，一律依宣告順序回報第一個未使用項目。語句與 `uses` 各保留一份目前使用的索引，切換清單時可能重建。兩者共用固定的 524,320 位元組靜態空間，不新增磁碟檔案。各種清單長度的量測見[審查紀錄](AUDIT.md#本機複核結果)。

## 按模組驗證與建置

Windows 和 Linux AMD64 的 `clself` 支援模組專案，強制採用嚴格驗證。[商店範例](examples/shop/shop.clproj)有兩個入口，共用計價規則。

```text
project modules [
    Pricing "pricing.cl" uses [] exports [netPrice],
    Checkout "checkout.cl" uses [Pricing] exports [payable],
    Offers "offers.cl" uses [Pricing] exports [savings]
];
```

```sh
./clself check examples/shop/shop.clproj
./clself modules examples/shop/shop.clproj --module Checkout
./clself build examples/shop/shop.clproj payable --module Checkout -o shop
./shop 80 30 6
```

Windows 使用 `.\clself.exe`、`-o shop.exe` 與 `.\shop.exe 80 30 6`。商品 80 折抵 30，再加運費 6，輸出 56。第二行輸出以下 JSON，指出本次需要的來源、直接依賴與公開函數。

```json
{"modules":[{"name":"Pricing","file":"pricing.cl","uses":[],"exports":["netPrice"]},{"name":"Checkout","file":"checkout.cl","uses":["Pricing"],"exports":["payable"]}]}
```

- 每個模組對應一個 `.cl` 檔案，先列提供功能的模組。模組名稱不可重複。只有明列 `for` 型別的泛型實例能共用同一個來源路徑。每個模組至少公開一個函數。意圖與實作必須在同一個檔案內。載入的檔案共用函數與意圖名稱空間。
- 模組的 `uses` 精確列出直接依賴。函數的意圖仍須宣告使用哪些契約，敘述仍須列出直接讀寫與呼叫。間接依賴不授予直接呼叫權。沒有列在 `exports` 的函數只供檔案內使用，不能當作建置入口。
- 省略 `--module` 時驗證全部檔案。指定名稱後，編譯器檢查整份清單的結構，只讀取該模組與其直接、間接依賴的來源。入口必須由指定的模組公開。未載入的來源及其公開函數實作不在此次證明範圍內。可搭配 `--incremental` 與 `--events`。
- 一份清單最多 1,024 個模組，每個模組最多 63 個直接依賴。AMD64 預設模式可選取 1,024 份來源，合計最多 2 MiB 和 1,024 個有契約的實作。它一次載入全部選取的函數本體，合計上限為 131,071 個運算式。
- `modules` 輸出可作為審查基準。來源路徑相對於清單，公開函數依實作順序列出。用 `--require-modules path.json` 核對本次範圍，也可在清單結尾加上 `modules "surface.json";` 固定全專案的公開範圍。修改規格時用 `preview-modules` 取得候選清單。契約與副作用基準各自保護函數規格和存取行為。專案內指定任一全域基準時，編譯器拒絕選取不完整的範圍。
- `source` 和 `graph` 會攤平選取的來源，無法保留模組邊界。需要強制執行公開規則時，請從模組清單建置。用 `./clself context examples/shop/shop.clproj netPrice --module Checkout` 可查到使用 `netPrice` 的 `payable`。未選取的 `Offers` 不會出現在呼叫者清單。

### 跨專案共用本機套件

用 `project packages` 讓每個來源以 `package Height "1.2" uses [Base "1.0"];` 宣告確切版本與直接依賴。專案的 `modules "packages.lock.json";` 核對來源、版本、內容摘要、公開型別、契約和副作用。套件專案強制嚴格驗證。版本衝突會列出兩條依賴路徑。[範例與升級步驟](tools/PACKAGES.md)說明如何審查變動和選取部分模組。內容摘要用於偵測本機變動，無法認證來源。

```sh
./clself build examples/packages/app.clproj extent --strict --separate -o extent
./extent 7
./clself check examples/packages/reader.clproj
```

### 以同一份泛型模組操作不同型別

[專案清單](examples/slots_demo.clproj)把同一個[容器模組](examples/slots.cl)分別用在頂點和材質識別碼。兩個實例的值域、單位和依賴分開驗證。

```text
project modules [
    Vertices "slots.cl" for Vertex uses [] exports [Vertices_fetch, Vertices_put],
    Materials "slots.cl" for Material uses [] exports [Materials_fetch, Materials_put],
    Model "slots_demo.cl" uses [Vertices, Materials] exports [lookup]
];
record Vertex(id:0..65535 @Vertex);
record Material(id:0..255 @Material);
```

```text
generic T(id:Value);

intent _Fetch(n:1..1048576, items[n]:Value, index:0..1048575) -> Value {
    uses [];
    requires index<n;
    ensures result==items[index];
}
proc _fetch implements _Fetch {
    [items,index] return items[index];
}
```

- `T` 代表 `for` 指定的具名記錄，`Value` 代表該記錄的 `id` 欄位型別。兩個參數名須不同且以大寫英文字母開頭。欄位名可自行選定。這一版限不含借用或字串的數值記錄，選定欄位必須是以記錄名為單位的整數，且 `Value` 必須單獨占用完整的型別位置。
- 在模板中，以底線開頭的名稱加上實例名稱。兩個實例中的 `_fetch` 分別成為 `Vertices_fetch` 和 `Materials_fetch`。點號後的欄位名和單位名保持原樣。寫入函數接收具名的 `entry:T`，以 `updates items[index]=entry.id` 限定寫入。
- [呼叫端](examples/slots_demo.cl)建立兩個堆積陣列，將動態長度切片分別交給兩個實例。即使值域相同，頂點和材質仍不能混用。這個容器儲存選定的欄位，沒有複製整筆記錄。
- `modules`、`contracts`、`context --links` 和 `diagnose` 可追到實例、元素型別及欄位。編譯時按清單展開，沒有實例來源檔寫入磁碟。每個實例的函數及展開後的詞元都計入原有上限。

```sh
./clself build examples/slots_demo.clproj lookup --strict --separate --require-modules examples/slots_demo.modules.json -o lookup
./lookup 8123 21 100 98
./clself context examples/slots_demo.clproj Materials_fetch items --links
./clself check examples/slots_demo.clproj --module Vertices
```

範例輸出 `8123`。只載入 `Vertices` 時，編譯器僅核對頂點實例。

### 依名稱查材質與去除重複邊

[映射與集合函式庫](stdlib/COLLECTIONS.md)用整數鍵直接定位資料。材質名稱透過前綴索引查找，無向邊的兩個方向共用同一個鍵。重複插入相同值會保留游標。新增、改寫或刪除成功後，舊游標回報失效。

```sh
./clself build stdlib/collections.clproj material --strict --separate -o material
./material 2
./material 3
./material 4
```

[材質範例](stdlib/materials.cl)依序顯示改寫 oak 後的編號 `37`、刪除後查無資料的 `-1` 和仍保留的 ore 編號 `29`。整數鍵上限是 1,048,575。值支援完整的 `u32` 範圍。每格占 8 位元組，依鍵遞增走訪時會跳過空格。

### 以物件池檢查跨物件參照

若選取清單仍保存一條已刪除的邊，重用同一格後，原參照也必須失效。AMD64 的[物件池](stdlib/pool.cl)用三個欄位保存一個識別碼。以 `Edge` 為例，`id` 是版本，`slot` 是位置，`pool` 是池編號。必須保留整筆值。同形的 `Vertex` 無法交給 `Edges_resolve`。

```sh
./clself build stdlib/mesh.clproj split --strict --separate -o split
./split 0 1
./split 0 2
./split 2 1
./clself context stdlib/mesh.clproj Edges_drop key.id --links
```

[網格範例](stdlib/split.cl)在兩側共用的邊上加入頂點 3。前兩次輸出 `132` 和 `231`，依序表示沿兩個方向走到的頂點。第三次因第二條邊的位置已占用而輸出 `102`，中間的零表示仍從 1 直達 2。把第一個參數改為 `1` 可試中點已占用的情況。

在自己的專案可沿用[清單](stdlib/mesh.clproj)的型別宣告及 `for Edge` 模組，將 `pool.cl` 放在清單可讀的位置。建立長度 `n` 為 2 到 1,048,576 的零初始化陣列，元素為 `0..2147483646 @Edge`。第 0 格保留給池編號，物件資料由呼叫端另存。每種型別共用一個相同元素型別、長度為 1 的計數器。

| 函數 | 用途與失敗結果 |
|---|---|
| `Edges_open(n,cells[0,n],last)` | 分配池編號。重複開啟或編號耗盡時回傳 0，池與計數器保持原值。 |
| `Edges_next(n,cells[0,n],slot)` | 預覽指定位置的下一個版本，直到池改變前有效。 |
| `Edges_take(n,cells[0,n],slot)` | 在指定位置建立物件，回傳版本。這兩個操作都要求 `1 <= slot < n`。池未開啟、位置已占用或已退役時回傳 0。 |
| `Edges_resolve(n,cells[0,n],Edge{key})` | 核對池、位置與版本。成功回傳可用的位置，失效時回傳 0。取用外部資料前先檢查結果。 |
| `Edges_drop(n,cells[0,n],Edge{key})` | 成功回傳 1 並讓原識別碼失效。失敗回傳 0，池保持原值。外部資料由呼叫端清理。 |

[生命週期範例](stdlib/lifecycle.cl)示範如何組合及保存整筆識別碼。同型池須共用持續遞增的計數器，並維持每個池的原始起點和版本資料。若自行重設、複製池狀態或重組識別碼，可能產生相同參照。函式庫不會自動分配空格或管理並行寫入。

### 逐個模組編譯

加上 `--separate` 可選取最多 1,024 份模組來源，每份最多 2 MiB，合計最多 64 MiB，最多 4,096 個有契約的函數與程序。編譯器讀完一份來源便可重用讀取空間，並保留詞元、來源位置及宣告目錄。它依清單順序驗證每個模組，依明列的依賴先驗證被呼叫的函數。只有入口可達的函數需要產生機器碼。所有選取的函數都要通過驗證，最後在記憶體內連結成一個執行檔。

```sh
./clself check examples/shop/shop.clproj --separate
./clself build examples/shop/shop.clproj payable --module Checkout --separate -o shop
./shop 80 30 6
```

選取的實作合計不超過 1,024 個時，編譯器保留全部契約，逐模組回收本體。超過時，每批只保留本模組的定義和它直接使用的外部公開契約。這兩者合計最多 1,024 個，相同匯入只計一次。例如一個模組有 1,000 個本地函數，又直接呼叫 24 個不同的外部函數，就恰好用完名額。再新增一個不同的外部呼叫會得到 `limit module signatures`。可將模組拆小或用 `--module` 縮小選取範圍。

每批最多 16,383 條程序敘述，當批契約及本體共用 131,071 個運算式和 65,535 格依賴表，列舉和事件宣告也占用依賴格。整輪共用 1,048,576 格詞元表及 8 MiB 輸出上限。

`--separate --incremental` 先按宣告順序為公開函數分配連結編號，再處理私有函數。增減私有函數不改變公開編號。重用證明前仍須比對介面和實作。機器碼的快取也比對直接呼叫的連結編號，若私有函數換了編號，直接呼叫它的程式碼會重新產生。

`--separate` 可用於 `build`、`check`、`diagnose`、`modules`、`contracts`、`effects` 及三種 `preview-*` 命令，支援相同的審查基準和增量建置。它只接受嚴格驗證的模組專案。`source` 與 `graph` 需要保留所有本體，請用預設模式匯出。

### 查詢驗證成本與設定預算

AMD64 的 `check`、`diagnose` 與 `build` 可加上 `--proof-costs`，將每個函數的驗證成本逐行寫到標準錯誤。標準輸出仍可用來接收診斷 JSON 或執行檔。

```sh
./clself check examples/shop/shop.clproj --separate --proof-steps 112 --proof-costs
./clself diagnose examples/shop/shop.clproj --separate --proof-steps 111 --proof-costs
```

第一個指令讓每個模組各用 112 步。`Pricing` 的 `sub` 和 `netPrice` 合計剛好用完。第二個指令少給一步，診斷指向 `pricing.cl` 的 `NetPrice` 契約。超出預算會中止驗證，不會產生新的執行檔。只有已確認的反例才會出現 `counterexample`。

- `--proof-steps N` 接受 1 到 10,000,000 的十進位整數，不加正負號或前導零。一般模式限制整輪。和 `--separate` 一起使用時，每個選取的模組有各自的額度。省略 `--proof-steps` 時，所有模組仍共用一千萬步。
- `module` 與 `function` 指出負責的模組和函數，非模組專案的 `module` 為 `-`。`at` 在成功時列出函數定義，失敗時列出錯誤位置。推導耗盡時會指向當前或最近一次處理的運算式。快取整筆拒絕時指向函數定義。
- `kind=fresh` 是新推導，`cache` 是命中，`failed` 表示證明中止，`cache-denied` 表示額度不足以接收快取。`steps` 和 `paths` 是這一函數已計入的步數與路徑，`used` 和 `limit` 屬於 `scope` 指定的專案或模組。命中仍計入原成本。快取被拒時會列出 `required`，不扣款也不發布產物。

## 跨檔專案與意圖保護

[離線範例](examples/offline/quotes.clproj) 的來源清單如下。

```text
project ["accept.cl", "quote_age.cl"];
strict;
contracts "contracts.json";
```

`strict;`、`contracts "檔名.json";` 和 `effects "檔名.json";` 是一般跨檔清單可選的三種要求，各最多出現一次。編譯器專案自行指定兩份審查基準，核心專案也打開嚴格驗證。比對路徑相對於清單，額外的命令列要求只會增加檢查。需要保護的檔案包括清單和基準本身，外部建置也可以用獨立的 `--require-contracts` 及 `--require-effects` 固定基準。匯出單檔圖或文字會合併來源，專案政策保留在清單內。

規格真的需要修改時，`preview-contracts` 與 `preview-effects` 可分別輸出候選 JSON。這兩個命令略過清單中的舊基準，仍遵守嚴格驗證和額外命令列要求，不接受 `--incremental`，也不能執行程式或產生 C。請將候選檔輸出到其他位置，比對後再更新基準。

清單內的路徑相對於清單所在目錄，使用正斜線分隔。來源檔須以 `.cl` 結尾，契約與副作用基準檔須以 `.json` 結尾，區分大小寫。每一段都要有名稱，首字元不能是句點，整條路徑不能含有反斜線、冒號或小於 32 的位元組。例如 `lib/price.cl` 可以使用，`lib//price.cl` 和 `../price.cl` 會被拒絕。清單必須明列所有來源，沒有目錄搜尋或巢狀匯入。每個檔案獨立結束，檔案間透過相同的名稱空間、契約和精確依賴邊連結。函數可以先於意圖宣告，緩衝區可以獨立成檔。每個檔案內仍依純函數、程序的順序排列。整個專案共用一組快取，名稱與規格相同的函數搬移到其他檔案後可以重用證明。

```powershell
.\build\clc.exe context examples/offline/quotes.clproj fresh
.\build\clc.exe contracts examples/offline/quotes.clproj --strict > build/quotes.json
.\build\clc.exe run examples/offline/quotes.clproj accept 1000 940 5 --strict --require-contracts build/quotes.json
```

- `context` 回傳 JSON，包含函數或緩衝區的來源、指定函數本體、直接依賴和直接使用者。純函數另外帶有意圖位置與公開契約。完整 `graph` 或 `source` 輸出會合併檔案，原本的分檔位置由 `context` 查詢。
- `--strict` 拒絕 `allows` 和任何豁免，包含沒有被入口使用的程序。可搭配已驗證的 `fn` 和 `proc`。
- `contracts` 按函數名稱排序匯出所有 `fn` 和有契約的 `proc` 的契約、意圖依賴和豁免狀態。請先核對規格，再把審查過的內容放在可信任的位置。日常建置只讀取該基準。`--require-contracts` 在重用證明時也會比對，能攔下同時改動意圖與實作、卻仍彼此一致的情況。它不鎖定程序行為或阻止有權修改基準的人改寫檔案。
- 增量工具也接受這兩個選項。CMake 自舉與 `tools/build.py` 建置編譯器時會自動套用 [核心契約基準](compiler/contracts.json)。

## 從變數查到相關程式碼

Windows 和 Linux AMD64 的 `clself` 可以直接查詢。要找修改一個函數時需要一起檢查的程式碼，先用 `context FILE SYMBOL` 查看 `dependencies` 和 `dependents`。要追蹤變數的每次讀寫，再指定函數名和變數名。以下範例在 Windows 套件根目錄執行，Linux 改用 `./clself`。

```powershell
.\clself.exe context examples/checkout.cl sub --strict
.\clself.exe context examples/inventory.cl twoOrders stock --links --strict
.\clself.exe context examples/delivery.clproj delivery pending --links
.\clself.exe events examples/delivery.clproj
```

在最後兩份圖中，`events.handler` 對應查詢的 `function`。按名稱把 `events.input.parameter`、`events.invariant` 和 `events.effects.updates` 對到該函數的參數。範例的 `pending` 是第 2 個參數，`updates` 位置以 `targets:[2]` 標出它，`writes` 則標出實作中寫入它的位置。

`clself context` 支援 `--module` 和契約、副作用、模組及事件基準。查詢需要保留本體，不接受 `--separate`。原生增量工作階段只支援 `check` 和 `build`。以下的 `clc context` 範例也可以在 AMD64 使用 `clself context`，無須建立磁碟快取。

AI 要建立全專案索引時，可以一次讀取所有函數的變數依賴圖。以下命令只驗證一次，輸出 JSON 到標準輸出。原始碼、專案清單和 `graph` 產生的 JSON 都能當作輸入。

```powershell
.\build\clc.exe context examples/inventory.cl --locals --strict
```

頂層為 `{"version":1,"functions":[...]}`。先列有契約的實作，再列無契約的程序，兩組各依輸入的定義順序排列。每一項等同單獨查詢該函數的 `--locals`。讀取時用函數名搭配區域編號定位變數或位置，透過 `calls` 連到被呼叫的函數。若要找呼叫者，可掃描一次 `calls` 建立反向索引。編譯器逐個函數輸出，重用同一組表格，不另建磁碟索引。驗證、嚴格模式或專案基準未通過時，不會輸出圖。

若只想看一個函數或某個名稱，可以縮小查詢範圍。

```powershell
.\build\clc.exe context examples/inventory.cl twoOrders stock --strict
.\build\clc.exe context examples/inventory.cl twoOrders --locals --strict
.\build\clc.exe context compiler/compiler.cl traceExpr mode
```

第一條查詢會列出 [twoOrders](examples/inventory.cl) 中 `stock` 的宣告、初始化、賦值及兩次呼叫 `take` 的位置。兩次呼叫同時讀取和更新庫存。只檢查 `stock[i] = ...` 這種寫法就會漏掉這些更新。第二條會列出函數內的完整圖。第三條直接查編譯器的實作。

| JSON 欄位 | 如何使用 |
|---|---|
| `bindings`、`matches` | 依函數內的編號辨識參數、區域變數、資料流節點、契約結果及直接引用的全域緩衝區。不同分支中同名的變數即使重用槽位，每個宣告仍有自己的編號。`matches` 是本次查到的編號。編號僅供同一份輸入、同一函數內關聯 |
| `sites` | 指定名字時只列直接讀寫或指定該目標的位置，保留完整的 `bindings` 供查閱相鄰變數。`--locals` 列出所有位置，包含沒有變數的語句。純函數的節點按拓樸順序列出 |
| `location`、`parent`、`arm` | 以檔名和行號定位。宣告用名稱所在行，程序語句用依賴清單起始行。`parent` 是外層條件或迴圈的位置編號，最外層為 0。若篩選後看不到父節點，可用 `--locals` 取得。`arm` 區分分支、主體、契約或證明 |
| `depends`、`calls` | `depends` 依原文列出明寫的依賴名稱。`calls` 依該位置首次遇到的順序列出直接呼叫的名稱，同名只列一次。`--links` 的運算式圖保留每次呼叫。沒有獨立依賴清單的契約子句保留空清單，讀值仍會列出。斷言和迴圈證明也保留來源中的呼叫 |
| `reads`、`writes`、`targets` | 用宣告編號分列讀取、寫入與規格或權限操作的目標。讀寫清單共用該位置第一次存取各變數的順序，重複引用只在每份清單各列一次。`[] x = 1;` 會列出寫入 `x`。`[a,i] a[i] = 1;` 會列出讀取 `i`、寫入 `a`。`updates`、`seal`、`release` 的目標列於 `targets` |

[查詢實作](compiler/trace.cl) 只走指定函數的直接關係，包含所有分支上可能出現的存取，不會逐層展開呼叫者或推斷哪些分支一定執行。跨函數的全域緩衝區影響可用既有的 `context FILE SYMBOL` 查 `reachableEffects`。找不到函數或變數會分別回報 `unknown-symbol` 或 `unknown-variable`，不會輸出半份 JSON 或提交快取。查詢沿用正常驗證與專案基準，不新增磁碟索引。

### 追蹤每次呼叫的引數

若只想知道哪些位置用到變數，沿用前面的摘要即可。要區分 `f(x, y)` 和 `f(y, x)`，或查看同一行對 `f` 的兩次呼叫，請加上 `--links`。

```powershell
.\build\clc.exe context examples/inventory.cl twoOrders stock --links --strict
.\build\clc.exe context examples/inventory.cl twoOrders --links --strict
.\build\clc.exe context examples/inventory.cl --links --strict
```

第一條指令查 [兩筆訂單](examples/inventory.cl) 的 `stock`。在 `take(stock,0,first)` 這次呼叫裡，`inputs` 的第一個節點指向 `twoOrders` 的區域變數 `stock`，對應到 `parameters` 的第一個參數 `take.stock`，權限是 `readwrite`。第三個節點指向 `first`，對應到唯讀的 `take.quantity`。第二次呼叫同一函數時，第三個引數變成 `second`。

第二條列出整個函數，第三條輸出全專案的 `{"version":2,"functions":[...]}`。每項與單獨查詢該函數相同。`--links` 放在函數名及變數名之後、通用選項之前，和 `--locals` 擇一使用。原有的摘要格式維持不變。

每個位置多一個 `links` 物件。下表前四列的編號以 0 表示該欄沒有對應項目。

| 欄位 | 查閱方式 |
|---|---|
| `value` | 主運算式的節點編號，如指定的右值、條件、回傳值或契約敘述 |
| `destination`、`index` | `destination` 指向指定目標，如 `a[i]`，其輸入可查下標。`index` 指向 `updates` 子句的下標運算式 |
| `length` | 宣告陣列時用作動態長度的變數編號 |
| `defines` | 這個位置定義的變數編號，包括宣告、`let` 和有契約的回傳結果 |
| `nodes` | 每個節點含 `id`、`op`、`line`、`inputs`。按子節點在前的順序輸出，用編號查找，不假設連號。運算元依原式排列。編號只用於這次查詢的同一位置 |

- `id`、`at`、`slice` 節點以 `binding` 指向目前函數的宣告，`access` 為 `read`、`write` 或 `readwrite`。常值保留 `value`，超出 JSON 安全整數範圍時用十進位字串。
- 每次呼叫各有一個 `call` 節點。`callee` 指出函數，`parameters` 與 `inputs` 依位置配對。每個參數的 `binding` 屬於被呼叫的函數，另列 `name` 和 `access`。內建操作的 `builtin` 為真，只列有序輸入，參數清單為空。
- `seal`、`release`、`split` 沿用位置的 `targets` 或 `reads`。短路運算和條件分支保留所有可能的輸入，圖不預測執行時會走哪一條路，也不推斷某次讀取必然來自哪一次寫入。

## 日常增量建置

### 在自舉編譯器重用證明與機器碼

`clself` 加上 `--incremental` 後立即工作一次。每收到一行輸入就重讀同一份原始碼、專案清單及基準。用下列指令檢查 [checkout](examples/checkout.cl)，看到第一輪結果後按 Enter，就能看到第二輪的結果。使用舊的 1.244 種子時，先用新來源連續自舉兩次再啟用此選項。

```powershell
.\clself.exe check examples/checkout.cl --strict --incremental
```

```sh
./clself check examples/checkout.cl --strict --incremental
```

第一輪會在標準錯誤顯示 `incremental verified=2 proof_hits=0 bytes=0`。若沒有修改，第二輪會顯示 `incremental verified=0 proof_hits=2 bytes=0`。若只改 `sub` 的本體且新實作仍符合原契約，`checkout` 可以重用證明。若改 `Subtract` 的契約，兩者都要重新驗證。每輪仍會檢查所有明列依賴，命中的證明也要計入驗證步數。

`build` 第一輪用 `-o` 的檔名。後續每行提供新的輸出路徑，空行沿用啟動參數，已存在的檔案仍會被拒絕。以下例子用一個程序建置兩次。

```sh
printf 'second\n' | ./clself build examples/checkout.cl checkout --strict --incremental -o first
```

- 請使用 UTF-8、LF 或 CRLF，行內容上限 4096 位元組。檔名中的空白會保留，不需要引號。結束輸入即退出。任何一輪失敗也會退出。
- 每次成功後的 `bytes` 是該次執行檔的長度。使用 `-o -` 時，接收端應同時讀取標準輸出和標準錯誤，以免管線填滿。檢查命令的 `bytes` 固定為零。
- Windows 和 Linux AMD64 第二輪應顯示 `native compiled=0 code_hits=2`，表示重用了兩個函數的機器碼。符合[快取條件](AUDIT.md#1254-amd64-字串與區域儲存快取)的已驗證函數可以包含字串常值、字串操作與區域陣列。每輪會重新配置私有儲存空間，並依當輪位置重算呼叫與資料位址。同一工作階段用固定的 8 MiB 記憶體保存前後兩輪的[機器碼片段](AUDIT.md#1336-amd64-增量機器碼快取)。每輪按實際長度共用空間，專案新增函數不會縮減其他函數的個別上限。單一片段最多 16,382 個封包，每個封包容納 1 至 7 個位元組或一筆重定位。
- 在 AMD64 上，只新增、移動或移除 `proof { split ... }` 時，編譯器會[重驗該函數](AUDIT.md#1405-分開比對證明與機器碼)。驗證成功後，原有機器碼仍可重用。無效的切點會中止建置。
- [重用機器碼前](AUDIT.md#1367-amd64-機器碼快取的讀取邊界)，編譯器會檢查片段是否完整落在上一輪的分區，核對封包數、長度、輸出空間和可用標號。檢查未通過或上一輪未保存片段時，重新編譯該函數，仍可重用符合條件的證明。
- [寫入快取](AUDIT.md#1368-amd64-機器碼快取的寫入與重讀)時，若某個片段放不下，編譯器仍會完成本次產碼，剩餘空間可以留給後續較小的片段。
- Mac 版目前只重用證明。各平台都會重新連結，快取只保留在目前程序，容量用完時重新驗證或編譯。關閉程序後不留下快取檔。

### C 參考版的磁碟快取

下列命令適用於搭配本機快取執行期的 C 參考版。

在 Windows 上，將 `--incremental 路徑.clcache` 放在指令最後。第一次會建立快取，之後同一份程式可在 `check`、`contracts`、`context`、`emit-c`、`graph`、`source` 和 `run` 間共用。省略選項可從頭驗證，完全不讀寫快取。

```powershell
.\build\clc.exe check examples/checkout.cl --incremental build/checkout.exe.clcache
.\build\clc.exe check examples/checkout.cl --incremental build/checkout.exe.clcache
```

### 原生增量編譯

以下增量編譯數據適用於選用的 [clbuild](native/) 和 Python 工具。以 `checkout` 為例，第一次建置會顯示 `compiled=2 reused=0 linked=1`，未改程式再建置會顯示 `compiled=0 reused=2 linked=0`。這裡只計算入口可達的函數與程序。入口包裝與共用常式在連結時處理。每次仍會核對依賴、專案政策及指定的基準。

只改子函數本體且介面不變時，呼叫端可沿用舊機器碼，連結時會依新配置重填位址。遺失或損壞執行檔時，可從有效物件包重新連結。改變目標、編譯器或後端實作會重新編譯。`--clean` 略過舊快取。

每個輸出只保留一份 `.clpack`。`clbuild` 採用未壓縮的二進位格式，超過 8 MiB 會略過儲存。不同建置工具會各自重建相符的格式。請只在可信任的本機建置目錄重用物件包，檔案摘要無法驗明提供者。

### 選用 C 後端

要連同 GCC 編譯和連結一起重用，可用 [tools/build.py](tools/build.py)。需要 Python 3.9 以上的標準函式庫、GCC 和已建好的 `build/clc.exe`。在 Windows 上建置編譯器或使用 `arg` 的原生程式還需要 `windres`。以下兩次建置使用相同的輸出路徑。

```powershell
python tools/build.py examples/checkout.cl checkout --cc gcc -o build/checkout.exe
python tools/build.py examples/checkout.cl checkout --cc gcc -o build/checkout.exe
.\build\checkout.exe 80 30

# 用現有的 clc 增量建置下一個開發版，保留原編譯器
python tools/build.py compiler/compiler.cl main --cc gcc -o build/clc-dev.exe
.\build\clc-dev.exe check compiler/compiler.cl
```

第二次建置折抵範例時，標準錯誤應顯示 `verified=0 proof_hits=2 emitted=0 code_hits=2` 和 `native compiled=0 reused=3 linked=0`。前一行統計重新推導與重用的證明、重新生成與重用的函數本體。後一行統計 GCC 編譯單元及是否連結。實際重做的項目另以 `verify`、`emit`、`compile` 列出。

| 變更 | 符號驗證 | 產生 C 與原生建置 |
|---|---|---|
| 只改空白或註解 | 重用既有證明 | 重用原有輸出 |
| 只調整 `unverified proc` 語句的依賴排列 | 重新核對每句依賴，漏列或多列會拒絕 | 重用原有本體 |
| 改函數本體，公開契約維持不變 | 重驗該函數 | 重新產生該本體，GCC 只編譯有變動的單元 |
| 只改證明切點 | 重驗該函數 | 重用本體 |
| 修改運算寬度、參數、輸入輸出範圍、前置或後置條件、陣列更新規格、豁免狀態 | 重驗該函數及直接呼叫者 | 重新檢查入口與邊界。各單元只引入實際引用的函數及緩衝區宣告 |
| 遺失執行檔，物件仍完整 | 重用有效證明 | 只重新連結 |

每次仍解析整份輸入並檢查名稱、型別、依賴與循環。每條契約依賴在繫結時記下對應編號。排序沿宣告順序逐條走訪，記錄呼叫者和下一條要看的依賴。共享的子函數只排入一次，遇到回到走訪中函數的邊就拒絕。證明按依賴順序重用，先確認子函數通過。每份契約只存一次，另存有序的 `uses`、實作與證明切點。這兩部分和直接依賴的契約都吻合，才可重用證明。命中時仍計入原有符號推導步數。額外的相等與位移查詢共用本條路徑的額度。已有等式時可查找相關運算元，字串長度等無法直接用線性係數表示的值也能比較常數位移。查詢時每剝去一層加減法都會扣除額度。驗證器在目前路徑最多記住 96 個算式。對 `#a + 2` 和 `#a + 3` 這類基底相同、位移不同的算式，可以跳過無用的相等查詢。位移相同仍須證明兩式相等。完整驗證與快取命中共同遵守整個專案一百萬步的上限。驗證失敗不會發布當次快取或替換可執行檔。函數和程序的 C 本體分別比對，入口及跨界檢查每次重新生成。

陣列索引的單位改名時，仍需重驗相應契約與直接呼叫者。只要 C 參數配置和本體都相同，便可重用既有程式碼。參數名稱依位置寫入 C 快取鍵，避免參數換序後取用錯誤的值。

只調換互相獨立的成員順序時，若快取各筆的群組、名稱、鍵與內容完全相同，編譯器保留原有 `.clcache`。輸出仍遵循新程式圖的順序。檔案長度相同的實質變更仍會更新快取。

### 檔案和信任範圍

- 增量模式一次只處理一筆待寫入紀錄。產生的 C 和索引鍵用完即釋放，不佔用永久文字池。單一 C 本體超過 2 MiB 時會直接寫出已產生的部分並串流後續內容，保留上次快取。契約與副作用基準會分段比對，不受來源檔 1 MiB 的讀入限制。
- C 後端每個輸出只保留最新一份 `.clcache` 和一份 `.clpack`。前者保存契約、證明結果與 C 本體，內容上限 2 MiB 和 3,072 筆。載入時按群組及名稱排序，查找時用二分搜尋並逐位元組比對鍵。後者集中儲存物件與建置資訊，上限 8 MiB。超限會略過該次儲存。快取內容相同時不重寫。
- GCC 從標準輸入讀 C，分組建置會使用專案提供的執行期標頭，避免引用工作目錄的同名檔案。最多分成 8 組函數與 1 個入口，較大的程式按名稱固定分組。連結時的物件和新執行檔放在同一個暫存目錄，正常完成或建置失敗時會清掉。更新 `.clcache` 時一次只建立一個暫存檔。若同名 `.tmp` 已存在，會保留該檔並嘗試帶程序編號的備用名稱，寫入成功後才替換快取。完全命中時不執行 GCC 或連結器。
- 快取檔案不存在時可建立新檔。若檔案標記不符，或開啟、讀取、關閉檔案時出錯，會保留原檔並停用這次的寫回。若標記相符但內容過期或損壞，則捨棄整份索引，從頭驗證並嘗試重建。成功更新回報 `cache=updated`，內容一致回報 `cache=unchanged`。
- Windows 版編譯器透過系統的 [Compression API](https://learn.microsoft.com/en-us/windows/win32/api/compressapi/nf-compressapi-compress) 壓縮快取，需 Windows 8 或 Windows Server 2012 以上版本。CMake 會連結 `crypt32` 和 `cabinet`。此需求限於啟用快取的編譯器。一般應用程式不需要這兩個函式庫。
- 快取達 4 KiB 且壓縮能節省空間時才採用壓縮格式。[解壓](https://learn.microsoft.com/en-us/windows/win32/api/compressapi/nf-compressapi-decompress)後仍受 2 MiB 限制。兩種格式都在記憶體內處理，使用相同的 Windows 保護機制。
- 請使用可信任的本機建置目錄。Windows 版以 DPAPI 將證明快取綁定至使用者和編譯器執行檔內容。編譯器改版、快取損壞或無法使用時會從頭驗證。其他平台與未啟用 `CLC_LOCAL_CACHE` 的編譯器會從頭驗證及生成 C。物件包只做本機一致性檢查，請勿匯入他人提供的快取。
- 建置工具會檢查輸出、兩個快取和輸入檔的路徑及已存在檔案的識別碼，避免覆寫指定的編譯器、專案成員、基準及原生工具檔。也會拒絕指向這些輸入的硬連結。這項檢查只讀取專案清單列出的路徑和已知建置輸入。
- 可用 `--clc` 和 `--cc` 指定編譯器路徑。原生快取會比對指定 C 編譯器的路徑與檔案內容。只改檔案時間仍可重用，替換內容會重編。更換系統標頭、函式庫或該編譯器在背後呼叫的工具後，請用 `--clean` 重建。

## 如何重建自己

AMD64 原生自舉見[只用 Codelang 重建編譯器](#只用-codelang-重建編譯器)。以下為選用的 C 參考版程序。

| 產物 | 由誰編譯 compiler.cl |
|---|---|
| `build/first.c` → `clc-first.exe` | 本專案的 C 種子 `clc-seed` |
| `build/second.c` → `clc-second.exe` | 第一代 `clc-first` |
| `build/third.c` → `clc.exe` | 第二代 `clc-second` |

每一代讀取同一份專案，先檢查契約、依賴和程序，再產生 C。啟動版來自已檢查並保存的 C11 原始碼，不需要現成的 Codelang 執行檔。各代都經過相同的運算、緩衝區、求值順序和呼叫深度檢查。

預設建置會逐位元組比對第二、三代產生的 C。在本機 MinGW GCC Release 組態還會檢查這兩代執行檔。測試另外重建第四代、檢查整個編譯器經 JSON 往返後的 C 輸出，並在建置目錄改動一份編譯器副本的診斷文字，確認子代真的採用修改。

舊編譯器若無法解析 `stream put(...)`，可從隨附的 C 種子重建。舊編譯器若在自舉時對 `joinText` 的後置條件回報 `unknown-value result` 或 `slice-range result`，請使用隨附的 C 種子重建。這份契約會讀取回傳字串中兩段原文的切片。

若指定的編譯器能以契約與副作用基準驗證 `compiler/compiler.cl`，便可略過 C 種子。否則 CMake 會自動使用 C 種子。Windows 的第一代使用 `build-host/compiler.clcache`，設定時可加上 `-DCL_INCREMENTAL=OFF` 關閉。後兩代獨立產生 C 並比對。請讓原編譯器與輸出使用不同的建置目錄。

```powershell
$hostClc = (Resolve-Path .\build\clc.exe).Path
cmake -S . -B build-host -G Ninja -DCMAKE_BUILD_TYPE=Release -DCMAKE_C_COMPILER=gcc "-DCL_HOST_COMPILER=$hostClc"
cmake --build build-host
ctest --test-dir build-host --output-on-failure
```

調整自舉實作後，先核對修改、契約與兩代輸出。若 `seed-source` 顯示保存的 C 種子需要更新，執行 `cmake --build build --target refresh-seed`，再重新建置和跑測試。這個命令只更新啟動版 C，不會改寫契約基準。

若編譯器的程式圖改變，使用可信任的編譯器執行 `python -B tools/bootstrap_native.py --candidate build/clc.exe`，產生 `build/seed-candidate.json` 並顯示摘要。審查差異及跨代輸出後，同步更新 `bootstrap/seed.json` 和 `tools/bootstrap_native.py` 的 `SEED_DIGEST`。再執行 `python -B tools/bootstrap_native.py` 及 `python -B tests/native_bootstrap.py build/clc.exe` 核對兩條啟動路徑。

### 程式圖與文字

```powershell
.\build\clc.exe graph examples/checkout.cl > build/checkout.json
.\build\clc.exe source build/checkout.json > build/roundtrip.cl
.\build\clc.exe run build/checkout.json checkout 80 30
```

所有命令均接受來源文字、專案清單或編譯器輸出的完整程式圖。輸入檔使用 UTF-8。舊版 Windows PowerShell 的重導向可能寫出 UTF-16，可改用 PowerShell 7 或 `Set-Content -Encoding utf8`。

JSON v1 使用固定欄位順序、未跳脫的 ASCII 名稱與依順序排列的參數陣列。表達式以整數、名稱或前綴陣列表示，例如 `["call","sub","price","saved"]`。條件式 `["?:",條件,成立分支,其餘分支]` 保留控制關係。讀入時會重新解析、核對邊與驗證。標準化文字依拓撲排序輸出，不保留排版或註解。建議寫入不同檔案，避免 shell 重導向先清空原始檔。

程式圖不接受 `//` 註解，負號必須緊接數字。引號內的 `//` 是字串內容。程式圖的 `version` 必須是數字 `1` 或 `2`，不能帶前置零或引號。兩個版本的程式圖都在 `intent` 與 `unverified` 之間用 `"arithmetic":"i64"` 指定 64 位元運算。省略表示 i32。為避免使用浮點數讀取 JSON 的工具改寫數值，絕對值超過 `9007199254740991` 的整數須用十進位字串保存，例如 `"-9223372036854775808"`。其餘整數用 JSON 數字。範圍、字面值、切點和診斷反例均遵循此規則。帶有前置零、空格、加號、小數點或指數的整數字串會被拒絕。

有契約的 `proc` 在 `functions` 以 `body` 取代 `nodes`，必須標記 `"unverified":false`。`var` 在名稱後保存 `[陣列長度或參數名稱或零,下限,上限]`，可再附加元素單位和索引單位，`while` 在條件後保存 `[不變量依賴,不變量,遞減量依賴,遞減量]`。

含有豁免程序的檔案使用 JSON v2。依序列出 `functions`、`buffers` 與 `procedures`。`procedures` 中每個程序必須帶有 `"unverified":true`、名稱、參數、`uses` 和有序的 `body`。每條陳述式均包含明列的依賴、操作與運算式。讀入程式圖時會重新檢查，無法從 JSON 匯入已驗證的狀態。

### 產生可獨立執行的程式

```powershell
.\build\clc.exe emit-c examples/checkout.cl checkout > build/checkout.c
if ($LASTEXITCODE -eq 0) {
    gcc -std=c11 -O2 build/checkout.c -o build/checkout.exe
    if ($LASTEXITCODE -eq 0) { .\build\checkout.exe 80 30 }
}
```

`run` 在驗證通過後執行指定的輸入。`emit-c` 將選定的函數包裝成命令列入口，輸出可由 C 編譯器建置的程式。入口會檢查參數數量、範圍和前置條件，輸入非法時回傳退出碼 2。產生的程式不依賴 clc 或驗證表。

兩個入口共用已驗證的 `entryOffset`。每個純量占一個命令列引數，陣列依索引順序展開。例如三個形參 `a[2]`、`b`、`c[3]` 要傳六個值，第四個值就是 `c[0]`。編譯器在產生 C 時已算好各引數的起點。生成的程式按固定位置讀取，執行時不會重跑證明。

### 匯出可連結的 C11 模組

```powershell
.\build\clc.exe emit-header examples/units.cl onShelf --strict > build/shelf.h
.\build\clc.exe emit-module examples/units.cl onShelf --strict > build/shelf.c
gcc -std=c11 -ffreestanding -fno-builtin -nostdinc -O2 -c build/shelf.c -o build/shelf.o
```

在另一個 C 檔引入 `shelf.h`，呼叫 `struct cl_result_onShelf r = cl_api_onShelf(7, 3);`。當 `r.status == 0` 時，`r.value` 為 6。狀態 1 表示參數超出範圍，2 表示前置條件不成立。整數以 `long long` 傳值。字串以 `struct cl_string` 傳值，欄位 `char data[4097]` 須在範圍內含有結尾零值。缺少結尾零值時回傳狀態 1。字串回傳值存於 `r.value.data`，不借用輸入記憶體。呼叫端應包含同版標頭。`cl_api_函數名` 透過巨集對應到帶有版本、參數數量、字串型別和各個陣列長度的連結名稱。改變配置後使用舊標頭的物件檔無法連結。同一份 C 檔同時引入兩個不同配置的介面，也會在預處理時拒絕。值域、單位或需求變更仍須靠契約基準核對。

模組只包含指定入口和可達的有契約實作。可達路徑中出現豁免會被拒絕。加上 `--strict` 也會拒絕無關的豁免。產生的 C 不包含 `main`、標準標頭或 Codelang 執行期。目標平台仍須提供 C 編譯器需要的底層函數、堆疊與啟動環境，目前僅做過本機的獨立編譯與連結測試。

### 資料流排程

```powershell
.\build\clc.exe context examples/parallel.cl combined --strict
.\build\clc.exe emit-parallel examples/parallel.cl combined --strict > build/parallel.c
gcc -std=c11 -O2 -fopenmp -c build/parallel.c -o build/parallel.o
```

`context` 的 `waves` 列出資料流函數的可執行順序。[parallel.cl](examples/parallel.cl) 先算 `partX` 與 `partY`，再算 `a` 與 `b`，最後合併成 `result`。每一層均等到上一層完成，同層節點不互相依賴且各自只寫入一個位置。

`emit-parallel` 沿用模組介面。`context` 的 `waves` 欄位和產生的平行 C 使用同一份分層，層內按宣告順序列出節點。只有入口 `fn` 的多節點層使用 OpenMP sections。子呼叫和 `proc` 內部仍循序執行。連結時也需加 `-fopenmp`。沒有啟用 OpenMP 時可用同一份 C 循序執行。執行緒調度有額外成本，短小的算式建議維持預設的 `emit-module`。

## 純函數語法

```text
intent Absolute(x: -100..100) -> 0..100 {
    uses [];
    ensures result == (x < 0 ? -x : x);
}

fn absolute implements Absolute {
    let magnitude [x] = x < 0 ? -x : x;
    return [magnitude] = magnitude;
}
```

- 每個意圖對應一個函數。參數及回傳型別可為 `string` 或含端點的整數區間，整數預設採用 i32。函數繼承意圖的參數。識別字由 ASCII 字母、數字與底線組成，首字不得是數字。行註解使用 `//`。
- `uses [Child]` 精確列出會直接呼叫的子意圖。所有函數和節點可前向引用。遞迴、循環依賴、重複定義和未連到回傳值的節點會被拒絕。
- `requires` 可省略，預設所有宣告範圍內的輸入都合法。`ensures` 必須是提到 `result` 的布林式。契約不可呼叫函數。完全沒有合法輸入的契約會被拒絕。
- 每個 `let` 和 `return` 的方括號必須精確列出表達式直接引用的參數、節點及函數，包括條件與兩側分支。編譯器核對語法上的直接引用，無法判斷它們在數學上是否真的影響結果。
- 節點只賦值一次，按依賴順序求值。所有 `let` 都會執行。若某操作只能在特定條件下執行，須放在 `?:` 的對應分支中。`&&`、`||` 也會短路。
- 支援整數 `+ - * / %`、比較 `== != < <= > >=`、布林 `! && ||` 與條件式。整數除法向零截斷。資料流節點和回傳值可以是整數或字串，參數還可使用有界整數陣列，布林只存在於表達式中。
- `unverified fn` 只略過該函數的後置條件求值，仍檢查依賴、型別、前置條件、輸出範圍、溢位及除零。編譯器會印出警告。父函數只能使用豁免子函數已檢查的回傳範圍，不可引用其後置條件。

## 整數寬度

[計數器範例](examples/counter.cl) 的意圖要求計數到達上限後保持原值。編譯器根據比較結果分成兩條路徑，只有未達上限的路徑會執行加法。

```text
intent NextCount<i64>(current: 0..9223372036854775807 @Count) -> 0..9223372036854775807 @Count {
    uses [];
    ensures result == (current < 9223372036854775807 ? current + 1 : current);
}
proc nextCount implements NextCount {
    [current] if (current == 9223372036854775807) { [current] return current; }
    [current] return current + 1;
}
```

```powershell
.\build\clc.exe check examples/counter.cl --strict
.\build\clc.exe run examples/counter.cl nextCount 9223372036854775807
```

- `<i64>` 指定有號整數範圍 `-9223372036854775808..9223372036854775807`。`<i32>` 與省略寬度相同。意圖與實作共用這個寬度，包含每個中間值、區域變數和陣列元素。跨寬度呼叫須先證明引數符合子契約，子契約按自己的寬度推導，回傳值也須符合呼叫端的寬度。
- 溢位、除零、最小值除以負一或對負一取餘都會被拒絕。計數器若刪除上限判斷，`current + 1` 就無法通過。產生的 C 使用有號 `long long`，目標平台須能表示完整 i64。
- 證明器以區間和明確的大小關係處理全幅 i64，可沿用 `a <= 9223372036854775807 - b` 等相同運算元的條件。可表示成仿射式的較小範圍仍保留係數推導。每條路徑最多為 96 個算式記錄可重用的值識別碼，失去相關性時仍須證明安全才能通過。
- 兩次讀取為同一個值時，`x*x` 的下界至少為零。仍須證明最大乘積可表示。證明 `x` 非零後，`x/x` 等於 1，`x%x` 等於 0。兩個變數的範圍相同，仍須另外證明值相等才能用這些規則。
- 若整個被除數區間的絕對值都小於除數的最小絕對值，商為 0，餘數保留被除數的值。例如 `-10..10` 的 `x` 可以證明 `x % 11 == x`，換成 `x % 10` 就不成立。

### 按份數取用整數商

[分配範例](examples/partial.cl) 先把總數平分成 `parts` 份，捨去餘數，再取 `takeCount` 份。總數可涵蓋整個有號 64 位元範圍。只要份數為正、取用數量介於零和總份數之間，結果就介於零和原總數之間，乘法不會溢位。

```powershell
.\build\clc.exe check examples/partial.cl --strict
.\build\clc.exe run examples/partial.cl shares -17 5 4 --strict
```

上例輸出 `-12`。整數除法往零截斷，`-17 / 5` 得到 `-3`，取四份就是 `-12`。若刪除 `requires takeCount <= parts;`，取用數量可能超過總份數，編譯器會拒絕這個實作。

一般而言，`(x / d) * m` 和 `m * (x / d)` 都能使用這條規則。當 `d > 0` 時須證明 `0 <= m && m <= d`，當 `d < 0` 時須證明 `d <= m && m <= 0`。除法本身仍須合法，包括排除最小整數除以 `-1`。

### 用整數除法驗證編碼與還原

[位置編碼範例](examples/radix.cl) 將頁碼與頁內位置存成一個整數。契約同時指定編碼和還原結果。只要 `0 <= offset < 1000`，且頁碼非負，除以 1000 就能取回頁碼，餘數則是頁內位置。若將位置上限放寬到 1000，兩個不同位置就可能產生相同的編碼。

```powershell
.\build\clc.exe check examples/radix.cl --strict
.\build\clc.exe run examples/radix.cl location 23 417 --strict
.\build\clc.exe run examples/radix.cl rebuild -13 5 --strict
.\build\clc.exe run examples/radix.cl minuteIndex 42 16 30 --strict
```

前兩次執行分別輸出 `23417` 和 `-13`。有號整數除法往零截斷，所以 `-13 / 5` 是 `-2`，`-13 % 5` 是 `-3`。只要除法本身合法，`(x / d) * d` 就介於零與 `x` 之間，加回 `x % d` 可還原 `x`。證明器要確認兩處的被除數與除數各自相同。若先計算 `x * d` 再除以 `d`，乘法仍須先證明不會溢位。

第三次執行輸出 `61470`。以第 0 天零時為起點，`minuteIndex` 把日、小時及分鐘編成一個整數。規格要求對全部合法輸入都能還原原始欄位。

```text
ensures result == (day * 24 + hour) * 60 + minute &&
        result / 60 / 24 == day && result / 60 % 24 == hour &&
        result % 60 == minute;
```

若把分鐘上限從 59 改成 60，第 0 天 0 時 60 分與第 0 天 1 時 0 分就會得到相同編碼，編譯器會拒絕這份規格與實作。這項推導也用在 [詞元編碼](compiler/bookkeeping.cl) 的 `encodeToken`。它直接呼叫實際的三個解碼函數做編譯期斷言。產生 C 時會移除斷言。

[編譯器自己的快取](compiler/bookkeeping.cl) 使用相同規則，把一筆證明的路徑數與步數合併。步數最多 1,000,000，因此使用 1,000,001 作為基數。`chargeSteps` 確認每筆成本能否扣除，若超出上限則保留原計數並回報失敗。`packProof` 保證商和餘數分別等於原資料，`restoreProof` 在接受快取時還要證明能由取回的路徑數及成本重建原紀錄。同一次更新也會核對重驗、命中或預算耗盡時的路徑數、總步數和命中次數。`nextImport` 逐一確認直接依賴綁定到已核對的契約。尚未確認的介面預設不能重用。

## 浮點數與向量運算

三個平台的離線套件都附有 `clref`。用 `./clref run examples/integer_lanes.cl prefixSum 5 --strict` 直接執行[有重疊寫入的整數向量](examples/integer_lanes.cl)，結果為 `26`。Windows 請加上 `.exe`。`./clref run examples/input_result.cl inputResult data 2 --strict` 可直接驗證並執行[整數 `match`](examples/input_result.cl)，輸出 `partial`。直譯器也能執行 `f64` 和 `f32`，例如 `./clref run examples/f64.cl tenths --strict` 會輸出 `0.30000000000000004`。用 `./clref run examples/heap_return.cl create 4 73 --strict` 可[直接取得具名堆積回傳](tests/BACKENDS.md#命令列的變長陣列與具名堆積回傳)，輸出 `4 0 0 0 73`。`./clref emit-c examples/vectors.cl dot --strict > dot.c` 可輸出浮點向量內積的 C11 原始碼，支援逐次捨入與陣列寫回。`./clref emit-module examples/dynamic_views.cl reflect --strict` 可讓 C 呼叫端[直接借出變長整數陣列](tests/BACKENDS.md#直接借用-c-呼叫端的整數陣列)。模組在寫入前檢查長度、值域與借用重疊。C 呼叫端也可以[借用變長浮點陣列與取得堆積回傳](tests/BACKENDS.md#借用變長浮點陣列與取得堆積回傳)。[浮點模組](tests/BACKENDS.md#在獨立-c-模組使用浮點數)直接用 C 的 `double` 和 `float` 傳入與寫回資料。[堆積陣列模組](tests/BACKENDS.md#在獨立-c-模組配置堆積陣列)由宿主提供配置、釋放及失敗處理函數。詳見[後端功能對照與 C 輸出](tests/BACKENDS.md)。

Windows 和 Linux AMD64 的 `clself` 支援 IEEE 754 binary64 和[單精度 binary32](#用-f32-計算頂點位置)。範圍的兩個端點都寫成帶小數點的數字時，這個值就是 binary64。`f64` 代表全部有限值。[浮點範例](examples/f64.cl)在兩個數之間線性內插。

```text
intent Mix<i64>(a: -10.0..10.0, b: -10.0..10.0, t: 0.0..1.0) -> -10.000000000000002..10.000000000000002 {
    uses [];
    ensures result == a + (b - a) * t;
}
fn mix implements Mix {
    let span [a,b] = b - a;
    return [a,span,t] = a + span * t;
}
```

```sh
./clself build examples/f64.cl mix --strict -o mix
./mix 1.0 3.0 0.25
```

程式輸出 `1.5`。把 `t` 換成 `1.5` 時，程式在計算前以狀態 2 結束。

- 每次 `+`、`-`、`*`、`/` 和取負都捨入到最接近的值，平手時取偶數。編譯器用相同的捨入計算常數，`0.1 + 0.2` 的結果是 `0.30000000000000004`。
- 每個值都是有限數，零只有一個。編譯器必須證明每個結果不溢位、除數的範圍不含零，否則分別回報 `overflow` 和 `division-by-zero`。執行時不會出現無限大、NaN 或負零。
- 整數和 binary64 需要[明確轉換](#整數和浮點數互轉)。兩種運算元相遇、對 binary64 取餘數，或把它當成陣列長度、索引、條件或迴圈遞減量，都會回報 `type`。比較兩個 binary64 的結果是整數 0 或 1。
- binary64 需要 `<i64>` 意圖，否則回報 `f64-width`。可用於一般單位、陣列、`updates`、區域變數和事件的持久狀態。列舉值、`match` 選擇值、`split` 的參數及事件輸入狀態碼 `0..5 @InputStatus` 須為整數。
- 字面值寫成 `數字.數字`，可接指數，例如 `6.02e23` 或 `1.0e-9`。最多 18 位有效數字。非零字面值不能捨入成零或超出有限範圍，否則回報 `f64-literal`。命令列和事件輸入另外接受不帶小數點的寫法。輸出使用能讀回同一個值的最短十進位數字。 浮點字面值超過 4,096 位元組時，編譯器以等值的十進位係數和指數輸出，讓程式圖能重新讀入。
- 每個中間運算都要通過有限性檢查。乘除法檢查區間的四個角。兩個運算元已證明同值時，`x*x` 的下界至少是零，`x-x` 的結果恰為零。僅有相同的宣告範圍不足以套用這兩條規則。
- 內插採用上例的運算順序。只要能確認兩次讀取的 `a` 相同，且 `t` 在 0 到 1 之間，編譯器就能依 `b-a` 的捨入誤差收緊結果。代入 `a=-1.0e16`、`b=-1.0` 和 `t=1.0` 會得到 `0.0`，因此無法一律把結果限制在兩個端點之間。
- `ensures result == ...` 以相同運算順序描述結果時可證明唯一。浮點加法和乘法不可逆，編譯器不會從 `result + 1.0 == x + 1.0` 推出 `result == x`。
- 浮點數和向量敘述目前只由 Windows 和 Linux AMD64 的 `clself` 解析與編譯。豁免程序不能使用 binary64 字面值。

### 整數和浮點數互轉

[投影範例](examples/project_pixel.cl)先把視窗寬高轉成浮點數。寬高都以 `@Pixel` 為單位，相除後得到無單位的長寬比。轉回整數時，編譯器會確認最後所得的位置必定小於視窗寬度。

```sh
./clself build examples/project_pixel.cl pixel --strict -o pixel
./pixel 1920 1080 0.5
./clself build examples/project_pixel.cl tryPixel --strict -o tryPixel
./tryPixel 1920.0 1920
```

第一個程式回傳 `540`。第二個程式接受任意有限座標，用 `x>=0.0 && x<toF64(width)` 先判斷能否轉換成有效像素，超出右邊界就回傳 `-1`。

- `toF64(i)` 將有號 64 位元整數捨入至最接近的 binary64，剛好一半時取偶數。若已證明 `i` 位於閉區間 `[-2^53, 2^53]`，就能直接證明 `truncI64(toF64(i))==i`。
- `truncI64(x)` 朝零截斷，`-1.5` 得到 `-1`。輸入須在 `[-2^63, 2^63)` 內，無法證明時回報 `overflow truncI64`。最大有號整數轉為 binary64 後等於 `2^63`，直接轉回會被拒絕。
- 兩種運算都保留原單位。AMD64 編譯器保留這兩個函數名稱及 `toF32`。程式圖使用單一運算元的 `["toF64","width"]` 和 `["truncI64","x"]`。可用 `./clself context examples/project_pixel.cl pixel column --links` 查詢兩種轉換和來源欄位。

### 用 f32 計算頂點位置

[單精度範例](examples/f32.cl)用 `f32` 儲存座標，對兩格陣列分別縮放，再把第一格的值擴為 `f64`。投影函數則直接將整數寬高轉為單精度，證明最後的像素欄位在視窗內。

```sh
./clself build examples/f32.cl vertexScale --strict -o vertexScale
./vertexScale 1.1 2.2 0.5
./clself build examples/f32.cl address32 --strict -o address32
./address32 1920 1080 0.5
```

第一個程式輸出 `0.550000011920929 0.550000011920929 1.100000023841858`，依序是回傳值和更新後的兩格。第二個輸出 `540`。

- `f32` 代表全部有限 binary32 值，`f32 -64.0..64.0 @Pixel` 另有限制範圍和單位。使用 `<i64>` 意圖。四則運算每一步都取最接近的單精度值，平手取偶數。支援次正規數，正負零合併為零。可能溢位或除以零的運算要先用範圍或分支排除。
- `toF32(i)` 直接從整數捨入，絕對值至多 2²⁴ 的整數可以精確轉回。`toF32(x)` 也能將 `f64` 縮成單精度，須證明結果有限。`toF64(x)` 可精確擴大 `f32`，`truncI64(x)` 對兩種浮點數都朝零截斷。三者保留單位。
- 小數字面值預設為 `f64`，單精度常數可寫 `toF32(0.5)`，零初始化可寫 `0.0`。十進位的宣告端點、命令列和事件文字先轉成 binary64，再縮成 binary32。這可能讓剛好靠近中點的十進位數和直接轉單精度有一格差異。例如輸入 `1.0000000596046448` 會得到 `1.0`。非有限或溢位的外部輸入會被拒絕。
- 記憶體中每個數值位置仍占 8 位元組，保存無損擴大的單精度值。輸出使用這個值的 binary64 十進位表示。需要交換緊密排列的四位元組頂點資料時，仍須另行處理二進位布局。

### 無號整數與單精度位元

Windows 和 Linux AMD64 可在參數、回傳值、區域變數、陣列與記錄欄位使用無號範圍。`u8`、`u16`、`u32` 分別表示 `0..255`、`0..65535`、`0..4294967295`。使用 `u32` 必須指定 `<i64>`。運算寬度仍依意圖宣告，窄化須能證明數值在目的範圍內，不自動截斷。程式圖和契約以等價範圍表示。內部每格仍占 8 位元組，外部檔案需按指定順序拆裝位元組。這三個名稱不能再用作記錄名稱。

[單精度編碼範例](examples/word.cl)可用 `f32Bits(x)` 取得 binary32 的無號位元值，並以 `fromBitsF32(word)` 讀回，兩者都保留單位。這兩個函數名為保留名稱。解碼前必須證明位元值落在下列兩個有限區間之一。

| 數值 | 可接受的位元值 |
| --- | --- |
| 非負 | 0 至 2,139,095,039 |
| 負號位為 1 | 2,147,483,648 至 4,286,578,687 |

指數為 255 的無限值和 NaN 一律拒絕。位元值 2,147,483,648 會解碼為零，再編碼時得到 0。需要逐位元相同時，請像範例的 `roundWord` 一樣另外排除負零。

```sh
./clself build examples/word.cl encode --strict -o encode
./encode -1
./clself build examples/word.cl decode --strict -o decode
./decode 3212836864
```

兩次輸出依序是 `3212836864` 和 `-1.0`。

### 二進位記錄與位元操作

[二進位函式庫](stdlib/BINARY.md)提供 8、16、32 位元的遮罩與移位，支援大小端序的無號整數和單精度浮點讀寫。`recordAt` 驗證整批記錄的大小、對齊、步距及長度，`fieldOffset` 核對欄位與預期端序。位移量須小於位元寬度，右移補零，左移捨棄超出寬度的位元。

```sh
./clself build stdlib/binary.clproj triangleLE --strict --separate -o triangle
./triangle
```

[三角形範例](stdlib/triangle.cl)從非零起點寫入三個頂點和三個 16 位元索引，讀回後驗證全部 58 個位元組，成功輸出 `1`。大端序入口為 `triangleBE`。遇到無限大、NaN 或負零，頂點讀取回傳 0 並保留三個原座標。

### 從指定位移讀取二進位檔案

[檔案事件](examples/inspect.clproj)使用 `reads [file] writes [stdout]`。處理函數收到唯讀的位元組區塊，以及實際讀取數量或終止碼。可選擇每次讀入 1 至 1,024 個位元組，短讀時剩餘區域清零。

```sh
./clself build examples/inspect.clproj inspect --strict --separate -o inspect
./inspect 0 examples/inspect.cl
```

[範例](examples/inspect.cl)從位移零開始，逐段輸出長度、首位元組和最後一個有效位元組組成的數字，正常結束時再輸出零。[檔案事件說明](stdlib/FILES.md#直接讀取二進位檔案)列出開啟、定位、讀取和關閉失敗的處理方式。

### 逐段寫入新檔案

宣告 `writes [newfile(written),stdout]` 後，[處理函數](examples/copy.cl)可決定每段要寫多少位元組，下一次事件會帶回實際寫入量。目的檔已存在時會拒絕建立，舊檔保持原狀。

```sh
./clself build examples/copy.clproj copyFile --strict --separate -o copy
./copy 0 model.bin candidate.bin
```

若已知來源應有的長度，可用[精確複製](examples/exact_copy.cl)拒絕截斷或超長資料。失敗可能留下部分檔案。只有程式成功退出後才採用新檔。[寫入契約和重試方式](stdlib/FILES.md#逐段寫入新檔案)

### 核對分段檔案傳輸

[檔案狀態函式庫](stdlib/FILES.md)依主機提供的傳輸量和結果，核對檔案識別碼、讀寫方向、64 位元位移和已初始化的前綴。可區分部分傳輸、檔尾、截斷、重試、取消及失敗。這一層只處理操作結果。實際分段讀寫可用上面的檔案事件。

```sh
./clself build stdlib/files.clproj retrySave --strict --separate -o save
./save 0
./save 1
```

[儲存範例](stdlib/recovery.cl)重試寫入後，關閉失敗會保留原編號 `1`，成功才會發布新編號 `3`。

### 用平方根正規化向量

Windows 和 Linux AMD64 的 `sqrt(x)` 接受非負、有限的 `f64` 或 `f32`，回傳相同精度的非負平方根。結果取最接近的可表示值，誤差至多半個末位單位（0.5 ulp）。編譯器保留函數名 `sqrt`。若輸入可能小於零，請先分支處理。驗證器也會拒絕開根號後帶有分數次方的單位，例如 `@Meter`。對 `@Meter*Meter/Second/Second` 開根號則得到 `@Meter/Second`。

[格點向量範例](examples/root.cl)先證明長度非負，再用一公尺的格距區分零向量和可安全相除的向量。零向量的分量回傳 0。其他分量限制在 `[-1,1]`。範例的輸入為整數公尺，連續座標應另選尺度並處理極小長度。

```sh
./clself build examples/root.cl normalX --strict -o normalX
./normalX 0 0
./normalX 3 4
```

兩次輸出依序為 `0.0` 和 `0.6`。若要在程式內處理負數，可參考同檔的 `root64` 與 `root32`，兩者都用 `-1` 表示失敗。

### 二至四維向量

[向量庫](stdlib/vector.cl)使用雙精度陣列，分量按 X、Y、Z、W 排列，輸入範圍各為 ±10⁷⁰。把下表的 N 換成 2、3 或 4。接收輸出的陣列必須與輸入分開。

| 呼叫 | 結果 |
| --- | --- |
| `addN(a,b,out)`、`subN(a,b,out)`、`scaleN(a,k,out)` | 寫入逐項和、差或純量乘積，回傳 0 |
| `dotN(a,b)`、`lengthN(v)` | 回傳內積或非負長度 |
| `normalizeN(v,out)` | 計算長度小於 10⁻⁷⁰ 時寫入零向量並回傳 0，其他情況寫入各分量除以長度的值並回傳 1 |
| `cross2(a,b)`、`cross3(a,b,out)` | 二維回傳有向面積，三維寫入右手系外積並回傳 0 |

```sh
./clself build stdlib/vector.cl normalize3 --strict -o unit
./unit 3 4 0 0 0 0
```

前三個數是向量，後三個是輸出陣列初值。結果為 `1 0.6 0.8 0.0`。每個正規化分量都已證明落在 [−1,1]。由於浮點捨入，重算長度不一定恰好為 1。

### 位置、方向和旋轉

[幾何專案](stdlib/geometry.clproj)把向量、角度、矩陣和四元數放在同一個右手座標系。矩陣按列連續儲存，乘在欄向量左邊。`composeAffine(a,b,out)` 先做 b 再做 a。位置會跟著平移，方向只受線性部分影響。

```sh
./clself build stdlib/geometry.clproj frameExample --strict --separate -o scene
./scene
```

[範例](stdlib/scene.cl)把正 X 軸繞 Z 軸轉 90 度後平移 (3,4,5)，驗證位置與方向不同，並用反矩陣還原起點。執行成功輸出 `1`。四元數依 (x,y,z,w) 排列，角度用弧度。一般 4×4 矩陣可用 `mul4Row` 逐列相乘，仿射變換則一次組合 12 格。[幾何指南](stdlib/GEOMETRY.md)列出求逆、零長度、透視除數和誤差的處理方式。

### 從方向求角度

Windows 和 Linux AMD64 可直接使用[三角函式庫](stdlib/trig.clproj)。角度以弧度表示，從正 X 軸朝正 Y 軸為正。`atan2(y,x)` 回傳 [−π,π]，可直接交給 `sin` 和 `cos`。這兩個函數接受 [−π,π] 並回傳 [−1,1]。

```sh
./clself build stdlib/trig.clproj atan2 --strict --separate -o heading
./heading 1 1
```

輸出約為 `0.7853981633974484`，也就是 45 度。方向分量各限於 ±10⁷⁰，計算長度小於 10⁻⁷⁰ 的向量視為無方向，回傳 0。函式庫使用雙精度，對有效輸入的絕對誤差上限為 10⁻¹²。編譯器驗證公式和範圍，誤差界另有[數學推導和數值比對](stdlib/TRIG.md)。[相機方向範例](stdlib/direction.cl)示範呼叫端如何使用這些範圍。

### 浮點誤差契約

[平方長度與容差](examples/float_bounds.cl)示範兩種保證。`lengthSquared` 可以直接宣告平方和非負。`shift` 用下列條件同時指定唯一答案與可接受的位移範圍。

```text
ensures result==x+0.01 &&
    result-x>=0.0099999999999998 && result-x<=0.0100000000000002;
```

若只要求與參考值相差不超過 0.001，可使用[容許多解的範例](examples/float_tolerance.cl)。

```text
allows result-x>=-0.001 && result-x<=0.001;
```

`allows` 仍須對全部合法輸入證明誤差界。檢查結果列為 `RELATION`，`--strict` 會拒絕多解契約。上述差值與容差都是 binary64，差值也會捨入。若在程式中需要同樣的比較，可呼叫 `within(value, reference, tolerance)`。通過容差檢查不代表兩個值相等，也不能據此調換加減順序。

### 向量敘述

在有契約的 `proc` 中，切片 `a[起點, 寬度]` 可以直接出現在指派的兩側。[向量範例](examples/vectors.cl)一次計算四個元素。

```text
proc axpy implements Axpy {
    [out,k,x,y] out[0, 4] = k * x[0, 4] + y[0, 4];
    [] return 0;
}
```

- 這條敘述等同依序寫出 `out[0] = k * x[0] + y[0]` 到 `out[3] = k * x[3] + y[3]`。每一道都各自檢查範圍、索引和 `updates`。`source` 和 `graph` 輸出展開後的敘述。
- 直接參與展開的切片寬度須為 1 到 1,024 的整數字面值。參與展開的切片寬度須相同，且起點內不能再展開切片，否則回報 `lane-width`。其餘運算元在每一道重新求值。直接作為函數引數的切片保留借用語意。
- 目標是純量時依序折疊。`total = total + x[0, 4] * y[0, 4]` 從左到右累加四個乘積，結果與逐項寫出的順序相同。
- 整數陣列也能使用。在 AMD64 上，編譯器可以用一條 SSE2 指令處理兩個相鄰的 binary64 常數索引。動態索引依序求值，第一道的寫入可能改變第二道的位置。
- 後面的道會讀到前面的道已寫入的值。來源與目標重疊時，請依[契約指定的陣列更新](#契約指定的陣列更新)的規則安排順序。

### 動態切片的 SIMD 迴圈

Windows 和 Linux AMD64 也能把[整段寫回](#動態切片與整段寫回)的相鄰兩格交給 SSE2。以[逐格乘加](examples/simd_slice.cl)為例，`updates data[each] = data[each] * 0.5 + 1.0;` 只讀本格的入口值。編譯器先驗證每次迭代都把相同公式寫回本格，再產生一次處理兩格的 `MULPD` 和 `ADDPD`。乘法和加法分別捨入。

```sh
./clself build examples/simd_slice.cl probe --strict -o probe
./probe 17 19 16 -1
./probe 17 19 17 -1
```

兩次都輸出 `0.5`。切片從位置 1 開始，位置 16 由最後一對處理，位置 17 由純量尾端處理。位置 0 和 18 在切片外，仍可分別讀到 `-2.0` 和 `-1.0`。

只有已符合整段歸納規則、且公式由 binary64 數值常數、本格讀取、取負或四則運算構成時，才會啟用這項最佳化。起點無須對齊 16 位元組，剩餘不足兩格時不做向量載入。含條件選擇的公式、可能改變下一個索引的寫入、重疊搬移及依序累加仍使用原順序。

## 語意型別

在整數範圍後加上 `@名稱`，就能在編譯時區分數值範圍相同、意義不同的資料。名稱區分大小寫。範例 [units.cl](examples/units.cl) 用 `0..7 @Shelf` 表示貨架編號，`0..7 @Packs` 表示件數。`inventory[8 @Shelf]: 0..14 @Packs` 只接受貨架編號作索引，讀取結果則為件數。交換兩者會在數學驗證之前報錯。

```powershell
.\build\clc.exe check examples/units.cl --strict
.\build\clc.exe run examples/units.cl onShelf 7 3 --strict
```

- 整數常數可配合所在位置的型別。未註記的整數變數無法直接當成具名數值使用。例如 `flag == 1 ? amount : 0` 可保留 `amount` 的 `@Money`，但把 `0` 換成未標單位的整數變數會得到 `unit-mismatch`。`let` 從右式推導型別，也可用 `let total @Packs [packs] = packs * 2;` 明列。
- 指派、回傳、傳參、加減、取餘數、比較和條件分支都會核對型別。具名數值乘除普通整數會保留原型別，同型別相除得到普通整數。
- [dimensions.cl](examples/dimensions.cl) 示範 `@Meter/Second` 乘以 `@Second` 得到 `@Meter`，兩個長度相乘得到 `@Meter*Meter`。用 `@1/Second` 表示倒數。每個單位宣告最多寫 16 個因子，每個名稱最多 63 位元組。正規化後的單位最長為 1,025 位元組。乘除時會先合併同名因子的指數，再計算約分後分子和分母的因子總數，超過 16 個會回報 `unit-limit`。例如 `@1/A/B` 除以 `@1/B/C` 得到 `@C/A`。量值仍以整數計算，沒有自動比例換算。
- 標記會進入程式圖與契約基準，產生 C 時消除。命令列和豁免程序傳入的原始整數只能檢查範圍及前置條件，外部呼叫端負責正確的單位。

## 可驗證的區域狀態

`proc` 預設必須實作意圖。可以使用區域變數、固定大小陣列、條件分支及迴圈。純量參數唯讀，所有路徑都須回傳契約指定的結果。只有指定 `updates` 的程序能改動借入的陣列。`fn` 只能呼叫對外沒有寫入的實作，呼叫圖仍須無環。

```text
intent Count(n: 0..1000000000) -> 0..1000000000 {
    uses [];
    ensures result == n;
}
proc countTo implements Count {
    [] var i: 0..1000000000 = 0;
    [i,n] while (i < n)
        invariant [i,n] i <= n;
        decreases [n,i] n - i;
    {
        [i] i = i + 1;
    }
    [i] return i;
}
```

驗證器先證明迴圈的不變量在入口成立。若純量和常數的簡單比較已能確定第一次條件為假，就保留原狀態。迴圈條件直接比較兩個字串的先後時，入口和迴圈內都按位元組順序推導。例如 `"aa" < "z"` 成立，與兩者的長度或宣告順序無關。若迴圈本體每條路都回傳，直接驗證條件與各分支。如果迴圈會[寫回借入的陣列](#在迴圈中寫回陣列)，驗證器逐次追蹤每筆更新。其餘情況使用歸納法，將可能改寫的純量及陣列位置換成宣告範圍內的任意值。假設不變量成立，若條件為真，須證明一次迭代後仍維持不變量，而且遞減量在迭代前非負、迭代後嚴格變小。若條件為假，就以此狀態繼續證明後續程式。提早回傳的分支直接驗證回傳契約。上例使用 3 條符號路徑。編譯後只保留實際計算。

[64 位元計數](examples/count_wide.cl) 的上限可以是任意非負 `i64`。只要進入迴圈時有 `i < n`，整數相鄰的性質就保證 `1 + i <= n`。因此更新後的 `i` 仍在範圍內，剩餘距離 `n - i` 嚴格變小。這份證明也適用於 `i + 1` 和 `i - (-1)`。若步長可能是零，便無法保證迴圈終止。若一次加二，則可能越過上限。

```powershell
.\build\clc.exe check examples/count_wide.cl --strict
.\build\clc.exe run examples/count_wide.cl countWide 9 --strict
```

第一條命令用 3 條符號路徑驗證整個輸入範圍。第二條實際執行 9 次迴圈並回傳 9。執行時間仍隨輸入增加。

[完整範例](examples/count.cl) 也示範陣列。執行第二條命令會輸出 7。

```powershell
.\build\clc.exe check examples/count.cl --strict
.\build\clc.exe run examples/count.cl store 7 3 --strict
```

- `[] var cells[4]: 0..100 = 0;` 宣告 4 個初值為零的整數。陣列由所在作用域擁有，可以在呼叫時依契約借出，不能取址或傳回給呼叫者。範圍省略時使用意圖指定的完整整數範圍。每次讀寫須能證明索引在界內，寫入值須符合宣告範圍。
- [length.cl](examples/length.cl) 示範 `[n] var data[n]: -100..100 = 0;`。長度來自唯讀參數，依賴必須包含 `n`。參數下限可為零，上限為 1 到 1024。索引必須小於實際長度。C 以參數上限預留空間，修改上限時會使相應的 C 本體失效。
- [heap.cl](examples/heap.cl) 示範 `[n] var data[heap n]: -100..100 = 0;`。Windows、Linux AMD64 和 macOS ARM64 的 `clself` 都能直接建置這個整數範例，`clref` 可直譯或輸出 C11。長度同樣來自唯讀純量參數，下限可為零，上限為 1 到 1,048,576 個元素。原生程式在執行到宣告時向作業系統取得儲存空間，內容為零。`release`、區塊結束及每個 `return` 都會歸還，迴圈每輪重新取得。索引、生命週期、`seal` 與 `release` 的證明規則和固定陣列相同，釋放後使用、越界及重複釋放均在編譯時拒絕。原生程式與 `emit-c` 產物未加 `reserve` 且作業系統無法提供空間時，程式在標準錯誤輸出 `runtime: out of memory` 並以檢查失敗的狀態結束，不會繼續執行。呼叫固定寬度的函數時傳入視窗，例如 `mark(first[0,64], 1)`。長度不能來自區域變數。AMD64 原生程式還能[傳回具名的堆積陣列](#傳回堆積陣列)。Mac 的 `clarm` 也能把區域整數陣列的變長切片借給其他函數。跨函數移交與擴容可先用 `clref` 直譯。原版 `clc` 不接受 `heap`。`clref run` 只為寫入的資料保留儲存格，不模擬系統配置失敗。
- [heap_regions.cl](examples/heap_regions.cl) 示範迴圈透過切片改寫陣列最後一格，驗證器能證明前一格仍是 `7`。Windows、Linux AMD64 和 macOS ARM64 都能以 `across` 為入口直接編譯。
- [heap_move.cl](examples/heap_move.cl) 示範 Windows、Linux AMD64 和 macOS ARM64 都支援的區域整數陣列等長所有權移交。寫成 `[data,n] var next[move n]: -100..100 = data;` 時，`next` 取得原配置與資料，`data` 立刻失效。來源必須是仍有效的區域堆積陣列，兩邊的長度參數、索引與元素單位、數值型別及範圍都要相同。若原本已經 `seal`，移交後仍為唯讀。整個操作只轉交指標，不配置第二個陣列。JSON 程式圖用 `[["move","n"],-100,100]` 表示這項宣告。
- [heap_reserve.cl](examples/heap_reserve.cl) 示範可復原的配置與擴容。初次配置寫成 `[reserve,n] if (reserve(n)) { [n] var data[heap n]: 0..9 = 0; ... }`。擴容寫成 `[reserve,data,m] if (reserve(data,m)) { [data,m] var next[move m]: 0..9 = data; ... }`。成功分支的第一句必須使用相同的來源和長度。兩個位置都要列出直接依賴。
- `m` 必須是非負的唯讀整數參數，允許宣告上限超過 1,048,576。實際要求超限、比原長度小或作業系統拒絕配置時，條件為假，舊陣列仍可讀寫。成功時新陣列保留原值，新增的格子全部初始化為零，原名稱失效。擴容只接受可寫的區域擁有者，增加容量時需要同時容納新舊兩份配置。若只是移交同一份配置，直接用 `[move n]`。
- [heap_capacity.cl](examples/heap_capacity.cl) 示範分批加入資料。`reserve(n,capacity)` 配置 `capacity` 格，成功後的 `[n] var data[heap n]` 只能讀寫前 `n` 格。之後用 `reserve(data,m,capacity)` 搭配 `[data,m] var next[move m]` 將有效長度增加到 `m`。兩個條件的依賴都要列出 `capacity`。容量與長度適用相同的整數和索引單位規則。
- 省略最後的容量參數時，要求的容量等於新長度。有效長度與容量都不能縮小，長度也不能超出容量。例如原長度 1、容量 10，想用到第 5 格時，應傳入新長度 5 和原容量 10。若只傳新長度 5，等同要求容量縮小到 5，條件會回傳假。容量值相同且長度合法時會直接沿用原配置，無須再次向作業系統申請空間。
- 編譯器分別驗證配置成功和失敗時的結果。`keep` 示範兩條路徑都滿足同一個 `ensures`。`append` 用 `allows` 描述回傳值隨配置結果改變的情形，這種多解契約不能加 `--strict`。
- [建構函數範例](examples/heap_builder.cl)中的 `[n,item,seed] var data[heap n]:0..100=seed(n,item);` 由呼叫端配置並持有陣列。編譯器會把清零的整個陣列當作最後一個引數傳給 `seed`，依它的 `updates` 驗證哪些格子改變、哪些仍為零。放在 `reserve` 成功分支的第一行時，配置失敗會跳過建構。
- 上述由呼叫端提供陣列的建構函數必須經過驗證、回傳無單位的整數 `0..0`，且只有最後一個動態陣列參數可以寫入。長度須傳入同一個唯讀參數，索引單位、元素型別、單位及範圍須相符，且範圍須包含零。呼叫端須宣告建構函數和引數的依賴。用 `context examples/heap_builder.cl make --links` 可從 `output.destination` 找到接收寫入的本地陣列。這個寫法不會把函數內部的配置傳回給呼叫端。
- 區塊內每個敘述、`invariant` 及 `decreases` 的方括號均列出該表達式的直接依賴。陣列寫入也要列出陣列及目的索引讀取的名稱。
- 若讀取位置和先前寫入位置可證明相同，驗證器會沿用該值。若當下無法確定，驗證器會保留讀取時的寫入紀錄，等比較條件足夠時再判斷。每條路徑最多保存 1,024 筆讀取快照，不同迴圈的入口狀態分開記錄。若寫入版本大於這條路徑上所有已記錄的版本，便能直接略過舊快照。其餘情況若最初一段讀取的索引都已確定，驗證器可以用記憶體中的提示找到先前的快照。必須核對陣列、版本及索引，否則從頭查找。資訊不足時只採用元素範圍。只變更不變量或遞減量會重驗該程序，產生的 C 本體可重用。

### 傳回堆積陣列

Windows 和 Linux AMD64 可以用 `-> heap data` 指定由函數建立並傳回的陣列。最後一個參數宣告它的名稱、長度和元素範圍，呼叫端只傳入前面的引數。

```cl
intent Create(n:1..1048576, item:0..100, data[n]:0..100) -> heap data {
    uses [];
    updates data[n-1]=item;
    ensures result==n;
}
proc create implements Create {
    [data,n,item] data[n-1]=item;
    [data] return data;
}
```

- `data` 在程序入口為全零，只有它可寫，須用 `updates` 指定寫入的內容。`ensures` 中的 `result` 代表可見長度，單位來自長度參數。所有分支都須傳回指定的陣列，其他本地配置在離開時釋放。
- [完整範例](examples/heap_return.cl)的 `[n,item,create] var data[heap n]:0..100=create(n,item);` 取得唯一所有權，可用 `move` 移交、用 `release` 提早釋放，或等到離開作用域自動回收。不能自行傳入最後一個引數，也不能把傳回值當作數字。
- 普通呼叫由 `create` 在入口配置。要自行處理配置失敗，可像 `tryTake` 一樣在 `reserve(n,room)` 成功分支的第一行接收陣列。此時直接使用保留的空間，失敗會跳過函數。`context examples/heap_return.cl take --links` 的 `output.ownership` 會標示 `return`。

### 在迴圈中寫回陣列

[向右輪移範例](examples/rotate.cl) 把四格陣列的最後一格移到開頭，其餘三格各向右移一格。契約用四條 `updates` 指定每格應得到的入口值。程序先保存最後一格，接著從尾端往前複製。若從前端往後複製，下一輪會讀到已覆寫的值，編譯器會報 `update-value`。

```powershell
.\build\clc.exe check examples/rotate.cl --strict
.\build\clc.exe run examples/rotate.cl rotate 11 22 33 44 --strict
```

第二條命令輸出 `44 44 11 22 33`。第一個數字是回傳值，其餘四個是更新後的陣列。

針對一般單格 `updates`，迴圈本體只要可能直接寫入借入的陣列，或透過呼叫把更新寫回這個陣列，驗證器就會在每條符號路徑上逐次檢查條件、不變量、遞減量和每筆寫入。即使多次執行同一行，每筆寫入都保有獨立的紀錄。若條件在第 16 次迭代後仍可能成立，會報 `update-loop`。這個上限也適用於包含這類寫入的外層迴圈。只更新區域陣列的迴圈仍可用歸納法驗證。

### 哪些陣列值會保留

[保留中間值的範例](examples/preserved.cl) 把 `marker` 存入 `cells[1]`。迴圈只寫 `cells[0]` 和 `cells[2]`。即使最多執行十億次，也只需要 4 條符號路徑來驗證整個程序，不必在不變量裡重述中間格的值。

```powershell
.\build\clc.exe check examples/preserved.cl --strict
.\build\clc.exe run examples/preserved.cl readMarker 10 7 1 --strict
```

第二條命令輸出 `7`。讀取 `saved = cells[index]` 時仍不知道索引。後面的分支確認 `index == 1` 後，編譯器可沿讀取當時的寫入紀錄找回 `marker`。即使中間格已清為零，先前存下的值仍可用於算式、回傳或索引。把迴圈內的 `cells[2] = 2` 改成 `cells[1] = 2`，原有契約就無法通過。

迴圈內的直接寫入若使用整數字面值，驗證器只記錄該格。把陣列或固定起點的切片傳給有契約的程序時，驗證器逐項讀取 `updates`。例如將 `a[2,3]` 傳給只寫入 `x[1]` 的程序，只有 `a[3]` 可能改變，仍可沿用 `a[2]` 和 `a[4]` 的既有值。若契約寫的是 `updates x[i]`，而呼叫端直接傳入整數 `1` 作為 `i`，也能得到相同的結論。借用是否重疊仍按完整區段判斷。

若索引是區域變數，驗證器採用宣告的完整範圍。假設迴圈寫入 `a[p]` 和 `a[i]`，其中 `p` 的範圍是 `0..1`，`i` 的範圍是 `3..4`，就能沿用 `a[2]` 的舊值。若把 `i` 的範圍改成 `2..4`，即使初值是 `4`，也必須考慮後續迭代寫到 `a[2]`。索引若是不可變的純量形參，則可使用目前切分後的輸入範圍。

切片起點和傳入的相對索引也適用這條規則。例如 `stamp(a[start,4],r)` 的契約只寫入 `v[i]`，`start` 和 `r` 的範圍都是 `1..2`。最早可能寫入 `a[1+1]`，最晚可能寫入 `a[2+2]`。因此 `a[1]` 和 `a[5]` 都能保留舊值。若 `r` 可以是 `0`，就不能再沿用 `a[1]`。

若契約寫的是 `updates v[i]`，驗證器會合併呼叫端已知的範圍和形參 `i` 的宣告。例如 `i:1..2`，呼叫端改傳 `r+1` 且 `r:0..1`，即使無法直接從算式取得每一輪的範圍，仍可用 `i` 的範圍保留上述兩格。每次呼叫都須另行證明實參合法。將 `r` 放寬到 `0..2` 就會被拒絕。

若契約的索引本身是 `i+1` 等算式，不能套用 `i` 的範圍。遇到無法界定的相對索引，驗證器會把整段切片視為可能改寫。各分支與巢狀迴圈都會列入計算。若無法界定起點或直接索引，或該路徑的 8,191 筆區段紀錄已滿，則把整個陣列視為可能改寫。

同一陣列同一版本的 `a[i] != a[j]` 可證明 `i != j`。若另有 `i == k`，也能證明 `k != j`，在兩邊加一均不會溢位的前提下還能證明 `k + 1 != j + 1`。這些條件沒有決定兩個索引的先後順序，也不足以推出 `k + 1 != j`。

### 編譯期斷言

在有契約的 `proc` 使用 `[i,n] assert i == n;` 可要求編譯器證明這個位置的中間性質。驗證器會檢查式子的依賴、型別、求值安全與真假。若有可達路徑無法證明就拒絕編譯。斷言保留在程式圖中，直譯及產生 C 時省略。單獨修改斷言會重做該程序的證明，可重用 C 本體。自舉編譯器在 `cellAddress` 用它核對陣列的相對位址。

### 唯讀陣列參數

[views.cl](examples/views.cl) 用 `data[4 @Slot]: 0..100 @Item` 宣告四格唯讀輸入。索引、元素單位和長度各自受檢查，元素範圍可以比要求更窄。傳入完整陣列時，用參數指定實際長度的區域陣列只有在能證明其實際長度與容量都符合要求時，才能傳給固定長度參數。借用在返回時結束。被呼叫者可以讀取或再借出，不能寫入、封存、釋放或保存參照。前置和後置條件都可依索引讀取陣列。

```powershell
.\build\clc.exe run examples/views.cl relay 5 8 9 42 3 --strict
.\build\clc.exe run examples/views.cl localPick 2 79 --strict
```

第一個入口接收四個元素及索引，回傳 42。第二個入口建立區域陣列、寫入 79，再透過兩層唯讀呼叫取回該值。直譯器和命令列程式會逐一核對外部元素。匯出的 C 模組用固定大小的結構按值接收，例如 `struct cl_arg_relay_0`。這兩個範例在程序間只傳遞唯讀參照。豁免程序不能直接傳入裸位址。

### 借用陣列的一段

`data[start, 2]` 表示從 `start` 開始的兩個元素。第二個數字是**長度**。例如 `data[2, 2]` 會借出第 2 和第 3 格，接收者用索引 0 和 1 存取。呼叫結束時借用就結束。

[slices.cl](examples/slices.cl) 的 `swapPair` 只處理兩個元素。`swapAt` 把六格陣列中的一段交給它，契約仍用原陣列的座標描述變化。

```text
intent SwapAt(data[6]: 0..99, start: 0..4) -> 0..99 {
    uses [SwapPair];
    updates data[start] = data[start+1];
    updates data[start+1] = data[start];
    ensures result == data[start];
}
proc swapAt implements SwapAt {
    [swapPair,data,start] return swapPair(data[start, 2]);
}
```

```powershell
.\build\clc.exe run examples/slices.cl sumAt 2 5 8 10 20 33 4 --strict
.\build\clc.exe run examples/slices.cl swapAt 2 5 8 10 20 33 2 --strict
.\build\clc.exe context examples/slices.cl swapAt --locals
```

第一條加總最後兩格，得到 `53`。第二條回傳原值 `8` 和更新後的整個陣列 `2 5 10 8 20 33`。第三條可查到呼叫讀取 `data` 和 `start`，寫入 `data`。

[windows.cl](examples/windows.cl) 的起點是 `i = x*x`。當 `i+2 <= n` 成立，`data[i+1]` 的寫入和 `data[i,2]` 的借用都能通過驗證。只知道 `i < n` 能保證第一格，第二格仍可能越界。取 `x = 2` 時，實際長度為 6 就剛好能放下這兩格，長度為 5 時則跳過存取。

```powershell
.\build\clc.exe run examples/windows.cl pick 6 2 9 --strict
.\build\clc.exe run examples/windows.cl pick 5 2 9 --strict
```

兩次分別回傳 `9` 和 `0`。

- 切片只能直接傳給有契約的陣列參數。固定長度切片的寬度須為 1 到 1,024 的整數字面值，等於參數長度。起點可使用表達式，單位要符合底層陣列的索引單位。程式圖記為 `["slice","data","start",2]`。
- 編譯器先證明 `0 <= start` 且 `start <= 實際長度 - 切片長度`。例如實際長度是 `n` 的區域陣列可用 `requires start + 2 <= n;` 和非負的起點範圍。證明不了時回報 `slice-range`。
- 起點由呼叫前的狀態決定，即使更新會改動用來算起點的元素，也不會移動借出的區段。唯讀切片可重疊。若同一陣列的兩個引數中有一個可寫，編譯器必須證明兩個切片完全分離。相鄰合法。即使只寫其中一格，也按整個借出區段檢查。無法證明時回報 `update-alias`。
- 在豁免程序中，已知重疊的常數切片也會在編譯時被拒絕。執行時按引數順序計算每個起點一次，用底層緩衝區的實際容量檢查範圍。所有引數就緒後，先檢查仍未證明的分離條件，再形成指標並檢查借出的元素和前置條件。已通過證明的呼叫直接使用偏移量。
- 例如豁免程序傳入 `data[i,2]` 與 `data[i+2,3]` 時，第二段恰好從第一段結束處開始，編譯器省去兩段之間的重疊比較，仍檢查兩次邊界。兩個合法的固定起點也適用。相對位移支援同一個區域變數或純量參數的 `i`、`i+k`、`k+i` 和 `i-k`，其中 `k` 是 0 到 1,048,575 的整數字面值。不同變數、函數呼叫和緩衝區讀取仍須在執行時確認兩段分離。

[segments.cl](examples/segments.cl) 從同一陣列複製兩格，傳回目的區段原本的第一個值。起點 `to` 和 `from` 都在 0 到 4 之間，還需要這條前提來排除重疊。

```text
requires to+2 <= from || from+2 <= to;
```

呼叫寫成 `[copyPair,data,to,from] return copyPair(data[to, 2], data[from, 2]);`。同一個 `data` 在依賴清單中只列一次，程式圖保留兩次借用的起點和長度。

```powershell
.\build\clc.exe run examples/segments.cl movePair 4 7 1 2 8 9 4 2 --strict
```

輸出 `8 4 7 1 2 1 2`。原本第 4 號位置的值是 `8`，第 2、3 號位置的值被複製到第 4、5 號位置。若從契約刪掉分離前提，編譯會報 `update-alias`。保留契約但在入口傳入重疊的起點 `2 3`，會在寫入前報 `precondition MovePair`。

### 動態切片與整段寫回

Windows 和 Linux AMD64 的 `clself` 支援執行時才知道長度的切片。[完整範例](examples/dynamic_views.cl) 把陣列中間的 `n` 格借給 `reflect`，前後各留一格。呼叫端用 `assert` 要求編譯器證明這兩格仍為 9 和 8。

```cl
intent Reflect(n: 0..100000, data[n]: 0..100) -> 0..100000 {
    uses [];
    updates data[each] = 100 - data[each];
    ensures result == n;
}
proc reflect implements Reflect {
    [] var each: 0..100000 = 0;
    [each,n] while (each < n)
        invariant [each,n] each <= n;
        decreases [n,each] n - each;
    {
        [data,each] data[each] = 100 - data[each];
        [each] each = each + 1;
    }
    [each] return each;
}
```

呼叫寫成 `[reflect,data,n] var done = reflect(n, data[1,n]);`。第二個索引是長度，這裡借出從位置 1 開始的 `n` 格。空切片可以從陣列尾端的下一個位置開始。長度 0 時不會讀寫任何元素。

```sh
./clself build examples/dynamic_views.cl window --strict --proof-costs -o window
./window 0 2
./window 17 19
./window 100000 100002
```

第二個引數是含頭尾兩格的配置長度。三次輸出依序為 `0`、`73`、`73`。Windows 使用 `.\clself.exe` 和 `.\window.exe`，建置時指定 `-o window.exe`。

Windows 和 Linux AMD64 的原生命令列也可以直接接收[變長陣列](examples/dynamic_views.cl)或傳回[具名堆積陣列](examples/heap_return.cl)。

```sh
./clself build examples/dynamic_views.cl reflect --strict -o reflect
./reflect 3 0 27 100
./clself build examples/heap_return.cl create --strict -o create
./create 4 73
```

第一個程式依宣告順序讀取長度和三個元素，輸出 `3 100 73 0`。長度是零時不傳元素。第二個程式自行配置四格並清零，只需給長度和最後一格的值，輸出 `4 0 0 0 73`。輸出先列回傳值，再依宣告順序列出所有需寫回的陣列。具名堆積回傳以陣列長度作為首值。

輸入受作業系統命令列長度限制。參數數量錯誤、元素超出範圍或前置條件不成立時，程式結束碼為 2，標準輸出為空。[事件模式](#跨事件保存堆積陣列)每個變長陣列仍接收一個填充值。`--library` 使用固定的參數佈局。參考前端的[命令列範例](tests/BACKENDS.md#命令列的變長陣列與具名堆積回傳)使用相同的逐項輸入方式。

- 長度參數須在陣列前宣告，為範圍在 0 到 1,048,576 之內的整數。切片長度與對應的純量引數必須使用同一個名稱。編譯器分別核對起點、長度、索引單位、讀寫權限和不重疊條件。程式圖寫作 `["slice","data",1,"n"]`。受檢函數可以借出動態切片。豁免程序仍不能直接傳入動態切片。
- `updates data[each]` 表示從 0 到長度之前的每一格。右側可用數值常數、本格的入口值和純數值運算，不能讀其他格或呼叫函數。這種程序只列一條更新，依上例用 `each` 從零逐格遞增，迴圈內依序寫入該格並遞增一次，最後回傳純量名稱或數值常數。漏寫最後一格會報 `update-coverage`，寫錯位置會報 `update-index`，改寫公式會報 `update-value`。
- 歸納步開始時，前面各格已更新，本格和後面各格尚未改動。迴圈只讀本格，再依契約寫回。編譯器驗證一次任意迭代的索引、算術、值域、不變量和遞減量。呼叫端保留一筆區間與入口版本，查詢某格時才套用更新公式。一次查詢最多回溯 32 層整段更新。
- 整段寫回限借用呼叫端自己的區域或堆積陣列。普通單格更新仍可轉借。若外層迴圈以歸納法驗證，動態切片的寫入可能使驗證器失去整個陣列的舊值，這會讓部分合法斷言無法證明。入口條件的具體見證每個動態參數最多記錄 16 個不同索引。

### 可讀取陣列的前置條件

[inventory.cl](examples/inventory.cl) 的 `take` 要求索引有效且庫存足夠，更新指定格並回傳餘量。

```text
intent Take(stock[4 @Slot]: 0..1000000 @Item, position: 0..4 @Slot,
            quantity: 1..1000000 @Item) -> 0..999999 @Item {
    uses [];
    requires position < 4 && stock[position] >= quantity;
    updates stock[position] = stock[position] - quantity;
    ensures result == stock[position] - quantity;
}
proc take implements Take {
    [stock,position,quantity] stock[position] = stock[position] - quantity;
    [stock,position] return stock[position];
}
```

`position` 的宣告範圍包含 4。左側條件為假時，`&&` 會短路，右側讀取不會執行。將兩個條件對調會讓索引 4 在檢查前就被使用，編譯器會以 `index-range` 拒絕。前置條件中的索引、單位、算術與除法也須通過安全檢查。

```powershell
.\build\clc.exe run examples/inventory.cl take 0 1 12 6 2 5 --strict
.\build\clc.exe run examples/inventory.cl twoOrders 12 5 7 --strict
.\build\clc.exe context examples/inventory.cl twoOrders --strict
```

第一條輸出 `7 0 1 7 6`。第二條輸出 `0`。第二次呼叫 `take` 時，編譯器用第一次扣除後的狀態證明數量仍足夠。將 `twoOrders` 的前提削弱成只夠第一筆，會在編譯時被拒絕。第三條可供 AI 直接讀取被呼叫者的 `requires`、`updates` 和 `ensures`。

有契約的呼叫者須在編譯期證明前提。命令列、公開 C 介面與豁免程序接收外部輸入時，先檢查所有參數及陣列元素的範圍，再依短路順序檢查前提。前提失敗時不會進入程序或執行更新。產生的程式不需要執行證明器。

在驗證函數自己的 `requires` 時，編譯器可以略過會立刻讓整個前提失敗的比較結果。例如 `x != 0 && 10 / x > 1` 在 `x == 0` 時不會執行除法。若改成 `x != 0 || 10 / x > 1`，零值會進入右側，編譯器會拒絕這段前提。呼叫者仍須證明每次呼叫都滿足前提。

#### 避免空的輸入範圍

編譯器為純量與實際讀取的元素分配最多 16 個符號座標，再從前提推導整數候選值。陣列參數本身不佔用座標。若兩個索引被選成同一位置，該位置只能有一個值。例如 `a[i] == 0 && a[j] == 1 && i == j` 不能通過。當兩個值必須不同時，編譯器可由仿射索引算出應避開的重疊點，再用同一組具體輸入重新求值。這只用來確認至少有一組合法輸入，所有合法輸入的正確性仍要另行證明。

只在陣列與寫入版本都相同時，`a[i] != a[j]` 才能推出 `i != j`。值的大小關係不能決定索引的先後。每條路徑最多記下 32 組這類不等關係，回到其他路徑時重新建立。例如 `a[k+1] != a[j+1]` 可保證兩筆更新指向不同位置。重新計算索引時，編譯器會核對仿射式的常數項和所有係數。若讀取時無法確定指向哪一格，後續條件可以幫助判斷。即使資料經過多個陣列轉存，判斷時也只沿著每一次讀取當下的寫入紀錄回溯。

### 契約指定的陣列更新

[updates.cl](examples/updates.cl) 的 `replace` 把指定元素換成新值，並傳回原值。

```text
intent Replace(position: 0..3 @Slot, data[4 @Slot]: 0..100 @Count, value: 0..100 @Count) -> 0..100 @Count {
    uses [];
    updates data[position] = value;
    ensures result == data[position];
}
proc replace implements Replace {
    [data,position] var old: 0..100 @Count = data[position];
    [data,position,value] data[position] = value;
    [old] return old;
}
```

`updates` 寫在可選的 `requires` 之後、`ensures` 或 `allows` 之前。**契約內的陣列讀取一律指這次呼叫開始時的值**。程序內則依語句順序讀取。編譯器驗證每一條回傳路徑上，列出的每個位置都恰好寫入一次，寫入值符合契約，其餘元素保持原值。索引和新值可以使用輸入，不能依賴 `result`。省略 `updates` 時，所有借入陣列都是唯讀的。

每條路徑都會從各形參宣告的更新筆數開始計算。直接寫入或把切片交給另一個程序修改，都會扣掉原始陣列的一筆。超出宣告時報 `update-multiple`，回傳前還有未完成的寫入則報 `update-required`。次數吻合後，仍須證明位置互異且寫入值正確。這些檢查都在編譯期完成。

- 每個有契約的 `proc` 最多列出 16 條單格更新，可涵蓋多個陣列。每對指向同一陣列的索引須可證明相異。實作可用不同順序寫入，也可在分支內寫入，或將更新交給另一個有契約的程序。對借入陣列的寫入可放入能證明至多執行 16 次的迴圈。AMD64 的 `updates data[each]` 另用歸納規則。程序自己的區域陣列可以重複更新。
- 可寫引數必須是仍可寫入的具名陣列或其切片。長度、索引單位、元素單位與元素範圍都必須和契約相同。每個可寫切片都須與同次呼叫中其餘引數借用的區段分離。唯讀切片之間仍可重疊。已封存、已釋放或唯讀的借用不能轉成可寫。
- 更新呼叫只能作為純量宣告、純量賦值或 `return` 的完整右式。條件、運算式內部、陣列賦值及斷言都不能隱藏這類呼叫。豁免程序另可用獨立呼叫敘述。
- 程式圖和契約基準在 `requires` 欄位後記錄 `"updates":["data","position","value"]`。多條更新用三元組列表，保留宣告順序。副作用基準只列可寫參數，一個用 `"updates":"data"`，多個依參數順序列出，例如 `"updates":["left","right"]`。改變更新規格會重驗本體及直接呼叫者，改變可寫參數時也會更新 C 簽名。

```powershell
.\build\clc.exe run examples/updates.cl forward 4 5 6 7 2 42 --strict
.\build\clc.exe run examples/updates.cl localUpdate 2 6 42 --strict
```

第一條輸出 `6 4 5 42 7`。入口契約有更新時，`run` 與 `emit-c` 產生的命令列程式依序輸出回傳值和更新後的完整陣列。第二條只更新區域陣列，輸出原值加新值的 `48`。

#### 交換兩個位置

[exchange.cl](examples/exchange.cl) 的 `exchange` 用以下契約描述交換。若移除 `requires i != j;`，兩個位置可能重疊，編譯器會回報 `update-overlap`。若實作未保留第一筆的原值就直接覆寫，會回報 `update-value`。

```text
intent Exchange(data[4]: 0..99, i: 0..3, j: 0..3) -> 0..99 {
    uses [];
    requires i != j;
    updates data[i] = data[j];
    updates data[j] = data[i];
    ensures result == data[i];
}
```

```powershell
.\build\clc.exe run examples/exchange.cl exchange 5 6 7 8 0 2 --strict
.\build\clc.exe run examples/exchange.cl exchangeAcross 5 6 7 0 8 9 10 11 2 --strict
.\build\clc.exe context examples/exchange.cl exchangeAcross --locals
```

第一條輸出 `5 7 6 5 8`。第二條跨陣列交換，輸出 `5 10 6 7 8 9 5 11`，即原值 `5`、左陣列 `10 6 7`、右陣列 `8 9 5 11`。每個可寫陣列按參數順序輸出一次。第三條列出兩個 `updates` 位置，各自包含所讀取的變數和寫入目標。

`emit-header`、`emit-module` 和 `emit-parallel` 的公開 C 介面按值接收陣列，保留呼叫者的原始輸入。成功時由 `r.value` 取得回傳值。範圍或前置條件失敗時，回傳值和所有輸出陣列均歸零。

| 可寫參數 | C 介面 | 更新後的陣列 |
|---|---|---|
| 無 | `v1` | 無 |
| 一個，含多格更新 | `v2` | `r.updated.data` |
| 兩個以上 | `v3` | 用從零開始的形參位置命名，例如 `exchangeAcross` 的 `r.updated0.data` 與 `r.updated2.data` |

### 陣列狀態與生命週期

`[inventory] seal inventory;` 將可讀寫陣列永久轉為唯讀。`[inventory] release inventory;` 結束對此名稱的存取權，之後再讀寫、釋放或變更狀態都會被拒絕。結束存取不承諾清除舊資料。未提前釋放的陣列由所屬區塊結束生命週期。固定陣列的狀態轉移不產生額外的執行期操作。堆積陣列由當下的擁有者負責歸還記憶體。

分支重新合流時，各條能繼續執行的路徑必須有相同的資源狀態。迴圈若會回到開頭，就必須恢復外層資源的入口狀態。直譯器讓互斥區塊重用同一段陣列空間，每次宣告都重新歸零。單一區塊內提早釋放的陣列仍佔用該區塊的空間預算。

## 需要共享緩衝區與輸入輸出時

同一檔案先寫完有契約的定義，再宣告固定大小的 `buffer` 與明確標記的 `unverified proc`。見 [sequence.cl](examples/sequence.cl)。以下指令將編譯並執行範例，輸出應為 7。

```powershell
.\build\clc.exe emit-c examples/sequence.cl main > build/sequence.c
if ($LASTEXITCODE -eq 0) {
    gcc -std=c11 -Ibootstrap build/sequence.c -o build/sequence.exe
    if ($LASTEXITCODE -eq 0) { .\build\sequence.exe }
}
```

- `run` 直接執行純函數和有契約的程序。豁免程序以無參數入口搭配 `emit-c` 建置，命令列參數透過 `arg`、`nargs` 讀取。
- 程序的 `uses` 精確列出直接呼叫的函數、內建操作與存取的緩衝區。方括號放在每句前，列出該句讀取的名稱、呼叫及存取的緩衝區。區域賦值左邊的名稱是明列的寫入目標，若右邊也讀取它就必須列入括號。
- 程序按陳述式順序執行，支援區塊、`var`、賦值、`if`、`else`、`while`、呼叫與 `return`。可呼叫純函數和有契約的程序，進入時檢查範圍與前置條件。有契約的實作不能呼叫豁免程序。
- 豁免程序只能用已宣告且長度相符的 `buffer` 或其切片傳遞陣列。逐句依賴與 `uses` 都須列出它和被呼叫者。產生的 C 會逐一檢查所有輸入元素。借出的緩衝區列入讀取，可寫的另列入寫入。編譯器本身把 `direction`、`choiceNode`、`choiceStart`、`choiceEnd` 一起交給 `startChoice`，由契約保證四筆寫入都對應同一分支。
- 豁免程序以有號 64 位元值運算，文字以執行期代號表示。執行期檢查整數運算、緩衝區索引、文字代號和呼叫深度。程序可以讀取檔案與寫出文字，未提供沙箱，不應直接執行不受信任的程序。
- `unverified proc` 只受結構和執行期檢查，沒有行為正確性、終止性或完整資源證明。可用 `clc check compiler/compiler.cl` 查詢目前數量。程序參數或區域變數不得遮蔽函數、內建操作或緩衝區。寫入緩衝區時先驗證目的索引，再求右側值。

在 Windows 上，[增量工具](tools/build.py)會為使用 `arg` 的程式連結 [UTF-8 資源](bootstrap/utf8.rc)。以手動方式編譯 `emit-c` 產生的原始碼時，請一併連結這份資源，否則原生 `argv` 可能使用本機字碼頁。下例在專案目錄執行，假設已將輸出存成 `build/stream.c`。

```powershell
windres -I bootstrap bootstrap/utf8.rc -o build/utf8.o
gcc -std=c11 -Ibootstrap build/stream.c build/utf8.o -o build/stream.exe
```

### 副作用基準

```powershell
.\build\clc.exe effects examples/sequence.cl > build/sequence.effects.json
.\build\clc.exe context examples/sequence.cl main
.\build\clc.exe check examples/sequence.cl --require-effects build/sequence.effects.json
```

`effects` 匯出共享緩衝區、大小、函數豁免狀態和直接呼叫。有契約的定義依 `graph` 和 `source` 的拓撲順序排列，先列被呼叫者。共享緩衝區和豁免程序保留宣告順序。對豁免程序，它還列出參數及直接讀寫的緩衝區。編譯器在函數的 `uses` 清單中記錄每個緩衝區的讀寫，依緩衝區宣告順序輸出。`context` 只沿明列的依賴彙總可達程序的讀寫。對有契約的函數，`localCells` 和 `peakCells` 分別表示該函數作用域內同時配置的陣列元素上限和呼叫路徑上同時保留的保守上限，未包含原生堆疊上的其他開銷。調整宣告或依賴順序也可能使基準改變。

編譯器在排序時算出各函數的 `peakCells`。例如主函數保留 3 格，先後呼叫的兩個函數各自最多需要 11 和 16 格，主函數的上限就是 `3 + max(11, 16) = 19` 格。兩個函數若共用同一個子函數，排序只需處理它一次，每個呼叫者都會計入它的峰值。這項估算不含原生工具鏈配置的額外空間。

遇到 `effect-mismatch` 時，可用 `preview-effects` 另存候選內容，按名稱核對每筆讀寫、呼叫與豁免，再決定是否更新。編譯器不會自行覆蓋舊基準。

`context` 的 `reachableEffects` 沿明列的呼叫邊走訪，每個函數最多一次。它列出可能讀寫的緩衝區、可達的內建操作與豁免，包含遞迴。即使某分支在特定輸入下不會觸發，也會計入。這份清單不保證操作次數、順序、讀取的檔案名稱或內容。

若要評估單一入口，請查看 `context FILE FUNCTION` 的 `reachableEffects.exemptions`。`builtins` 按廣度優先走訪依賴時第一次遇到的順序列出，每個名稱只出現一次。`diagnose FILE` 的 `exemptions` 則包含全專案的豁免。即使某個入口沒有可達豁免，`--strict` 仍會拒絕專案中其他地方的豁免及允許多解的規格。

編譯器本身的 CMake 與增量建置均強制核對 [契約](compiler/contracts.json) 與 [副作用](compiler/effects.json)。修改後先將候選結果輸出到建置目錄，再審查新增的讀寫、呼叫與豁免，通過後才更新對應基準。只要任一項不符，即使命中快取也會拒絕輸出。獨立測試從 C 語法樹核對 `AT` 讀取、`CL_INDEX` 寫入以及實際呼叫。

### 程序暫存空間

編譯器在核對每個運算式的依賴時，一併計算同時需要保留的暫存值數量。函數呼叫保留先前求出的引數，緩衝區寫入保留目的索引，短路運算的分支則能重用空間。純函數 `peak` 的契約要求結果恰好是「先前峰值」與「已保留數量加上子運算需求」兩者中較大的一個。傳入整個緩衝區時直接使用其編號（1 到 512），不占暫存格。傳入巢狀呼叫的結果時，呼叫目標可達編號 1,024，結果占一格。每個程序最多可用 64 個位置，不需要暫存空間時省略陣列。產生 C 的過程會逐一檢查暫存索引。

這份契約涵蓋峰值合併規則。走訪順序、分支與索引存取另由自舉測試檢查。C 編譯器可以自行消除暫存陣列，實際堆疊用量取決於工具鏈和最佳化等級。

## 驗證範圍與成本

每次編譯均檢查整份檔案的結構。預設對所有有契約的函數和程序進行符號推導，增量模式只重做失效的證明。編譯期不枚舉輸入、不建立函數值表，也不會在證明失敗後退回暴力搜尋。只有 `run` 或生成的原生程式會對指定輸入執行。

```powershell
.\build\clc.exe check examples/linear.cl
.\build\clc.exe check examples/budget.cl
.\build\clc.exe check examples/square.cl
.\build\clc.exe check examples/adjacent.cl --strict
.\build\clc.exe check examples/cross_pairs.cl --strict
.\build\clc.exe check examples/wrong.cl
```

- `linear.cl` 驗證 `2 * (x + y) == 2 * x + 2 * y`。編譯器把每個輸入表示為下界加上區間寬度乘以位置變數，再比較兩邊的常數項及係數。各步運算都要能證明在 i32 範圍內。完整等式只需要一條符號路徑。
- [budget.cl](examples/budget.cl) 的 100 萬種輸入組合共用一條代數推導。
- [square.cl](examples/square.cl) 保留 `proof { split x at 0; }` 以便和舊版 C 參考編譯器交叉比對。自舉編譯器已能直接證明 `x*x` 非負，刪除切點仍通過。若契約只寫 `ensures result >= 0;`，會因答案不唯一被拒絕。
- [adjacent.cl](examples/adjacent.cl) 計算 `x*(x-1)`。兩個因子的差為 1，下界可直接收窄到 0。需要另外切分其他式子時仍可用 `proof { split x at 1; }`。
- `wrong.cl` 刻意寫錯，編譯器指出 `absolute(x=-2)`。若無法確定具體反例，診斷只表達證明尚未成立。

驗證器會依比較式的正、零、負分類分析分支。除了已驗證子函數的輸出範圍及形如 `result == expression` 的契約，還可沿用由 `&&` 結合、直接比較 `result` 與輸入式的大小關係。[guarantees.cl](examples/guarantees.cl) 中，`gap` 僅靠 `larger` 的兩個下界就能完成證明。`||` 內的個別條件和豁免後置條件不能單獨用作前提。呼叫端仍須證明輸入合法。一般乘法的區間估計可能失去變數間的關係。比較兩個乘積時，編譯器會另外查找可證明相等的因子。前置條件需要可證明的合法輸入。條件複雜時，即使程式正確也可能被拒絕。現有證明語法支援區間切分、斷言、迴圈不變量與遞減量，尚不支援任意定理或外部證明檔。

### 用整數倍數證明索引安全

[取出每對資料的第二項](examples/scaled_index.cl)接收 100 個元素和兩個非負整數。前提 `x+y < 50` 保證 `x+y` 至多為 49，所以 `2*x+2*y+1` 的索引落在 1 到 99。若將前提放寬成 `x+y <= 50`，索引可能為 101，編譯器會回報 `index-range data`。

```powershell
.\build\clc.exe check examples/scaled_index.cl --strict
```

編譯器只從第一個非零係數提出倍數，先核對前 4 個係數，再驗完其餘 12 個才換算常數項。若前提是目標式的整數倍，例如 `3*x+3*y < 50`，可反推 `x+y <= 16`。負倍數會反轉上下界方向。無法整除的等式不會被取整成另一個等式。這些推導都在編譯時完成。

### 分段驗證同一個實作

`fn` 和有契約的 `proc` 可以在最外層的最後一個敘述後指定一個切點。參數必須是整數純量。對宣告範圍 `L..H`，切點 `c` 必須滿足 `L < c <= H`。編譯器分別證明 `L..c-1` 和 `c..H`，兩段共用原本的路徑與步數上限。前置條件可以排除其中一整段，整個輸入範圍仍須至少有一組符合前置條件的輸入。

[分段證明索引安全](examples/split_index.cl)使用 `x*x + (4-x)*(4-x)` 讀取 21 格陣列。`x` 的範圍是 0 到 4，若把兩個平方的上界直接相加會得到 32。加入 `proof { split x at 2; }` 後，第一段可得上界 17，第二段可得上界 20，都在合法索引內。

```powershell
.\build\clc.exe check examples/split_index.cl --strict
.\build\clc.exe context examples/split_index.cl pick x --links
```

程式圖用 `"split":["x",2]` 保存切點，變數圖將它列為讀取 `x` 的證明位置。切點只影響驗證。修改切點後，增量模式會重驗該實作，仍可重用未變動的 C 本體。

### 兩個因子的和或差固定時

將六十億件物品分成兩組。若第一組有 `x` 件，另一組就有 `6000000000 - x` 件。從兩組各選一件，總共有多少種配對？

```codelang
intent CrossPairs<i64>(left: 0..6000000000) -> 0..9000000000000000000 {
    uses [];
    ensures result == left * (6000000000 - left);
}

fn crossPairs implements CrossPairs {
    let right [left] = 6000000000 - left;
    return [left,right] = right * left;
}
```

若分別取兩組的最大值再相乘，結果會超出 i64。但兩組總數固定，只有各分到三十億件時，配對數才會達到 9,000,000,000,000,000,000。編譯器在編譯時利用下列整數關係。

| 已證明的關係 | 可用的界限 |
|---|---|
| `a + b = s` | `a * b ≤ floor(s² / 4)` |
| `a - b = d` | `a * b ≥ -floor(d² / 4)` |

例如 `a+b=5` 時上界為 6，取 2 和 3 就能達到。若 `a-b=1`，下界為 0。這也說明了為什麼直接使用整數除法計算 `(5 / 2) * (5 / 2)` 會得出錯誤上界。

編譯器核對兩個因子的全部 16 個仿射係數，確認能逐項消去才採用這條規則。令 `m` 為固定和或差的絕對值，以 `(m / 2) * ((m + 1) / 2)` 取得界限，避免先算平方。超過 6,074,000,999 時放棄這項推導。若無法確認因子間的關係，仍按原有範圍規則檢查。乘積的另一端、每個中間值及最終宣告範圍都必須通過檢查。產生的程式直接執行原算式。

### 先確認剩餘容量再相加

[capacity.cl](examples/capacity.cl) 的 `totalUnits` 接受庫存量、入庫量和當次容量。前兩個值都可以大到 i64 的最大值，容量介於 0 和一百萬之間。

```text
requires incoming <= capacity-stored;
ensures result == stored+incoming && result <= capacity;
```

因為三個輸入都非負，`capacity-stored` 一定能用 i64 表示。編譯器將前提移項，證明 `incoming+stored` 介於零和本次的 `capacity` 之間。即使實作交換了兩個加數，仍可證明加法安全。若庫存是 999,995，容量是一百萬，入庫 5 件會剛好裝滿，入庫 6 件會在執行加法前被拒絕。

同樣的規則也適用於差值。例如 `b >= a-limit` 可以證明 `a-b <= limit`。改用另一個同範圍的變數當上限，必須另外證明兩者的關係。每個中間運算和另一側的界限也都要能通過驗證。

### 從和差反推輸入範圍

[withdrawal.cl](examples/withdrawal.cl) 以期初庫存和剩餘庫存計算實際出庫量。剩餘庫存最多一百萬件，申報出庫量為 1 到 100 件，期初庫存可以是任何非負 i64。

```text
requires remaining == opening-quantity;
ensures result == quantity && result == opening-remaining;
```

由前提可得 `opening = remaining+quantity`，所以期初庫存一定在 1 到 1,000,100 之間。編譯器先找出一組能通過原前提的輸入，再對所有合法輸入證明兩種出庫量相同。執行時只需檢查輸入與前提，函數本體做一次減法。

```powershell
.\build\clc.exe run examples/withdrawal.cl withdrawn 103 96 7 --strict
```

這組輸入會得到 `7`。若申報量改成 6，前提不成立。反推只會使用已檢查的算式，不會免除原算式的溢位檢查。比較條件過於複雜時，仍可能得到 `domain-unproved`。

### 從商與餘數建立合法輸入

[宣告紀錄](examples/declaration.cl) 將行號、類別和名稱編號存成一個整數。低 16 位是名稱編號，再往上 3 位是類別。區域變數的類別為 4。

```text
requires record % 65536 == key && record / 65536 % 8 == 4 &&
         record / 65536 / 8 == source;
ensures result == source;
```

取行號 1、名稱編號 1，得到 `(1 * 8 + 4) * 65536 + 1 = 786433`。編譯器會用實際輸入核對完整前提，再證明對所有符合前提的紀錄，解出的行號都等於 `source`。

```powershell
.\build\clc.exe run examples/declaration.cl localLine 786433 1 1 --strict
```

這組輸入回傳 `1`。若把名稱編號改為 2，入口會拒絕。除法向零截斷，非零餘數的正負跟被除數相同。編譯時只對能確定為單一非零值的除數做這項反推。巢狀除法會依除數的正負調整方向。例如 `x:1..4` 且 `x%2 == 0 && x/-2%2 == 0` 時，編譯器可以找到唯一的合法輸入 4。同一被除式搭配正負相反的固定除數時，驗證器會合併已知的商與餘數限制。例如 `x:0..100` 且 `x/-10 < 0 && x/10 == 2 && x%10 == 5` 時，三個條件任意排列都能找到 25。若除數有多種絕對值，或商與餘數彼此相依，即使有合法輸入，仍可能得到 `domain-unproved`。

### 用除法限制乘積

[bounded_product.cl](examples/bounded_product.cl) 讓 `amount` 和 `rate` 都能取完整的 64 位元有號整數，要求 `amount * rate` 落在正負一百萬之間。可以先除再比較，避免在檢查前就讓乘法溢位。

```text
requires rate == 0 ||
    rate > 0 && amount >= -1000000/rate && amount <= 1000000/rate ||
    rate < 0 && amount >= 1000000/rate && amount <= -1000000/rate;
```

負數乘法會反轉順序，零倍率直接得到零。驗證器核對除數與乘數是同一個值，並按除數的正負判斷上界或下界。整數除法向零截斷，將商乘回除數會往零靠近，偏差至多為除數絕對值減一。例如 `(-5 / 2) * 2` 等於 `-4`。嚴格比較下，另一個乘數與商至少差一，乘回除數後的差距一定大於餘數的絕對值。乘積的上下界仍需各自證明。

```powershell
.\build\clc.exe check examples/bounded_product.cl --strict
.\build\clc.exe run examples/bounded_product.cl boundedProduct 333333 -3 --strict
```

第二條指令輸出 `-999999`。把 `333333` 改成 `333334` 會違反前置條件。

### 限制整箱出貨的件數

[裝箱範例](examples/packed_units.cl) 允許把目標數量向下取到整箱，再視需要增加箱數。每箱裝 2 到 4 件，目標為 15 到 80 件，出貨上限為 100 件。

```text
requires boxes >= target/capacity && boxes <= 100/capacity;
```

每箱至多 4 件，向下取整最多損失 3 件。因此出貨量至少是 `15 - 3 = 12` 件。若把條件改成 `boxes > target/capacity`，就至少要裝 16 件。編譯器可以分別證明這兩個下界。

```powershell
.\build\clc.exe run examples/packed_units.cl packedUnits 3 4 15 --strict
```

這組輸入剛好裝 12 件。保留原條件，將回傳範圍從 `12..100` 改成 `13..100`，編譯器會拒絕產生程式。

### 比較兩個帶有相同倍率的數值

[scaled_order.cl](examples/scaled_order.cl) 的 `comesFirst` 規格只要求判斷 `first < second`。實作用 `first * scale + 7 < 7 + scale * second`。編譯器會先驗證乘法與加法都在整數範圍內，再移除兩邊的常數 7。當 `scale` 保證為正數時，兩個乘積的順序與原數值相同。

- 負倍率會反轉比較方向。若倍率可能為零，不能用兩個乘積判斷原數值的嚴格順序。`descending` 示範先保存乘積，再用 `scale < 0` 確認方向。
- 減法的共用運算元必須位於同一側。`k-x < k-y` 可以推出 `x > y`。整數除法與取餘數不適用此規則。
- 每次化簡只沿現有的運算元關係前進，要求兩個資料列編號的總和下降，並受既有的驗證步數限制。比較所用的推論只在編譯時執行。

```powershell
.\build\clc.exe check examples/scaled_order.cl --strict
.\build\clc.exe run examples/scaled_order.cl comesFirst 3 8 100 --strict
.\build\clc.exe run examples/scaled_order.cl descending 3 8 -10 --strict
.\build\clc.exe run examples/scaled_order.cl countdown 8 10 --strict
```

三次執行依序得到 `1`、`1`、`0`。最後一個迴圈以 `w * k` 作為遞減量。把 `k` 的下界改成零後，該遞減量可能始終為零，無法通過終止證明。

### 從三筆到八筆資料的最大值

[peaks.cl](examples/peaks.cl) 的 `peak` 接受三個涵蓋完整有號 64 位元範圍的整數。`peak` 先取得 `larger(x,y)`，再將它和 `z` 交給 `larger`。它的意圖只描述答案須滿足的條件。

```text
ensures result >= x && result >= y && result >= z &&
    (result == x || result == y || result == z);
```

若只保留第一行的三個下界，回傳最大的 64 位元整數也會符合條件。若只保留第二行，任選一筆都符合。兩項條件合起來才決定唯一的最大值。即使多筆並列，回傳值仍然唯一。

```powershell
.\build\clc.exe check examples/peaks.cl --strict
.\build\clc.exe run examples/peaks.cl peak -9223372036854775808 7 1 --strict
```

執行結果為 `7`。驗證器透過 `larger` 的公開契約傳遞下界。只檢查下界時，呼叫者可在一條符號路徑完成證明。需要判斷相等或不相等時，才會按需檢查回傳值等於哪個輸入。同一條路徑會沿用先前的選擇。產生的 C 程式執行兩次比較取大，執行時無須搜尋答案。

同一份範例的 `peakEight` 將八筆資料分成兩組，分別呼叫 `peakFour`，最後取兩組中的較大值。執行下列命令會得到 `9223372036854775807`。

```powershell
.\build\clc.exe run examples/peaks.cl peakEight -8 0 7 4 3 2 1 9223372036854775807 --strict
```

編譯器會檢查候選清單中的每一項是否都有同方向的下界或上界。以最大值為例，若兩個合格答案都來自同一份清單，而且都不小於清單中的每一項，兩個答案就必須相等。這項推論只處理唯一性。函數本體仍要證明結果符合全部條件。

可跨呼叫傳遞的候選清單含二到八條等式，例如 `result == a || b == result || result == c`。每一項必須直接比較回傳值與純量參數。各項可交換左右、改變順序或加上括號。若問的是「答案是否在這份清單裡」，只要呼叫端的清單包含子函數的全部候選，便可直接證明。若只問是否等於其中一項，驗證器會在需要時逐一考慮所有選擇。同一條路徑會保留呼叫當下的值。

呼叫端也可以用區域變數保留答案。假設 `saved` 是 `selected` 的副本，且兩者都沒有再賦值，則 `x == selected || saved == y` 可以證明答案屬於 `x` 或 `y`。驗證器會確認每條等式都有同一個值，並核對所有候選。若之後把 `saved` 改成別的值，就要依當下的綁定重新判斷。

不符合這個形式的條件、超過八項的清單或超出候選表容量時，編譯器仍會嘗試一般證明。它不會用不完整的清單代替原條件。

### 查找第一個相符位置

[lookup.cl](examples/lookup.cl) 在 12 個編號中查找 `key`。編號可以重複，契約要求回傳第一個相符位置，查無資料時回傳 `-1`。

```powershell
.\build\clc.exe check examples/lookup.cl --strict
.\build\clc.exe run examples/lookup.cl lookup 7 1 4 7 8 7 3 2 4 8 9 6 10 --strict
```

編號 7 在位置 2 和 4，結果為 `2`。驗證器只需處理 13 條路徑，涵蓋 12 個可能的第一個相符位置和全部未命中的情況。若把最後一個回傳位置改錯，即使上面的輸入仍得到 2，也無法通過編譯。

當程式只需判斷兩個值是否相等時，`==` 和 `!=` 在小於和大於時各自得到同一個答案。驗證器可以把這兩種情況合併成一條「不同」的路徑，保留這一對值，不從中推斷大小。若後來確定其中一個是 0，另一個的範圍是 0 到 1，就只剩下 1。

合併只用於兩邊都還有多個可能值、三種大小關係都未排除的比較。前提求值、需要大小或算術推導的函數、呼叫、動態索引、寫入和迴圈仍保留方向。每條路徑最多 32 個比較假設。彼此獨立的條件仍可能產生大量路徑，超過預算會拒絕編譯。

### 比較完整範圍的整數與線性算式

[fits.cl](examples/fits.cl) 判斷可用空間能否放下標頭和資料。實作先保存 `header + payload`，契約則以 `available >= payload + header` 描述結果。`available` 可以是任意有號 64 位元整數。驗證器會比對兩個和的常數項與每個輸入的係數，不必計算可能溢位的 `available - needed`。

```powershell
.\build\clc.exe run examples/fits.cl fits 64 60 4 --strict
.\build\clc.exe run examples/fits.cl fits 63 60 4 --strict
```

第一個例子剛好放得下，回傳 `1`。第二個例子少一格，回傳 `0`。即使事先知道 `available >= payload + header`，仍無法保證多加一格後也放得下。若已知的是嚴格大於，才可以用整數的性質推出多一格仍足夠。

### 用大小關係證明陣列索引安全

[ordered.cl](examples/ordered.cl) 的 `markByte` 只允許寫入封包中的一段資料。前置條件明列 `start <= index && index < stop && stop <= length`，編譯器沿著這些關係推出 `index < length`。把中間的 `<` 放寬為 `<=` 會容許 `index == stop == length`，編譯器因此拒絕存取。區間下界由參數的非負範圍保證。

```powershell
.\build\clc.exe check examples/ordered.cl --strict
.\build\clc.exe run examples/ordered.cl markByte 16 3 16 15 255 --strict
.\build\clc.exe run examples/ordered.cl ordered -9223372036854775808 0 9223372036854775807 --strict
```

兩次執行依序得到 `255` 和 `1`。第二個例子可以在整個有號 64 位元範圍上比較三個整數，無須計算可能溢位的兩端差值。

[congruence.cl](examples/congruence.cl) 的 `leftOver` 用實收量計算零散件數，契約用登記量描述答案。`requires received == recorded;` 讓編譯器能證明兩者除以同一個容量時餘數相同。只知道實收量不大於登記量就無法推得這個結論。

```powershell
.\build\clc.exe check examples/congruence.cl --strict
.\build\clc.exe run examples/congruence.cl leftOver 29 29 6 --strict
.\build\clc.exe run examples/congruence.cl averageCopies -4611686018427387904 -4611686018427387904 --strict
```

零散件數為 `5`。最後一個範例先把兩個相等的負數相加，得到最小的有號 64 位元整數，再除以二，結果為 `-4611686018427387904`。只要加數的下限再放寬一個單位，編譯器就會因為原來的加法可能溢位而拒絕程式。

每條符號路徑只使用已成立的前提。兩個同方向的不等式可沿共同的值傳遞，相等可以代換，方向相反的嚴格不等式無法決定兩端的順序。若比較的可行符號包含負、零、正三種，`==` 和 `!=` 都需要考慮中間的零。只比較區間兩端會漏掉這項情況。

整數區間共用一個端點時，驗證器可以沿相等關係證明非嚴格比較。[elapsed.cl](examples/elapsed.cl) 比對兩組時間戳記。當 `start == first`、`finish == last`、`first < 51` 和 `last > 49` 都成立時，起點至多是 50，終點至少是 50，因此 `finish-start` 不會為負。兩個時間都可以是 50，所以不能據此保證經過時間大於零。把下界放寬為 `last > 48`，就可能得到負數，編譯器會拒絕產生程式。

每條路徑有 32 個比較前提位置，需要展開的候選選擇各使用一個位置。原式與化簡式合計最多 64 條大小關係，另保留最多 32 條從呼叫契約取得的直接關係。額滿後，若剩下的資訊不足以完成證明，編譯器會拒絕。每次單向走訪時，同一條關係至多進入佇列一次。只查相等時，若兩個值無法直接判定相同，且起點不在任何有效等式的兩端，查詢就回報未知。未知仍不能用來證明兩值相異。一般的大小比較還可用區間界限推導關係。第一輪會順便核對另一端能否接上目前的關係。若值已固定為單一整數，即使識別碼不同，仍會保留反向搜尋。入口條件成立後，編譯器先合併同一個值的界限，再沿比較關係收窄上下界。即使推導得到候選值，也要在同一組實際輸入上重新計算完整前置條件。這些工作在編譯時進行，不建立額外磁碟索引。

| 限制 | 預設值 |
|---|---|
| 每個函數的符號路徑 | 1,024 |
| 每條路徑的比較假設 | 32 |
| 每條路徑保留的三至八項候選清單 | 32 組，兩項清單直接存入運算元欄位 |
| 每條路徑的大小關係 | 96 條，含最多 32 條來自呼叫契約的直接關係 |
| 每條路徑的算式記錄 | 96 筆。額外相等查詢的累計成本達 65,536 時停止新查詢，保留已取得的證明 |
| 每個程序的 `updates` 條數 | 16 |
| 每次進入可能寫回借入陣列的迴圈 | 一般單格更新最多 16 次迭代。AMD64 整段更新依長度做歸納驗證 |
| 每條路徑的陣列寫入紀錄、歸納迴圈版本 | 32,767 筆、8,191 次 |
| 每個函數的 `inputCells`、區域陣列同時配置量、每條路徑的獨立仿射變數 | 1,024 格、1,024 格、16 個變數。固定長度參數逐格計算，AMD64 動態參數各占一個入口位置，實際長度見契約 |
| 符號推導步數 | 預設每次建置 1,000,000 步。AMD64 可用 [分模組預算](#查詢驗證成本與設定預算) |
| 單次記憶體輸出擷取、執行期文字池 | 各 4 MiB |
| AMD64 執行檔大小 | 8 MiB，含檔頭、程式碼、常數和檔案對齊空間 |
| run 具體執行步數 | 1,000,000 |
| 原始檔合計或圖輸入大小 | AMD64 `clself` 預設 2 MiB，`--separate` 每份 2 MiB、模組合計 64 MiB。其他前端 1 MiB |
| 每份來源、清單或圖輸入的換行數 | 最多 1,048,576 個 LF，最後一行可達第 1,048,577 行 |
| 單輪來源檔、緩衝區數量 | AMD64 `clself` 最多 1,024 份來源，其他專案前端最多 64 份。緩衝區最多 512 個 |
| AMD64 模組宣告、單一模組直接依賴 | 1,024、63 |
| 專案依賴表 | 65,535 格，每個名稱占一格，每份清單另占一格作結尾，空清單也占一格。`--separate` 在模組間回收本體依賴 |
| 有契約的實作數量、每函數參數、資料流節點含回傳 | 1,024（AMD64 `--separate` 全案 4,096，每批含直接匯入 1,024）、8、32 |
| 函數與程序合計、每程序可見參數與區域名稱合計 | AMD64 `clself` 的一般專案、單檔與程式圖可混合最多 1,408 個實作，其中有契約的實作和 `unverified proc` 各最多 1,024 個。其他前端合計最多 1,024 個。AMD64 `--separate` 全案最多 4,096 個有契約的實作。每程序最多 64 個名稱 |
| 詞元表、運算式節點、運算式樹高度 | 1,048,576 格（每個來源檔的結尾各用一格）、131,071、64 |
| 程序陳述式、區塊巢狀深度、豁免程序的 C 呼叫深度 | 16,383（`--separate` 按模組計算）、48、384 |

單檔最多容納 1,048,575 個詞元，最後一格留給檔案結尾。括號本身不增加運算式樹高度，剖析時的遞迴深度上限另為 128。輸出原始碼時，前八層區塊每層縮排四格，之後每層再增加一格。

直譯器依函數及運算式編號記錄求值位置。引數都算完才進入下一個呼叫框，最多容納 1,024 層有契約的函數。每一層各有 64 個純量槽和 1,024 個陣列槽。呼叫框起點必須對齊 64 格，借入的定長儲存區來自尚未返回的上層呼叫框或獨立的入口引數區。`clref` 還可向呼叫端借用仍存活的堆積陣列。整陣與切片都不得跨越各自的儲存範圍。這與豁免程序的 C 呼叫深度計數分開。直譯器有獨立的 100 萬步執行預算。每次開始求值一個運算式節點用一步，從子節點返回時不重複計算，未走到的分支不計步。驗證通過的長迴圈仍可能超出這個預算。大型程式匯出的圖與文字若超出輸入上限，也可能無法重新讀取。

經 C 後端建置的程式需要足夠的執行緒堆疊。若每層同時保留 1,024 個 64 位元元素，1,024 層光是區域陣列就需 8 MiB。`tools/build.py` 在 Windows 以 GCC 連結時預留 16 MiB 堆疊。自行連結輸出或使用 OpenMP 時，請依 `effects` 的 `peakCells` 和工具鏈的額外開銷，為每個工作執行緒預留空間。

驗證只涵蓋宣告的有限域及本版語義。規格仍可能寫錯、過弱或與實作一起被修改。編譯器及 C 後端仍需信任，未實作機器碼等價性證明。共享緩衝區與檔案存取只在豁免程序中使用。尚未實作一般指標、跨函數動態所有權轉移或共享可變狀態的並行執行。

## 金融專案的離線驗收

[quote_age.cl](examples/offline/quote_age.cl) 只接收同一基準下的非負整數秒。報價時間在現在往前 60 秒之內時回傳 1，包含恰好 60 秒。未來或更舊的資料回傳 0。此輸出只表示時效。測試資料全為合成數字，沒有接入報價、帳戶或交易服務。

```powershell
.\build\clc.exe run examples/offline/quote_age.cl fresh 1000 940
.\build\clc.exe run examples/offline/quote_age.cl fresh 1000 939
```

預期依序得到 1、0。測試也涵蓋同秒、未來時間、i32 邊界及超出範圍的輸入。這些結果不足以證明能部署到真實金融系統。

## 原始碼

| 檔案 | 職責 |
|---|---|
| `compiler/compiler.cl` | 編譯器來源清單。`project.cl` 處理跨檔案輸入，`incremental.cl` 判定快取重用，`verify.cl` 負責符號推導 |
| `compiler/entry.cl`、`compiler/proof_pass.cl`、`compiler/views.cl` | 入口條件求解及重算、借用與陣列版本、寫入契約 |
| `compiler/numbers.cl`、`compiler/order.cl`、`compiler/projection.cl` | 嚴格驗證的數值運算、比較判定與界限收窄 |
| `compiler/affine.cl` | 證明器用來初始化符號值、登記座標及判斷索引相同的嚴格程序 |
| `compiler/transfers.cl`、`compiler/residuals.cl`、`compiler/extrema.cl` | 符號值複製、前提投影的殘差、整數和、差、乘積與餘數的界限及帶符號的整數係數 |
| `compiler/uniqueness.cl` | 等式消項、唯一性判定及可傳遞給呼叫者的結果 |
| `compiler/history.cl`、`compiler/loops.cl`、`compiler/frames.cl`、`compiler/interpreter_*.cl`、`compiler/logical_width.cl`、`compiler/bookkeeping.cl` | 陣列寫入紀錄、迴圈的可能寫入範圍、運算式建構、直譯器的呼叫與陣列長度、詞元、依賴佇列及快取成本 |
| `compiler/division.cl`、`compiler/radix.cl`、`compiler/addresses.cl` | 除法安全、整數編碼、運算元與陣列讀取紀錄、切片及位址檢查 |
| `compiler/wide.cl` | 整數運算端點、順序前提的傳遞及符號值走訪 |
| `bootstrap/seed.c`、`src/` | 可重建的 C 啟動版，以及獨立的舊版純函數編譯器 |
| `bootstrap/cl_runtime.h` | 程序使用的文字、輸入輸出、緩衝區與整數檢查 |
| `bootstrap/local_cache.h` | Windows 版編譯器的單檔快取讀寫、保護和替換 |
| `tools/prove_reference.py` | 核對交叉比對器的檔案長度、詞元讀取、名稱儲存、依賴清單、運算子優先序與引數個數、宣告容量、格式選擇、十進位整數、區間端點與交集、係數限制、仿射投影、算式樹的配置與比對、名稱查找、槽位選擇、兩層依賴排序、短路求值、除法與餘數、契約代入、輸入候選的二次核對、分割與重播、命令列引數、診斷與三種輸出的欄位順序。呼叫端前提列在 `bootstrap/native.json` |
| `tools/prove_capture.py`、`tools/prove_capture_cache.py` | 輸出容量、擁有權移交、超限串流及快取欄位檢查 |
| `tools/prove_cache_rows.py`、`tools/prove_cache_commit.py`、`tools/prove_cache_file.py` | 快取記錄的解析、排序、重排後的完整比對、提交與檔案替換 |
| `tools/prove_stream.py`、`tools/prove_strings.py` | 來源與契約檔讀取、數字、診斷、呼叫深度及跳脫字元檢查 |
| `compiler/macos/` | Codelang 的 ARM64 產碼、Darwin 執行期、Mach-O 連結及簽章 |
| `native/` | 獨立建置工具、AMD64 產碼、系統介面、連結與快取 |
| `tools/build.py` | 用 Python 獨立比對 AMD64 執行檔，或以 `--cc` 選用 C 後端與物件重用 |
| `tools/native.py`、`tools/amd64.py`、`tools/amd64_io.py`、`tools/amd64_cache.py` | 從已驗證的程式圖產生指令，處理原生增量編譯、連結及命令列輸入輸出 |
| `tools/amd64_procedures.py`、`tools/amd64_pool.py`、`tools/amd64_stream.py`、`tools/amd64_system.py` | 程序入口、契約呼叫檢查、文字表、輸出及系統介面 |
| `compiler/amd64.cl`、`tools/amd64_fields.py`、`tools/bootstrap_amd64.py` | 指令欄位契約、表格載入與原生重建 |
| `compiler/images.clproj`、`tools/amd64_images.py` | PE32+、ELF64 標頭契約與欄位計算 |
| `tools/pe64.py`、`tools/elf64.py` | Windows 匯入表與兩種執行檔的區段組裝 |
| `bootstrap/seed.json`、`tools/bootstrap_native.py` | 原生編譯器的文字種子、來源重驗與啟動 |
| `bootstrap/translate.cmake` | 執行指定世代的編譯器，成功後才替換 C 輸出 |
| `tests/compiler_rules.cmake`、`tests/native_rules.py`、`tests/reference.cmake` | 啟動版及子代的拒絕測試、C 防護變異測試和獨立交叉比對 |
| `tests/generated_graph.py`、`tools/translation.py` | 從 C 語法樹核對每個實作的參數、運算子、常數、分支、暫存與陣列讀寫。原生稽核工具可用時，更新種子前也會先核對 |
| `tests/check.cmake` | 純函數、契約、相依圖、反例與原生程式測試 |
| `tests/bootstrap.cmake` | 跨代比對、修改傳遞、程序安全檢查、離線合成資料驗收 |
| `compiler/module.cl`、`compiler/waves.cl` | C11 模組輸出及與原生查詢共用的資料流排程 |
| `compiler/trace.cl`、`tests/local_graph.py` | 單一變數、函數與全專案的宣告、讀寫、運算式及呼叫引數關係查詢，以及來源、程式圖與查詢結果的交叉比對 |
| `compiler/units.cl`、`compiler/machine/units.cl`、`compiler/unit_factors.cl`、`compiler/effects.cl` | 名義型別檢查、直接讀寫與可達副作用 |
| `compiler/flow.cl`、`compiler/views.cl`、`tests/flow.py` | 有契約程序的驗證與測試，包含迴圈、區域陣列、圖往返和 C 輸出 |
| `tests/incremental.py` | 比對全量與增量輸出、失效邊界、損壞復原與快取檔數量 |

