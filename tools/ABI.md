# 從 C 或 C++ 呼叫 Codelang

Windows 和 Linux AMD64 的 `clself build --library` 直接產生可由宿主載入的函式庫。每個檔案匯出一個具名入口。該入口及專案必須通過嚴格驗證。編譯器自行產生機器碼與載入表，不呼叫外部組譯器或連結器。

```sh
./clself build examples/abi.clproj movePoint --library --separate -o point.so
./clself build examples/abi.clproj movePoint --library --separate --target windows-amd64 -o point.dll
./clself contracts examples/abi.clproj --separate
./clself records examples/abi.clproj --separate
./clself context examples/abi.clproj movePoint --links
```

Windows 可用 `.\clself.exe build examples/abi.clproj movePoint --library --separate -o point.dll`。兩個平台都能交叉建置。宿主以系統載入器取得同名符號，先確認載入和查找成功，維持函式庫已載入直到最後一次呼叫完成。卸載後不能重用先前取得的函數指標。

## 呼叫方式

使用 [codelang.h](codelang.h) 的 `cl_entry`。Windows 使用 x64 呼叫慣例，Linux 使用 System V AMD64 呼叫慣例。兩者都接受三個引數，分別是介面版本、總格數和陣列起點。

```c
#include "codelang.h"

int32_t example(cl_entry move) {
    cl_slot frame[6] = {
        {.real = -4}, {.real = 6}, {.real = -1}, {.real = 1},
        {.integer = 1}, {.integer = 0}
    };
    return move(CL_ABI_VERSION, 6, frame);
}
```

範例的 [Point 記錄](../examples/abi.clproj) 占前兩格。[movePoint](../examples/abi.cl) 將第二個點往第一個點移動一半。選擇 y 軸後，第 3、4 格會從 `(-1, 1)` 變成 `(-2.5, 3.5)`，第 6 格收到回傳值 `3.5`。上面 C 函數的回傳值為狀態碼。實際載入和查找可參閱 [C 宿主](../tests/amd64_library.c) 與 [Windows 宿主](../tests/amd64_library.ps1)。

| 索引 | 格式 | 內容 |
| --- | --- | --- |
| 0、1 | `real` | `p.x`、`p.y` |
| 2、3 | `real` | `target[0]`、`target[1]`，成功後寫回 |
| 4 | `integer` | `axis` |
| 5 | `real` | 回傳值 |

## 版本 1 的記憶體布局

- 宿主提供可讀寫、8 位元組對齊、連續的 `cl_slot` 陣列，全程保有所有權。格數為展開全部輸入後再加一格回傳值，零參數的入口也需一格。有效呼叫期間宿主須保持記憶體有效，並保證其他工作不存取它。函式不持有跨呼叫指標。
- 輸入按契約順序排列。記錄依欄位宣告順序展開，固定陣列的每個元素各占一格。數值的單位、欄位名稱及列舉順序由契約決定。請勿直接轉型宿主的結構，編譯器不採用宿主編譯器的填補規則。
- 整數使用有號 64 位元 `integer`。浮點使用 `double` 成員 `real`，包括精確拓寬的 `f32`。對於 `f32`，先將宿主的值轉為 `float` 再拓寬。不接受非有限數、超出範圍的值或無法精確表示為 `f32` 的輸入。
- 入口在私有堆疊副本上做檢查和計算，成功後寫回所有宣告為可修改的陣列及尾端的回傳值。浮點陣列整段寫回時會將負零正規化為正零。唯讀陣列及純量輸入不變。宿主的浮點控制與狀態暫存器會在返回時恢復。
- 請使用 `contracts` 核對輸入、前置條件、更新及結果，使用 `records` 核對欄位順序，並可用 `--require-contracts`、`--require-records` 和 `--require-effects` 鎖定審查過的版本。介面版本只識別呼叫規則，無法辨識同樣格數的不同語意。

## 呼叫結果

| 狀態 | 含義 |
| --- | --- |
| `CL_OK` 0 | 成功，最後一格可讀 |
| `CL_VERSION` 1 | 版本不符 |
| `CL_LENGTH` 2 | 格數不符 |
| `CL_FRAME` 3 | 空指標、未對齊或位址加法溢位 |
| `CL_RANGE` 4 | 數值越界、非有限或不符合浮點精度 |
| `CL_PRECONDITION` 5 | 前置條件不成立 |
| `CL_RUNTIME` 6 | 執行期檢查未通過 |

回傳非零時不寫回。宿主仍需提供實際足夠的有效儲存空間及執行緒堆疊。編譯器無法驗證宿主是否已釋放非空指標、是否照實提供格數或是否同時存取。平台載入器、宿主、機器碼呼叫邊界與實際指標存取仍在形式化證明範圍外。

目前匯出支援固定大小數值輸入與單一數值結果。拒絕事件入口、字串、動態借用、堆積配置及需要全域儲存的程式。

## 匯入一個具名的 C 回呼

[範例專案](../examples/foreign.clproj)把一次外部讀取接到 [weightedPoint](../examples/foreign.cl) 的最後一個參數。每次宿主呼叫入口，已驗證的程式都會收到剛讀取的兩個權重。外部提供者可以是既有 C 函式庫加上一層符合標頭的轉接函數。宿主負責找出正確的函式、設定提供者及管理載入期間。

```text
events weightedPoint(weights) reads [foreign(readWeights)] writes [result] invariant [p.x,p.y];
```

```sh
./clself events examples/foreign.clproj --separate > foreign.json
./clself contracts examples/foreign.clproj --separate
./clself context examples/foreign.clproj --links
./clself build examples/foreign.clproj weightedPoint --library --separate --require-events foreign.json -o weighted.so
```

Windows 在 PowerShell 執行 `.\clself.exe build examples/foreign.clproj weightedPoint --library --separate -o weighted.dll`。兩平台的 `events` 會列出輸入來源、符號、宿主信任、讀寫範圍、所有權、事件不變式、處理函數的副作用和契約。`contracts` 的 `provider` 也會記錄符號與回覆參數。整份專案的 `context --links` 在 `foreign` 列出所讀和所寫的處理函數綁定編號。範例中讀取 1 和 2，寫入 3。函數內的每一個使用位置可用 `context examples/foreign.clproj weightedPoint weights --links` 查詢。

### 版本 2 的呼叫順序

1. 使用 [C 標頭](codelang.h) 的 `cl_import_entry`，以 `CL_PROVIDER_VERSION`、格數、呼叫陣列和 `const cl_provider *` 呼叫匯出符號。按版本 1 的規則展開所有前置參數，略過最後一個由外部提供的參數，再加一格結果。範例的三格是 `p.x`、`p.y` 和結果。
2. 匯出入口先檢查格數、宿主輸入及事件不變式。這些條件只能引用外部讀取前就存在的資料。提供者必須使用版本 2，`active` 設為 1，`symbol` 是與宣告完全相符且以零結尾的名稱，`read` 是有效的 `cl_read` 函數指標。
3. 回呼取得唯讀的請求副本、請求格數、已清零的獨立回覆區和回覆容量。兩塊記憶體只在這次同步呼叫有效。回呼只能寫入回覆區內的資料。回傳型別為有號 64 位元整數，代表實際填滿的格數。負值代表失敗。最後一個參數可以是純量或固定長度數值陣列，不可由處理函數修改。
4. 只有回覆格數恰好等於容量、且每格符合宣告的數值格式和範圍時，才執行受檢函數。主機回傳失敗、短少或過量都會終止這次呼叫，保留原始呼叫陣列。成功時採用和版本 1 相同的寫回規則。

```c
/* consume and read_weights were resolved by the host. */
cl_provider source = {CL_PROVIDER_VERSION, 1, "readWeights", read_weights};
cl_slot frame[3] = {{.real = 4}, {.real = 8}, {.real = 0}};
int32_t status = consume(CL_PROVIDER_VERSION, 3, frame, &source);
```

[測試提供者](../tests/amd64_provider.c)回傳 `0.25` 和 `0.75` 時，範例得到 `4 × 0.25 + 8 × 0.75 = 7`。驗證對所有合格權重成立，不假設其總和為 1。

| 額外狀態 | 含義 |
| --- | --- |
| `CL_MISSING` 7 | 缺少提供者、名稱不符或缺少回呼 |
| `CL_INACTIVE` 8 | 提供者已停用 |
| `CL_REPLY_LENGTH` 9 | 非負的回覆格數與宣告長度不同 |
| `CL_EXTERNAL` 10 | 回呼回傳負值 |

回覆值錯誤仍回傳 `CL_RANGE`。宿主需保證載入期間、有效指標、真實符號與版本相符，並確保外部程式遵守唯讀、容量和借用約定。停用前先等待使用中的呼叫返回，將 `active` 設為 0 並清除指標，再卸載外部庫。停用後的提供者描述本身仍須有效，才能檢查狀態。外部實作沒有形式化證明，也沒有行程隔離。檢查回傳長度不能阻止不守約的原生程式預先越界寫入。

目前每個專案接受一個具名的同步讀取回呼，僅適用於 `--library`。不支援直接依路徑自動載入、任意 C 簽章或可變長度回覆。

## 驗收

Linux 可用 `sh tests/amd64_library.sh ./clself` 核對兩種平台的匯出表。若另有 C 編譯器，可用 `sh tests/amd64_library.sh ./clself clang` 編譯測試宿主，實際呼叫一般、含行號與分批建置的共享函式庫。Windows 可用 PowerShell 7 執行 `.\tests\amd64_library.ps1 .\clself.exe`。這些宿主僅用於互通性驗收。

Linux 可用 `sh tests/amd64_foreign.sh ./clself clang` 編譯[獨立的 C 宿主](../tests/amd64_foreign.c)和外部 C 函式庫，核對雙向呼叫、錯誤碼和失效狀態。省略 `clang` 時只核對建置、契約、事件與依賴。Windows 可用 PowerShell 7 執行 `.\tests\amd64_foreign.ps1 .\clself.exe` 驗收回呼。
