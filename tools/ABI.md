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

目前匯出支援固定大小數值輸入與單一數值結果。拒絕事件入口、字串、動態借用、堆積配置及需要全域儲存的程式。尚不支援從 Codelang 內部載入外部函式庫。

## 驗收

Linux 可用 `sh tests/amd64_library.sh ./clself` 核對兩種平台的匯出表。若另有 C 編譯器，可用 `sh tests/amd64_library.sh ./clself clang` 編譯測試宿主，實際呼叫一般、含行號與分批建置的共享函式庫。Windows 可用 PowerShell 7 執行 `.\tests\amd64_library.ps1 .\clself.exe`。這些宿主僅用於互通性驗收。
