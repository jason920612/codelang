# 堆積陣列、浮點和向量的後端差異

同一份程式應保有相同的契約、逐道更新順序及拒絕條件。下表以 [Windows 和 Linux AMD64 自舉編譯器](../compiler/self.clproj)、[Apple Silicon 交叉編譯器](../compiler/macos.clproj)及 [Codelang 撰寫的參考前端](../compiler/compiler.cl)核對。參考前端的兩欄分別是 `clc emit-c` 和 `clc run`，不涵蓋早期獨立的 `src/` 子集。

| 輸入 | Windows / Linux AMD64 | macOS ARM64 | 參考版產生 C | 直譯器 |
| --- | --- | --- | --- | --- |
| [heap.cl](../examples/heap.cl) 的動態配置與釋放 | 已執行 | 讀取長度時拒絕 | 同左 | 同左 |
| [f64.cl](../examples/f64.cl) 的 binary64 | 已執行 | 讀取範圍時拒絕 | 同左 | 同左 |
| [vectors.cl](../examples/vectors.cl) 的混合浮點及整數向量 | 已執行 | 先拒絕浮點範圍 | 同左 | 同左 |
| [integer_lanes.cl](../examples/integer_lanes.cl) 的整數向量原始碼 | 已執行 | 拒絕切片賦值 | 同左 | 同左 |
| 上列整數向量及單獨的 `halve` 展開為程式圖 | 已執行 | 已交叉產生 Mach-O，尚待實機執行 | 兩平台產生 C，Linux 已執行 | 兩平台已執行 |

目前不支援的前端分別會報 `expected ]`、`expected ..` 或 `assignment v`。這些是解析失敗，並未證明程式有誤。後續仍需提供明確的功能診斷，並補齊直接讀取、驗證和執行。進度見 [#27](https://github.com/jason920612/codelang/issues/27)。

## 在其他後端執行整數向量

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
| `sh tests/backend_parity.sh portable ./clself` | 從 AMD64 產生整數程式圖，核對參考版讀回的圖、直譯結果和 C 輸出。刪除依賴、錯置契約或效果時必須拒絕。 |
| `sh tests/backend_parity.sh cross ./clself` | 在上述程式圖驗收外，使用現有交叉編譯器產生兩個 ARM64 Mach-O，核對格式和處理器標記。 |
| `sh tests/backend_parity.sh run ./clc` | 直接以直譯器執行原始語法，要求達到與 native 相同的標準。現階段會在整數切片賦值失敗。 |

如要另外執行輸出的 C，可在 `portable` 或 `cross` 指令末尾加上本機 C 編譯器路徑。未指定時不呼叫外部編譯器。反覆配置可核對迴圈行為，實際記憶體回收另見 [AMD64 堆積驗收](amd64_heap.sh)。
