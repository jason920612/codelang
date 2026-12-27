# 視窗事件與相機

Windows AMD64 的[選用宿主](Window.ps1)使用 PowerShell 7、.NET Windows Forms 與 GDI+。在解壓目錄執行下列指令，拖曳線框立方體或按住左右方向鍵。Esc 或關閉按鈕會停止計時器並關閉視窗。

```powershell
pwsh -NoProfile -File tools/Window.ps1 -Compiler .\clself.exe
pwsh -NoProfile -File tools/Window.ps1 -Compiler .\clself.exe -Smoke
```

宿主用目前的編譯器建立暫存 DLL，釋放後移除。只有視窗示範用到 .NET 和 PowerShell。兩個 AMD64 平台皆能獨立建置[事件入口](../examples/window.clproj)並接上自己的[版本 2 宿主](ABI.md)。標準輸入事件的使用方式不變。

```sh
./clself events examples/window.clproj
./clself context examples/window.clproj --links
./clself build examples/window.clproj windowStep --library --strict --separate -o viewport.so
./clself build examples/window_replay.clproj windowStep --strict --separate -o replay
./replay 800 600 2 0 0 0 6 -12 20
# 1 800 600 2 0 -3000 5000
sh tests/amd64_window.sh ./clself
```

## 同一個處理函數的兩種輸入

[windowStep](../examples/window.cl) 每一步接收六格狀態，依序為寬、高、模式、按鍵方向、水平角和俯仰角。模式 0 表示失焦、1 表示可操作、2 表示拖曳、3 表示已關閉。角度用千分之一度表示。初始模式和按鍵皆為零。重播入口最後三個引數是事件，輸出先列動作，再列六格新狀態。下一步沿用新狀態。

視窗入口的七格整數框架則是六格狀態加上末格動作。同步回呼 `nextWindowEvent` 借用前六格，回傳三格整數 `kind, a, b`。每格範圍為 −65535 到 65535。動作 1 要求重繪、0 無須重繪、−1 停止。每次派送須先核對入口狀態碼為零，然後才讀回動作。

| kind | 事件 | a、b |
| --- | --- | --- |
| 1 | 改變尺寸，結束拖曳 | 非負寬、高，最小化送兩個零 |
| 2、3 | 取得或失去焦點 | 失焦清除按鍵與拖曳 |
| 4、5 | 滑鼠按下或釋放 | 失去擷取也送 5 |
| 6 | 拖曳 | 水平、垂直位移，每像素四分之一度 |
| 7、8 | 鍵按下或放開 | 7 使用 a 的正負決定方向，8 清除方向 |
| 9 | 單調計時 | a 為經過的毫秒，每步最多計入 100 毫秒，每秒 60 度 |
| 10、11 | 重繪或關閉 | 關閉後所有事件均回傳 −1 並保持狀態 |

角度達到水平 ±180 度、俯仰 ±85 度時停止。尺寸任一為零時不驅動相機或重繪。按鍵只保留最近的方向。宿主在釋放目前方向的按鍵時送 8。重繪處理不再排入新的重繪。

## 保證與限制

- 嚴格建置核對明列的依賴、狀態範圍、每格寫回及動作。跨事件條件要求失焦或關閉時方向為零。外部回覆會先經過格數和範圍檢查。
- 宿主負責視窗與滑鼠擷取、事件順序、尺寸及位移換算、單調時鐘、繪圖和釋放。回呼、時鐘是否真實、原生指標有效性、機器碼和 Windows API 均在相機證明之外。
- [無視窗驗收](../tests/amd64_window.sh)核對每步輸出及違反不變式的拒絕行為。`-Smoke` 在 Windows 建立隱藏的真實視窗，使用訊息佇列、計時器、尺寸變更、點陣圖重繪與關閉。焦點與拖曳使用合成事件，按鍵直接觸發視窗處理函數。實體鍵鼠操作及畫面觀感仍須互動驗收。
