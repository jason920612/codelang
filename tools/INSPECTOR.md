# 場景清單、檢視區與屬性欄

Windows AMD64 使用 PowerShell 7、Windows Forms 和[繪圖示範](../stdlib/GPU.md)相同的 OpenGL 環境。從解壓後的根目錄啟動獨立程序。

```powershell
pwsh -NoProfile -File tools/Inspector.ps1 -Compiler .\clself.exe
pwsh -NoProfile -File tools/Inspector.ps1 -Compiler .\clself.exe -Smoke
```

左欄選擇兩個物件之一。檢視區顯示選取的模型，向左右拖動可旋轉。拖動分隔線可調整屬性欄寬度。編輯名稱或角度後按 Enter 套用，離開欄位會放棄未提交的草稿。名稱去除首尾空白後須占 1 至 96 個 UTF-8 位元組。輸入法選字期間的 Enter 交給輸入法處理，完成組字後再按 Enter 提交。角度限 −180 至 180 的整數，輸入錯誤時保持模型與原值。

## 查詢與無視窗重播

```sh
./clself events examples/inspector.clproj
./clself context examples/inspector.clproj inspector mode --links
./clself build examples/inspector_replay.clproj inspector --strict --separate -o edit
./edit 1 2 -35 42 8 8 6 1 90
# 1 1 2 90 42 8 8
sh tests/amd64_inspector.sh ./clself
```

[受檢步驟](../examples/inspector.cl)共用於[桌面專案](../examples/inspector.clproj)及[重播專案](../examples/inspector_replay.clproj)。六格狀態是選取物件、模式、兩個角度和兩個已提交名稱的位元組數。物件編號為 1、2，選取為 0 代表已關閉。模式 0 是無欄位焦點，1、2、3 為名稱、角度、檢視區，4、5 為組字和拖曳。重播輸出先列動作，再列下一次要傳入的六格狀態。

[桌面回呼](DesktopEvents.cs)以版本 2 的 `nextEditorEvent` 傳回三格，依序是事件編號、目標物件及值。動作 1 允許更新選取或發布編輯，0 只讀回模式與狀態，−1 停止派送。

| 編號 | 用途 | 值 |
| --- | --- | --- |
| 1 | 選取目標並結束原模式 | 忽略 |
| 2 | 變更焦點 | 0 至 3，重複取得相同焦點保留組字或擷取 |
| 3、4 | 開始或結束組字 | 忽略 |
| 5 | 提交名稱 | 編碼後位元組數 |
| 6 | 提交角度 | 整數度數 |
| 7、8 | 開始或結束滑鼠擷取 | 忽略 |
| 9 | 關閉 | 此後任何事件皆保持關閉 |
| 10 | 拖曳 | 換算後的絕對角度 |

## 責任與驗收

- Codelang 檢查事件與模式是否相符、目標物件、寫回、名稱長度、角度、關閉不變式和結果。程式另用受檢的 `gpuStep` 與 `gpuCamera` 來繪圖。[Linux 重播](../tests/amd64_inspector.sh)涵蓋切換、錯誤物件、重複焦點、組字中的提交、擷取、非法角度和關閉後的事件。
- [Windows 宿主](Inspector.cs)負責名稱字串、嚴格 UTF-8 編碼、整數解析、實際鍵盤焦點、[開始組字](https://learn.microsoft.com/en-us/windows/win32/intl/wm-ime-startcomposition)和[結束組字](https://learn.microsoft.com/en-us/windows/win32/intl/wm-ime-endcomposition)通知、擷取、縮放與渲染。只有受檢步驟回覆允許更新後，才將草稿同步到模型。關閉先停止派送，再釋放裝置與回呼。
- `-Smoke` 使用隱藏 Windows 控制項的焦點、擷取、分隔線、125% 縮放和 GPU 畫格。組字由合成開始及結束訊息配合中文草稿重播，提交鍵與指標動作也在控制項內重播。未操作系統輸入法候選窗或切換實體螢幕。
