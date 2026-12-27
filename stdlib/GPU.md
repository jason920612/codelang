# 受檢的索引繪圖與 GPU 生命週期

[Vulkan、OpenGL 緩衝區與無裝置重播](TRANSFERS.md)支援 Windows、Linux AMD64 上的非同步複製與顯式讀寫依賴。同一條佇列可以執行以 Codelang 編寫的 [SPIR-V 運算著色器](COMPUTE.md)。Windows 上另可使用 [DirectX 12](COMPUTE.md#directx-12)，沿用相同的傳輸、派送和延遲釋放 API。各後端都能設定[緩衝區容量預算](TRANSFERS.md#緩衝區容量預算)，查詢目前用量、峰值和剩餘額度。

[動態網格與多畫格繪圖](SCENE.md)支援兩個 AMD64 平台的 Vulkan 和 OpenGL 4.3。Windows 另支援 [DirectX 12](SCENE.md#directx-12-繪圖)。兩個平台都能透過 [Metal](SCENE.md#metal-繪圖) 使用 Mac 的 GPU。可以建立和局部修改網格，使用貼圖、材質、相機與光照，在三個離屏目標之間輪替。以下的立方體範例另提供 Windows 互動視窗。

[Apple GPU 運算](METAL.md)使用相同的像素函數。AMD64 主機負責驗證與產生 Metal 原始碼，Mac 負責載入與執行。兩個 AMD64 平台也能用[共用佇列](METAL.md#從-amd64-使用同一套佇列)控制 Mac 上的緩衝區、運算、繪圖及延遲釋放。

## 相容性實測

表中「運算通過」代表 `luminance`、`swapRB` 和 `invertWord` 的兩輪結果共 6,292,632 筆和同源 CPU 計算完全一致，且尾端檢查通過。這些資料只涵蓋所列裝置及操作。

| 執行環境 | 裝置或驅動 | 後端 | 運算 | 百萬頂點繪圖 |
| --- | --- | --- | --- | --- |
| Windows AMD64 | NVIDIA RTX 4060 | Vulkan 1.4.341 | 通過 1.362 | 通過 1.362 |
| Windows AMD64 | NVIDIA RTX 4060，610.47 | OpenGL 4.6 | 通過 1.344 | 通過 1.343 |
| Linux AMD64，WSL | Mesa llvmpipe，LLVM 21.1.8，軟體 | Vulkan 1.4.335 | 通過 1.362 | 通過 1.362 |
| Linux AMD64，WSL | Mesa llvmpipe，26.0.8，軟體 | OpenGL 4.5 | 通過 1.342 | 通過 1.343 |
| macOS 27.2，ARM64 | Apple A18 Pro | Metal，Windows 和 Linux AMD64 呼叫 | 通過 1.347 | [通過 1.372](SCENE.md#metal-繪圖) |
| Windows 或 Linux AMD64 | AMD、Intel 實體 GPU | Vulkan、OpenGL | 未測 | 未測 |
| Linux AMD64 | NVIDIA 實體 GPU | Vulkan、OpenGL | 未測 | 未測 |
| Windows AMD64 | NVIDIA RTX 4060 | DirectX 12 | 通過 1.347 | 通過 1.371 |
| Windows AMD64 | Microsoft Basic Render Driver，軟體 | DirectX 12 | 通過 1.347 | 通過 1.371 |
| Windows AMD64 | AMD、Intel 實體 GPU | DirectX 12 | 未測 | 未測 |

[佇列選擇](TRANSFERS.md#選擇佇列數)以同一份核心和相依的複製檢查三種模式。[驗收](../tests/amd64_gpu_queues.ps1)在 Windows RTX 4060 的 Vulkan、DirectX 12 及 Microsoft 軟體 DirectX 12 選到雙佇列。兩個 AMD64 平台呼叫 Apple A18 Pro 的 Metal 也都選到雙佇列。Windows 與 Linux WSL 的 OpenGL、Linux WSL 的 Mesa 軟體 Vulkan 均採單佇列，改用 `-Parallel` 則拒絕。CPU 重播採雙佇列。另以測試版 Mac 宿主模擬第二條佇列建立失敗，確認回報單佇列後仍能完成運算和複製。

[雙佇列排程](TRANSFERS.md#雙佇列排程)的 1.347 驗收涵蓋 Windows 的 Vulkan、兩個 DirectX 12 裝置，以及從 Windows 和 Linux 操作的 Metal。各自通過全量運算、65 筆連續派送及[多讀者與覆寫](../tests/amd64_gpu_parallel.ps1)。Linux WSL 的軟體 Vulkan 在這次列舉中無法提供同族雙佇列，要求雙佇列時回報錯誤，單佇列仍通過傳輸。OpenGL 使用單佇列。尚未量測實體執行重疊程度。

[非同步上傳與讀回](TRANSFERS.md#非同步上傳與讀回)在 Windows 的 Vulkan、OpenGL、DirectX 12、Metal，以及 Linux WSL 的軟體 Vulkan、OpenGL 和同一台 Mac 的 Metal 均通過[快照與回收驗收](../tests/amd64_staging.ps1)。雙佇列另驗收 Windows 的 Vulkan、DirectX 12 和兩個平台的 Metal。

[Vulkan 與 OpenGL 運算](COMPUTE.md)使用同一份 SPIR-V。Windows 已在兩個 DirectX 12 裝置分別與 Vulkan 及 OpenGL 交叉核對局部編輯結果。[Metal 運算](METAL.md)由 AMD64 編譯器產生原始碼，再由 Mac 載入。兩個 AMD64 平台的五份 Metal、五份 HLSL 和五份 SPIR-V 產物逐位元組一致。使用同一個 `swapRB` 串接局部複製與再次派送，在 Windows 上用 Vulkan、OpenGL、DirectX 12 和 Mac 上的 Metal 逐位元組比對，結果一致。Linux WSL 使用 Mesa 軟體 Vulkan、OpenGL 及同一台 Mac 的 Metal，結果也一致。新加入的[綠幕去背](COMPUTE.md#逐像素條件選值)在 Windows、Linux WSL 和 Mac 上各自比對同源 CPU 結果。表中其餘數據沿用實際執行版本。CPU 重播另見[資源與傳輸](TRANSFERS.md)。[場景量測](SCENE.md#百萬頂點量測)列出每秒畫格、容量及傳輸時間。其餘平台與硬體組合均未驗收。

## Windows 立方體範例

[GPU 專案](gpu.clproj)另提供索引繪圖和相機兩個嚴格入口。Windows AMD64 的[選用示範](../tools/Gpu.ps1)需要 PowerShell 7、Windows Forms 和支援 GLSL 3.30、頂點陣列物件及離屏緩衝區的桌面 OpenGL 驅動。執行第一行可觀看旋轉，Esc 關閉。第二行建立真實隱藏視窗，驗收後寫出一張新 PNG。路徑已存在時拒絕覆寫。只帶 `-Png` 可單獨產生離屏影像。

```powershell
pwsh -NoProfile -File tools/Gpu.ps1 -Compiler .\clself.exe
pwsh -NoProfile -File tools/Gpu.ps1 -Compiler .\clself.exe -Smoke -Png cube.png
```

兩個 AMD64 平台均可建置與查詢。Linux 端可在無螢幕、無 GPU 的環境驗收契約。此版本的 WGL 宿主只在 Windows 提供。

```sh
./clself context stdlib/gpu.clproj gpuStep vertex --links
./clself effects stdlib/gpu.clproj
./clself contracts stdlib/gpu.clproj --separate
./clself enums stdlib/gpu.clproj
./clself build stdlib/gpu.clproj gpuStep --library --separate -o step.so
./clself build stdlib/gpu.clproj gpuCamera --library --separate -o camera.so
sh tests/amd64_gpu.sh ./clself
```

## 介面

[資源規則](gpu.cl)以一個裝置、一組網格和一對同尺寸的顏色及深度緩衝區為單位。每組使用獨立的狀態。以[版本 1](../tools/ABI.md)呼叫時，`gpuStep` 接受 14 個整數格。只有狀態碼為零才允許執行對應操作，拒絕時保持原狀。

| 格 | 資料 | 存取 |
| --- | --- | --- |
| 0 | 階段，初始 Empty | 讀寫 |
| 1、2 | 上次配置的寬與高，初始為零 | 讀寫 |
| 3 | 操作編號 | 讀 |
| 4、5 | 頂點總位元組、步距 | 讀 |
| 6 至 8 | 索引總位元組、本次繪製的索引數、其中最大索引 | 讀 |
| 9、10 | 相機矩陣與材質各自的位元組數 | 讀 |
| 11、12 | 請求寬、高，各 0 至 4096 | 讀 |
| 13 | 操作後的階段 | 寫 |

| 操作 | 允許的原階段 | 下一階段與行為 |
| --- | --- | --- |
| 0 Upload | 0 Empty、1 Idle | 1 Idle，檢查布局後才上傳頂點與索引 |
| 1 Resize | 1 Idle | 1 Idle，替換成對的顏色與深度目標，任一邊為零即暫停 |
| 2 Draw | 1 Idle | 2 Busy，尺寸須相符且非零，讀網格、相機、材質，寫顏色與深度 |
| 3 Finish | 2 Busy | 1 Idle，只能在驅動確認完成後送出 |
| 4 Lose | 除 4 Closed | 3 Lost，清除尺寸，停止所有繪製，捨棄失效裝置 |
| 5 Close | 除 2 Busy | 4 Closed，清除尺寸且不可重用 |

Upload 和 Draw 要求頂點為六個連續 binary32 值，前三個是位置，後三個是顏色。索引是從偏移零開始的非空 uint32 三角形串列。檢查最大索引指向完整的 24 位元組頂點、三角形數目完整、索引讀取範圍以及 64 和 12 位元組的 uniform 大小。應用須從真實資料取得最大索引，跨呼叫保持資料一致。

[相機](gpu_camera.cl)使用 23 格。前六格依序為水平與垂直投影比例、水平角的餘弦與正弦、俯仰角的餘弦與正弦。接著十六格以欄優先順序寫回矩陣，最後一格為整數零。前 22 格用 binary64。受檢算式指定透視投影與旋轉的乘積，宿主負責三角函數及最後轉成 binary32。

## 驗收與信任範圍

- 編譯器檢查上述數值條件、狀態轉移、矩陣算式及寫回。查詢反映 Codelang 參數的讀寫。GPU 物件與驅動呼叫不會自動出現在語言的依賴圖中。
- [Windows 宿主](../tools/Gpu.cs)使用單一執行緒與私有 WGL 內容，固定 24 個頂點、36 個索引、RGBA8 和 DEPTH24_STENCIL8。顯示前將離屏結果複製到視窗，讀回時使用 BGRA8。每次送出都用 [glFinish](https://github.com/KhronosGroup/OpenGL-Refpages/blob/main/gl4/glFinish.xml) 等待完成，不重疊多個畫格。實際記憶體、編譯及連結著色器、驅動完成訊號和像素正確性都依賴外部實作。
- 建立失敗時會解除綁定並銷毀未共享的內容，連同已建立的資源一起釋放。繪製或配置出錯時整組失效。檢查作用中的內容、GL 錯誤、呈現結果，以及驅動有提供時的[重設狀態](https://github.com/KhronosGroup/OpenGL-Refpages/blob/main/gl4/glGetGraphicsResetStatus.xml)。實際重設是否能被通知取決於平台。標記失效後須先呼叫 `Dispose()` 釋放舊內容，再建立新內容。
- `-Smoke` 故意使片段著色器編譯失敗，接著在同一視窗重新建立裝置。先畫近面再畫遠面，核對中心仍為青綠色，旋轉半圈後改為紅色。再核對零尺寸、恢復尺寸、呈現、模擬失效、停止繪製與重複釋放。未觸發硬體重設。
