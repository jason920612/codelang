# 在 Apple GPU 執行 Codelang 整數運算與網格繪圖

Windows 和 Linux AMD64 的 `clself` 可從[相同的整數函數](../examples/compute.cl)產生 Metal Shading Language 原始碼。用 `metal-compute` 時強制驗證契約、依賴及[整數子集](COMPUTE.md#語言及介面限制)。編譯器直接輸出文字，不需要 Apple SDK。載入和執行時由 Mac 的 Metal 驅動編譯。這個目標不產生 `.metallib` 或 Apple GPU 機器碼。Mac ARM64 版 `clself` 尚無這個選項。

## 產生與執行

在 AMD64 主機執行下列指令。Windows 在 `clself` 後加上 `.exe`。輸出須為新路徑。

```sh
./clself build examples/compute.cl luminance --target metal-compute -o luminance.metal
```

將生成的檔案和[選用宿主](../tools/MetalHost.swift)放在 Mac 的同一個資料夾。在有 Swift 和 Metal 的 macOS 上執行下列指令。只載入可信任的產物。宿主不會重新驗證任意傳入的 Metal 原始碼。

```sh
printf '\377\000\000\000' > red.bin
swift MetalHost.swift luminance.metal red.bin gray.bin
od -An -tu4 gray.bin
```

輸出為 `76`。輸入與輸出均為無標頭、小端序無號 32 位元陣列。宿主只接受 1 至 4,194,240 個完整元素，使用預設裝置，拒絕覆寫既有檔案。每次派送一個核心，等待指令完成才取回資料。可把 `luminance` 換成 `swapRB`、`invertWord`、可使用不同網格寬度的 [`gridCell`](COMPUTE.md#每筆資料使用不同的除數) 或綠幕去背的 [`chromaKey`](COMPUTE.md#逐像素條件選值)。

## 從 AMD64 使用同一套佇列

在可信任的 Mac 準備本版 [MetalHost.swift](../tools/MetalHost.swift)。以具備 Swift、Metal 和統一記憶體的 Mac 為例，可以在個人目錄將它建成一個可重用的程式。以下指令假設 `MetalHost.swift` 已放在該目錄，並使用新的輸出名稱。

```sh
swiftc -O MetalHost.swift -o metal-host
```

在 Windows 或 Linux AMD64 用 PowerShell 7.4 以上執行。下例使用已設定好主機身分與公鑰登入的 SSH 別名 `my-mac`。換成自己的別名。Linux 把執行檔改為 `./clself`。

```powershell
$mac = @('ssh', '-T', '-o', 'BatchMode=yes', '-o', 'StrictHostKeyChecking=yes',
         'my-mac', './metal-host --queue')
./tools/Buffers.ps1 -List -Backend Metal -MetalCommand $mac
./tools/Buffers.ps1 -Compiler ./clself.exe -Source examples/compute.cl -Kernel luminance `
    -Backend Metal -MetalCommand $mac -Device 0 -Run {
        param($q)
        $source = $q.Create(8,'Storage')
        $result = $q.Create(8,'Storage')
        $q.Upload($source,0,[byte[]](255,0,0,0,0,255,0,0))
        $ticket = $q.Dispatch($source,0,$result,0,2)
        $q.Retire($source)
        $null = $q.Wait($ticket)
        $bytes = $q.Read($result,0,8)
        [BitConverter]::ToUInt32($bytes,0),[BitConverter]::ToUInt32($bytes,4) -join ','
    }
```

輸出為 `76,149`。裝置編號依 Mac 上[此次列舉](https://developer.apple.com/documentation/metal/mtlcopyalldevices%28%29)為準。選不到編號或裝置缺少統一記憶體時會拒絕。清單列出單一緩衝區上限和建議工作集大小。佇列另將每個緩衝區限制在 2,147,483,647 位元組內。

`-MetalCommand` 是使用者指定的可執行檔與引數陣列。只用可信任的命令、核心與對端。每個 `-Run` 區塊啟動一個子程序，透過標準輸入及輸出交換二進位資料。標準輸出必須保留給協定。這條連線會傳送產生的 Metal 原始碼、命令和上傳的內容。遠端沒有常駐服務，也不需要專案原始碼或私鑰。宿主不會替呼叫者選擇主機。每次請求的回應期限為兩分鐘。中斷時請重新建立佇列，切勿假設尚未收到回應的工作已完成。

### 佇列如何檢查操作

- AMD64 執行 [gpuAllocate、gpuHost、gpuTransfer 和 gpuDispatch](gpu_access.cl) 的受檢實作，沿用[共用規則](TRANSFERS.md#顯式依賴與同步)。每次確認兩邊的讀寫前序和範圍後，[gpuMetalPlan](gpu_metal.cl) 再選擇操作並產生四個傳輸參數。傳回提交序號代表 Mac 已提交命令，完成進度另由 `Poll` 或 `Wait` 更新。
- macOS 的[原生緩衝區複製](https://developer.apple.com/documentation/metal/mtlblitcommandencoder/copy%28from%3Asourceoffset%3Ato%3Adestinationoffset%3Asize%3A%29)需要來源偏移、目的偏移與長度都為四的倍數。契約對齊時選擇原生複製。其餘範圍用逐位元組的運算核心，每組 64 個執行緒，最多 65,535 組，較長範圍按整個網格的寬度跨步。核心在首次使用時建立，之後重用。
- [AMD64 宿主](../tools/Metal.cs)檢查回應的協定標記、請求編號及長度。Mac 端檢查配置和已初始化前綴、兩個角色、依賴種類、群組數和提交序號。預設採用一條命令佇列，每次複製或運算送出一份[保留資源參照的命令緩衝區](https://developer.apple.com/documentation/metal/mtlcommandqueue/makecommandbuffer%28%29)。只有連續確認成功的區段能推進完成序號。中間發生錯誤時不會跳過那筆。
- 加上 `-Parallel` 時，AMD64 宿主在選定裝置後、首次配置前送出操作 12。Mac 建立第二條命令佇列與兩個 [MTLEvent](https://developer.apple.com/documentation/metal/mtlevent) 後才確認。舊宿主不支援這個操作，請同步更新。啟用後，操作 7 到 9 的 48 位元組標頭再附加一個 32 位元小端序等待序號。Mac 按實際資源歷史重算並核對[跨佇列等待](TRANSFERS.md#雙佇列排程)，在命令編碼前加入等待，在編碼完成後送出本佇列的進度訊號。
- `-PreferParallel` 改用操作 13。Mac 以一個小端序的 32 位元整數回報採用的佇列數。若第二條佇列或任一事件無法建立，保留原佇列並回傳 1。回傳 2 才會加上等待序號。舊版宿主不認得操作 13 時會報錯，請重建 Mac 宿主。
- `Upload`、`Read` 會同步傳輸。可以在兩者之間多次 `Copy` 或 `Dispatch`，把中間結果留在 Mac 上。`Retire` 將緩衝區標為不可再用，完成後才送出釋放。正常關閉先排空佇列。網格繪圖和複製共用一組提交與完成序號。
- [非同步上傳與讀回](TRANSFERS.md#非同步上傳與讀回)使用 Mac 上的獨立暫存緩衝區。`UploadAsync` 先同步傳送輸入，接著排入 GPU 複製。`ReadAsync` 只排入快照複製，直到 `Receive` 才同步傳回內容。放棄請求可避免傳回資料。

### 網格繪圖協定

先按上文重建 Mac 宿主，在同一個 PowerShell 工作階段以 `-Backend Metal -MetalCommand $mac` 執行[陶器場景](SCENE.md#metal-繪圖)。Mac 上的網格、貼圖和畫格在整段 `-Run` 期間可以重用。每次 `Draw` 等到 Mac 確認已提交就返回。讀回畫格前須先確認該序號完成。

- 操作 14 開啟專用的單佇列繪圖模式，建立固定管線和深度測試。舊宿主不認得此操作，請同步更新。操作 15 建立貼圖或成對的顏色與深度附件。操作 16 傳入緊密排列的 RGBA8 矩形，第一次須覆蓋整張貼圖。操作 17 只傳回顏色。操作 4 釋放已完成的資源。
- 操作 18 按 [gpuMetalSampler](gpu_metal.cl) 的編號建立不可變取樣器。Mac 將傳輸值轉換成平台設定，每條佇列至多保留 18 組，結束時一併釋放。
- 操作 19 送出畫格編號、模型數、本次序號與畫格的上次使用序號。資料先放 64 位元組的相機矩陣，每個模型接著佔 48 位元組，包含頂點、索引、貼圖及取樣器的四個編號，位置與縮放，還有補齊到四個浮點數的 RGB 色彩。[gpuMetalDraw](gpu_metal.cl) 證明每筆起點與總長度，單次允許 1 至 1,000,000 個模型。實際可繪製數量仍受裝置資源限制。
- Mac 再檢查影像用途、初始化、前序與完成狀態，以及網格的角色、長度與最大索引。修改索引後第一次繪製會重新計算最大值，之後重用。網格只允許 CPU 寫入。宿主資料打包、裝置資源對應、內嵌的 Metal 著色器及實際同步仍需信任。

### 共用介面驗收

```powershell
./tests/amd64_transfers.ps1 -Compiler ./clself.exe -Backend Metal -MetalCommand $mac
./tests/amd64_gpu_parallel.ps1 -Compiler ./clself.exe -Backend Metal -MetalCommand $mac
./tests/amd64_staging.ps1 -Compiler ./clself.exe -Backend Metal -MetalCommand $mac -Parallel
./tests/amd64_compute.ps1 -Compiler ./clself.exe -Backend Metal -MetalCommand $mac
./tests/amd64_compute_calls.ps1 -Compiler ./clself.exe -Backend Metal -MetalCommand $mac
./tests/amd64_gpu_backends.ps1 -Compiler ./clself.exe -MetalCommand $mac -DirectXDevice 0
./tools/TransferGrid.ps1 -Compiler ./clself.exe -Backend Metal -MetalCommand $mac
```

跨後端驗收需要 Vulkan 和 OpenGL。Linux 省略 `-DirectXDevice 0`。此項驗收會將局部修改和兩次運算的結果逐位元組比對。另以 `toneMap` 比對[巢狀函數呼叫](COMPUTE.md#共用純函數)的 450 個像素。傳輸驗收另含偏移 3 至偏移 5 的 4,194,305 位元組複製，比單輪網格可處理的資料多 65 位元組。運算驗收另含連續 65 次派送，兩個配置分別比有效範圍多一及三個位元組。詳見[相容性表](GPU.md#相容性實測)及[含網路的往返時間](TRANSFERS.md#驗收與限制)。

## 緩衝區與同步

入口為 `codelang_compute`。綁定 0 是唯讀的 `uint` 陣列，綁定 1 是相異的寫入陣列，兩者偏移均為零。綁定 2 傳入 16 位元組的 `uint4`，依序為有效元素數、來源容量和目的容量（均為位元組）、保留值零。宿主從兩個 `MTLBuffer.length` 取得容量，每次交換讀寫角色後重新綁定。工作群組為 `64 × 1 × 1`，群組數為 `(lanes+63)/64` 的整數商。每個執行緒先檢查元素數及兩個容量，再按相同索引讀寫。

[兩次派送的契約](gpu_sequence.cl)以兩個相異配置模擬上傳、A 到 B、B 到 A、讀回。第二次必須等第一次寫入 B 及讀取 A 的序號。讀回須有第二次派送完成的證據。第一輪結果留在 B，第二輪在 A。驗收以 `gpuPair` 取得群組數並在宿主重現這個順序。傳入契約的完成序號是模型假設，實際完成由宿主等待並檢查指令狀態。採用 Metal 的[循序派送](https://developer.apple.com/documentation/metal/mtlcommandbuffer/makecomputecommandencoder%28%29)與[資源相依追蹤](https://developer.apple.com/documentation/metal/mtlhazardtrackingmode/tracked)，兩次派送之間不做 CPU 等待。

## 離線驗收資料

在 Windows 或 Linux AMD64 上使用 PowerShell 7.4 以上和新的輸出資料夾。這一步建立一份可傳送的驗收資料，包含來源快照、群組數、輸入、五份 Metal 原始碼及同源 AMD64 CPU 的兩輪結果。若舊資料夾缺少 `chromaKey`，請用以下指令重新產生，讓 `--verify` 能核對所有五個核心。完成後可刪除整個驗收資料夾。一般編譯不會產生這批資料。

```powershell
pwsh -File tests/amd64_metal.ps1 -Compiler ./clself.exe -Output cases
```

Linux 改用 `./clself`。把 `cases` 和 `tools/MetalHost.swift` 送至 Mac，保留相對路徑。

```sh
swift tools/MetalHost.swift --verify cases
```

[產生器](../tests/amd64_metal.ps1)和宿主逐一比對 1、63、64、65、1,048,579 個元素的兩輪結果，並檢查兩邊各 256 位元組的尾端未被改寫。輸入包含零、純紅綠藍、全一、最高位元及固定種子的隨機資料。[各平台結果](GPU.md#相容性實測)分開列出硬體及軟體環境。

[形式化驗證](../AUDIT.md)涵蓋選定函數的契約、指定範圍內的整數運算判定、拼出識別字與敘述的規則、派送模型的讀寫前序和範圍。編譯器走訪與輸出、外部宿主、容量及序號的真實性、驅動和裝置仍須信任。佇列契約另覆蓋三種操作的選擇、參數及容量限制。連線協定、逐位元組複製核心、實際命令提交和資源釋放仍須信任。
