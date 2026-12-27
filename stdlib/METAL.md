# 在 Apple GPU 執行 Codelang 整數運算

Windows 和 Linux AMD64 的 `clself` 可從[相同的像素函數](../examples/compute.cl)產生 Metal Shading Language 原始碼。用 `metal-compute` 時強制驗證契約、依賴及[整數子集](COMPUTE.md#語言及介面限制)。編譯器直接輸出文字，不需要 Apple SDK。載入和執行時由 Mac 的 Metal 驅動編譯。這個目標不產生 `.metallib` 或 Apple GPU 機器碼。Mac ARM64 版 `clself` 尚無這個選項。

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

輸出為 `76`。輸入與輸出均為無標頭、小端序無號 32 位元陣列。宿主只接受 1 至 4,194,240 個完整元素，使用預設裝置，拒絕覆寫既有檔案。每次派送一個核心，等待指令完成才取回資料。可把 `luminance` 換成 `swapRB` 或 `invertWord`。

## 緩衝區與同步

入口為 `codelang_compute`。綁定 0 是唯讀的 `uint` 陣列，綁定 1 是相異的寫入陣列，兩者偏移均為零。綁定 2 傳入 16 位元組的 `uint4`，依序為有效元素數、來源容量和目的容量（均為位元組）、保留值零。宿主從兩個 `MTLBuffer.length` 取得容量，每次交換讀寫角色後重新綁定。工作群組為 `64 × 1 × 1`，群組數為 `(lanes+63)/64` 的整數商。每個執行緒先檢查元素數及兩個容量，再按相同索引讀寫。

[兩次派送的契約](gpu_sequence.cl)以兩個相異配置模擬上傳、A 到 B、B 到 A、讀回。第二次必須等第一次寫入 B 及讀取 A 的序號。讀回須有第二次派送完成的證據。第一輪結果留在 B，第二輪在 A。驗收以 `gpuPair` 取得群組數並在宿主重現這個順序。傳入契約的完成序號是模型假設，實際完成由宿主等待並檢查指令狀態。採用 Metal 的[循序派送](https://developer.apple.com/documentation/metal/mtlcommandbuffer/makecomputecommandencoder%28%29)與[資源相依追蹤](https://developer.apple.com/documentation/metal/mtlhazardtrackingmode/tracked)，兩次派送之間不做 CPU 等待。

## 重現比對

在 Windows 或 Linux AMD64 上使用 PowerShell 7.4 以上和新的輸出資料夾。這一步建立一份可傳送的驗收資料，包含來源快照、群組數、輸入、三份 Metal 原始碼及同源 AMD64 CPU 的兩輪結果。完成後可刪除整個驗收資料夾。一般編譯不會產生這批資料。

```powershell
pwsh -File tests/amd64_metal.ps1 -Compiler ./clself.exe -Output cases
```

Linux 改用 `./clself`。把 `cases` 和 `tools/MetalHost.swift` 送至 Mac，保留相對路徑。

```sh
swift tools/MetalHost.swift --verify cases
```

[產生器](../tests/amd64_metal.ps1)和宿主逐一比對 1、63、64、65、1,048,579 個元素的兩輪結果，並檢查兩邊各 256 位元組的尾端未被改寫。輸入包含零、純紅綠藍、全一、最高位元及固定種子的隨機資料。[各平台結果](GPU.md#相容性實測)分開列出硬體及軟體環境。

[形式化驗證](../AUDIT.md)涵蓋選定函數的契約、指定範圍內的整數運算判定、拼出識別字與敘述的規則、派送模型的讀寫前序和範圍。編譯器走訪與輸出、外部宿主、容量及序號的真實性、驅動和裝置仍須信任。Metal 目前只提供上述運算與驗收流程，尚未接入 [Buffers.ps1](../tools/Buffers.ps1) 的通用佇列或網格繪圖。
