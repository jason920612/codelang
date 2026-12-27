# 動態網格與多畫格繪圖

[陶器場景](../tools/Scene.ps1)繪製七個物件。Windows 和 Linux AMD64 都能用 Vulkan 或桌面 OpenGL，Windows 還能用 DirectX 12。兩個平台也能透過 Metal 將繪圖交給 Mac。每件陶器用一條二次貝茲曲線組成的輪廓繞 Y 軸旋轉。三種釉色和三種底座材質共用方向光、環境光、鏡面高光和距離霧。底座貼圖包含接觸陰影。以 `-Yaw` 和 `-Pitch` 指定相機角度，單位為弧度。畫格之間改變水平角度。

[檢視 960 × 640 的 OpenGL 百萬頂點畫面](https://github.com/jason920612/codelang/releases/download/v1.343/ceramics.png) · [檢視 Vulkan 畫面](https://github.com/jason920612/codelang/releases/download/v1.362/ceramics-vulkan.png) · [檢視 DirectX 12 畫面](https://github.com/jason920612/codelang/releases/download/v1.371/ceramics-directx12.png) · [檢視 Metal 畫面](https://github.com/jason920612/codelang/releases/download/v1.372/ceramics-metal.png)

## 執行

請使用 PowerShell 7.4 或更新版本和原生 Codelang 編譯器，搭配 Vulkan 1.0、桌面 OpenGL 4.3 以上、DirectX 12 或 [Metal 宿主](#metal-繪圖)。Windows 把 `./clself` 換成 `./clself.exe`。Linux 的 OpenGL 路徑使用 EGL，在沒有桌面的 Mesa 環境可設定 `EGL_PLATFORM=surfaceless`。各後端都使用離屏畫格，不會彈出視窗。輸出須指定新檔案。

```powershell
./tools/Buffers.ps1 -List -Backend OpenGL
./tools/Buffers.ps1 -List -Backend Vulkan
./tools/Scene.ps1 -Compiler ./clself -Backend Vulkan -Million -Frames 36 -Png vk.png
./tools/Scene.ps1 -Compiler ./clself -Yaw 0.08 -Pitch 0.21 -Png still.png
./tools/Scene.ps1 -Compiler ./clself -Million -Frames 36 -Png dense.png
./tests/amd64_mesh.ps1 -Compiler ./clself
./tests/amd64_texture.ps1 -Compiler ./clself
./tests/amd64_mesh.ps1 -Compiler ./clself -Backend Vulkan
./tests/amd64_texture.ps1 -Compiler ./clself -Backend Vulkan
./tests/amd64_graphics.ps1 -Compiler ./clself
```

`-Million` 提高中央花瓶的取樣密度。每一個輪廓段分成 128 份，每個圓環有 1,024 個頂點，包含 UV 接縫的兩端。其餘物件保持原密度。可另指定 `-Width` 和 `-Height`，各為 1 至 4,096。

## Vulkan 繪圖

`tools/Scene.ps1` 預設使用 OpenGL。指定 `-Backend Vulkan -Device 0` 選取 Vulkan 清單的第一張裝置。用 `-Readback ([ref]$image)` 可以取得最後一幀的 RGBA8 陣列。呼叫前先設 `$image=$null`。下文的 `Buffers.ps1 -Graphics` 範例只需改用 `-Backend Vulkan`。兩者皆可與同一佇列的緩衝區複製交錯。繪圖限一條佇列，`-Parallel` 會拒絕，`-PreferParallel` 可由 `QueueFallback` 讀取降級原因。

- 裝置需支援繪圖佇列、可映射的一致性緩衝區、裝置本地影像、RGBA8 顏色附件與線性取樣。深度優先使用 D24S8，缺少時選用 D32。建立影像前按格式、用途和大小核對驅動限制。
- 裝置支援時啟用 [fullDrawIndexUint32](https://docs.vulkan.org/refpages/latest/refpages/source/VkPhysicalDeviceFeatures.html)。否則 [gpuVkVertices](gpu_vk.cl) 將可索引頂點數限制在 16,777,216 以內。`gpuMeshRange` 要求實際上傳的最大索引小於此值及網格頂點數。新增與局部修改採用同一規則。
- [繪圖介面](../tools/VulkanDraw.cs)共用一條管線。每個物件綁定獨立的貼圖與取樣器描述集，推送 96 位元組的相機矩陣、變換和材質。每幀的描述池和命令緩衝區都保留到該筆提交完成。[固定著色器](../tools/VulkanMeshShaders.cs)透過 Codelang 編碼器組成 SPIR-V 1.0。頂點階段將裁切空間深度轉為 `(z+w)/2`，維持兩條路徑的讀回列序。使用者不必安裝 Vulkan SDK。目前只提供這組內建繪圖著色器。
- Vulkan 繪圖需要保留 `compiler/machine/` 下的 [mesh.clproj](../compiler/machine/mesh.clproj)、[spirv.cl](../compiler/machine/spirv.cl) 和 [mesh.cl](../compiler/machine/mesh.cl)。執行 `./clself check compiler/machine/mesh.clproj --strict` 即可核對兩個編碼契約。每條指令按操作碼、結果形式和尾端字數檢查，再寫入指令標頭與結果編號。編號從 1 開始，型別編號必須大於 0 且小於目前的編號上界。編碼器只在[快取](COMPUTE.md#著色器快取)未命中時載入。
- [gpuVkBarrier](gpu_vk.cl)約束六種顯式影像轉移。初次上傳必須填滿整張貼圖。局部更新保留先前的內容，讀回後恢復取樣布局。畫格在繪完後轉成可讀回布局。貼圖操作及畫格讀回是同步傳輸，會等待本次複製的圍欄，可能受同一佇列較早的工作影響。這些內部複製不推進公開的完成序號。使用者仍須呼叫 `Wait` 或 `Poll`。可參考 Khronos 的[同步範例](https://docs.vulkan.org/guide/latest/synchronization_examples.html)。
- [跨後端驗收](../tests/amd64_graphics.ps1)在 320 × 224、水平角 0.08 及 −0.59 弧度下比對七件物件。每幀要求 Alpha 全部為 255、足夠的亮像素、RGB 通道平均絕對誤差至多 2，且任一通道誤差大於 24 的像素比例至多 2%。Windows RTX 4060 兩個視角的所有位元組相同。Linux WSL 的兩個視角平均絕對誤差均約 0.00005，兩者皆無像素超過 24。若有 `spirv-val`，驗收會額外檢查實際送給 Vulkan 的兩個模組。

## DirectX 12 繪圖

Windows AMD64 可直接用以下指令列出裝置、繪圖與驗收。裝置索引以本次列舉結果為準。前四行只需要選定的 DirectX 12 裝置。最後一行另需 OpenGL 作為畫面比對基準。

```powershell
./tools/Buffers.ps1 -List -Backend DirectX12
./tools/Scene.ps1 -Compiler ./clself.exe -Backend DirectX12 -Device 0 -Million -Frames 1200 -Png dx.png
./tests/amd64_mesh.ps1 -Compiler ./clself.exe -Backend DirectX12 -Device 0
./tests/amd64_texture.ps1 -Compiler ./clself.exe -Backend DirectX12 -Device 0
./tests/amd64_graphics.ps1 -Compiler ./clself.exe -Backend DirectX12 -Device 0
```

- 在下文的 `Buffers.ps1 -Graphics` 範例指定 `-Backend DirectX12`。每個畫格使用一張 RGBA8 顏色貼圖和一張 D32 深度貼圖。輸出從底列開始。繪圖與緩衝區複製共用一條 DIRECT 佇列，`-Parallel` 會拒絕，`-PreferParallel` 可取得降級原因。
- [繪圖宿主](../tools/DirectX12Draw.cs)用 Windows 內建的 `d3dcompiler_47.dll` 載入[固定的 HLSL 頂點和像素著色器](../tools/mesh.hlsl)。請保留這兩份檔案。每次建立繪圖佇列時建立管線，無需額外安裝 SDK。每個物件傳入 96 位元組的相機、變換與材質資料。同一幀內，共用貼圖的物件共用一個檢視，取樣器可各自選擇。命令清單和描述符等到對應圍欄完成後才重用。
- [三個 DirectX 12 契約](gpu_dx.cl)分別計算暫存緩衝區的列距與長度、選擇取樣器、檢查影像狀態。RGBA8 上傳和讀回採 [256 位元組列距對齊](https://learn.microsoft.com/en-us/windows/win32/direct3d12/upload-and-readback-of-texture-data)，使用者仍傳入緊密排列的像素。貼圖初次上傳必須完整，之後才可局部更新。複製前後[切換資源狀態](https://learn.microsoft.com/en-us/windows/win32/direct3d12/using-resource-barriers-to-synchronize-resource-states-in-direct3d-12)，結束時還原成像素著色器讀取或繪圖目標。貼圖操作和畫格讀回會同步等候本次複製，公開的提交序號和完成序號維持原值。
- [畫面比對](../tests/amd64_graphics.ps1)沿用 Vulkan 的場景和門檻。RTX 4060 的兩個視角與 OpenGL 逐位元組相同。Microsoft Basic Render Driver 的兩個視角平均每個 RGB 通道絕對誤差分別為 0.03259 和 0.03059，均無像素的任一通道誤差超過 24。

## Metal 繪圖

在具備統一記憶體的 Mac 上更新 [MetalHost.swift](../tools/MetalHost.swift)。先依[操作說明](METAL.md#從-amd64-使用同一套佇列)準備 `$mac`，再於 Windows 或 Linux AMD64 的同一個 PowerShell 工作階段執行。Windows 請將 `./clself` 換成 `./clself.exe`。最後一行另外需要 AMD64 主機上的 OpenGL。

```powershell
$metal = @{ Backend = 'Metal'; Device = 0; MetalCommand = $mac; Compiler = './clself' }
./tools/Scene.ps1 @metal -Million -Frames 120 -Png ceramics-metal.png
./tests/amd64_mesh.ps1 @metal
./tests/amd64_texture.ps1 @metal
./tests/amd64_graphics.ps1 @metal
```

- 下文的範例可用 `./tools/Buffers.ps1 @metal -Graphics -Run { ... }`。繪圖採單佇列，能與複製交錯提交，與運算核心分開。每張畫格包含 RGBA8 顏色與 32 位元浮點深度，讀回時第一列為下緣。
- [Mac 宿主](METAL.md#網格繪圖協定)使用固定的 Metal 頂點和片段著色器。改變相機不需重傳幾何或貼圖。七個物件合計每幀只傳送 400 位元組的資料及 48 位元組的請求標頭。輪詢、等待及讀回另計。修改頂點、索引或貼圖只需傳送變動區域。
- [兩個視角的比對](../tests/amd64_graphics.ps1)採用相同門檻。以 Windows RTX 4060 的 OpenGL 為基準，Apple A18 Pro 的平均 RGB 通道絕對誤差分別為 0.02571、0.02556，兩張均無像素的任一通道誤差超過 24。以 Linux WSL 的 Mesa 軟體 OpenGL 為基準則為 0.06262、0.05293，分別有 1 和 0 個像素超過 24，每張共 71,680 個像素。

## 修改一個正在使用的網格

```powershell
./tools/Buffers.ps1 -Compiler ./clself -Backend OpenGL -Graphics -Run {
    param($q)
    [single[]]$v=-1,-1,0,0,0,1,0,0, 1,-1,0,0,0,1,1,0, -1,1,0,0,0,1,0,1, 1,1,0,0,0,1,1,1
    $mesh=$q.CreateMesh($v,$q.GridIndices(2,2,$false))
    $tex=$q.CreateTexture(1,1,[byte[]](240,180,75,255))
    $model=$q.Place($mesh,$tex,0,0,0,1,1,1,1)
    $target=$q.CreateFrame(256,256)
    $first=$q.Draw($target,0,0,0,$model)
    $null=$q.Wait($first)
    $q.EditVertices($mesh,3,$first,[single[]](0.5,1,0,0,0,1,1,1))
    $q.EditIndices($mesh,0,$first,$q.GridIndices(2,2,$true))
    $second=$q.Draw($target,$first,0,0,$model)
    $q.RetireMesh($mesh)
    $q.RetireTexture($tex)
    $null=$q.Wait($second)
    $pixels=$q.ReadFrame($target)
    $q.RetireFrame($target)
    $pixels.Length
}
```

輸出 262,144。每個像素為 RGBA8，從最底下一列開始。這個例子修改第四個頂點的位置，再換成沿另一條對角線切出的兩個三角形。兩次修改都要指明網格上次讀取的序號。

| 操作 | 規則 |
| --- | --- |
| `CreateMesh(vertices,indices)` | 每個頂點為 8 個有限的 binary32 值，依序為位置 XYZ、法線 XYZ、紋理座標 UV。每三個 uint32 索引描述一個三角形。 |
| `GridIndices(columns,rows,alternate)` | 依列生成索引，至少 2 × 2。`alternate` 切換對角線。 |
| `Revolve(profile,segments,steps)` | 輪廓先給起點的半徑和高度，之後每段給控制點和終點，各值介於 −4 和 4。圓周至少三段，輪廓每段至少一次細分。 |
| `EditVertices(mesh,first,after,data)`、`EditIndices(mesh,first,after,data)` | `first` 為從零開始的頂點或索引編號。修改整個元素，不會改變數量。需要變更數量時可建立新網格並延遲釋放舊網格。 |
| `CreateTexture(w,h,rgba)` | 寬與高各為 1 至 4,096。大小為 `4*w*h` 位元組。RGB 為表面顏色，範例著色器以 A 控制光澤。預設使用線性取樣和重複環繞。 |
| `EditTexture(texture,x,y,w,h,after,rgba)` | 更新一個非空矩形。起點從左下角算起。每列緊密排列，總長必須是 `4*w*h` 位元組。 |
| `ReadTexture(texture,after)` | 讀回整張 RGBA8 貼圖。第一列對應 y = 0。 |
| `CreateSampler(filter,u,v)` | 濾波方式為 `Nearest` 或 `Linear`，U 與 V 可分別選擇 `Repeat`、`Clamp` 或 `Mirror`。 |
| `Place(mesh,texture,x,y,z,scale,r,g,b)` | 以平移、正的等比縮放、0 至 1 的材質色建立物件。可在貼圖後加上取樣器。不同物件可以共用網格、貼圖和取樣器。 |
| `CreateFrame(w,h)`、`Draw(target,after,yaw,pitch,models)` | 每個目標有獨立的 RGBA8 和深度附件。指定上一次使用的序號，新目標填 0。一次提交可畫多個物件。 |
| `ReadFrame(target)` | 必須已完成繪製。僅在明確要求時將畫面讀回 CPU。 |
| `RetireMesh`、`RetireTexture`、`RetireFrame` | 立即停止接受新使用，等最後一次使用完成再回收。離開區塊時清理其餘資源。 |

## 局部更新貼圖和選擇取樣器

下例先設定取樣器，再畫一幀，最後更新貼圖中央的四個像素。貼圖未用於繪圖時，使用序號是 0。每次更新和讀回都要指明貼圖最後一次被繪圖讀取的序號。若尚未完成，先透過 `Wait` 或 `Poll` 確認。讀寫貼圖不會增加繪圖序號。

```powershell
./tools/Buffers.ps1 -Compiler ./clself -Backend OpenGL -Graphics -Run {
    param($q)
    $tex=$q.CreateTexture(4,4,[byte[]]::new(64))
    $sample=$q.CreateSampler('Nearest','Clamp','Mirror')
    [single[]]$v=-1,-1,0,0,0,1,0,0, 1,-1,0,0,0,1,1,0, -1,1,0,0,0,1,0,1
    $mesh=$q.CreateMesh($v,[uint[]](0,1,2))
    $model=$q.Place($mesh,$tex,$sample,0,0,0,1,1,1,1)
    $target=$q.CreateFrame(32,32)
    $after=$q.Draw($target,0,0,0,$model)
    $null=$q.Wait($after)
    [byte[]]$patch=255,0,0,255, 0,255,0,255, 0,0,255,255, 255,255,255,255
    $q.EditTexture($tex,1,1,2,2,$after,$patch)
    $rgba=$q.ReadTexture($tex,$after)
    $rgba[20..23] -join ','
    $rgba[36..39] -join ','
    $q.RetireTexture($tex)
}
```

矩形第一列的起始像素是紅色 `255,0,0,255`，第二列是藍色 `0,0,255,255`。來源每列 8 位元組，目的貼圖每列 16 位元組。只上傳這 16 位元組的新內容，保留矩形外的像素。

`Nearest` 取最近的紋素，`Linear` 在相鄰紋素間插值。放大和縮小採用同一種濾波。超出單位區間時，`Repeat` 重複、`Clamp` 取最近邊緣、`Mirror` 鏡像重複。每個佇列按需建立最多 18 個不可變的取樣器，同一組參數會取得同一物件。取樣器由佇列管理，關閉時在所有繪圖完成後釋放。跨佇列使用會被拒絕。

## 同步與驗證

場景使用三個畫格目標輪替。每幀會送出一個圍欄。重用目標前先看完成序號，需要時輪詢，仍未完成才等該目標的序號。不同畫格可同時讀取網格和貼圖。繪圖入口不呼叫 `glFinish` 或 `vkDeviceWaitIdle`。三筆未確認完成的提交可並存，實際硬體排程由驅動決定。

- [網格契約](gpu_mesh.cl)驗證位移、位元組上界、畫格尺寸與重用條件、方格索引、曲線及旋轉後的頂點公式。[相機矩陣](gpu_camera.cl)沿用既有契約。動態值在原生函式庫入口檢查。
- `gpuImageBytes` 根據附件數計算[容量預算](TRANSFERS.md#緩衝區容量預算)。`gpuTexelRegion` 驗證矩形、資料長度、起始位移和跨列範圍，`gpuHost` 再核對整段範圍與已配置容量。`gpuSampler`、`gpuVkSampler`、`gpuDxSampler` 和 `gpuMetalSampler` 分別決定四個後端的取樣設定，使用相同的位置編號。宿主和驅動負責實際傳輸及繪圖。
- [宿主](../tools/Mesh.cs)先複製網格修改資料，再從同一份快照取最大索引。底層緩衝區不對外暴露。頂點數不變，未修改的索引仍有效。每筆繪圖都對三類讀取和一個寫入套用[傳輸契約](gpu_access.cl)。驗證全部通過才送出。使用者不能在同一繪圖佇列指定運算核心。
- [驗收](../tests/amd64_mesh.ps1)會讀回不同位置的像素，檢查修改索引和頂點、材質、深度遮蔽與相機角度。另涵蓋未初始化、缺少前序、錯誤長度、越界、非有限數、過早覆寫與延遲釋放。[貼圖驗收](../tests/amd64_texture.ps1)檢查跨列更新、取樣器切換、預算與回收。無 GPU 時可執行 `sh tests/amd64_gpu.sh ./clself` 驗收契約。
- 幾何輸入快照、取最大值、浮點轉換、資源與物件的對應、[OpenGL 驅動呼叫](../tools/OpenGLDraw.cs)、[頂點](../tools/mesh.vert)和[片段](../tools/mesh.frag)著色器、Vulkan 影像布局的選擇、SPIR-V 操作數的內容和型別、指令順序、DirectX 12 的描述符、列複製和 HLSL、Metal 的傳輸封包、Swift 宿主和著色器、驅動呼叫、實際成像和同步仍須信任。這兩個 GLSL 檔案由驅動載入。Codelang 編譯器本身沒有 Vulkan、OpenGL、DirectX 12、Metal 或 PowerShell 依賴。可查閱 Khronos 的[索引繪製](https://github.com/KhronosGroup/OpenGL-Refpages/blob/main/gl4/glDrawElements.xml)、[畫格完整性](https://github.com/KhronosGroup/OpenGL-Refpages/blob/main/gl4/glCheckFramebufferStatus.xml)與[圍欄語義](https://github.com/KhronosGroup/OpenGL-Refpages/blob/main/gl4/glFenceSync.xml)。

## 百萬頂點量測

下表為 以 Ryzen 7 5700X3D 為主機的單次量測，960 × 640，1,066,083 個不重複計入共用網格的頂點，每幀提交 2,142,464 個三角形，包含曲面端點的退化三角形。先畫三幀暖機，等完成後開始計時，直到最後的圍欄完成。涵蓋主機的逐幀操作和佇列等待。繪圖 FPS 排除啟動、資料生成、上傳、讀回、PNG 編碼與螢幕呈現。

| 裝置 | 計時幀數 | 離屏 FPS | 網格生成至送交上傳 | 其中上傳呼叫 | 最後一幀讀回 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Windows，RTX 4060，OpenGL 4.6，NVIDIA 610.47 | 1,200 | 1,787.05 | 407.33 ms | 34.68 ms | 2.48 ms |
| Linux WSL，Mesa llvmpipe 26.0.8，OpenGL 4.5，軟體繪製 | 36 | 3.49 | 474.55 ms | 7.10 ms | 2.10 ms |
| Windows，RTX 4060，Vulkan 1.4.341 | 1,200 | 1,798.91 | 373.59 ms | 38.97 ms | 3.01 ms |
| Linux WSL，llvmpipe LLVM 21.1.8，Vulkan 1.4.335，軟體繪製 | 36 | 4.20 | 467.60 ms | 77.68 ms | 5.79 ms |
| Windows，RTX 4060，DirectX 12 | 1,200 | 1,706.93 | 397.38 ms | 19.95 ms | 3.14 ms |
| Windows，Microsoft Basic Render Driver，DirectX 12，軟體繪製 | 36 | 9.21 | 464.68 ms | 46.67 ms | 2.92 ms |
| Windows 經 SSH，Apple A18 Pro，Metal | 120 | 254.12 | 5,037.52 ms | 4,592.01 ms | 173.57 ms |
| Linux WSL 經 SSH，Apple A18 Pro，Metal | 120 | 213.33 | 5,493.07 ms | 5,069.70 ms | 299.43 ms |

兩次 Metal 量測均使用相同的 Mac 和 Windows OpenSSH 用戶端。Linux 經 WSL 呼叫該用戶端。表中的 Metal FPS 包括逐幀提交和查詢完成狀態的網路往返，會受網路延遲影響。網格首次上傳和最後一幀讀回的時間也含網路傳輸。Metal 的 `ResourceBytes` 回報邏輯大小，Mac 的程序峰值與實體記憶體駐留量未量測。

網格上傳共 59,639,904 位元組。上傳時間為八次受檢主機寫入從呼叫到返回的累計，驅動可延後實際傳輸。畫格讀回為 2,457,600 位元組。各後端的網格、六張貼圖與三對畫格附件合計要求 74,584,164 位元組。容量由資源布局計算，不含 CPU 副本、驅動內部配置或額外對齊。另以獨立的 `pwsh -NoProfile` 程序在讀回後、編碼前取得 `PeakWorkingSet64`，OpenGL 的 Windows 峰值為 493,289,472 位元組，Linux 為 685,891,584 位元組。Vulkan 的 Windows 峰值為 435,277,824 位元組，Linux 為 632,344,576 位元組。兩次 Vulkan 量測的 `AllocatedBytes` 含配置對齊，分別為 74,615,392 和 74,615,136 位元組。DirectX 12 的 `AllocatedBytes` 記錄資源的邏輯大小，未計入驅動對齊、描述符及傳輸暫存。RTX 4060 和軟體裝置的程序峰值分別為 479,141,888 和 511,950,848 位元組。程序峰值包含宿主、編譯介面、暫存陣列和驅動在程序內的用量。實體顯示記憶體駐留量未量測。
