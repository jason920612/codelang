# 用 Codelang 編寫 GPU 運算著色器

Windows 和 Linux AMD64 的 `clself` 可直接把[逐元素整數函數](../examples/compute.cl)編譯成 SPIR-V 1.0。Vulkan 和 OpenGL 可載入相同的二進位檔。以下指令只需原生編譯器。Windows 改用 `./clself.exe`，輸出路徑須為新檔案。

```sh
./clself context examples/compute.cl luminance weighted --links
./clself build examples/compute.cl luminance --target spirv-compute -o luminance.spv
./clself build examples/compute.cl luminance --strict -o luminance
./luminance 255
```

CPU 回傳 `76`。輸入以最低位元組放紅色，其次是綠、藍和透明度。亮度取 `(77R + 150G + 29B) / 256` 的整數商。另可選 `swapRB` 交換紅藍並保留透明度，或 `invertWord` 反轉全部 32 位元。

## 依元素位置運算

[棋盤格範例](../examples/compute_index.cl)的入口宣告為 `CheckerTint<i64>(pixel:0..4294967295, index:0..4294967295)`。第一個參數來自來源緩衝區，第二個參數是本次派送中從零起算的元素位置。參數名稱可自訂。索引跨越 64 個執行緒的群組時繼續累計，每次新派送都從零開始。它直接取自 GPU 的全域執行緒編號，不需要另外上傳。

範例把輸入看成每列 64 個像素的 RGBA8 影像。每隔 8 欄和 8 列切換方格。位於深色格時反轉 RGB 並保留透明度。`let invert [checker,index] = checker(index);` 明列了索引與函數依賴，漏掉任一個都會被拒絕。

```sh
./clself context examples/compute_index.cl checkerTint invert --links
./clself build examples/compute_index.cl checkerTint --strict -o checker
./checker 4294967295 8
./clself build examples/compute_index.cl checkerTint --target spirv-compute -o checker.spv
```

CPU 版明確傳入像素和索引。上例位於第二格，輸出 `4278190080`，即 `0xFF000000`。用 [Buffers.ps1](../tools/Buffers.ps1) 時選 `-Source examples/compute_index.cl -Kernel checkerTint`，`Reference`、重播與各 GPU 後端都會自動提供索引。

## 依派送長度運算

[整數均分範例](../examples/compute_share.cl)用第三個參數 `lanes:1..4294967295` 接收本次派送的有效筆數。把 101 填入四個輸入元素，整數商是 25，餘數是 1。因此只有索引 0 多分到一單位。換成五個元素分配 3 單位時，輸出為 1、1、1、0、0。

```sh
./clself context examples/compute_share.cl share extra --links
./clself build examples/compute_share.cl share --strict -o share
./share 101 0 4
./share 101 1 4
./clself build examples/compute_share.cl share --target spirv-compute -o share.spv
```

CPU 版的兩次呼叫分別回傳 `26` 和 `25`。直接呼叫時要自行傳入索引及長度。長度為零時程式拒絕執行。依賴圖顯示餘數 `extra` 讀取 `budget` 和 `lanes`。漏寫任一項都無法編譯。

在 [Buffers.ps1](../tools/Buffers.ps1) 指定 `-Source examples/compute_share.cl -Kernel share`。對容量為 128 個元素的兩個緩衝區派送 65 筆，所有有效呼叫都收到 65。最後一組多出的 63 個執行緒會在運算前退出。下一次派送 64 筆就收到 64，即使兩次共用同一管線。CPU 的 `Reference` 使用輸入陣列的長度，空陣列會直接得到空結果。

Vulkan 和 OpenGL 以來源綁定區段的長度取值。DirectX 12 和 Metal 使用 `bounds.x`。兩邊的存取範圍都在讀取前檢查，只有索引小於有效筆數才會進入運算，因此可以直接以長度為除數。參數依位置綁定，名稱可自訂。

## 共用純函數

[灰階範例](../examples/compute_calls.cl)把一個 RGBA8 像素拆成三個色彩分量，計算四捨五入後的亮度，再把三個分量都設成相同亮度並保留透明度。`toneMap` 明列 `uses [Channel,Shade,PackGray]`。其中 `channel` 被呼叫三次，在每份著色器中只定義一次。

```sh
./clself context examples/compute_calls.cl toneMap brightness --links
./clself build examples/compute_calls.cl toneMap --strict -o gray
./gray 255
./clself build examples/compute_calls.cl toneMap --target spirv-compute -o gray.spv
./clself build examples/compute_calls.cl toneMap --target hlsl-compute -o gray.hlsl
./clself build examples/compute_calls.cl toneMap --target metal-compute -o gray.metal
```

輸入 `255` 時，紅色分量是 255，其餘三個分量為零。亮度是 `(77*255+128)/256` 的整數商 77，結果是 `5066061`，即 `0x004D4D4D`。

- 入口可以呼叫接受 0 到 8 個參數的純 `fn`。各參數與回傳值須為無單位整數，範圍可縮小至一個值。呼叫可巢狀組合，依賴圖須無環。編譯器只為入口能到達的函數產生著色器程式碼。
- 呼叫參數的推導範圍須完全落在被呼叫函數的宣告範圍內。若 `small` 只接受 `0..255`，完整的無號輸入 `x` 可寫成 `small(x%256)`。寫成 `x<256 ? small(x) : 0` 會被拒絕，因為 GPU 會先算出兩支的值。診斷以 `-argument` 結尾。帶有 `requires` 的輔助函數也會被拒絕，診斷以 `-function` 結尾。
- 使用 `--incremental` 時，只改共用函數的本體且保留契約，呼叫者可以重用證明。每輪都會重新輸出著色器，防止沿用過期的函數本體。

## 每筆資料使用不同的除數

[`gridCell`](../examples/compute.cl) 把網格中的線性索引轉成列與欄，每筆資料可有不同的寬度。輸入的高 16 位元是寬度減一，低 16 位元是索引。索引和結果都從零起算。

```sh
./clself context examples/compute.cl gridCell width --links
./clself build examples/compute.cl gridCell --target spirv-compute -o grid.spv
./clself build examples/compute.cl gridCell --strict -o grid
./grid 589861
```

輸入 `589861 = 9 × 65536 + 37` 表示寬度 10、索引 37。整數商為 3，餘數為 7，輸出 `196615 = 3 × 65536 + 7`。編譯器沿著明列的依賴，先算出 `width` 的範圍是 1 到 65,536，因此 `index/width` 和 `index%width` 都可以直接產碼。兩項運算都可在 `width` 宣告之前引用它。

[DirectX 12](#directx-12) 和[Metal 目標](METAL.md)也接受相同的整數子集。要在同一套緩衝區介面驅動 Mac，請指定 `-Backend Metal` 和[宿主命令](METAL.md#從-amd64-使用同一套佇列)。可參考[相容性實測](GPU.md#相容性實測)選擇後端。

## 逐像素條件選值

[`chromaKey`](../examples/compute.cl) 可用來去掉綠幕。每個 RGBA8 像素獨立判斷。當綠色至少為 128 且嚴格大於紅、藍兩色，輸出透明黑。其他像素完整保留，包括原有透明度。

```cl
fn chromaKey implements ChromaKey {
    let red [pixel] = pixel%256;
    let green [pixel] = pixel/256%256;
    let blue [pixel] = pixel/65536%256;
    return [pixel,red,green,blue] = green>=128 && green>red && green>blue ? 0 : pixel;
}
```

```sh
./clself build examples/compute.cl chromaKey --strict -o key
./key 4278255360
./key 32896
./clself build examples/compute.cl chromaKey --target spirv-compute -o key.spv
```

第一筆是純綠，輸出 `0`。第二筆的紅、綠都是 128，輸出 `32896`。目標也可換成 `metal-compute` 或 `hlsl-compute`。在下方的佇列範例指定 `-Kernel chromaKey` 即可載入同一份核心。

GPU 先計算各個運算元，再選出結果。即使條件會排除某個分支，其中的除法與取餘數也必須安全。例如 `x == 0 ? 0 : 100/x` 在 CPU 可用，三個著色器目標都會拒絕。範圍分析合併兩個分支的上下界。例如 `x/(x > 32 ? 2 : 1)` 的除數範圍是 1 到 2，可以通過檢查。

## 同一份來源在 CPU 與 GPU 執行

[選用宿主](../tools/Buffers.ps1)使用 PowerShell 7.4 或更新版本，從一份獨立的 `.cl` 快照編譯 CPU 函式庫和著色器。請使用可信任的編譯器與宿主。每個區塊共用一個運算管線，結束時清理臨時檔案。指定 `Replay` 可在沒有 Vulkan 的環境用 CPU 重播。指定 `Vulkan` 需要驅動程式、支援運算的佇列和可映射的一致性記憶體。選不到指定裝置會報錯。

把以下範例的 `-Backend Vulkan` 改成 `-Backend OpenGL` 即可在相同的程式碼上切換介面。Windows 使用 WGL，Linux 使用 EGL 和一個離屏表面。OpenGL 只接受裝置編號 0，使用系統預設裝置。請在沒有其他 OpenGL 上下文的專用 PowerShell 程序中執行。Linux 每次使用一條 EGL 佇列。桌面 OpenGL 至少需要 4.3，載入 SPIR-V 另需 4.6 或 [GL_ARB_gl_spirv](https://github.com/KhronosGroup/OpenGL-Registry/blob/main/extensions/ARB/ARB_gl_spirv.txt)。查詢結果 `compute=False` 時只能執行傳輸，指定運算時會回報錯誤。

```powershell
./tools/Buffers.ps1 -List
./tools/Buffers.ps1 -List -Backend OpenGL
./tools/Buffers.ps1 -Compiler ./clself -Source examples/compute.cl -Kernel luminance -Backend Vulkan -Device 0 -Run {
    param($q)
    $src=$q.Create(8,'Storage')
    $dst=$q.Create(8,'Storage')
    $q.Upload($src,0,[byte[]](255,0,0,0,0,255,0,0))
    $ticket=$q.Dispatch($src,0,$dst,0,2)
    $null=$q.Wait($ticket)
    $data=$q.Read($dst,0,8)
    [BitConverter]::ToUInt32($data,0),[BitConverter]::ToUInt32($data,4) -join ','
    $q.Reference([uint[]](255,65280)) -join ','
}
```

兩次都輸出 `76,149`。`Dispatch(src, readAfter, dst, writeAfter, lanes)` 與[複製](TRANSFERS.md)共用完成序號及顯式讀寫依賴。讀取前序必須等於來源最近一次寫入，寫入前序必須等於目的地最近一次使用。初始序號為零。兩個緩衝區必須相異且具有 Storage 角色。各自從開頭使用 `4 * lanes` 位元組，來源必須已初始化。取得序號後可立即排入下一筆相依工作。等確認寫入完成後才能讀回。

## 著色器快取

在同一個 PowerShell 程序內，`Buffers.ps1` 預設保留嚴格建置的著色器、CPU 參考函式庫和共用契約函式庫。更新宿主或切換宿主版本時，請重新啟動 PowerShell 以載入新的 C# 類別。以下範例不需要 GPU。

```powershell
./tools/Buffers.ps1 -ClearCache
$info=$null
1..2 | ForEach-Object {
    ./tools/Buffers.ps1 -Compiler ./clself -Backend Replay -Source examples/compute.cl -Kernel luminance -BuildInfo ([ref]$info) -Run {
        param($gpu)
        $gpu.Reference([uint[]]@(255))[0]
    }
    $info
}
```

兩次都得到 `76`。本例第一次 `Compiled` 是 6，第二次是 0，`ShaderHit` 為真、`LibraryHits` 是 5。`CachedKernels` 為保留的核心數，`CacheBytes` 是保存的輸入與產物位元組數，不含物件額外開銷。傳入 `-NoCache` 可讓這一次完全重建並保留原有快取。使用 `-ClearCache` 可放棄所有快取項目，不影響已經開啟的佇列。

- [宿主](../tools/GpuBuild.cs)只使用可信任的獨立 AMD64 編譯器。更換編譯器路徑或可執行檔內容後會重建。核心依完整原始碼位元組與入口名稱區分。註解變動也視為新輸入。即使檔案大小和時間相同也會比對內容。
- Vulkan、OpenGL 和 Replay 共用 SPIR-V。Metal 和 DirectX 12 各自保存 Metal 原始碼和 HLSL，同一核心可共用 CPU 參考函式庫。平台管線、GPU 命令、執行中資源與驅動產物均不跨佇列保存。
- Vulkan 繪圖另外快取一對已組好的頂點和片段模組。`-BuildInfo` 的 `MeshHit` 表示本次是否重用了這一對，`ShaderHit` 仍只報告運算核心。輸入包含 [mesh.clproj](../compiler/machine/mesh.clproj)、[spirv.cl](../compiler/machine/spirv.cl) 和 [mesh.cl](../compiler/machine/mesh.cl)。首次組譯會用一份短期原生函式庫，兩個階段組好後立即卸載並刪除。命中時不再編譯或載入編碼器。這對模組與來源計入相同的 16 MiB 限額。更換 PowerShell 或 C# 宿主程式碼時請重開 PowerShell。
- 契約函式庫的輸入是 `stdlib/gpu.clproj` 及同目錄的 `gpu*.cl` 全部檔名和位元組。這些模組須形成完整的專案。變更任何一份會重建所需的契約函式庫。只有本次所有建置都成功時才更新快取。載入及每次資源操作仍檢查實際參數。
- 最多保留八份最近使用的核心，快取資料上限 16 MiB。超過時先移除最久未使用的核心，無法容納的新集合只供本次使用。快取只存在該程序的記憶體中。未命中時用私有暫存目錄保存建置輸入，從編譯器的標準輸出直接接收產物。每個佇列仍以短期檔案載入原生函式庫，關閉後卸載並刪除。

### 重複開啟佇列的量測

以同一程序交替清空快取與重用，先暖機一組，接著各量七次取中位數。每次執行上例的建置、載入、CPU 單像素運算與關閉。量測不含列印與清空快取。這些數字只適用於本機 Replay 宿主，未量測 GPU 執行時間。

| AMD64 主機 | 清空後 | 重用 | 保存的資料 |
| --- | ---: | ---: | ---: |
| Windows | 1,042.23 ms | 15.47 ms | 1,343,410 B |
| Linux WSL | 1,021.36 ms | 51.56 ms | 1,376,090 B |

用 `pwsh -File tests/amd64_gpu_cache.ps1 -Compiler ./clself` 重現[快取驗收](../tests/amd64_gpu_cache.ps1)。測試會清空此程序的 GPU 快取。

## DirectX 12

Windows 和 Linux AMD64 均可直接輸出 HLSL。入口為 `codelang_compute`。編譯器只依賴自己的嚴格前端與產碼器。Windows 的[選用宿主](../tools/DirectX12.cs)在記憶體中用系統 [D3DCompile](https://learn.microsoft.com/en-us/windows/win32/api/d3dcompiler/nf-d3dcompiler-d3dcompile) 產生 `cs_5_1` 位元碼，每個區塊共用一次建立的管線。它需要 Direct3D 12、DXGI、`d3dcompiler_47.dll` 及支援功能層級 11.0 的裝置。這個目標的輸出檔為文字。編譯與自舉皆不需安裝 Windows SDK。

```powershell
./clself.exe build examples/compute.cl luminance --target hlsl-compute -o luminance.hlsl
./tools/Buffers.ps1 -List -Backend DirectX12
./tests/amd64_compute.ps1 -Compiler ./clself.exe -Backend DirectX12 -Device 0
./tests/amd64_transfers.ps1 -Compiler ./clself.exe -Backend DirectX12 -Device 0
./tests/amd64_gpu_backends.ps1 -Compiler ./clself.exe -DirectXDevice 0
```

上面的亮度範例可直接改用 `-Backend DirectX12`。裝置編號依 DXGI 本次列舉為準，`software=True` 表示軟體驅動。指定不存在的裝置會拒絕執行。最後一條指令需要 Vulkan、OpenGL 和 DirectX 12 同時可用，`-VulkanDevice` 可獨立選擇 Vulkan 裝置。

- 核心使用 `64 × 1 × 1` 的工作群組。`t0` 和 `u0` 是相異的 `StructuredBuffer<uint>` 和 `RWStructuredBuffer<uint>`。[根描述元](https://learn.microsoft.com/en-us/windows/win32/direct3d12/using-descriptors-directly-in-the-root-signature)只綁定位址。[gpuDxPlan](gpu_dx.cl)檢查從零開始的工作範圍、完整元素、兩邊容量及群組數，在 `b0` 傳遞有效元素數、來源和目的容量（位元組）及保留值零。每一執行緒在讀取和寫入前檢查三個上限。位元組複製另允許不對齊的範圍。
- 每筆工作分開提交。前序、序號、完成與延遲釋放沿用[傳輸規則](TRANSFERS.md#顯式依賴與同步)。預設為單一循序佇列。Vulkan、DirectX 12 和 Metal 可用 `-Parallel` 開啟[雙佇列排程](TRANSFERS.md#雙佇列排程)。[動態網格繪圖](SCENE.md)使用單一 Vulkan、OpenGL、DirectX 12 或 Metal 佇列。
- 在 RTX 4060 和 Microsoft Basic Render Driver 上分別通過下表的完整比對，以及連續 65 次交換來源與目的、檢查兩個不等長尾端的驗收。另將 `swapRB`、局部複製和再次派送的結果與 Vulkan、OpenGL 逐位元組比對。宿主所提供的配置大小、位址、同步和裝置狀態以及 HLSL 到 GPU 的轉譯仍須信任。

## 語言及介面限制

- `spirv-compute`、`metal-compute` 與 `hlsl-compute` 都自動要求嚴格驗證。可用 `--module` 選擇模組，或用 `--incremental` 重用證明。拒絕 `--allow-procedures`、`--self`、`--separate`、`--library`、`--symbols`、`--events`。
- 入口為無前提的整數 `fn`，第一個參數是輸入值，選填的第二個參數是[元素索引](#依元素位置運算)。兩者均須宣告完整、無單位的 `0..4294967295` 純量，輸出範圍須完全在此區間。可在索引後再宣告[派送長度](#依派送長度運算)，限無單位的 `1..4294967295` 純量。函數本體支援明列依賴的 `let`、正向參照、輸入、32 位元非負常數和整數 `+ - * / %`。也支援 `== != < <= > >=`、`! && ||` 以及 `?:`。同一個條件式的兩支可以同為整數或同為布林值，最終輸出須為整數。可以[呼叫純函數](#共用純函數)，尚不支援迴圈。
- 比較的兩側都要能完整表示為無號 32 位元整數。若 `x` 可達 4,294,967,295，`x+1 > x` 在 i64 成立，到了 GPU 卻可能因環繞而反轉。這時各目標會回報 `spirv-comparison`、`metal-comparison` 或 `hlsl-comparison`。
- 加減乘保留低 32 位元。已驗證的輸出範圍使最後結果可精確表示。除數可為常數、名稱或整數運算式。對每個 `/` 和 `%`，[產碼範圍檢查](../compiler/machine/entry.cl)必須能確認被除數在 0 到 4,294,967,295 之間，除數在 1 到 4,294,967,295 之間。檢查在編譯時完成。
- 例如 `pixel/(pixel%256+1)` 的除數介於 1 到 256，可以編譯。`pixel/(pixel+1)` 的除數在最大輸入時需要第 33 位元，截成 32 位元會變成零。因此即使 i64 來源合法也會拒絕。`(pixel+1)/2` 也會因無法保留完整被除數而被拒絕。範圍分析只使用各運算元的上下界，可能無法利用兩者之間的關係。
- SPIR-V 入口 `main`，工作群組為 `64 × 1 × 1`。集合 0 的綁定 0 唯讀、綁定 1 唯寫，兩者有獨立的區塊型別，都是以 4 位元組為步幅的無號整數陣列。每次派送 1 至 4,194,240 個元素，群組數為 `(lanes+63)/64` 的整數商。兩個描述範圍均限制在作用中的前綴。每個執行個體先檢查兩邊的陣列長度，再按相同索引存取。

## 驗收和信任範圍

[產碼契約](../compiler/machine/entry.cl)檢查呼叫參數的上下界、函數與參數編號、比較與除法條件、布林與整數選值、SPIR-V 的常數階段、運算元編號、結果和模組上界，以及 Metal、HLSL 每行的運算、首行防護與末行寫回。[文字寫入契約](../compiler/machine/images.cl)另檢查整段字串的剩餘空間。HLSL 和 Metal 檔案只包含原始碼位元組，末尾沒有額外的零。編譯器仍須正確走訪依賴圖、傳入對應欄位並依序輸出。下方第一個驗收指令會單獨核對這些契約，再刻意改錯上下界、算術運算子及緩衝區保護條件等實作，確認編譯器會拒絕。

```sh
sh tests/amd64_compute.sh ./clself
sh tests/amd64_gpu.sh ./clself
pwsh -File tests/amd64_compute.ps1 -Compiler ./clself -Backend Replay
pwsh -File tests/amd64_compute.ps1 -Compiler ./clself -Backend Vulkan
pwsh -File tests/amd64_compute_calls.ps1 -Compiler ./clself -Backend Vulkan
pwsh -File tests/amd64_compute.ps1 -Compiler ./clself -Backend OpenGL
pwsh -File tests/amd64_gpu_backends.ps1 -Compiler ./clself
```

[原生驗收](../tests/amd64_compute.sh)可另用環境變數 `SPIRV_VAL` 和 `SPIRV_DIS` 指向開發者的 SPIRV-Tools，分別檢查 Vulkan 1.0 和 OpenGL 4.5 目標環境。建置和執行均不依賴這些工具。[運算驗收](../tests/amd64_compute.ps1)逐一比較 1、63、64、65、1,048,579 個元素的兩輪運算，並核對尾端 256 位元組保持不變。另有人工已知值、錯誤前序、角色、範圍、別名、過早讀回及延遲釋放的檢查。

[函數呼叫驗收](../tests/amd64_compute_calls.ps1)在 1、63、64、65、257 個像素上執行 `toneMap`。每次比對完整結果及未使用的 256 位元組。Windows 的 RTX 4060 使用 Vulkan、OpenGL、DirectX 12，Microsoft Basic Render Driver 使用 DirectX 12。Linux WSL 使用 Mesa 軟體 Vulkan、OpenGL。兩個 AMD64 主機也各自在 Apple A18 Pro 執行 Metal。以上八組各 450 筆，最大無號整數絕對誤差皆為零。

同一支驗收程式也在上述八組環境和兩個主機的 CPU 重播執行 `checkerTint`。每組 1、63、64、65、257、511、512、513、4,097 個元素，共 6,083 筆，誤差皆為零。測試先用索引的第 3、9 位元獨立核對 CPU 結果，再比對整個回讀緩衝區，包含不應變動的 256 位元組尾端。

`share` 在同樣十組環境各比對 70,157 筆，最大誤差皆為零。先對 1、4、5、63、64、65、257、4,097、65,537 筆獨立計算商和餘數，核對逐筆結果與分配總和。65 筆那輪緊接著反向派送 64 筆，中途不等待，最後比對兩次完整回讀及各自未使用的尾端。

[跨後端驗收](../tests/amd64_gpu_backends.ps1)使用同一份 `swapRB`。第一次派送處理 130 個元素中的前 129 個，再用傳輸改寫其中一個。第二次處理全部 130 個元素，同時讀取著色器輸出、局部更新和原本的尾端。可帶 `-MetalCommand $mac` 加入 Metal，或帶 `-DirectXDevice 0` 加入 DirectX 12。所有參與的後端都須符合獨立推算的結果，並直接逐位元組比對。

下表各列均比對 `luminance`、`swapRB`、`invertWord`、`gridCell` 和 `chromaKey`。每個函數各跑兩輪。Metal 另以 Windows AMD64 準備的[離線資料](METAL.md#離線驗收資料)在 Mac 上核對。

| 環境 | 每個函數的比對數 | 最大無號整數絕對誤差 |
| --- | ---: | ---: |
| Windows AMD64，NVIDIA GeForce RTX 4060，Vulkan 1.4.341 | 2,097,544 | 0 |
| Windows AMD64，NVIDIA GeForce RTX 4060，OpenGL 4.6，NVIDIA 610.47 | 2,097,544 | 0 |
| Windows AMD64，NVIDIA GeForce RTX 4060，DirectX 12 | 2,097,544 | 0 |
| Windows AMD64，Microsoft Basic Render Driver，軟體 DirectX 12 | 2,097,544 | 0 |
| Windows 或 Linux AMD64 送往 macOS 27.2，Apple A18 Pro，Metal | 2,097,544 | 0 |
| Linux AMD64，WSL，Mesa llvmpipe LLVM 21.1.8，軟體 Vulkan 1.4.335 | 2,097,544 | 0 |
| Linux AMD64，WSL，Mesa llvmpipe LLVM 21.1.8，軟體 OpenGL 4.5，Mesa 26.0.8 | 2,097,544 | 0 |

[契約](gpu_access.cl)驗證群組數公式、位元組數、角色條件和資源狀態轉移。[OpenGL 契約](gpu_gl.cl)還會在執行期核對兩個儲存範圍使用的位元組數、工作群組覆蓋條件與驅動回報的限制。[OpenGL 介面](../tools/OpenGL.cs)、[Vulkan 管線](../tools/VulkanCompute.cs)、[同步和回收](../tools/Vulkan.cs)、編譯器尚未證明的走訪與輸出、驅動及硬體仍在信任範圍內。同步設計參照 Khronos 的[同步範例](https://docs.vulkan.org/guide/latest/synchronization_examples.html)及[派送介面](https://docs.vulkan.org/refpages/latest/refpages/source/vkCmdDispatch.html)。兩平台均另通過 CPU 重播。這些量測未涵蓋其他實體 GPU 廠商、其他圖形後端或繪圖效能。
