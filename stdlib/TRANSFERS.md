# Vulkan、OpenGL、DirectX 12、Metal 緩衝區與無裝置重播

[GPU 專案](gpu.clproj)以同一組嚴格契約檢查 AMD64 上的 CPU 存取與非同步緩衝區複製。只查依賴圖、驗證或重播序號時，用套件內的編譯器即可。以下指令以 Linux 為例，Windows 的執行檔加上 `.exe`。

```sh
./clself check stdlib/gpu.clproj --strict --separate --proof-costs
./clself context stdlib/gpu.clproj gpuSequence ready --links
./clself context stdlib/gpu.clproj gpuTransfer after --links
./clself build stdlib/gpu.clproj gpuSequence --strict --separate -o sequence
./sequence 25165824 2
sh tests/amd64_gpu.sh ./clself
```

[範例](gpu_sequence.cl)模擬配置、第一次寫入、第二次讀取和釋放。回傳 `1` 代表先寫後讀。最後一個引數是已確認完成的序號，若只完成第一筆，此範例拒絕釋放。把讀取使用的 `ready` 改成 `ready-1` 會在建置時被拒絕。這個範例用本地陣列，請建置為普通命令。可從宿主載入的入口是 [gpuAllocate、gpuHost 和 gpuTransfer](gpu_access.cl)。

## 送出複製

[選用的宿主](../tools/Buffers.ps1)使用 PowerShell 7.4 或以上。Windows 和 Linux 都能使用。Vulkan 路徑需要系統 Vulkan 載入器與支援傳輸、可映射一致性記憶體的驅動。OpenGL 路徑和[運算著色器](COMPUTE.md)共用宿主，傳輸需要桌面 OpenGL 4.3。Windows 的 `-Backend DirectX12` 使用 Direct3D 12，`-List` 可查 DXGI 裝置編號、軟體標記、功能層級 11.0 支援、專用顯示記憶體及共用記憶體容量。[Metal 佇列](METAL.md#從-amd64-使用同一套佇列)可在兩個 AMD64 平台操作 Mac 上的共享緩衝區。無裝置時可明確指定 `-Backend Replay`，該路徑不呼叫 Vulkan。編譯器和契約沒有 PowerShell 或圖形驅動依賴。

```powershell
./tools/Buffers.ps1 -List
./tools/Buffers.ps1 -List -Backend OpenGL
./tools/Buffers.ps1 -Compiler ./clself -Backend Vulkan -Device 0 -Run {
    param($gpu)
    $source=$gpu.Create(4,'Staging')
    $mesh=$gpu.Create(4,'Vertex')
    $out=$gpu.Create(4,'Staging')
    $gpu.Upload($source,0,[byte[]](10,20,30,40))
    $first=$gpu.Copy($source,0,0,$mesh,0,0,4)
    $second=$gpu.Copy($mesh,0,$first,$out,0,0,4)
    $gpu.Retire($source)
    $null=$gpu.Wait($second)
    $gpu.Read($out,0,4) -join ','
}
```

輸出 `10,20,30,40`。Vulkan 裝置清單列出本次列舉的索引、名稱、供應商與裝置編號、裝置類型、API 與驅動版本、傳輸、運算和繪圖佇列、完整 32 位元索引支援及記憶體能力。重新列舉時順序可能變動。預設選第 0 個裝置。選不到指定裝置、找不到可用記憶體類型或配置失敗時回報錯誤。每個區塊在建立它的執行緒上提交，預設使用一條佇列。離開時等待尚在執行的工作並清理所有資源。只使用傳輸時，Vulkan 和 CPU 重播載入三個臨時函式庫，OpenGL、DirectX 12 和 Metal 各額外載入一個後端契約。選擇雙佇列時再載入佇列規劃和排程契約。設定容量預算時額外載入一個契約。離開區塊後清理臨時檔案，同一程序可[重用建置產物](COMPUTE.md#著色器快取)。

| 呼叫 | 規則 |
| --- | --- |
| `Create(bytes, role)` | 容量為 1 至 2,147,483,647 位元組。角色為 Staging 或 Vertex、Index、Uniform、Storage 的組合。新配置沒有可讀資料。 |
| `Upload(buffer, offset, data)` | 同步寫入緩衝區。允許覆蓋或緊接已初始化範圍追加，不能留下空洞。須先確認所有使用者完成。 |
| `Read(buffer, offset, bytes)` | 同步取回位元組。整段必須已初始化，且先前的寫入已確認完成。允許與其他讀取重疊。 |
| `UploadAsync(dst, offset, writeAfter, data)` | 將輸入複製到獨立的暫存緩衝區，排入 GPU 寫入並回傳序號。須給目的地最後使用序號。 |
| `ReadAsync(src, offset, readAfter, bytes)` | 以來源最後寫入序號排入 GPU 複製，回傳含 `Ticket` 的讀回請求。 |
| `Receive(request)`、`Discard(request)` | 由同一宿主取回已完成的快照或放棄請求，兩者合計只能成功一次。 |
| `Copy(src, start, readAfter, dst, offset, writeAfter, bytes)` | 送出一筆非同步複製，回傳從 1 開始的序號。兩個緩衝區必須不同、同屬此佇列且仍可用。分別聲明來源的最後寫入、目的地的最後使用。沒有前序時填 0。 |
| `Poll()`、`Wait(serial)` | 查詢連續完成的序號，或等到指定序號。兩者都回收已完成的命令、圍欄和到期的延遲釋放。 |
| `Resize(buffer, bytes)` | 等待由呼叫端明確完成。閒置時先配置新空間，成功才替換。原內容及依賴紀錄清空。 |
| `Release(buffer)`、`Retire(buffer)` | 前者要求最後使用已完成。後者立即禁止後續存取，最後使用完成後才釋放。兩者均拒絕重複釋放。 |

## 緩衝區容量預算

用 `-BufferBudgetBytes` 限制一個佇列同時持有的緩衝區和影像容量。單位為位元組，接受 0 到 9,223,372,036,854,775,807。指定 0 會拒絕所有正容量請求。省略時沿用原有流程，略過預算契約的建置與載入，以下四個屬性均為空值。

```powershell
./tools/Buffers.ps1 -Compiler ./clself -Backend Replay -BufferBudgetBytes 64 -Run {
    param($q)
    $b=$q.Create(24,'Storage')
    $q.Resize($b,40)
    $q | Select-Object CapacityBytes,PeakCapacityBytes,RemainingBufferBytes
    $q.Release($b)
}
```

這裡 `BufferBudgetBytes` 是 64。替換時舊的 24 位元組要保留到新的 40 位元組配置成功，因此峰值 `PeakCapacityBytes` 是 64。完成後 `CapacityBytes` 為 40，`RemainingBufferBytes` 為 24。若嘗試將最初的 24 擴為 41，會在呼叫驅動前收到 `Buffer capacity budget exceeded`，原本的資料、依賴、容量和峰值都會保留。

所有後端共用 [gpuBudget](gpu_access.cl) 的容量判斷。網格頂點及索引、非同步上傳及讀回暫存都計入。延遲釋放的緩衝區要等 `Wait` 或 `Poll` 確認已完成並回收後才歸還額度。已完成的讀回快照仍佔用額度，直到 `Receive` 或 `Discard`。可用 [amd64_gpu_budget.ps1](../tests/amd64_gpu_budget.ps1) 以相同的後端、裝置和 Metal 命令驗收。

[Vulkan 及 OpenGL 繪圖](SCENE.md#局部更新貼圖和選擇取樣器)的貼圖每像素計入 4 位元組，畫格每像素計入 8 位元組，包含 RGBA8 與四位元組的深度附件。只讀回顏色，已排入釋放的附件仍計入容量。若使用固定的舊預算，請按每個畫格的寬乘高再乘 4 補足深度容量。

此限制只計入應用要求的緩衝區與影像容量。驅動對齊、同步傳輸內部的暫存、取樣器與著色器等驅動物件和其他程序用量均在範圍外。原有 `AllocatedBytes` 依後端的配置紀錄計算，可能包含 Vulkan 對齊。即使仍有額度，裝置也可能無法配置。

## 顯式依賴與同步

[介面版本 1](../tools/ABI.md)中三個傳輸入口的前四格都是 `storage`，依序為容量、已初始化的連續位元組數、最後一次 GPU 使用序號和最後一次 GPU 寫入序號。初始皆為 0。其餘引數依契約排序，最後一格為結果。

- `gpuAllocate` 接收動作、位元組數與完成序號。建立、替換、釋放的動作編號分別為 0、1、2。回傳新容量。
- `gpuHost` 接收模式、偏移、位元組數與完成序號。讀為 0，寫為 1，回傳範圍尾端的下一個位置。
- `gpuTransfer` 接收模式、偏移、位元組數、直接前序與已提交序號。依公開提交順序，寫入要求上次使用，讀取只要求上次寫入。即使先前的操作已完成，仍須給出同一前序。每次複製以相同的已提交序號檢查兩端，上限為第 2,147,483,647 筆。用完後須建立新佇列。

[宿主](../tools/Buffers.cs)先檢查兩份私有狀態，兩者通過且驅動接受提交後才發布。可查詢各緩衝區的 `Capacity`、`Initialized`、`LastUse`、`LastWrite`，以及佇列的 `Submitted`、`Completed`、`PendingReleases`、`AllocatedBytes`、`LastHazards`。最後一項合併兩端的位元遮罩。

| 位元 | 資源關係 | 傳輸屏障 |
| --- | --- | --- |
| 1 | 先寫後讀 RAW | 寫入對後續讀取可見 |
| 2 | 先讀後寫 WAR | 等待讀取結束 |
| 4 | 先寫後寫 WAW | 上次寫入先於本次寫入 |

[Vulkan 介面](../tools/Vulkan.cs)按整個緩衝區保守追蹤，每次複製後另加通往主機讀取的屏障。每筆提交各有一個圍欄。送出下一筆不用先等待前一筆，裝置是否並行執行由驅動決定。可參考 Khronos 的[同步範例](https://docs.vulkan.org/guide/latest/synchronization_examples.html)、[命令提交](https://docs.vulkan.org/refpages/latest/refpages/source/vkQueueSubmit.html)、[圍欄等待](https://docs.vulkan.org/refpages/latest/refpages/source/vkWaitForFences.html)與[裝置失效規則](https://docs.vulkan.org/spec/latest/chapters/devsandqueues.html#devsandqueues-lost-device)。

[OpenGL 介面](../tools/OpenGL.cs)由 [gpuGlPlan](gpu_gl.cl)選擇後續存取使用的屏障。無衝突時遮罩為 0。衝突後的儲存緩衝區運算使用 `GL_SHADER_STORAGE_BARRIER_BIT`，複製和主機讀寫使用 `GL_BUFFER_UPDATE_BARRIER_BIT`。有著色器存取紀錄時，主機存取前也會保守地加入屏障。每筆命令排入圍欄並送出，輪詢採零逾時，關閉才呼叫 `glFinish`。裝置可自行決定實際排程。參照 Khronos 的 [glMemoryBarrier](https://github.com/KhronosGroup/OpenGL-Refpages/blob/main/gl4/glMemoryBarrier.xml) 和 [glClientWaitSync](https://github.com/KhronosGroup/OpenGL-Refpages/blob/main/gl4/glClientWaitSync.xml)。

[DirectX 12 介面](../tools/DirectX12.cs)預設每筆複製或運算都在同一條 DIRECT 佇列單獨呼叫一次 [ExecuteCommandLists](https://learn.microsoft.com/en-us/windows/win32/api/d3d12/nf-d3d12-id3d12commandqueue-executecommandlists)。因此上一筆完成後才執行下一筆。預設堆積的緩衝區依賴[狀態自動提升與回復](https://learn.microsoft.com/en-us/windows/win32/direct3d12/using-resource-barriers-to-synchronize-resource-states-in-direct3d-12#implicit-state-transitions)。若改成一次送出多份命令清單，必須重新判定屏障。單佇列策略允許 CPU 連續提交，但相互獨立的 GPU 工作仍依序執行。

單佇列以同一個圍欄的遞增值記錄進度。同步的 `Upload` 及 `Read` 透過臨時 UPLOAD 或 READBACK 緩衝區完成，會[同步等待](https://learn.microsoft.com/en-us/windows/win32/api/d3d12/nf-d3d12-id3d12fence-seteventoncompletion)，可能連帶等到同佇列較早的操作。這些內部複製不增加公開序號。`Poll` 與 `Wait` 依提交順序對應實際完成值，只有[確認完成](https://learn.microsoft.com/en-us/windows/win32/api/d3d12/nf-d3d12-id3d12commandallocator-reset)才重用命令配置器，突發工作結束後保留至多兩對已回收的命令清單及配置器。驅動回傳[裝置已移除](https://learn.microsoft.com/en-us/windows/win32/api/d3d12/nf-d3d12-id3d12fence-getcompletedvalue)時會報錯。

[Metal 介面](../tools/Metal.cs)透過明確指定的子程序送出工作。Mac 預設使用一條受追蹤的 Metal 佇列。`Upload`、`Read` 會傳送資料，`Copy` 與 `Dispatch` 只送出命令並等待提交回覆。[繪圖](SCENE.md#metal-繪圖)傳送相機、物件變換、色彩與資源編號。結果會留在 Mac，直到讀回。通用契約和 [gpuMetalPlan](gpu_metal.cl) 在 AMD64 執行，實際命令完成與資源持有由 [Mac 宿主](../tools/MetalHost.swift)檢查。

## 非同步上傳與讀回

下例在等待前連續提交四筆命令。第二筆讀回使用獨立空間，即使稍後改寫來源並先取第四筆，也能讀到原值。

```powershell
./tools/Buffers.ps1 -Compiler ./clself -Backend Replay -Run {
    param($gpu)
    $a=$gpu.Create(4,'Storage')
    $first=$gpu.UploadAsync($a,0,0,[byte[]](1,2,3,4))
    $before=$gpu.ReadAsync($a,0,$first,4)
    $edit=$gpu.UploadAsync($a,1,$before.Ticket,[byte[]](8,9))
    $after=$gpu.ReadAsync($a,0,$edit,4)
    $gpu.Retire($a)
    $null=$gpu.Wait($after.Ticket)
    $gpu.Receive($after) -join ','
    $gpu.Receive($before) -join ','
}
```

輸出 `1,8,9,4` 和 `1,2,3,4`。可把 `Replay` 改成所用的後端。每次排入上傳或讀回都占用一個公開序號，其他命令可以直接依賴它。可用 `Poll()` 確認進度。當 `Completed` 小於請求的 `Ticket`，`Receive` 會拒絕取回並保留請求。放棄時可立即 `Discard`，實際釋放仍等到複製完成。未取回的快照會占用空間直到放棄或關閉宿主。

每筆非同步傳輸使用一份與資料長度相同的暫存緩衝區，計入 `AllocatedBytes`。上傳呼叫返回後可以修改原陣列，暫存緩衝區會在確認序號完成時回收。Vulkan 使用主機可見且一致的記憶體。DirectX 12 直接對 [UPLOAD 或 READBACK 堆積](https://learn.microsoft.com/en-us/windows/win32/api/d3d12/ne-d3d12-d3d12_heap_type)進行 CPU 存取，依[讀回規則](https://learn.microsoft.com/en-us/windows/win32/direct3d12/readback-data-using-heaps)在完成後才映射快照。OpenGL 和 Metal 使用各自的獨立緩衝區。

非同步範圍是排入 GPU 的複製。配置、填入暫存資料、提交命令及取回快照仍由呼叫執行緒處理。遠端 Metal 在 `UploadAsync` 傳送輸入，在 `Receive` 才傳回快照，兩次網路傳輸都是同步的。需要限制記憶體用量時，定期確認完成並取走或放棄請求。[嚴格驗證範例](gpu_sequence.cl)中的 `gpuStaging` 證明上傳、讀回和覆寫的資源存取次序，實際資料內容另由[宿主驗收](../tests/amd64_staging.ps1)核對。

## 選擇佇列數

預設使用一條佇列。加上 `-Parallel` 就要求兩條，不足時在執行區塊開始前報錯。若兩種配置都可接受，改用 `-PreferParallel`。兩個選項互斥，裝置編號和後端始終由呼叫端指定。更新宿主後請重開 PowerShell，Metal 另需更新 Mac 端的 [MetalHost.swift](METAL.md#佇列如何檢查操作)。

```powershell
./tools/Buffers.ps1 -Backend Vulkan -List
./tools/Buffers.ps1 -Compiler ./clself -Backend Vulkan -Device 0 -PreferParallel -Run {
    param($q)
    $q.QueueCount
    if ($q.QueueFallback) { $q.QueueFallback }
}
```

`QueueCount` 是實際採用的佇列數。只有要求優先並行、實際降成單佇列時，`QueueFallback` 才有原因。[gpuQueuePlan](gpu_schedule.cl) 接收同一裝置上符合用途的佇列數（最多兩條）、跨佇列同步能力和最低需求。回傳 2 表示具備雙佇列與同步，1 表示只能使用單佇列且呼叫端接受，0 表示拒絕。兩種配置都要遵守相同的[資料依賴](#顯式依賴與同步)。選擇在提交前完成。

- Vulkan 清單的 `transferPair`、`computePair` 表示能否在同一個佇列族找到兩條符合用途的佇列。另需 1.2 和時間軸信號量。若不支援 1.2、同族佇列不足，或驅動明確回報缺少所請求的時間軸功能，可在初始化時降級。
- OpenGL 固定單佇列。Metal 由 Mac 回報能否同時建立第二條佇列和兩個事件。DirectX 12 和 CPU 重播提供雙佇列路徑。DirectX 12 建立裝置、佇列或圍欄失敗時直接報錯。 `-Graphics` 一律使用單佇列，可搭配 `-PreferParallel` 查詢降級原因，若指定 `-Parallel` 會拒絕。
- 不能用降級略過錯誤的裝置編號、不合法的著色器、通訊失敗或提交失敗。宿主不會自動改選其他裝置、改用 CPU 或重送已提交的工作。

```powershell
./tests/amd64_gpu_queues.ps1 -Compiler ./clself -Backend Replay -ExpectedQueues 2
./tests/amd64_gpu_queues.ps1 -Compiler ./clself -Backend Vulkan
```

## 雙佇列排程

在 `tools/Buffers.ps1` 的執行指令加上 `-Parallel`，原有的 `Copy`、`Dispatch`、前序參數和 `Wait` 不變。仍從建立佇列的同一個執行緒提交。可查 `QueueCount`、`LastQueue` 和 `LastWait`，最後一項是剛才那筆命令須等待的另一條佇列的序號。零表示無跨佇列等待。

```powershell
./tools/Buffers.ps1 -Compiler ./clself -Backend Replay -Parallel -Run {
    param($gpu)
    $a,$b,$c,$d=1..4 | ForEach-Object { $gpu.Create(4,'Storage') }
    $gpu.Upload($a,0,[byte[]](1,2,3,4))
    $gpu.Upload($d,0,[byte[]](5,6,7,8))
    $one=$gpu.Copy($a,0,0,$b,0,0,4)
    $two=$gpu.Copy($a,0,0,$c,0,0,4)
    $three=$gpu.Copy($d,0,0,$b,0,$one,4)
    $four=$gpu.Copy($d,0,0,$a,0,$two,4)
    $gpu.LastWait
    $null=$gpu.Wait($four)
    $gpu.Read($c,0,4) -join ','
}
```

輸出 `1` 和 `1,2,3,4`。第 1、2 筆可同時讀取 A。第 4 筆覆寫 A，和第 2 筆在同一條佇列，仍須等另一條佇列上的第 1 筆。第 3 筆對 A 沒有影響。[gpuForkJoin](gpu_sequence.cl) 在編譯時證明這組等待關係。

[排程契約](gpu_schedule.cl)按提交序號奇偶輪流選擇佇列 0、1。每份配置保存兩個序號，初始都是 0。讀取更新本佇列的使用紀錄並保留另一邊。寫入必須涵蓋兩邊的使用者，成功後以新寫入取代原有紀錄。對另一條佇列，需要等到來源最後寫入和目的地最後使用兩者中較晚的一筆，只納入位於該佇列的前序。等待序號永遠小於本次序號。宿主在驅動接受提交後才發布紀錄。確認完成和延遲釋放仍按照公開序號連續推進。

- Vulkan 需要 1.2、同一個佇列族的兩條可用佇列及[時間軸信號量](https://docs.vulkan.org/refpages/latest/refpages/source/VkPhysicalDeviceTimelineSemaphoreFeatures.html)。每條佇列各有一個信號量。[提交](https://docs.vulkan.org/refpages/latest/refpages/source/VkTimelineSemaphoreSubmitInfo.html)保留原有的緩衝區屏障與完成圍欄。
- DirectX 12 使用兩條 DIRECT 佇列，每條各有一個圍欄。依[多佇列同步規則](https://learn.microsoft.com/en-us/windows/win32/direct3d12/user-mode-heap-synchronization)插入 [GPU 端等待](https://learn.microsoft.com/en-us/windows/win32/api/d3d12/nf-d3d12-id3d12commandqueue-wait)。內部同步傳輸另用獨立圍欄。
- [Metal](METAL.md#佇列如何檢查操作) 需要本版 Mac 宿主。每條佇列各有一個 [MTLEvent](https://developer.apple.com/documentation/metal/mtlevent)，Mac 端會再次核對等待序號。
- Replay 在 CPU 上優先執行佇列 1 中可執行的工作，用來檢查相依次序。OpenGL、繪圖和缺少必要能力的裝置拒絕雙佇列。

```powershell
./tests/amd64_gpu_parallel.ps1 -Compiler ./clself -Backend Replay
./tests/amd64_gpu_parallel.ps1 -Compiler ./clself -Backend Vulkan
./tests/amd64_transfers.ps1 -Compiler ./clself -Backend Vulkan -Parallel
./tests/amd64_compute.ps1 -Compiler ./clself -Backend Vulkan -Parallel
```

可替換為 Windows 的 `-Backend DirectX12` 或 [Mac 命令](METAL.md#從-amd64-使用同一套佇列)搭配 `-Backend Metal`。[驗收](../tests/amd64_gpu_parallel.ps1)包含多讀者、兩種前序的最大值、拒絕過期前序、延遲釋放和重新配置。資源依賴按整份配置追蹤，沒有按位元組切分。兩條佇列允許工作重疊，實際同時執行與效能取決於裝置和工作負載。

## 驗收與限制

```powershell
./tests/amd64_transfers.ps1 -Compiler ./clself -Backend Replay
./tests/amd64_staging.ps1 -Compiler ./clself -Backend Replay
./tests/amd64_staging.ps1 -Compiler ./clself -Backend Vulkan
./tests/amd64_transfers.ps1 -Compiler ./clself -Backend Vulkan -Device 0
./tests/amd64_transfers.ps1 -Compiler ./clself -Backend OpenGL -Device 0
./tools/TransferGrid.ps1 -Compiler ./clself -Backend Vulkan -Device 0
./tools/TransferGrid.ps1 -Compiler ./clself -Backend OpenGL -Device 0
./tools/TransferGrid.ps1 -Compiler ./clself.exe -Backend DirectX12 -Device 0
```

[傳輸驗收](../tests/amd64_transfers.ps1)在第一次等待前連續送出六次複製，檢查依賴、拒絕後的狀態、延遲釋放、讀回、改變容量和帶著未完成命令關閉佇列。預設的單佇列重播立即複製資料，但要等查詢或等待才推進可見的完成序號。

[網格量測](../tools/TransferGrid.ps1)使用 1,048,576 個頂點，每個有六個 binary32 值。每次先把 24 MiB 資料寫入暫存區，送出兩筆各 24 MiB 的複製，等待後讀回並核對每個位元組。測量含宿主呼叫、上傳、兩次複製、等待與讀回，排除準備資料、建立三個長期配置和逐位元組比對。DirectX 12 的臨時傳輸緩衝區配置及釋放計入時間。預熱一次後取五次中位數。另修改中心頂點四個位元組，核對其他資料未變。以下是本機量測，Vulkan 使用 Khronos 同步驗證。各自使用三個緩衝區，緩衝區容量總計 75,497,472 位元組，未計驅動內部及宿主陣列。

| 環境 | 執行方式 | 傳輸往返中位數 |
| --- | --- | --- |
| Windows AMD64，NVIDIA GeForce RTX 4060 | Vulkan 1.4.341，實體顯示卡 | 11.05 ms |
| Windows AMD64，NVIDIA GeForce RTX 4060 | OpenGL 4.6，實體顯示卡 | 11.69 ms |
| Windows AMD64，NVIDIA GeForce RTX 4060 | DirectX 12，實體顯示卡 | 16.85 ms |
| Windows AMD64，Microsoft Basic Render Driver | DirectX 12，軟體驅動 | 36.79 ms |
| Linux AMD64，WSL，Mesa llvmpipe LLVM 21.1.8 | Vulkan 1.4.335，軟體驅動 | 34.57 ms |
| Linux AMD64，WSL，Mesa llvmpipe LLVM 21.1.8 | OpenGL 4.5，軟體驅動 | 32.63 ms |
| Windows 與 Linux AMD64 | CPU 重播，通過依賴與資料驗收 | 未計時 |

編譯期驗證涵蓋三份契約的前提、狀態更新、衝突遮罩及[範例](gpu_sequence.cl)的呼叫順序。動態輸入在受檢入口檢查。宿主仍負責對應真實物件、佇列序號和完成訊號，並正確執行屏障、指標存取及釋放。缺少完成證據且驅動未回報裝置失效時，拒絕繼續使用並保留可能在用的資源。實體裝置失效尚未注入驗收。

另以 Windows AMD64 透過內網 SSH 連至 macOS 27.2 的 Apple A18 Pro，測得相同網格的 **遠端往返中位數 3,034.86 毫秒**。每輪包含上傳 24 MiB、Mac 上兩次各 24 MiB 的複製、等待、讀回 24 MiB 及通訊開銷。四位元組的局部修改亦通過。此數據高度依賴連線，無法從中分離出 GPU 執行時間。

緩衝區傳輸可和[運算著色器](COMPUTE.md)共用同一套排程。Vulkan 的 Staging 優先使用主機快取，其他角色優先使用裝置本地記憶體，兩者皆須可映射且一致。Vulkan 每個緩衝區使用一份獨立配置。OpenGL 使用緩衝區物件，DirectX 12 使用獨立的預設堆積緩衝區。兩者的 `AllocatedBytes` 回報要求的容量，不含 DirectX 12 的臨時上傳與讀回空間，驅動的實際佔用量可能不同。此處量測僅涵蓋傳輸。[動態網格](SCENE.md#百萬頂點量測)另列 OpenGL 的離屏繪圖 FPS。既有的 [OpenGL 繪圖宿主](GPU.md)使用獨立介面。其他實體 GPU 廠牌及圖形後端尚待驗收。
