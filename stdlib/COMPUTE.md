# 用 Codelang 編寫 Vulkan 運算著色器

Windows 和 Linux AMD64 的 `clself` 可直接把[像素函數](../examples/compute.cl)編譯成 SPIR-V 1.0。以下指令只需原生編譯器。Windows 改用 `./clself.exe`，輸出路徑須為新檔案。

```sh
./clself context examples/compute.cl luminance weighted --links
./clself build examples/compute.cl luminance --target spirv-compute -o luminance.spv
./clself build examples/compute.cl luminance --strict -o luminance
./luminance 255
```

CPU 回傳 `76`。輸入以最低位元組放紅色，其次是綠、藍和透明度。亮度取 `(77R + 150G + 29B) / 256` 的整數商。另可選 `swapRB` 交換紅藍並保留透明度，或 `invertWord` 反轉全部 32 位元。

## 同一份來源在 CPU 與 GPU 執行

[選用宿主](../tools/Buffers.ps1)使用 PowerShell 7.4 或更新版本，從一份獨立的 `.cl` 快照編譯 CPU 函式庫和著色器。請使用可信任的編譯器與宿主。每個區塊共用一個運算管線，結束時清理臨時檔案。指定 `Replay` 可在沒有 Vulkan 的環境用 CPU 重播。指定 `Vulkan` 需要驅動程式、支援運算的佇列和可映射的一致性記憶體。選不到指定裝置會報錯。

```powershell
./tools/Buffers.ps1 -List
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

## 語言及介面限制

- `spirv-compute` 自動要求嚴格驗證。可用 `--module` 選擇模組，或用 `--incremental` 重用證明。拒絕 `--allow-procedures`、`--self`、`--separate`、`--library`、`--symbols`、`--events`。
- 入口為無前提的整數 `fn`，輸入是單一無單位的 `0..4294967295` 純量，輸出範圍須完全在此區間。函數本體支援明列依賴的 `let`、正向參照、輸入、32 位元非負常數和整數 `+ - * / %`。呼叫、條件式及迴圈不在此子集內。
- 加減乘保留低 32 位元。已驗證的輸出範圍使最後結果可精確表示。除法和餘數需要正的字面常數，且[產碼範圍檢查](../compiler/machine/entry.cl)必須能確認被除數完整落在無號 32 位元。即使來源合法，無法確認時仍拒絕。例如 `(pixel+1)/2` 的加法可能需要第 33 位元。
- SPIR-V 入口 `main`，工作群組為 `64 × 1 × 1`。集合 0 的綁定 0 唯讀、綁定 1 唯寫，兩者都是以 4 位元組為步幅的無號整數陣列。每次派送 1 至 4,194,240 個元素，群組數為 `(lanes+63)/64` 的整數商。兩個描述範圍均限制在作用中的前綴。每個執行個體先檢查兩邊的陣列長度，再按相同索引存取。

## 驗收和信任範圍

```sh
sh tests/amd64_compute.sh ./clself
sh tests/amd64_gpu.sh ./clself
pwsh -File tests/amd64_compute.ps1 -Compiler ./clself -Backend Replay
pwsh -File tests/amd64_compute.ps1 -Compiler ./clself -Backend Vulkan
```

[原生驗收](../tests/amd64_compute.sh)可另用環境變數 `SPIRV_VAL` 和 `SPIRV_DIS` 指向開發者的 SPIRV-Tools。建置和執行均不依賴這些工具。[運算驗收](../tests/amd64_compute.ps1)逐一比較 1、63、64、65、1,048,579 個元素的兩輪運算，並核對尾端 256 位元組保持不變。另有人工已知值、錯誤前序、角色、範圍、別名、過早讀回及延遲釋放的檢查。

| 環境 | 每個函數的比對數 | 最大無號整數絕對誤差 |
| --- | ---: | ---: |
| Windows AMD64，NVIDIA GeForce RTX 4060，Vulkan 1.4.341 | 2,097,544 | 0 |
| Linux AMD64，WSL，Mesa llvmpipe LLVM 21.1.8，軟體 Vulkan 1.4.335 | 2,097,544 | 0 |

[契約](gpu_access.cl)驗證群組數公式、位元組數、角色條件和資源狀態轉移。執行期檢查動態值。[管線](../tools/VulkanCompute.cs)、[同步和回收](../tools/Vulkan.cs)、編譯器尚未證明的走訪與輸出、驅動及硬體仍在信任範圍內。同步設計參照 Khronos 的[同步範例](https://docs.vulkan.org/guide/latest/synchronization_examples.html)及[派送介面](https://docs.vulkan.org/refpages/latest/refpages/source/vkCmdDispatch.html)。兩平台均另通過 CPU 重播。這些量測未涵蓋其他實體 GPU 廠商、其他圖形後端或繪圖效能。
