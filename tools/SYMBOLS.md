# 查詢 AMD64 原生位址

建置時加上 `--symbols`，編譯器會把來源對照附在同一個執行檔末尾。省略時不建立符號表。兩種建置都能離線完成，不需要外部組譯器、連結器或除錯工具。

## Linux

```sh
./clself build stdlib/collections.clproj material --strict --separate --symbols -o material
sh tools/claddr.sh --list ./material
id=$(sh tools/claddr.sh --id ./material)
pc=$(sh tools/claddr.sh ./material | awk '$3=="Map.mapChange" { print $1; exit }')
sh tools/claddr.sh --expect "$id" ./material "$pc"
printf '%s\n' "$pc" "$pc" | sh tools/claddr.sh --samples --expect "$id" ./material
```

[查詢工具](claddr.sh)使用 Linux 的 `/proc`、標準 shell、`od`、`awk` 等工具。輸出依序是區間起點、排除的終點、模組與函數、檔案和行號，欄位以 Tab 分隔。沒有傳位址時列出全表。取樣模式從標準輸入每行讀一個位址，輸出每個函數的樣本數。

## Windows

```powershell
.\clself.exe build stdlib/collections.clproj material --strict --separate --symbols -o material.exe
$rows = .\tools\Resolve-Codelang.ps1 .\material.exe
$id = .\tools\Resolve-Codelang.ps1 .\material.exe -IdOnly
$pc = ($rows | Where-Object Function -CEQ Map.mapChange | Select-Object -First 1).Start
.\tools\Resolve-Codelang.ps1 .\material.exe -Expect $id -Address $pc
.\tools\Resolve-Codelang.ps1 .\material.exe -Expect $id -Samples -Address @($pc,$pc)
```

[PowerShell 查詢工具](Resolve-Codelang.ps1)回傳物件，可用 `Format-Table` 或 `ConvertTo-Json` 檢視。

## 呼叫堆疊與錯版檢查

- 查詢值預設為相對於載入映像起點的位址（RVA）。接受十進位或帶 `0x` 的十六進位值。若除錯器提供絕對位址，用 `--base` 或 `-Base` 傳入該次執行的實際載入基址。ELF 和 PE 的載入位址都可能隨執行而改變。
- 用 `--stack` 或 `-Stack` 依序傳入當前指令位址和同一映像內由近到遠的返回位址。查詢端只對第二個及後續位址減一，將返回點對應回呼叫敘述。位址由除錯器提供，工具不會自行擷取程序的堆疊。
- 採集時連同位址保存整個執行檔的 SHA-256。日後查詢用 `--expect` 或 `-Expect` 指定當時的摘要，錯版會停止。符號直接從這份執行檔讀取。即使機器碼相同，僅行號有變，摘要也會不同。只有數字位址時無從判斷來源版本。
- 每一行號表示敘述或純函數節點，函數開頭對應宣告。沒有產碼的斷言不占區間，相同位址採最後一筆。向量化迴圈、合併的運算式、展開的記錄欄位和清理指令，可能只對到所在敘述或相鄰敘述。啟動和執行期代碼通常顯示 `<unmapped>`，可改查呼叫它的返回位址。
- `--symbols` 可配合 `--incremental`，證明仍可重用。編譯器借用原有機器碼快取空間保存本輪符號，因此這個模式每輪都重新產生機器碼。一般模式保留原有快取策略。符號會含來源檔路徑與函數名稱。

[雙平台布局驗收](../tests/amd64_symbols.sh)涵蓋只改行號、改動機器碼長度、跨模組呼叫、增量重建與錯版拒絕。另可在備有 GDB 和 `prlimit` 的 Linux AMD64 開發環境執行 `sh tests/amd64_symbol_debug.sh ./clself`。此[選用驗收](../tests/amd64_symbol_debug.sh)在幾何迴圈中每 17 條指令取一個樣本，另以限制記憶體的方式追蹤配置失敗的來源。樣本分布不代表經過時間。

## CLMAP001 格式

從檔尾讀取最後 12 個位元組，前 4 個是符號表在檔案中的起點，後 8 個是 ASCII `CLMAP001`。所有整數都是小端序無號 32 位元。表格由起點延伸到這 12 個位元組之前。執行檔連同符號表的上限為 8 MiB。

每筆以 RVA 和 `line * 4 + kind` 開頭。kind 為 1 時開始一個函數，後接函數名、來源檔及模組名三個 UTF-8 字串，每個以零結束。沒有模組時最後一個字串為空。kind 為 0 時開始一段來源行，kind 為 2 時結束函數，該位址不包含在函數內。3 保留不用。未產生獨立指令的敘述可共用同一個 RVA。讀取時只輸出正長度的半開區間。
