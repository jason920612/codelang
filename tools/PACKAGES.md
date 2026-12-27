# 在多個專案共用本機套件

Windows 和 Linux AMD64 的 `clself` 可以核對已備妥的本機來源。[應用](../examples/packages/app.clproj)和[讀取器](../examples/packages/reader.clproj)共用同一份 `pkg/base.cl` 與 `pkg/width.cl`。即使編譯時沒有網路，也能從已核對的來源重建。

```sh
./clself build examples/packages/app.clproj extent --strict --separate -o extent
./extent 7
./clself build examples/packages/reader.clproj width --strict -o width
./width 7
```

分別輸出 31 和 15。Windows 把命令名稱換成 `.\clself.exe`，建置目標加上 `.exe`。編譯器無須套件服務、登錄檔或外部工具鏈。

## 直接依賴與版本

```text
project packages [
    Base "pkg/base.cl" uses [] exports [twice],
    Width "pkg/width.cl" uses [Base] exports [width],
    Height "pkg/height.cl" uses [Base] exports [height],
    App "app.cl" uses [Width, Height] exports [extent]
];
modules "packages.lock.json";
```

每個來源是單一模組，第一項宣告給出模組名稱、版本，以及和清單順序相同的直接依賴。下面是 `pkg/height.cl` 的開頭。

```text
package Height "1.2" uses [Base "1.0"];
```

版本必須是非空字串，依解析後的值完全相等才相容。沒有自動選版、版本範圍或下載。路徑相對於專案檔，需符合模組的本機相對路徑限制。提供者排在使用者前面。每個名稱只有一個提供者。多個泛型實例共用來源時，套件標頭使用第一個實例的名稱，鎖定清單分列各實例的具名型別與版本。

若 `Height` 要求 `Base "2.0"`，而 `Width` 仍要求 `Base "1.0"`，編譯器會列出兩個請求及各自往上的一條路徑。

```text
package-conflict Base@"1.0" <- Width <- App vs Base@"2.0" <- Height <- App
```

單一請求與實際版本相異時，另一側會列出實際提供的版本。即使兩個使用者同意同一版本，也必須與來源宣告吻合。套件和普通模組一樣，只能呼叫直接依賴的公開實作。嚴格模式拒絕未驗證的實作與多解意圖。

## 建立和升級鎖定清單

1. 先在專案寫好 `modules "packages.lock.json";`。專案檔本身也在摘要範圍內。新專案可直接執行預覽，首次建立後核對並提交清單和來源。
2. 更新來源與版本請求後，先把候選清單另存到檔案。只有命令成功才審查輸出，直接覆蓋現有鎖定檔會失去對照依據。預覽仍會驗證選定的程式，但跳過專案內的基準比對。命令列明確要求的基準仍會核對。
3. 核對內容變動與依賴路徑。接受升級時將候選清單原樣換入，再執行一般的 `check` 或 `build`。其他契約、副作用和列舉基準仍須分別通過。

```sh
./clself preview-modules examples/packages/app.clproj --separate > candidate.json &&
    diff -u examples/packages/packages.lock.json candidate.json
```

PowerShell 7.4 以上可用原生命令的位元組重新導向，再用選用的[審查工具](Compare-CodelangPackages.ps1)逐項查看前後內容。

```powershell
.\clself.exe preview-modules examples/packages/app.clproj --separate > candidate.json
if ($LASTEXITCODE -eq 0) {
    .\tools\Compare-CodelangPackages.ps1 examples/packages/packages.lock.json candidate.json | Format-List
}
```

- `modules` 記錄來源、版本、位元組數、摘要、依賴、公開契約及副作用。版本請求已逐一核對，沿 `uses` 指到的提供者即可讀到確切版本。私有實作的變動也會改變來源摘要。
- `declarations` 保留專案政策和具名型別的詞元，包括欄位值域、單位、事件處理規則。`types` 列出函數與欄位綁定，`domains` 列出列舉。嚴格專案的 `exemptions` 固定為空陣列。嘗試加入豁免會使預覽失敗。
- 使用 `--incremental` 時每輪核對鎖定清單。修改公開契約會重新驗證直接使用者。其餘函數沿用通過現有相依檢查的證明。沒有套件解壓快取或每個模組的暫存檔。
- 如果要以 `--module` 選取部分依賴，專案內不要指定全域模組、契約或副作用基準。用相同的選取範圍執行預覽，並在一般命令加 `--require-modules 選取範圍.json`。未提供任何鎖定清單時，一般命令會拒絕套件專案。

## 比對邊界

`packages-v1` 使用 UTF-8 與 LF。保留預覽命令產生的格式，編譯器逐位元組核對，僅允許檔尾多出的 CR 或 LF。內容摘要涵蓋註解及換行，所以版本控制應在各平台保留相同的來源位元組。

`rolling62` 是兩個初值為零的整數。對每個位元組 `b`，分別計算 `(a * 1000003 + b + 1) % 2147483647` 和 `(c * 1000033 + b + 1) % 2147483647`。鎖中以十進位字串保存 `a * 2147483647 + c`。此摘要只用來偵測本機變動，可能碰撞，不提供來源認證或防蓄意竄改保證。

完整報告受編譯器的 4 MiB 擷取空間與共用字串池容量限制。一般差異會指出第一個不同的套件或專案清單。若新報告或舊鎖超過 2 MiB 的來源讀取範圍，或舊鎖含無效位元組，拒絕後的診斷可能只能定位到整份鎖定檔。可用上面的預覽與逐行比較定位變更。
