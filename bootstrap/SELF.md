# Codelang AMD64 自舉套件

解壓後，在套件根目錄操作。每個平台只需一個已編好的 Codelang 種子。Windows 使用 `clself.exe`，Linux 使用 `clself`。建置應用程式只需這個檔案與應用程式來源。重建編譯器時還要保留 `compiler/` 內的來源和基準。

## Windows AMD64

```powershell
.\clself.exe check examples/strings.cl --strict
.\clself.exe build examples/checkout.cl checkout --strict -o checkout.exe
.\checkout.exe 80 30
.\clself.exe build compiler/self.clproj machine --allow-procedures --self -o next.exe
.\next.exe build compiler/self.clproj machine --allow-procedures --self -o third.exe
Get-FileHash clself.exe,next.exe,third.exe
```

## Linux AMD64

```sh
./clself check examples/strings.cl --strict
./clself build examples/checkout.cl checkout --strict -o checkout
./checkout 80 30
./clself build compiler/self.clproj machine --allow-procedures --self -o next
./next build compiler/self.clproj machine --allow-procedures --self -o third
sha256sum clself next third
```

`checkout` 應輸出 `50`。若來源與套件相同，三個同平台編譯器的 SHA-256 應一致。最後一行只供核對。可以另行比對儲存庫中的 `bootstrap/self.sha256`。第一次執行請先確認種子的來源可信。

- `-o` 只建立新檔。重跑時請指定新名稱。編譯失敗不會先截斷舊檔。輸出階段若磁碟發生錯誤，請捨棄未完成的新檔。`-o -` 會把二進位資料寫到標準輸出，只適合能保留原始位元組的接收端。
- 在 `build` 後面的選項加上 `--target windows-amd64` 或 `--target linux-amd64` 就能交叉編譯。從 Windows 複製到 Linux 後可能要補執行權限。
- `--allow-procedures` 只適用於明確豁免、沒有參數的程序入口。`--self` 另外啟用編譯器的檔案輸出介面，並逐項比對自舉專案的豁免清單。一般程式請省略這兩個選項。
- `clself` 內建檢查、診斷、程式圖、原始碼、契約和副作用輸出。如需 `context` 與 `run`，由同一顆種子執行 `clself build compiler/compiler.cl main --allow-procedures -o clc`。Windows 請使用 `.\clself.exe` 並將輸出命名為 `clc.exe`。
- 自舉版每次重新驗證和產碼，單一輸出上限 2 MiB。它不寫入中間碼或快取。編譯器和執行期仍有未證明的部分，不適合直接用於金融實盤。
