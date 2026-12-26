# Codelang AMD64

解壓後在此目錄執行。首次建置會從附帶的文字種子與原始碼建立 `build/clc-native` 或 `build/clc-native.exe`，不需要網路、Python、GCC 或其他開發工具。請保留 `compiler` 和 `bootstrap` 兩個目錄。

## Windows PowerShell

```powershell
.\clbuild.exe examples/checkout.cl checkout --strict -o build/checkout.exe
.\build\checkout.exe 80 30
.\build\clc-native.exe check examples/strings.cl --strict
```

## Linux

```sh
./clbuild examples/checkout.cl checkout --strict -o build/checkout
./build/checkout 80 30
./build/clc-native check examples/strings.cl --strict
```

兩個平台的範例都應印出 `50`。在建置指令加入 `--target windows-amd64` 或 `--target linux-amd64` 即可指定輸出格式。預設使用本機格式。

## 重建前端

兩個平台都可以用下列指令重建。Windows 將 `./clbuild` 改為 `.\clbuild.exe`，輸出檔名加上 `.exe`。

```sh
./clbuild bootstrap
./clbuild compiler/compiler.cl main --allow-procedures -o build/clc-next
```

`--allow-procedures` 只用於明確允許豁免程序的專案。自舉前端仍有這類程序，用 C 撰寫的 `clbuild` 也尚未形式化驗證。請在可信任的目錄建置，避免將本實驗版本用於金融實盤。

[原始碼與完整說明](https://github.com/jason920612/codelang)
