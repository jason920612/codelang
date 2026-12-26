# Codelang

請使用與本機平台相符的套件，解壓後在此目錄執行。請保留 `compiler` 和 `bootstrap` 兩個目錄。

## macOS ARM64

Apple Silicon Mac 需要 Xcode Command Line Tools。若尚未安裝，先執行 `xcode-select --install`。前端內建於 `clbuild`，本機建置會呼叫 Apple Clang 產生 ARM64 Mach-O，每次都重新編譯。

```sh
./clbuild examples/checkout.cl checkout --strict -o build/checkout
./build/checkout 80 30
./clbuild clc check examples/strings.cl --strict
```

## Windows 與 Linux AMD64

首次建置會從附帶的文字種子與原始碼建立 `build/clc-native` 或 `build/clc-native.exe`，不需要網路、Python、GCC 或其他開發工具。

### Windows PowerShell

```powershell
.\clbuild.exe examples/checkout.cl checkout --strict -o build/checkout.exe
.\build\checkout.exe 80 30
.\build\clc-native.exe check examples/strings.cl --strict
```

### Linux

```sh
./clbuild examples/checkout.cl checkout --strict -o build/checkout
./build/checkout 80 30
./build/clc-native check examples/strings.cl --strict
```

## 選擇輸出格式

各平台的折抵範例都應印出 `50`。預設使用本機格式。所有平台都能指定 `--target windows-amd64` 或 `--target linux-amd64`。只有 Mac 版支援 `--target macos-arm64`。

## 重建前端

各平台都可以用下列指令重建。Windows 將 `./clbuild` 改為 `.\clbuild.exe`，前端與輸出檔名加上 `.exe`。

```sh
./clbuild bootstrap
./clbuild compiler/compiler.cl main --allow-procedures --clc build/clc-native -o build/clc-next
```

`--allow-procedures` 只用於明確允許豁免程序的專案。自舉前端仍有這類程序，用 C 撰寫的 `clbuild` 也尚未形式化驗證。請在可信任的目錄建置，避免將本實驗版本用於金融實盤。

[原始碼與完整說明](https://github.com/jason920612/codelang)
