# Codelang 版本紀錄

[使用說明](README.md) · [編譯器審查](AUDIT.md) · [逐版驗證與豁免統計](AUDIT.md#豁免數量的變化)

## 1.455

Stage B4 葉節點推進（Issues `#40`、`#32`、`#38`、`#41`：零未驗證呼叫者程序 `realApply`、`realParse`、`laneWidth`、`showLocation`、`showExpr` 全數形式證明）：在不動 `compiler.cl` 與 `macos.clproj` 的前提下，將 `compiler/machine/{real,syntax,graph,emit}.cl` 的 5 個共用 `SRA-` 葉節點轉換為嚴格契約／效果 `<i64>` 程序，`self`/`reference`/`arm64` 豁免各減少 `5` 個。

- **變更摘要**：
  - `compiler/machine/real.cl`（`#40`）：型別化 `buffer realLimb[56]: 0..1073741823;` 與 `buffer realEdge[2]: -9223372036854775808..9223372036854775807;`。以 1 行不透明值域包裝（`realNormWord`、`realPackWord`、`realAlignWord`、`realSigWord`、`singlePatternWord`、`singleImageWord`、`realExpOf`、`realAddWord`、`realSignedWord`）避免大型純決策樹 `ensures` 展開造成 `budget paths`，並將 `realApply` 拆為 `realApplySqrt`（線性守衛證 `RealRootDigit`／`RealRootRound`）、`realApplyPackKey`、`realApplyMulDivB`、`realApplyMulDiv`、`realApplyAddSub`、`realApply`（全值域接受 `i64`、無 `requires`、越界回傳 `realNone()`）；將 `realParse` 拆為 `realLimbMul10`、`realLimbDiv10`、`realParseScale`、`realParsePack`、`realParseExp`、`realParseFinish`、`realParseFrac`、`realParse`（內聯純量 `e10` 更新、單一迴圈尾呼叫、無區域陣列）。
  - `compiler/machine/syntax.cl`（`#32`）：將 `laneWidth` 移至 `buffer tokens[1048576];` 之前的檢查前綴，轉為 `diverges;` 效果化 `<i64>` 程序（顯式 `v >= -1 && v <= 1024` 守衛與線性迴圈不變式）。
  - `compiler/machine/graph.cl`（`#38`/`#41`）：將 `showLocation` 移至檔首並轉為嚴格效果 `<i64>` 程序（比照 `mShaderIssue` 顯式守衛 `mGenericReport` 長度前置條件，移除 `stream`）。
  - `compiler/machine/emit.cl`（`#41`）：將 `showExpr` 拆為 `showExprText`、`showExprCall`、`showExprNative`、`showExprNum`、`showExprVariant`、`showExpr`（`diverges;`、直接呼叫 `put(...)` 移除 `stream`、顯式守衛 `spec`/`extent`/`len` 前置條件），控制全域證明步數低於 `10,000,000`。
- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增 31 份嚴格契約／效果程序（契約總數：`self` `1,153 / 1,408`，餘量 `255`；`reference` `924`；`arm64` `929`；`macos` `659`）。所有迴圈遞減量、緩衝區索引與前置條件皆靜態證明。
  - **仍豁免項目**（`check_limits.py` 全部嚴格 `<= HEAD`、`0` 新增、`0` 調高、`0` `arm64` 一致性落差）：
    - `compiler/self.clproj.limits.json`: `140` -> **`135`**（移除 `laneWidth`、`realApply`、`realParse`、`showExpr`、`showLocation`）
    - `compiler/reference.clproj.limits.json`: `141` -> **`136`**（移除同 5 項）
    - `compiler/arm64.clproj.limits.json`: `126` -> **`121`**（移除同 5 項）
    - `compiler/macos.clproj.limits.json`: `124`（零變動）
    - `bootstrap/exemptions.json`: `141`（零變動）
  - **執行期檢查與已知限制**：`diverges;` 遞迴程序（`laneWidth`、`showExpr` 族群）保留呼叫深度守衛；`realApply` 越界輸入回傳 `realNone()`。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out455\{one,two,three,cross}.exe` 位元完全一致（SHA-256 `5FABADF9924B91698DE16641C7EAF986989ED17556FE354C4B08AF1E870FD715`）。
  - **四前端 `check` 與輸出驗證**：`self`（`135`）、`reference`（`136`）、`arm64`（`121`）、`macos`（`124`）皆 `RC=0`；`self.clproj` 的 `contracts`（`1,342,992` B）、`graph`（`4,016,358` B）、`source`（`3,319,640` B）皆 `RC=0`（驗證移除 `stream` 未耗盡字串池）。
  - **交叉建置與自舉稽核**：`linux-amd64`、`reference.clproj`、`arm64.clproj` 皆 `RC=0`；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）。
  - **嚴格模式檢查**：`str_boundary.cl`、`rec_pos.cl`、`real_check.cl`（涵蓋 `sqrt`、次正規數 `4.9406564584124654e-324`、`toF32`、`f32Bits`、`fromBitsF32`、`toF64`、`truncI64`）皆 `--strict` 通過並執行 `RC=0`。

## 1.454

Stage B3a（Issue `#48` 推進：macOS ARM64 後端 Stage A2.3／A3 + B1e 降階與 Apple Silicon 三向自舉固定點）：將 `compiler/macos/{lowering,entry,cli,runtime,parser}.cl` 升級以支援型別化全域緩衝區（`buffer : lo..hi`）、`effects [...]` 效果化檢查程序、`diverges;` 遞迴深度守衛／遞減與 `boundaryUse` 位元遮罩（`0..3`），並維持 `compiler/macos.clproj` 原有的 `64` 檔上限（不修改 `compiler/macos.clproj`、`compiler/project.cl` 或 `bootstrap/seed.*`）。

- **變更摘要**：
  - `compiler/macos/lowering.cl`：新增純驗證輔助 `ArmEntryText`、`ArmNamedSlice`、`ArmLoadOrSave`、`ArmLogicCond`、`ArmNarrow`、`ArmGlobalSym`、`ArmTextMode`、`ArmOutKind`、`ArmCopyText`、`ArmCallCount`、`ArmAbsExpr`、`ArmIsBranchOp`；擴充 `ArmCallee(streaming: 0..3)` 與 `ArmFinish(unitName: string)`；`mExpr` 支援全域／型別化緩衝區、純文字控制碼、效果化空字串與返還拷貝判斷；`mBlock` 改收 `s`（`divergesFn[spec[f]] ? 0 : spec[f]`）以去除 `spec`／`divergesFn` 依賴並嚴格壓低指標。
  - `compiler/macos/entry.cl`：擴充 `ArmFirstField(self, entryName)`；新增 `ArmSelfError`、`ArmNeg8`、`ArmIsStream`、`ArmParamKey`、`ArmNextBound`、`ArmBoundaryCheck(raw:0..1, r:0..1, u:0..3)`（修正 `boundaryUse[g]` 位元遮罩值域）；更新 `mBoundary` 以支援全域緩衝區保留與 `ArmRuntime(0..3)`。
  - `compiler/macos/cli.cl`：擴充 `ArmOptionWidth(option, mode)`、`ArmRequest(..., mode, platform, over)`、`ArmEntry(..., eff) -> 0..2`；新增 `ArmIsPreview`、`ArmEnforceMode`；更新 `machine()` 傳遞 `seq-1` 與 `s` 給 `mBoundary`／`mBlock`。
  - `compiler/macos/runtime.cl`：將 `ArmRuntime` 重新編號為 `0..3`（移除未用 `ArmRecord` 分支，`0/1` 為命令／原始邊界尾段、`2/3` 為 pool/stream 區段），避免 `mBoundary` 多餘呼叫 `ArmEndSection`。
  - `compiler/macos/parser.cl`：置入舊版 `macos.clproj` 專用的零值 `buffer effectList[1409];`、`buffer divergesFn[1409];`，讓 `macos.clproj` 維持 `64` 檔上限。
- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增／強化上述 macOS 後端純驗證輔助契約；四個修改之豁免程序指標全數嚴格 `<= HEAD`：
    - `mBlock`: `(39, 154, 162)` -> **`(39, 153, 161)`**
    - `mBoundary`: `(35, 156, 155)` -> **`(29, 155, 154)`**
    - `mExpr`: `(89, 414, 351)` -> **`(74, 408, 350)`**
    - `machine`: `(58, 308, 242)` -> **`(52, 308, 242)`**
  - **仍豁免項目**：`arm64`（`126`）與 `macos`（`124`）皆零新增、零調高、各減少 `9` 個欄位值，`arm64` 與 `reference`/`macos` 零一致性落差；`self`（`140`）、`reference`（`141`）、`bootstrap/exemptions.json`（`141`）零變動。
  - **已知限制**：`compiler/macos.clproj` 仍使用舊版 `compiler/syntax.cl` + `macos/parser.cl` 前端，尚不解析 `buffer : lo..hi` / `diverges;` 語法（後續切換 Stage A 前端後即可於 Mac 原生編譯 `str_boundary.cl` 與 `rec_pos.cl`）；`compiler/arm64.clproj` 仍使用單檔 `machine/reference.cl` 前端。
- **驗收結果**：
  - **Windows AMD64 交叉建置**：`clmac-win.exe`（`E1BB24AA...`）成功交叉編譯 Mach-O ARM64 `clmac1`（`842,240` B，SHA-256 `0A32B39BA2E5C7AC699C296473D4FB24C87CC82CB47CD3AEBDB1314FC80915B3`）；`clarm-win.exe` 與 `clmac-win.exe` 交叉編譯 `pure_main.cl` 皆產出 `33,152` B（`RC=0`）。
  - **Apple Silicon Mac ARM64 原生驗證（macOS `27.2`）**：`clmac1 -> clmac2 -> clmac3` 三向自舉位元完全一致（`0a32b39ba2e5c7ac699c296473d4fb24c87cc82cb47cd3aebdb1314fc80915b3`）；`codesign --verify --strict` 通過 `clmac1`、`clmac2`、`pure_arm`、`pure_mac_native`、`raw_mac_native`；原生執行 `pure_arm`（`RC=0`）、`pure_mac_native`（`RC=0`）與 `raw_mac_native`（`RC=3`）。
  - **四前端 `check` 與自舉稽核**：`self`、`reference`、`arm64`、`macos` 皆 `RC=0`；`python tools/bootstrap_native.py` 通過（`0` 變動）。

## 1.453

Stage B2e（Issue `#46` 推進：`mProgram`、`mApplication` 驗證完成；`entry.cl` 僅餘共用 `mCompile`）：將 `compiler/machine/entry.cl` 的 `mProgram`（`109` 路徑、`diverges;`）與 `mApplication`（`902` 路徑、`diverges;`；拆出 `mAppShader`、`mAppShaderCheck`、`mAppShaderParam`、`mAppLibrary`、`mAppLibArg`、`mAppLibWrite`、`mAppConsole`、`mAppConsoleStartup`、`mAppConsoleStart`、`mAppRequiredStep`、`mAppConsolePrefix`、`mAppEvents`、`mAppEventsInput`、`mAppEventsGrow`、`mAppConsoleFinish`、`mAppWriteback`）轉換為已形式證明之嚴格效果 `<i64>` 程序，並將 11 個共用緩衝區型別化置於各檔檢查前綴：`syntax.cl`（`fnName`、`fnLine`、`nb`、`body`、`boundaryUse`、`pureCount`）、`units.cl`（`listedMode`、`reached`）、`views.cl`（`writeCount`）與 `real.cl`（`realOutLow`、`realUse`）。

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增 18 份嚴格契約／效果程序（契約總數 `1,122 / 1,408`，餘量 `286`）。消除 `diverges;` 效果化程序內之區域陣列宣告（避免舊版 `runtime: buffer bounds`），並將 `mAppLibrary`（`slots <= 8193`）與 `mAppConsoleStart`（`required <= 8196`）之累計上界改為顯式檢查與單純線性不變式；著色器路徑顯式守衛 `et: 1..131071` 與 `f: 1..1024` 以符合 `MachineShaderBase` 契約；`mInteractive[0]` 透過區域 `sm: -1..1` 先行拒絕負值。
  - **執行期強制檢查**：互遞迴 `diverges;` 程序保留 `384` 幀呼叫深度執行期守衛（`fault:call depth`）；生成之程式入口／函式庫 ABI／事件迴圈維持原有執行期引數、長度槽位、溢位與前置條件檢查。
  - **仍豁免項目**：`compiler/self.clproj.limits.json` 由 `142` 降至 **`140`**（移除 `mApplication`、`mProgram`；零新增、零調高；`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141` 皆零變動）。僅 `reference`／`arm64` 的 `*_effects.json` 因共用緩衝區位置調整而刷新效果順序。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out453\{one,two,three,cross}.exe`（`out452\two.exe` 與 `out451\two.exe` 雙種子）完全一致（SHA-256 `7F8DD338B96B14BDE057257F6EBA5684345BB0E17546A60C8463CE8FE074D7E4`）。
  - **四前端 `check`**：`self`（`140`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out453\clself-linux`（`1,376,528` B、`8D482CEB2A32B594548D88A223177632263948D28192E8AF55E065A59F0447B8`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` `check`、`build` 與執行皆 `RC=0`。

## 1.452

Stage B2d（完成 Issue `#43` **12/12**，正式關閉 `#43`）：將 `compiler/machine/lowering.cl` 的 `mBlock` 與 `compiler/machine/entry.cl` 的 `mCheckedCall`、`mBoundary` 轉換為已形式證明之嚴格效果 `<i64>` 程序（`diverges;` 互遞迴與迴圈遞減量皆靜態證明），並將 18 個共用緩衝區型別化置於各檔檢查前綴：`bounds.cl`（`pre`、`divergesFn`）、`syntax.cl`（`action`、`stLine`、`lhs`、`rhs`、`yes`、`no`、`after`）、`flow.cl`（`heapCells`、`memOffset`）、`units.cl`（`paramUnit`、`varUnit`）、`views.cl`（`updateSize`、`updateCount`、`updateIndex`）、`modules.cl`（`mEventId`）與 `lowering.cl`（`mHeapLive`）。

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增 14 份嚴格契約／效果程序（`mBlock` `36` 路徑、`mBlockControl` `17`、`mBlockVarSet` `34`、`mBlockVarScalar` `112`、`mBlockHeapVar` `917`、`mBlockHeapIf`、`mBlockHeapIfFinish`、`mBlockWhileSimd` `172`、`mBlockCleanup`、`mRecordSource`、`mCheckedCall` `52`、`mBoundary` `41`、`mBoundaryPair` `13`、`mBoundaryArgs` `5`）；全部索引範圍、視圖端點、堆疊區域與迴圈遞減量（`mBlock` 以 `rem` 計步上界 `16,384`）皆獲靜態證明。契約總數 `1,104 / 1,408`（餘量 `304`）。
  - **執行期強制檢查**：互遞迴 `diverges;` 程序保留 `384` 幀呼叫深度執行期守衛（`fault:call depth`）；`mBoundary` 與 `mCheckedCall` 產生的機器碼於執行期檢查跨邊界別名、引數範圍、字串長度與前置條件。
  - **仍豁免項目**：`compiler/self.clproj.limits.json` 由 `145` 降至 **`142`**（移除 `mBlock`、`mBoundary`、`mCheckedCall`；零新增、零調高；`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141` 皆零變動）。僅 `reference`／`arm64` 的 `*_effects.json` 因共用緩衝區位置調整而刷新效果順序。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out452\{one,two,three,cross}.exe`（`out451\two.exe` 與 `out450\two.exe` 雙種子）完全一致（SHA-256 `93572EDA4B092AD454702DA99B5FDC0A4A46B1CC67CF96C030B40945A486FCB1`）。
  - **四前端 `check`**：`self`（`142`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out452\clself-linux`（`1,376,464` B、`9C9A6D93D9B608656AD63CB8C154BB4CD83AA281BE2EFC3E8DEB65CC9F7BA40E`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` `check`、`build` 與執行皆 `RC=0`。

## 1.451

Stage B2c（Issue `#43` 進度 `5/12 -> 9/12`：**首度驗證互相遞迴的 `diverges;` 效果化 `<i64>` 程序**）：將 `compiler/machine/lowering.cl` 的 4 個遞迴／互遞迴運算式降階程序轉換為已形式證明之嚴格效果程序：`mLane`（`371` 路徑、`diverges;`）、`mAddress`（拆出 `mAddressBounds`，`216` 路徑、`diverges;`）、`mExpr`（拆出 `mExprShaderArg`、`mExprShaderStep`、`mExprShaderLoop`、`mExprShader`、`mExprCallNamed`、`mExprCallEmit`、`mExprCall`、`mExprUnary`、`mExprDiv`、`mExprOp`，`312`／`146`／`18` 路徑、`diverges;`）與 `mVector`（`18` 路徑、`diverges;`）；新增 `mShaderMem[286752]: 0..4294967297` 取代 `entry.cl` 的 `flowMemory`、`mNewLabel` 與 `mShaderIssue`，並將 17 個共用緩衝區型別化置於各檔檢查前綴：`syntax.cl`（`eTop`、`op`、`val`、`loc`、`count`、`child`、`slot`、`target`、`nf`）、`bounds.cl`（`wide`、`outLo`、`outHi`、`effectList`）、`flow.cl`（`extent`、`lengthName`）、`units.cl`（`outUnit`）、`real.cl`（`realText`、`realExpr`）、`modules.cl`（`mLinkSlot`、`mRecords`）。

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增 16 份嚴格契約／效果程序（含互遞迴 `diverges;`），全部陣列／運算式／標籤／著色器索引與迴圈遞減量皆靜態證明；GPU 著色器路徑仍守衛 `131,071` 上界以配合既有著色器契約，其餘運算式路徑支援完整 `262,143` 上界。
  - **執行期強制檢查**：互遞迴 `diverges;` 程序保留 `384` 幀呼叫深度執行期守衛（`fault:call depth`）；純 `$string` 邊界呼叫仍經 Stage B1e 執行期把關。
  - **仍豁免項目**：`compiler/self.clproj.limits.json` 由 `149` 降至 **`145`**（移除 `mAddress`、`mExpr`、`mLane`、`mVector`；零新增、零調高；`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141` 皆零變動）。僅 `reference`／`arm64`／`macos` 的 `*_effects.json` 因共用緩衝區位置調整而刷新效果順序。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out451\{two,three,cross2}.exe`（`out450\two.exe` 與 `out450\one.exe` 雙種子）完全一致（SHA-256 `56B6994F3441716497F8DB1DA146443DB1097127B19BBAB5F88A65A59DBE03F3`）。
  - **四前端 `check`**：`self`（`145`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out451\clself-linux`（`1,372,320` B、`80C9794DE1CA2496D763254D0DF5BA7A6065475E3743007FF930F63ACD8F88A0`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.450

正式啟用 **`262,144`** AST 運算式節點容量（解除 `cli.cl:684: limit expressions` 瓶頸，供後續驗證 `lowering.cl` 與其餘 149 個豁免程序使用）：將 `compiler/machine/syntax.cl` 的 `op`、`val`、`loc`、`count`、`height`、`slot`、`target` 擴至 `[262144]`、`child` 擴至 `[2097152]`、`make` 內 `nextIndex(eTop[0], 262144)`；同步將 `compiler/machine/real.cl`（`realText`、`realExpr`）、`compiler/machine/views.cl`（`writeSite`）與 `compiler/machine/reference_heap.cl`（`parentEdge`）擴至 `[262144]`。零修改 `compiler/*.cl`、`compiler/macos/*`、`bootstrap/*`、`tools/*`。

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：`self`／`reference`／`arm64` 僅因緩衝區大小更新刷新 `*_effects.json`；`macos` 與所有合約基線零變動。
  - **執行期強制檢查**：全部運算式節點配置與借用邊界皆受 `v1.447`–`v1.449` 擴寬後之契約保護；`child[2097152]` 通過 `ViewStarts`／`NamedView`／`ViewWindow`／`ViewFault`／`SliceLimit` 檢驗。
  - **仍豁免項目**：五份豁免上限檔**零變動**（`self` `149`、`reference` `141`、`arm64` `126` 零差異、`macos` `124`、`bootstrap/exemptions.json` `141`）。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out450\{two,three,cross2}.exe`（`out449\two.exe` 與 `out449\one.exe` 雙種子）完全一致（SHA-256 `FB82A096CB2F30F5C82C52F4703E20FC9F4E3A6A558F8DFCB69AC19ED1A246F5`）。
  - **四前端 `check`**：`self`（`149`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out450\clself-linux`（`1,363,784` B、`D17A47473FFBB568B54BC1A2F81C3CADE10A9C24A125A8ABF054310C68798ECD`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.449

放寬 `compiler/addresses.cl` 中緩衝區借用與切片起點契約的容量上界至 `2,097,152`（為 `v1.450` 啟用 `child[2097152]` 消除最後一個 `runtime: argument-range` 障礙）：將 `ViewStarts`（`physical: 1..2097152 -> 0..2097152`）、`KnownAlias`（`capacityLimit: 1..2097152`）與 `LoanGuard`（`capacityLimit: 1..2097152`）以及 `tools/audit_native.py` 對應規則放寬至 `2,097,152`；維持 `LiteralOffset`、`LoanShift`、`RelativeGuard` 與 `loops.cl:WriteBound` 不變以避免無關漣漪。

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：`compiler/contracts.json` 與四個 `.clproj` 契約／效果基線同步；`tools/audit_native.py`（`capacity = [1, 1 << 21]`、`viewStarts` 上界 `1 << 21`）通過。
  - **執行期強制檢查**：`bootstrap/seed.json`（SHA-256 `f7635751b9e67f1f789f35699a88d91be86d51b62b2409cd21f9326d0c3f7648`）與 `bootstrap/seed.c`（僅 `z_viewStarts`、`z_loanGuard` 兩行差異）同步更新。
  - **仍豁免項目**：五份豁免上限檔**零變動**（`self` `149`、`reference` `141`、`arm64` `126` 零差異、`macos` `124`、`bootstrap/exemptions.json` `141`）。
- **驗收結果**：
  - **2 MiB 緩衝區驗證**：`buffer b[2097152];` 透過 `bindBuffers`/`viewStarts` 進行唯讀與可寫切片呼叫（`f(b[0, 8])`、`f(b[i, 1])`）皆 `RC=0`。
  - **Windows AMD64 四向固定點**：`build\out449\{two,three,cross2}.exe`（`out448` 與 `out447` 雙種子）完全一致（SHA-256 `0C043E380BE75962821E469A51EC9E4B743EF7065B98EC680CDD945244A35507`）。
  - **四前端 `check`**：`self`（`149`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out449\clself-linux`（`1,363,784` B、`3C53D971F53C89FC2BA9131B0205EA9C6FC068C841EF23E236D9675CAFE9DFC8`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.448

檢視與切片寬度契約擴張（讓 `v1.449` 可啟用 `child[2097152]` 而不觸發 `bindName`／`proveWindow` 執行期 `argument-range`）：將 `compiler/machine/views.cl` 的 `NamedView`（`0..2097152 -> -1..2097152`）、`compiler/machine/binding_limits.cl` 的 `ViewWindow`（`extD: 0..2097152 -> 0..2097153`）與 `ViewFault`（`physical: -1..2097152`、`window: 0..2097153`），以及 `compiler/checked.cl` 的 `SliceLimit`（`available: 0..2097152 -> -1..2097151`）與 `tools/audit_native.py` 規則同步放寬至 `2,097,152`。

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：`compiler/contracts.json` 與四個 `.clproj` 契約／效果基線全面同步；`tools/audit_native.py` 對應更新，`SliceLimit`／`NamedView`／`ViewWindow`／`ViewFault` 全部通過。
  - **執行期強制檢查**：`bootstrap/seed.json`（SHA-256 `d2f964b8051eb2163f563e535c54d1cd161b503aa31da6157d6cd9820e025394`）與 `bootstrap/seed.c`（僅 `z_sliceLimit` `1048576 -> 2097152` 單行差異）同步更新。
  - **仍豁免項目**：五份豁免上限檔**零變動**（`self` `149`、`reference` `141`、`arm64` `126` 零差異、`macos` `124`、`bootstrap/exemptions.json` `141`）。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out448\{two,three,cross2}.exe`（`out447` 與 `out446` 雙種子）完全一致（SHA-256 `FE50311A70D5D481B6BD162BA37A5D8B6EA3DFEBC7F38D605557C08241E39830`）。
  - **四前端 `check`**：`self`（`149`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out448\clself-linux`（`1,363,784` B、`1E21873C162E1304D604B20EAD3CEC3570E5AD468EBAC084C07A1AE5AC3099D4`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.447

AST 節點容量擴張前置作業（為 `v1.448` 啟用 `262,144` 運算式節點做準備）：`self.clproj` 在驗證 `lowering.cl` 遞迴運算式降階程序時觸及 `eTop == 131,072` 上限（`cli.cl:684: limit expressions`）。本版先將 `BufferSize`（`binding_limits.cl`、`syntax.cl`、`views.cl`、`entry.cl`、`interface.cl`、`runtime.cl`、`macos/entry.cl`、`macos/lowering.cl`）上限由 `1,048,576` 擴至 **`2,097,152`**，並將共用 `compiler/*.cl`、`compiler/machine/*.cl`、`compiler/macos/*.cl` 與 `tools/audit_native.py` 中所有運算式編號契約上界由 `131,071` 擴至 **`262,143`**（`ChoiceSite` 基數 `131,072 -> 262,144`、`MachineResource`／`mRefs` 擴至 `2^36 - 1`／`2^59 - 1`、`MachineDataMarker` 偏移 `-500000 -> -600000`、`evalValue` 先擴至 `262,144`），同步保留 `child[1048576]` 與 `lowering.cl` 既有邏輯以便 `out446` 與 `clc-native` 無縫自舉；實際啟用 `262,144` 運算式緩衝區與 `lowering.cl` 4 程序驗證移至 `v1.448`。

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：`compiler/contracts.json`、`compiler/effects.json` 與四個 `.clproj` 契約／效果基線全面同步；`tools/audit_native.py` 對應更新（`radix = 1 << 18`、`childEdge`／`attachOperand` `2,097,151`、`evalValue == 262,144` 等），全部規則通過。`MachineMarker` 文字標記下界為 `-862,142 > -1,000,000`，與跳躍標記域完全分離。
  - **執行期強制檢查**：`bootstrap/seed.json`（SHA-256 `72eb64cf7dff0ec43da23770b177a5acf1c3935ea15caef652ec4d61ae3c1a74`）與 `bootstrap/seed.c`（`63+/63-` 精確 1:1 界限擴寬）同步更新；執行期 `argument-range` 檢查跟隨放寬至新上界。
  - **仍豁免項目**：五份豁免上限檔**零變動**（`self` `149`、`reference` `141`、`arm64` `126` 零差異、`macos` `124`、`bootstrap/exemptions.json` `141`）。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out447\{two,three,cross2}.exe`（`out446` 與 `out445` 雙種子）完全一致（SHA-256 `61147492A6D6791BB4B807E58F7C917A6E754F7AE60D332A83ED80BC2F8038ED`）。
  - **四前端 `check`**：`self`（`149`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out447\clself-linux`（`1,363,784` B、`C731256D242CE9A47D7D6A671A9A3F7F9AFAE3D10BA56976C661B1A6AE8EDC4D`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.446

Stage B2b（`#43` 與 `#46` 續批：`compiler/machine/entry.cl` 6 個非遞迴程序驗證）：將 `entry.cl` 的 6 個豁免程序轉換為已形式證明的效果化 `<i64>` 程序並移至未型別化緩衝區（`mHost`、`mOutput`、`mNextOutput`）之前：`mPrologue`（`46` 路徑）、`mGuard`（`4` 路徑）、`mElements`（`11` 路徑）屬於 `#43`；`mPublish`（`52` 路徑）、`mProofStore`（`17` 路徑）、`mSession`（將檔案事件分支拆為 `MachineSessionFile`／`mSessionFile` `20` 路徑，其餘 `mSession` `942` 路徑）屬於 `#46`。同步將 8 個共用緩衝區型別化並置於各檔檢查前綴：`bounds.cl`（`spec`、`lower`、`upper`、`heapResult`）、`flow.cl`（`lengthSlot`）、`real.cl`（`realVar`，置於 `realLimb` 之前）、`syntax.cl`（`arity`、`fnIndex`）。

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增 `MachinePrologue`、`MachineGuard`、`MachineElements`、`MachinePublish`、`MachineProofStore`、`MachineSessionFile`、`MachineSession` 七份嚴格效果契約，`self.clproj` 合約總數升至 **`1,073 / 1,408`**。全部參數／迴圈索引、標籤配置（`mFresh` 前界限守衛）、重定位索引、`mEventPolicy[11]` 容量與 `mSession` 迴圈遞減量皆已靜態證明。
  - **執行期強制檢查**：各程序透過 Stage B1e 邊界呼叫純 `$string` 契約（`mSingleKey`、`mPublishOpen`、`mFrameCode`、`mSessionOpen`、`mSessionCode`、`mSessionReadArgs`、`mInputLabel`、`mInputTarget`），前置條件與邊界仍由 `mBoundary` 執行期把關；產出執行檔對 OS 檔案／程序呼叫仍依賴作業系統契約。
  - **仍豁免項目**：`compiler/self.clproj.limits.json` 由 `155` 降至 **`149`**（**首度跌破 150**；移除 `mElements`、`mGuard`、`mPrologue`、`mProofStore`、`mPublish`、`mSession`；零新增、零調高；`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141` 皆零變動）。僅 `reference_effects.json` 與 `arm64_effects.json` 因共用緩衝區位置調整而刷新效果順序。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out446\{two,three,pinned2}.exe`（`out445` 與 `out444` 雙種子）完全一致（SHA-256 `FAAB8CBD8F51047974CF630F225E29F9F41F0B4C6879E097FC2CF79631C0E3BF`）。
  - **四前端 `check`**：`self`（`149`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out446\two-linux-amd64`（`1,363,784` B、`4FC46656FD8A2CBA70A80176FF8CF4B57586DB099DCDE5C6E6356FA0C9550610`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.445

Stage B2a（Issue `#45` 完成並關閉：`compiler/machine/runtime.cl` 清零）：一次將 `runtime.cl` 全部 10 個剩餘豁免程序（`mTransfer`、`mSystem`、`mFault`、`mPool`、`mMessage`、`mStream`、`mRuntime`、`mArgument`、`mAppend`、`mFinish`）轉換為已形式證明的效果化 `<i64>` 程序，並將 `compiler/machine/syntax.cl` 的 `size[513]: 0..1048576` 與 `compiler/machine/runtime.cl` 的 `mReal[1]: 0..1` 型別化。在 `mSystem` 與 `mFinish` 頂端單次綁定 `win`／`ev`／`fsrc` 以收斂路徑數，於 `mStream` 補上標籤／重定位／`mRefs` 界限守衛與 `while (step < 5)` 遞減量，並於 `mAppend` 的文字輸出分支補上 `MachineOutputSetup` 要求的 `window >= 4096` 守衛。**`compiler/machine/runtime.cl`（`#45`，共 17 個豁免程序）全部清零。**

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增 `MachineTransfer`、`MachineSystem`、`MachineFault`、`MachinePool`、`MachineMessage`、`MachineStream`、`MachineRuntime`、`MachineArgument`、`MachineAppend`、`MachineFinish` 十份嚴格效果契約，`self.clproj` 合約總數升至 **`1,066 / 1,408`**。全部 BSS 配置範圍、重定位表索引、故障群組迴圈（`mFault`）、跳脫探測迴圈（`mStream`）、視窗容量（`mAppend`）與跨平台旗標分流皆已靜態證明。
  - **執行期強制檢查**：各程序透過 Stage B1e 邊界呼叫純 `$string`／更新型 `$string` 契約（`mTransferCode`、`mTransferFault`、`mFrameCode`、`mOsExit`、`mIoReturn`、`mLinuxOpen`、`mFileErrorCode`、`mFaultSymbol`、`mFaultText`、`mParseNumber`、`mDecodeEscape`、`mStreamDecimal`、`mStreamScan`、`mEscapeText`、`mArgumentSetup`、`mOutputSetup`、`mOutputCopy`、`mDecimalCode`、`mRealText`），前置條件與邊界仍由 `mBoundary` 執行期檢查。產出之執行檔對作業系統呼叫（Win32／Linux syscall）仍依賴 OS 回傳契約。
  - **仍豁免項目**：`compiler/self.clproj.limits.json` 由 `165` 降至 **`155`**（移除上述 10 個程序；零新增、零調高；`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141` 皆零變動）。僅 `reference_effects.json` 與 `arm64_effects.json` 因 `size[513]` 宣告位置調整而刷新效果順序。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out445\{two,three,pinned2}.exe`（`out444` 與 `out443` 雙種子）完全一致（SHA-256 `578C4CD3A9A7E365FDEE4AA672B98DB8DADF381EFD137CF9344AFAD513BCA379`）。
  - **四前端 `check`**：`self`（`155`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out445\two-linux-amd64`（`1,363,760` B、`61CA461BD5F7F3CF777520C953D9930E7C771FC6B6A90B7F7A4A5D53109A1137`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.444

Stage B1g（Issue `#44` 完成並關閉：`compiler/machine/images.cl` 清零）：將 `images.cl` 最後 3 個豁免程序 `mApi`、`mImports`、`mLink` 轉換為已形式證明的效果化 `<i64>` 程序。為控制符號路徑數並將 `MachineHeap` 的 `windows` 分支固定為常數 `0`／`1`（消除 `mImports` 呼叫 `mHeap` 時的 `runtime.cl:571` `inconsistent comparison`），抽出 `MachineEmitHeap`／`mEmitHeap`（`88` 路徑）、`MachineEmitMap`／`mEmitMap`（`45` 路徑）與 `MachineLinkTail`／`mLinkTail`；將 `MachineImports<i64>`、`MachineHeapImports<i64>` 的 `directory` 上界擴至 `4294967295`，`MachineInit`／`MachineSeal<i64>` 標籤上界擴至 `0..2147483647` 並將 `mSeal` 哨兵 `-1` 改為 `1`；同步將 12 個共用緩衝區型別化並置於未型別化緩衝區前：`entry.cl`（`mInteractive`）、`lowering.cl`（`mHeapUse`、`mHistory`）、`syntax.cl`（`mSourcePages`、`files`、`bufIndex`）、`modules.cl`（`mEventPolicy`、`mModuleName`、`mFileModule`）、`proof_pass.cl`（`incremental`、`codeHits`、`emitted`）。**`#44` 涵蓋的三個模組（`amd64_symbols.cl`、`assembler.cl`、`images.cl`，共 16 個豁免程序）全部清零。**

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增 `MachineEmitHeap`、`MachineImportTable`、`MachineApi`、`MachineEmitMap`、`MachineLinkTail`、`MachineLink` 六份嚴格效果契約，`self.clproj` 合約總數升至 **`1,056 / 1,408`**。所有影像位置、匯入表／relocation 欄位、來源對照表索引與迴圈遞減量（`mImports`、`mEmitMap`、`mLinkTail`）皆已靜態證明。
  - **執行期強制檢查**：`mApi`、`mImports`、`mEmitHeap`、`mLink`、`mEmitMap` 透過 Stage B1e 邊界呼叫純 `$string`／更新型 `$string` 契約（`mApiSlot`、`mHeap`、`mImportName`、`mRelocation`、`mStrings`），前置條件與邊界仍由 `mBoundary` 執行期把關。
  - **仍豁免項目**：`compiler/self.clproj.limits.json` 由 `168` 降至 **`165`**（移除 `mApi`、`mImports`、`mLink`；零新增、零調高；`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141` 皆零變動）。僅 `reference_effects.json` 與 `arm64_effects.json` 因共用緩衝區宣告位置調整而刷新效果順序。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out444\{two,three,pinned2}.exe`（`out443` 與 `out442` 雙種子）完全一致（SHA-256 `BF2FAFF0F8C64B5C864C24FF7B8109382F85409EDE98E270D03E57F1CE98CA3D`）。
  - **四前端 `check`**：`self`（`165`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out444\two-linux-amd64`（`1,363,760` B、`3777B40D2B7BB62D9F4CDD712CAEB83308404665C3F7E02ED26100194C9AAA93`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.443

Stage B1f（Issue `#44` 續批：`compiler/machine/assembler.cl` 清零並驗證 `mCString`／`mPE`／`mELF`）：以解除 `1,045` 上限且具備 Stage B1e `$string` 邊界呼叫的 `v1.442`（`build\out442\two.exe`）作為自舉種子，將 4 個豁免程序轉換為已形式證明的效果化 `<i64>` 程序：`compiler/machine/assembler.cl` 的 `mRip`（拆分為 `MachineRipEmit`／`mRipEmit` 與 `MachineRip`／`mRip` 以收斂 `mRipRoom × mRipPacket` 符號路徑數至 1,024 內）及 `compiler/machine/images.cl` 的 `mCString`（`MachineCString<i64>`）、`mPE`（`MachinePE<i64>`）、`mELF`（`MachineELF<i64>`）；同步將 `compiler/machine/entry.cl` 的 `mFlags[22]: -1..2147483647` 與 `compiler/machine/images.cl` 的 `mSizes[7]: 0..8589934591`、`mImportSizes[5]: 0..1024`、`mWindows[1]: 0..1` 型別化並移至未型別化緩衝區前。**`compiler/machine/assembler.cl` 正式達成零豁免程序、零未型別化緩衝區。**

- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：新增 `MachineRipEmit`、`MachineRip`、`MachineCString`、`MachinePE`、`MachineELF` 五份嚴格效果契約，`self.clproj` 合約總數跨越 **`1,050 / 1,408`**。所有位置／表索引／PE／ELF 區塊範圍守衛皆已靜態證明。
  - **執行期強制檢查**：`mRipEmit` 透過 Stage B1e 邊界呼叫純 `$string` 輔助函式 `mControl`／`mMemoryOp`／`mProbeOp`；`mCString` 透過邊界呼叫 `mTextPacket`，其前置條件由 `mBoundary` 在執行期檢查。
  - **仍豁免項目**：`compiler/self.clproj.limits.json` 由 `172` 降至 **`168`**（移除 `mRip`、`mCString`、`mPE`、`mELF`；零新增、零調高；`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141` 皆零變動）。`#44` 累計已消除 **`13 / 16`** 個程序，僅剩 `mApi`、`mImports`、`mLink`。
- **驗收結果**：
  - **Windows AMD64 固定點**：`build\out443\{one,two,three}.exe` 三檔完全一致（SHA-256 `E368E6AF0BFF3499386F3825CD5C7ECCCABC3245629BC1AE8C0CEE39DC8FE376`）。
  - **四前端 `check`**：`self`（`168`）、`reference`（`141`）、`arm64`（`126`）、`macos`（`124`）皆 `RC=0`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out443\two-linux-amd64`（`1,363,720` B、`E9A58640B7C45235802624ACDA0BE5A0EF43C0FF4C403995FC36FF5649533E81`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）；`str_boundary.cl` `--strict` 編譯與執行皆 `RC=0`。

## 1.442

解除 `1,045 -> 1,046` 合約上限的兩處遺漏邊界：於 `compiler/checked.cl` 將 `MergeAccess` 的 `owner` 上限由 `1..1024`（回傳 `-65599..64`）擴充至 `1..1408`（回傳 `-90175..64`），並將 `DeclareWidth` 的 `ownerId` 上限由 `0..1024` 擴充至 `0..1408`（補齊 `v1.429`／`v1.436`／`v1.437` 擴充函式表至 `1,408` 時遺漏的兩條核心契約；實際觸發點為 `compiler/machine/entry.cl` 內 `declareWidth` 在 `ns` 跨過 `1,024` 後收到 `ownerId > 1024` 拋出的 `runtime: argument-range`）。同步更新五份 `*_contracts.json`、`bootstrap/seed.c`（僅兩行 `1024LL -> 1408LL`）、`bootstrap/seed.json`（`SHA-256`: `94737a1ac551e09ef6d1a8f8a57e8bc61922c8466c2f6ee246fc9f31258fce3a`）、`tools/audit_native.py` 與 `tools/bootstrap_native.py`。

- **已形式證明與原生驗收**：`python tools/bootstrap_native.py` 通過（新種子與 `compiler/compiler.cl` 一致，`569` 嚴格／`141` 豁免、`0` 變動）；`build\out442\two.exe check` 通過全部四個前端（`self`／`reference`／`arm64`／`macos`，皆 `RC=0`）。
- **豁免與仍未實作**：全部五份豁免限制檔（`self` `172`／`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141`）與全部五份 `*_effects.json` 零變動。本版徹底解除 `1,045` 上限，`v1.443` 隨即以 `build\out442\two.exe` 繼續清空 `#44`（`mRip`、`mCString`、`mPE`、`mELF`、`mApi`、`mImports`、`mLink`）。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2` = `76F53B305672338F2FE7C55DC91AF6E2DA8E4E2B22BF5E9454F0F23E02F75446`）、Linux AMD64 交叉編譯（`ELF` `1,363,648` B、`61BCB63FF3C8DE4EE4D8FC5702A6E3ED7754ECDE419495AE645F5F5942EE28DC`），以及 Apple Silicon Mac ARM64 `macos.clproj` 固定點（`clself == clself2` = `345cf1511d64dbb97c5a2dce675cb0ac769424afeebcd56dcc7023fd83944483`）與 `codesign --verify --strict` 通過；遠端暫存目錄 `/tmp/cl442` 已清除。

## 1.441

Stage B1e（效果化 `<i64>` 程序呼叫純 `$string` 邊界）：僅修改 `compiler/machine/{units,lowering,real}.cl`，在不觸及 `compiler/verify.cl`、`compiler/uniqueness.cl`、`compiler/macos*`、`bootstrap/*` 與 `tools/*`（保留信任根與既有 `seed.json` AST 雜湊零變動）的前提下，打通效果化 `<i64>` 程序對純 `$string` 輸入／輸出契約的跨邊界呼叫。

- **設計與實作**：
  - `compiler/machine/units.cl`：以 `CallMode`／`mCallMode` 將邊界模式編碼於 `slot[e]`（`0..3`：bit 0 = `$string` 輸出、bit 1 = `$string` 輸入），同步標記 `boundaryUse[d]` 與 `ownedText[f]`，並以 `UnitOp`／`mUnitOp`、`RootStep`／`mRootStep`、`CallArgUnit`／`mCallArg` 精簡 `measure`（`77/398/295 -> 65/398/295`）。
  - `compiler/machine/lowering.cl`：新增 `MachineArithFault`／`mArithFault`，並在 `mExpr` 將 `slot[e] != 0` 的呼叫導向 `67000 + g`（`mBoundary` 執行期邊界包裝），`mExpr` 縮減為 `130/620/502`（原 `132/625/504`）。
  - `compiler/machine/real.cl`：在 `symbolic` 中直接處理 `slot[e]` 邊界模式，並抽出純輔助契約 `SymJoinExt`／`mSymJoin`、`SymSpanCheck`／`mSymSpan`、`SymTextPred`／`mSymTextPred`、`SymCorner`／`mSymCorner`、`SymChoiceRow`／`mSymChoiceRow`、`SymDemandLeft`／`mSymDemandLeft`、`SymLeafKind`／`mSymLeafKind`，使 `symbolic` 在 `self`／`reference`／`arm64` 皆嚴格下降（`197/1428/1056 -> 191/1422/1055`）。
- **已形式證明 vs 執行期檢查與豁免**：
  - **靜態已證明**：呼叫參數範圍（`$string` 引數視為 `0..65535` ID 範圍）、緩衝區切片視窗（`proveWindow`）、`writeCount` 效果失效化（`bindFlow(-effectList[curSpec], ...)`）、無 `$string` 輸入之純被呼叫端的前置條件，以及全部新增輔助契約。`self.clproj` 合約總數升至 **`1,045 / 1,408`**（`reference` `893`、`arm64` `877`）。
  - **執行期強制檢查**：含 `$string` 輸入之純被呼叫端的前置條件由 `mBoundary`（`67000 + g`）在執行期驗證，失敗時以 `runtime: precondition` 終止。
  - **仍豁免項目**：全部五份限制檔零新增、零調高；`self` `172`（3 項指標下降）、`reference` `141`（2 項下降）、`arm64` `126`（2 項下降，零差異）、`macos` `124`（未變更）、`bootstrap/exemptions.json` `141`（未變更）。
- **驗收結果**：
  - **Windows AMD64 四向固定點**：`build\out441\{one,two,three,pinned1,pinned2}.exe` 五檔完全一致（SHA-256 `5F6D27CD7123245082042FB64A89782264AF126664AD8716E65D108F47C6FA7E`）。
  - **四前端 `check`**：`self`、`reference`、`arm64`、`macos` 皆 `RC=0`。
  - **`--strict` 邊界實證**：`str_boundary.cl` 編譯與執行皆 `RC=0`；`str_boundary_neg_rt.cl`（`badRun`）觸發 `runtime: precondition`（`RC=1`）；`str_boundary_neg_pre.cl` 靜態拒絕 `precondition PickStrict`；`str_boundary_neg_range.cl` 靜態拒絕 `argument-range smallArg`。
  - **Linux AMD64 交叉編譯與自舉稽核**：`build\out441\two-linux-amd64`（`1,363,648` B、`BFB983D5AA3DCE66ACBD18365479198CB20D8B2F874CB22F4E4A3F720A64E875`）；`python tools/bootstrap_native.py` 通過（`569` 嚴格／`141` 豁免、`0` 變動）。
  - **Mac ARM64（SSH）**：`yangchiehsheng@192.168.1.171` 驗證 `macos.clproj` 固定點（`clself == clself2` = `562cf5662b301299f2ce0c9c1c2351086815fa646192597fde6dee5f91d18543`）與 `codesign --verify --strict` 通過；遠端暫存目錄 `/tmp/cl441` 已清除。（`clself2` 對未精簡的 `arm64.clproj`／`reference.clproj`／`self.clproj` 受既有專案位元組上限限制，三者已於 Windows `out441\two.exe` 通過完整 `check`。）

## 1.440

Stage B1d（Issue `#44` 續批：`compiler/machine/amd64_symbols.cl` 清零）：以具備 `mProofBegin` 的 `v1.439`（`build\out439\two.exe`）作為自舉種子，將 `compiler/machine/amd64_symbols.cl` 最後 2 個豁免程序轉換為已形式證明的效果化 `<i64>` 程序：`mBss`（`MachineBss<i64>`，`effects [mNext, mSymbols, failAt]`）與 `mLit`（`MachineLit<i64>`，`effects [mLiteral, mValues, mValueCount, mDataBytes, mNext, mSymbols, len, failAt]`，補齊 `vc >= 65536`、`lbl < 80000 || lbl >= 262144` 與 `mSymbols[lbl] != 0` 守衛）。**`compiler/machine/amd64_symbols.cl` 正式達成零豁免程序、零未型別化緩衝區。**

- **已形式證明與原生驗收**：新增 `MachineBss` 與 `MachineLit` 兩份嚴格效果契約，`self.clproj` 合約總數升至 **`1,033 / 1,408`**；`build\out440\two.exe check` 通過全部四個前端（`self`／`reference`／`arm64`／`macos`，皆 `RC=0`）。`compiler/self_contracts.json`、`self_effects.json` 與 `self.clproj.limits.json` 已重新產生為 LF 格式。
- **豁免與仍未實作**：`compiler/self.clproj.limits.json` 豁免程序由 `174` 降至 **`172`**（移除 `mBss`、`mLit`；零新增、零調高、其餘 172 項不變；`reference` `141`／`arm64` `126` 零差異／`macos` `124`／`bootstrap/exemptions.json` `141`）。`#44` 累計已消除 **`9 / 16`** 個程序，剩餘 `mRip`、`mCString`、`mImports`、`mApi`、`mPE`、`mELF`、`mLink`（多數僅待純 `$string` 邊界呼叫即可一併清空並關閉 `#44`）。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2` = `B301101D8C7328813F59A640886AA0DA682FFAFDE0662F5332E6B30D16B12351`）、Linux AMD64 交叉編譯（`ELF` `1,359,552` B、`0F70A68F17AD408078571DB41972711CBC9ED16CB3B9A6712900A819FA4880C1`）與 `tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免、`0` 變動）。未觸及任何 `reference`／`arm64`／`macos` 共用或平台檔案。

## 1.439

Stage B1c（狀態依賴效果回傳值支援、`assembler.cl` 緩衝區全數型別化與驗證 `mPatch`）：在 `compiler/machine/proof_pass.cl` 新增嚴格契約 `ProofBegin`（`mProofBegin`，在 `sol[0] == 0 && hasEffect != 0` 時寫入既有語意哨兵 `-1`，免除 `proveUnique` 對純輸入唯一性的要求同時保留 `ensures` 與範圍證明，且同步設定 `mProofSite[0]`／`proofStart[0]` 並回傳 `hitsBefore`）、`SolveExtreme`（`mSolveExtreme`，整合 `ProjectSides` 與 `CommonExtreme`），並將 `mProofSite[0] = 0` 收合進 `ProofAdmission`（`mAdmitProof`），使 `verify` 三項指標嚴格下降（`45/192/212 -> 40/186/207`）。同步於 `compiler/machine/assembler.cl` 型別化全部 8 個剩餘緩衝區（`mNext`、`mRefs`、`mRefCount`、`mLiteral`、`mValues`、`mValueCount`、`mDataBytes`、`mPage`），並於 `compiler/machine/amd64_symbols.cl` 將 `mPatch` 轉為嚴格效果化 `<i64>` 程序 `MachinePatch`（重用 `mWordPacket` + `mEmit` 直接寫入 4 位元組小端位移，位元組等價且免去 `mPatchError` `$string` 邊界呼叫）。

- **已形式證明與原生驗收**：新增 `SolveExtreme`、`ProofBegin`（`self`／`reference`／`arm64` 共用）與 `MachinePatch`（`self`）；`self.clproj` 合約總數升至 **`1,031 / 1,408`**；`build\out439\two.exe check` 通過全部四個前端（`self`／`reference`／`arm64`／`macos`，皆 `RC=0`）。`compiler/{self,reference,arm64}_{contracts,effects}.json` 與 `compiler/{self,reference,arm64}.clproj.limits.json` 已重新產生為 LF 格式。
- **豁免與仍未實作**：`compiler/self.clproj.limits.json` 豁免程序由 `175` 降至 **`174`**（移除 `mPatch`；`verify` 在 `self`／`reference`／`arm64` 皆嚴格下降 `-5s/-6e/-5d`；`arm64` 零差異；`macos` 與 `bootstrap/exemptions.json` 零變動）。本版已啟用 `mProofBegin`，`v1.440` 隨即驗證 `mBss` 與 `mLit`，清空 `amd64_symbols.cl`。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2` = `3BBCF294A4E80A8DDDD792E0C69BC57B7F22315652410B0C7245FC36C2C020AC`）、Linux AMD64 交叉編譯（`ELF` `1,359,512` B、`971476378E5EF37F4522075F0818397CCEFCB66BA3B8036FEDC190F27485C6D8`）、`tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免、`0` 變動），以及 Apple Silicon Mac ARM64 `clself`／`clself2`（`562cf5662b301299f2ce0c9c1c2351086815fa646192597fde6dee5f91d18543`，固定點一致）／`clref`（`bb3dbbc1f2d444f547e5c537fb265535055bf475526809c3bcd318a8fd293cce`）／`clarm`（`8685fb4b1fe346ac3eab2cd13e9a14a7fba35cec26e206dcb3d15fba04ca4dda`）全數通過 `codesign --verify --strict`。

## 1.438

Stage B1b（Issue `#44` 續批：首次突破 `1,024` 份合約）：以具備 `[1409]` 函式表與 `mergedNames[1024]` 的 `v1.437`（`build\out437\two.exe`）作為自舉種子，將 `#44` 的 4 個豁免程序轉換為已形式證明的效果化 `<i64>` 程序：`compiler/machine/assembler.cl` 的 `mEmit`（拆分 `MachineEmitLoop<i64>` 輔助程序以避免 `mPacketSize` × `mWritePlane` 超過 1,024 條符號路徑預算）、`mRaw`（`MachineRaw<i64>`）、`mImm`（`MachineImm<i64>`）與 `compiler/machine/images.cl` 的 `mRecord`（`MachineRecord<i64>`），並將 `mImage[1048576]: 0..255`、`mImage2[1048576]: 0..72057594037927935`、`mWords[16]: 0..4294967295` 型別化且置於各自檔案第一個未型別化緩衝區之前。

- **已形式證明與原生驗收**：`self.clproj` 合約總數由 `1,023` 增至 **`1,028 / 1,408`**（正式跨越 `1,024` 門檻；總步數約 `986,319 / 10,000,000`），五份新增嚴格效果契約全數一次通過（`mEmitLoop` `34,439` 步／`102` 路徑、`mEmit` `5,800`／`73`、`mRaw` `3,400`／`31`、`mImm` `890`／`15`、`mRecord` `89`／`3`）。`build\out438\two.exe check` 通過全部四個前端（`self`／`reference`／`arm64`／`macos`，皆 `RC=0`）。`compiler/self_contracts.json`、`self_effects.json` 與 `self.clproj.limits.json` 已重新產生為 LF 格式。
- **豁免與仍未實作**：`compiler/self.clproj.limits.json` 豁免程序由 `179` 降至 **`175`**（移除 `mEmit`、`mRaw`、`mImm`、`mRecord`；零新增、零調高、其餘 175 項不變）；`reference` `141`／`arm64` `126`（零差異）／`macos` `124`／`bootstrap/exemptions.json` `141`。`#44` 累計已消除 `6` 個程序，下一階段接續 `mBss`、`mLit`、`mRip`、`mPatch`、`mCString`、`mImports`、`mApi`、`mPE`、`mELF`、`mLink`。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2` = `721B234D0264A099C9872FE30BE8D5671C82F2D31B1EC4A8B3F27F23C88E709F`）、Linux AMD64 交叉編譯（`ELF` `1,359,488` B、`BC5EA152E1612E33270E7D13614A10A9C3F352565C65D2AAF4329AA06019F1A4`）與 `tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免、`0` 變動）。未觸及任何 `reference`／`arm64`／`macos` 共用或平台檔案。

## 1.437

修正合約名稱合併排序暫存區 `mergedNames` 的容量缺陷：將 `compiler/cli.cl` 的 `buffer mergedNames[512];` 擴充至 `buffer mergedNames[1024];`（補齊 `v1.429` 擴充 `byName[1409]` 至 `1,408` 份合約時遺漏的半幅暫存區，避免 `pureCount > 1024` 在最終合併層 `width = 1024` 觸發 `runtime: buffer bounds`）。同步更新 `bootstrap/seed.c`、`bootstrap/seed.json`（`SHA-256`: `f4cb662898318a7d3231cb8ec4d0aebb0cad5559e0f791c6e6215f08e4bdd768`）、`tools/bootstrap_native.py`、`tools/audit_native.py` 及五份 `effects` 基準檔（`compiler/{,self_,reference_,arm64_,macos_}effects.json`，皆僅更新 `mergedNames` `512 -> 1024`）。

- **已形式證明與原生驗收**：`tools/bootstrap_native.py` 通過（新種子與 `compiler/compiler.cl` 位元組完全一致；`569` 嚴格／`141` 豁免）；`build\out437\two.exe check` 通過全部四個前端（`self`／`reference`／`arm64`／`macos`，皆 `RC=0`）。
- **豁免與仍未實作**：全部五份豁免限制檔（`self` `179`／`reference` `141`／`arm64` `126`／`macos` `124`／`bootstrap/exemptions.json` `141`）與所有 `*_contracts.json` 零變動。本版完成最後一項 `<= 1,024` 函式容量上限修復，`v1.438` 隨即以 `build\out437\two.exe` 推進 `#44`（`mEmit`、`mRaw`、`mImm`、`mRecord`）。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2` = `9D07328477FC2A39AE87D6CF5605AF12738D3B3DD84259EB0E24BDC9542CA840`）、Linux AMD64 交叉編譯（`ELF` `1,359,488` B、`61021936A22170D9E1D9F15E3D629BD0548F16A006A5F3889C66D0A899E3F744`），以及 Apple Silicon Mac ARM64 `clself`／`clself2`（`562cf5662b301299f2ce0c9c1c2351086815fa646192597fde6dee5f91d18543`，固定點一致）／`clref`（`b936b34dac6685a08ab3b3c68892705aeab5752224e22ab959b7ff0b7d3aae7c`）／`clarm`（`f16a15a602b55fe547a5ec2f2fc6698b2b98995a769eb22536b0385d694531f4`）全數通過 `codesign --verify --strict`。

## 1.436

Stage B1a（Issue `#44` 首波豁免消除與 `1409` 容量擴充）：將 `self.clproj` 的建置種子切換至可重現建置的 `v1.435`（`build\out435\two.exe`），把 `compiler/machine/modules.cl` 中三組依函式編號索引的緩衝區 `mLinkSlot`、`mLive`、`mImportPeak` 由 `[1025]` 擴充至 `[1409]`（解除 `1,024` 份合約的執行期陣列上限），並將 `#44` 的前 2 個豁免程序轉換為已形式證明的效果化 `<i64>` 程序：`compiler/machine/images.cl` 的 `mError`（`MachineError<i64>`，`effects [failAt]`，置於 `buffer mWords[16];` 之前）與 `compiler/machine/amd64_symbols.cl` 的 `mMark`（`MachineMark<i64>`，`effects [mSymbols, mPos, mBias, failAt]`，補齊 `mSymbols[label] != 0` 重複標籤檢查）；同時於 `compiler/machine/assembler.cl` 將 `mPos[1]: 0..8388608`、`mBias[1]: 0..7168`、`mSymbols[262144]: 0..8589934591` 型別化並移至第一個未型別化緩衝區（`mImage`）之前。`mEmit`（需拆分迴圈輔助契約以避免 `mPacketSize` × `mWritePlane` 超過 1,024 條符號路徑預算）、`mRaw`、`mImm`、`mRecord` 保留至 `v1.437`（本版 `two.exe` 已具備 1,408 份合約容量）。

- **已形式證明與原生驗收**：`self.clproj` 合約總數由 `1,021` 增至 `1,023 / 1,408`（仍位於 `v1.435` 種子 `1,024` 執行期上限內），新增 `MachineError` 與 `MachineMark` 兩份嚴格效果契約全數通過；`build\out436\two.exe check` 通過全部四個前端（`self`／`reference`／`arm64`／`macos`，皆 `RC=0`）。`compiler/self_contracts.json`、`self_effects.json`、`reference_effects.json`、`arm64_effects.json` 已重新產生為 LF 格式；`reference_contracts.json`、`arm64_contracts.json`、`macos_*.json`、`reference.clproj.limits.json`、`arm64.clproj.limits.json`、`macos.clproj.limits.json` 與 `bootstrap/exemptions.json` 零變動。
- **豁免與仍未實作**：`compiler/self.clproj.limits.json` 豁免程序由 `181` 降至 **`179`**（移除 `mError`、`mMark`；零新增、零調高、其餘 179 項不變）；`reference` `141`／`arm64` `126`（與 `reference`/`macos` 逐列對齊，零差異）／`macos` `124`／`bootstrap/exemptions.json` `141`。`mEmit`、`mRaw`、`mImm`、`mRecord` 與 `#44` 其餘程序將於 `v1.437+` 接續消除。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2` = `1A090299426D2A4C58BB4BF727124A4D1E89ECAAC9DE02859BC9E478254891D1`）、Linux AMD64 交叉編譯（`ELF` `1,359,488` B、`B653AECF8AE9113AAE00BF03C2CC4DB6AB69F006FCDCCEC26570CA33072802DA`）、`tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免、`4,971` 敘述／`24,679` 運算式／`21,118` 依賴欄位，`0` 變動），以及 Apple Silicon Mac ARM64 `clself`／`clself2`（`4b4a4276871725325581f7da1544b42ad86e8882b92723d42f2a802d80107d79`，固定點一致）／`clref`（`7d356fc8d4f7cb93c4e299b5f57e304d7b5203bccfb77f73fd1d82a54b36d75a`）／`clarm`（`6a6a924c04bb0003a7c0ea92b30006353d60e7d11b54c240f0f606ccd3f18b8c`）全數通過 `codesign --verify --strict`。

## 1.435

Stage B0：修正未驗證程序經由 `mBoundary` 呼叫 `diverges;` 驗證程序時重複遞增呼叫深度（`depth` 洩漏）的缺陷。`compiler/machine/entry.cl` 將 `mPrologue(f)` 改為 `mPrologue(f, track)` 並移除 `mPrologue` 對 `divergesFn`/`mTracksDepth` 的依賴，讓 `mBoundary` 呼叫 `mPrologue(f, 0)`（深度僅由目標函式自身的序言追蹤一次），並反轉 `mBoundary` 第二個參數檢查迴圈；`compiler/machine/lowering.cl` 的 `mFunction` 改以 `mPrologue(f, mTracksDepth(s, divergesFn[s]))` 呼叫序言，並提出 `s`／`bf`／`ncf`／`f32` 與收合單組 `put` 輸出以嚴格壓低豁免指標。`mLinkSlot` 暫維持 `1025`（`v1.331` CI 種子在 `--self` 建置時要求 `size == 1025`），待 Stage B 正式升級自舉種子時一併擴至 `1409`。

- **已形式證明與原生驗收**：`self.clproj` 所有既有嚴格契約維持通過（`1,021 / 1,024` 份；`two.exe` 總步數 `941,654 / 10,000,000`；`build\out421\seed.exe check compiler/self.clproj` `RC=0`），`compiler/reference*`、`arm64*`、`macos*` 與 `bootstrap/exemptions.json` 零變動。以 `raw_div_depth.cl`（`unverified proc main()` 迴圈呼叫 `diverges;` `<i64>` 驗證程序 `bump()` 500 次）對照驗證：`v1.434` 在第 385 次呼叫時發生 `runtime: call depth`（退出碼 `1`）；`v1.435` 正常完成並輸出 `500`（退出碼 `0`）。
- **豁免與仍未實作**：`self.clproj.limits.json` 3 項嚴格下降、零新增豁免（`mBoundary` `63/190/202`，`+0/-1/+0`；`mFunction` `129/657/515`，`-2/-1/-1`；`mPrologue` `24/73/80`，`+0/-3/-4`）。豁免程序總數維持 `self` 181／`arm64` 126／`reference` 141／`macos` 124（全庫 265）；純 `$string` 邊界呼叫與 `mLinkSlot[1025] -> [1409]` 移至 Stage B1 之後處理（待規劃種子切換策略並逐模組消除 `#32`–`#49`）。
- **跨平台驗收**：Windows AMD64 四向固定點（`one.exe` `2148B1B2410EC618A8AE1A1153E7D93D2FE75697AE21C54467640A681570FA87`；`two == three == pinned2` = `78A2A27D5F64BE651D51E6BF29E66E05AEABE193E5F7791751EFFC05F81F294A`）、Linux AMD64 交叉編譯（`834CD68DAF4A5C7FBC9B6435C02FEA3147976C5CDADA01BA527460125AE47E30`）、`tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免、`4,971` 敘述／`24,679` 運算式／`21,118` 依賴欄位，`0` 變動），以及 Apple Silicon Mac ARM64 `clself`／`clself2`（`4b4a4276871725325581f7da1544b42ad86e8882b92723d42f2a802d80107d79`，固定點一致）／`clref`（`e03ceecd7640fa444d1183fc481123e1f766ad778bd1d0d282a1f8f3515e1768`）／`clarm`（`1d1d6abe9e92e110f90b5d53815bd34d5031a7193456506a1991f7bdf121c9fd`）全數通過 `codesign --verify --strict`。

## 1.434

Stage A3（Stage A 完成）：在機器前端、驗證器與原生後端（`compiler/machine/{bounds,format_source,emit,entry,lowering,proof_pass,binding_limits,project,syntax,cli,modules}.cl`）實作 `diverges;` 遞迴、相互歸納部分正確性與執行期呼叫深度守衛。`bounds.cl` 新增 `divergesFn[1409]`；`project.cl` 擴充 `EffectToken` 為單運算式 `fn`（辨識 `; diverges` 標記）並在 `loadProgram` 解析 `diverges;`；`modules.cl` 新增單運算式 `fn mResolveCallErr implements ResolveCallErr`（拒絕無效果上下文的 `diverges;` 與非 `diverges;` 呼叫 `diverges;`）、於 `resolve` 以 `tail = last` 倒填分區將 `diverges;` 函式排至 `schedule` 尾端（讓既有 `sortFn` 自動跳過並維持 DAG 順序）、修正 `mark<0` 短路分支與 `ce` 成立（`ef==0`）仍走 callee 效果迴圈的兩處缺陷，並保留 `match` 建樹嚴格後序（`keyExpr`／`ref` 先於 `pivotExpr`／`endpoint`）；同步將 `EnumOrdinal` 升級為 `<i64>` 單運算式 `fn`、將 `RecordArgument`／`EventGrowthReference`／`MachineQueryMode`／`MachineQueryNext`／`MachineProviderContract`／`OutcomeHead` 改為單運算式 `fn`（並於 `binding_limits.cl` 擴充 `HasString4(inU[8])`、`EffectHeaderCheck`、`MatchBadSelector`、`ReservedLocal` 且移除未用的 `BadEffect`）。`proof_pass.cl` 將 `ProofDependency` 的 `callerRank` 改為 `done:0..1408` 並加入 `allowCycle:0..1`（`diverges;` 允許自身與相互呼叫形成循環）；`entry.cl`／`lowering.cl` 將 `MachineTracksDepth` 擴充為 `(signature, diverges)`，於 `mPrologue` 與 `mBlock` 對 `diverges;` 函式啟用 `depth` 檢查與遞增／遞減（超過 384 層輸出 `runtime: call depth` 並以退出碼 `1` 結束）；`format_source.cl`／`emit.cl` 輸出 `diverges;` 與 JSON `"diverges":true`。

- **已形式證明與原生驗收**：`self.clproj` 所有既有與更新後嚴格契約維持通過（`1,021 / 1,024` 份；`two.exe` 總步數 `941,654 / 10,000,000`；`build\out421\seed.exe check compiler/self.clproj` `RC=0`），`compiler/macos*` 與 `bootstrap/exemptions.json` 零變動。另以 `build\out434\two.exe build --strict`（`0` 豁免程序）通過零豁免原生程式：自遞迴 `sumDown`（`effects [acc]; diverges;`）、非平凡相互遞迴 `ping <-> pong`（`effects []; diverges; ensures result == n;`）與深度守衛 `spin(500)`：正常路徑輸出 `sum=55 ping=8 pong=7`（退出碼 `0`）、帶引數 `deep` 輸出 `runtime: call depth`（退出碼 `1`），`contracts` 輸出 `"diverges":true`、`source` 輸出 `diverges;`。4 項 `--strict` 反例全數以退出碼 `1` 拒絕：`diverges;` 缺 `effects [...]`（`effect-context Bad`）、非 `diverges;` 呼叫 `diverges;`（`diverges-context caller`）、非 `diverges;` 自遞迴（`cycle cyc`）、跨越 `diverges;` 呼叫保留舊全域緩衝區斷言（`assertion proof required`）。
- **豁免與仍未實作**：`self.clproj.limits.json` 5 項嚴格下降、零新增豁免（`loadProgram` `771/4420/3193`、`mPrologue` `24/76/84`、`primary` `50/219/196`、`resolve` `319/1726/1395`、`showContract` `38/182/165`；`self` 合計減少 `12` 條敘述、`10` 個運算式、`3` 個依賴欄位；`reference`／`arm64` 各緊縮 3 項且 `arm64` 與 `reference`/`macos` 零差異）。豁免程序總數維持 `self` 181／`arm64` 126／`reference` 141／`macos` 124（全庫 265）。Stage A（`v1.428`–`v1.434`）已完成；Stage B 將處理 `mLinkSlot[1025] -> [1409]`、純 `$string` 邊界呼叫、種子策略與逐模組消除全部 265 個豁免程序（`#32`–`#49` 及 `#31`）。
- **跨平台驗收**：Windows AMD64 四向固定點（`one.exe` `98E7A8A84399B0E25137D0981048366BC2A0C112F95D45D9DC0336450ECCD1A2`；`two == three == pinned2` = `2F51A94E37DDCE9DEEA64420C0F3B4B55F9AC94AACDFB07DCD104F95CCEF7E36`）、Linux AMD64 交叉編譯（`D1DB5B8A68E021BBACD82DBBB45B83D320BD6732B1D9C3B1DA6E31CE0A849824`）、`tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免、`4,971` 敘述／`24,679` 運算式／`21,118` 依賴欄位，`0` 變動），以及 Apple Silicon Mac ARM64 `clself`／`clself2`（`4b4a4276871725325581f7da1544b42ad86e8882b92723d42f2a802d80107d79`，固定點一致）／`clref`（`minref` 64 檔 `971,511` B、`e03ceecd7640fa444d1183fc481123e1f766ad778bd1d0d282a1f8f3515e1768`）／`clarm`（`minarm` 60 檔 `950,145` B、`1d1d6abe9e92e110f90b5d53815bd34d5031a7193456506a1991f7bdf121c9fd`）全數通過 `codesign --verify --strict`。

## 1.433

Stage A2.3：在 `self.clproj` 後端（`compiler/machine/lowering.cl`、`entry.cl`、`cli.cl`）實作 `<i64>` 效果化驗證程序的 AMD64 原生下降、型別化全域 `buffer` BSS 配置與定址、駐留字串常值延遲駐留（`cstr`），以及零豁免（`--strict`）零引數入口路由。`mAddress` 統一處理 `d >= 27656` 全域緩衝區（`71000 + d % 27656`）與邊界檢查；`mExpr` 以 `pure = s && !effectList[s]` 區分純程序與效果化程序，讓效果化程序共用駐留字串常值與全域緩衝區 `lea rax` 定址，並僅在 `pure` 時執行 `$string` 回傳複製；`mProgram` 在倒數迴圈中為 `listedMode[b] || extent[27656+b]` 配置 BSS（並將 `argvText` 移入 `mInteractive` 分支、折疊 `mBoundary` 迴圈）；`mCompile` 將 `spec[f] && !effectList[spec[f]]` 導向 `mApplication(f)`、其餘（含效果化驗證入口）導向 `mProgram(f,self)`；`machine` 拒絕具引數（`arity > 0`）的效果化入口。純 `$string` 邊界呼叫改延至 Stage B（以效果化 `<i64>` 程序直接實作，避免受限於 `v1.331` 種子合約與豁免上限）。

- **已形式證明與原生驗收**：`self.clproj` 所有既有嚴格契約維持通過（`1,021 / 1,024` 份；`build\out421\seed.exe check compiler/self.clproj` `RC=0`），`compiler/self_contracts.json`、`reference*`、`arm64*`、`macos*` 與 `bootstrap/exemptions.json` 零變動。另以 `build\out433\two.exe build --strict`（`0` 豁免程序）通過零豁免原生程式（型別化全域 `buffer` 讀寫、切片視圖傳入 `updates` 純程序、整段緩衝區讀取、內建函數 `put`/`num`/`len`/`byte`/`nargs`/`arg`/`number`、裸呼叫敘述、`""` 與非空駐留字串常值及 `failAt` 發散）：正常路徑輸出 `b=27`／`s=37`（退出碼 `0`）、帶引數 `42` 輸出 `l=2 c=52 n=42`（退出碼 `0`）、`failAt` 路徑輸出 `input:1: boom bang`（退出碼 `1`）；反例 `arity > 0` 效果化入口遭拒（退出碼 `1`）。
- **豁免與仍未實作**：`self.clproj.limits.json` 5 項嚴格下降、零新增豁免（`mAddress` `23/102/99`、`mCompile` `54/302/257`、`mExpr` `132/625/504`、`mProgram` `37/150/123`、`machine` `459/1715/1389`；共減少 `12` 條敘述、`1` 個運算式、`8` 個依賴欄位）。豁免程序總數維持 `self` 181／`arm64` 126／`reference` 141／`macos` 124（全庫 265）；純 `$string` 邊界呼叫延至 Stage B，有界遞迴（`decreases`/`diverges`，Stage A3）將於 `v1.434` 實作。
- **跨平台驗收**：Windows AMD64 四向固定點（`one.exe` `3F29EC8207348844E4014EC48E062FA5CC690771516575A238DA50CFB6915E02`；`two == three == pinned2` = `06814BD51415AD7E5821A500F45825C74C6429C435D1F05DB3A4966EACDD1807`）、Linux AMD64 交叉編譯（`6A3F8FFC57CEB7F01134F4DAD79A9B0B5E9BC4D0A2F858693211D7CA31C17573`）、`tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免，`0` 變動），以及 Apple Silicon Mac ARM64 `clself`／`clself2`（`4b4a4276871725325581f7da1544b42ad86e8882b92723d42f2a802d80107d79`，固定點一致）／`clref`（`ref.cl` `970,994` B、`3265f84023cbb89a2490f8f6f0bb23e377739c002b49f154a97d98c47635209d`）／`clarm`（`arm.cl` `949,628` B、`9751723e28b90e8a0bf062a085232ba724ff497585e07e0b3ffee7b4f0acb318`）全數通過 `codesign --verify --strict`。

## 1.432

Stage A2.2b1：在驗證器（`compiler/machine/`）實作全部 21 個內建函數的型別／界限驗證、效果化程序中的裸呼叫敘述（`do`）、`failAt` 路徑發散證明，以及 `<i64>` 效果化程序內的駐留字串常值（`0..65535`、單位 `0`）。新增嚴格契約 `BuiltinHi<i64>`（加上 `proof { split width at 6; }` 由 `868` 降至 `708` 步）、`BuiltinCallErr`（含 `marked` 參數避免 `has` 回傳 `1` 時略過參數個數檢查）、`GroupForm`、`TextChoiceReady`（合併五項非負零值檢查）、`SymBound<i64>`、`IsFailAt<i64>` 與 `ViewWindow<i64>`（將 `window` 夾至 `0..1048577` 使 `ViewFault` 恢復 32 位元快取路徑）；同步將 `EachInput`、`HeapExit`、`BuilderView`、`ReservePair`、`HeapStorage`、`HeapTransfer`、`ZeroInitFault`、`IdName` 與 `VariantHandled` 升級為就地接收原始欄位以維持零回退。`bindName` 透過 `builtin`／`has`／`builtinCallErr` 驗證效果化內建函數依賴與參數個數（修正 `ba>=0 && has(...)` 原本會繞過 `arity` 的潛在缺陷）；`bindFlow` 允許效果化程序使用 `do` 敘述並將 `failAt` 標記為發散退出；`proveBlock` 經由 `bindFlow(0,0,i,v,0,0)` 共用路徑處理 `do` 與 `failAt`（回傳 `-1` 交由既有 `checkPath` 跳過發散分支的後置條件檢查）；`symbolic` 對駐留字串常值回傳 `val[e]`、對內建呼叫驗證所有引數並回傳 `BuiltinHi` 保守界限；`measure` 與 `classifyNode` 利用未使用的簽章列 `0`（`spec[0]=0`、`arity[0]=0`、`paramUnit[0..7]=0`、`outUnit[0]=0`、`realVar[16384..16391]=0`）統一處理一般與內建呼叫。

- **已形式證明**：所有既有與新增嚴格純契約（`self` `1,021 / 1,024` 份；`v1.331` 種子 `999,862 / 1,000,000` 步，`138` 步餘裕；`two.exe` `942,120 / 10,000,000` 步），並以 `build\out432\two.exe check --strict` 通過 4 正例（`put`/`len`/`byte`/`arg`/`nargs`/`number` 回傳界限、`do` 呼叫內建與 `updates` 純程序、`failAt` 發散後安全除零、駐留字串常值 `==`/`len`/`put`）與 5 反例（`missing-dependency`、`arity`、`unused-result`、`local-range`、`type f64 argument`）。
- **豁免與仍未實作**：四份 `*.clproj.limits.json` 全數嚴格不增（`self` 緊縮 6 項：`bindFlow` `153/1143/867`、`bindName` `85/646/465`、`classifyNode` `55/347/240`、`measure` `77/398/295`、`proveBlock` `44/292/188`、`symbolic` `197/1428/1056`；共減少 `34` 條敘述、`12` 個運算式、`17` 個依賴欄位；`arm64` 與 `reference`/`macos` 逐列對齊；`macos` 與 `bootstrap/exemptions.json` 零變動）。豁免程序總數維持 `self` 181／`arm64` 126／`reference` 141／`macos` 124。純 `$string` 邊界呼叫與 AMD64 原生下降（Stage A2.3）將於 `v1.433` 實作；有界遞迴（Stage A3）將於 `v1.434` 實作。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2` = `e239002522158df0520a90a735c2e8947f3b09e1e210293dc8218c3eb4f7ddba`）、Linux AMD64 交叉編譯（`77f7a3ee66d91698d8ef56ae9903d3de80978b4d290b152507ffdee052e47fd1`）、`tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免，`0` 變動）、以及 Apple Silicon Mac ARM64 `clself`（`4b4a4276871725325581f7da1544b42ad86e8882b92723d42f2a802d80107d79`，與 `v1.331` 種子交叉結果位元組一致且自建固定點一致）／`clref`（`ref.cl` `970,994` B、`3265f84023cbb89a2490f8f6f0bb23e377739c002b49f154a97d98c47635209d`）／`clarm`（`32fad327d0054d6895534106a4225b5491ee21b66a0ecce5228fc8c431e71c7b`）`codesign --verify --strict`。

## 1.431

Stage A2.2a：在驗證器（`compiler/machine/`）實作型別化全域 `buffer` 綁定、效果子句傳遞與迴圈／呼叫 havoc 健全性。統一描述子列 `d = 27656 + b`（`27657..28168` 對應 `b = 1..512`，`27656` 為未使用哨兵），將描述子陣列由 `27656` 擴至 `28169` 並擴寬共用契約（`27655 → 28168`、`905346815 → 922140383`，另於 `outputAccess`／`recordWrite` 加 `split descriptor at 16384`、於 `mFileEventInputs` 加 `split plain at 1`）。`loadProgram` 將型別化 `buffer` 界限寫入 `varLo`/`varHi`/`extent[27656+b]`；`bindName` 經由 `GlobalBuffer` 解析全域緩衝區並檢查 `effects` 依賴；`bindFlow` 以 `f<=0` 共用路徑執行進入點重設、效果化呼叫新鮮戳記（`-8192-stamp`）與迴圈遮罩（`-8192-site`）；`havocBlock` 支援全域緩衝區並以 `HavocFormal`/`HavocSelect`/`HavocTarget`/`HavocCell` 消除 `varLo[-1]` 越界讀取；`resolve` 驗證 `effects [...]` 並傳遞被呼叫端效果（純函數呼叫效果化程序僅報 `effect-context`，不重複報 `missing-dependency`）。同步修正三項執行期 `argument-range` 缺陷：`bindFlow` 誤讀 `transition`/`bindName` 前的舊 `tl = target[l]` 且呼叫 `formalPosition(0)`、`HavocFormal` 未允許 `slotVal = -1`、`RecordIndexBad` 未允許負數 `grp`。

- **已形式證明**：所有既有與新增嚴格純契約（`GlobalBuffer`、`VariantHandled`、`HavocFormal`、`HavocSelect`、`HavocTarget`、`HavocCell`、`BuilderCheck`、`ZeroInitFault`、`RangeHasZero`、`IdName`、`MatchBadSelector`、`RecordIndexBad`、`EffectHeaderCheck`、`BadEffect`、`ReservedLocal`、`SharedLenBad`；`v1.331` 種子 `998,486 / 1,000,000` 步）、`tools/audit_native.py` 統一描述子斷言，並通過 4 正例（讀寫後置條件、效果呼叫鏈、迴圈寫入、借用切片）與 9 反例（`unknown-value`、`missing-dependency`、`update-value`、`index-range`、`effect-context`、呼叫 havoc `postcondition`、迴圈 havoc `proof-required`/`assertion proof required`）規則檢查。
- **豁免與仍未實作**：四份 `*.clproj.limits.json` 全數嚴格不增（`self` 緊縮 7 項：`symbolic` `208/1429/1057`、`bindFlow` `165/1145/868`、`havocBlock` `31/275/196`、`proveBlock` `45/292/192`、`bindName` `90/646/466`、`resolve` `329/1727/1396`、`loadProgram` `773/4421/3193`；`arm64` 與 `reference`/`macos` 逐列對齊；`macos` 與 `bootstrap/exemptions.json` 零變動）。豁免程序總數維持 `self` 181／`arm64` 126／`reference` 141／`macos` 124。內建函數／`do`／`stream`／`failAt` 與字串邊界（Stage A2.2b）及 AMD64 原生下降（Stage A2.3）將於後續版本實作。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2` = `6640038b...`）、Linux AMD64 交叉編譯（`8c05061c...`）、`tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免、`seed.json` `1,008,855` B）、以及 Apple Silicon Mac ARM64 `clself`（`4b4a4276...`，與 `v1.331` 種子交叉結果位元組一致且自建固定點一致）／`clref`（`ref.cl` `967,407` B、`40f65c1b...`）／`clarm`（`18aac96c...`）`codesign --verify --strict`。

## 1.430

Stage A2.1：在機器前端（`compiler/machine/`）加入型別化全域 `buffer name[N]: lo..hi;`（以 `BufferSize` 驗證容量 `1..1048576` 且要求 `0` 落在 `lo..hi` 內）以及 `<i64>` `proc` 意圖的可選 `effects [...]` 子句。新增嚴格契約 `BufferSize`、`HasString4`、`EffectHeaderError`、`SourceText`、`EffectToken`、`ClearRow16`、`PackageStart`、`EventError`、`MatchError`、`MatchStop`、`MatchAbsent`，並擴充 `ImplementationHead`、`RequiresHead`、`MachineSplitVisible`、`MachineProviderContract`、`GenericField`／`GenericBefore`／`GenericAfter`／`GenericToken`、`RecordReturnSite`、`RecordMapSignature`、`FileEventInputs`、`EventReservation`、`EventGrowthReference`。`loadProgram` 僅在第一階段解析型別化 `buffer`（保留無型別 `buffer` 註冊順序不變）；`resolve` 驗證 `effect-context`、`effect-width`、`effect-string`、`unknown-effect` 與重複子句，並修正多分支 `match` 的 `SaveDirect` 運算式順序；`showSource` 支援 `effects [...]` 與 JSON `"effects":[...]` 輸出。

- **已形式證明**：容量與含零區間檢查、效果子句標頭／位寬／字串／符號檢查、來源／圖輸出格式、所有既有嚴格契約（`self` `999` 份，`v1.331` 種子 `995,322 / 1,000,000` 步），並通過 2 正例／6 反例規則檢查（`buffer-size`、`effect-context`、`effect-width`、`effect-string`、`unknown-effect`、`duplicate`）。
- **豁免與仍未實作**：四份 `*.clproj.limits.json` 全數嚴格不增（`self` 緊縮 `graphProcs` `40/133/128`、`loadProgram` `775/4421/3193`、`resolve` `332/1728/1398`、`showSource` `44/205/222`；`macos` 與 `bootstrap/exemptions.json` 零變動）。豁免程序總數維持不變（`self` 181／`arm64` 126／`reference` 141／`macos` 124），全域 `buffer` 讀寫與內建／`do`／`stream`／`failAt` 驗證（Stage A2.2）及 AMD64 原生下降（Stage A2.3）將於後續版本實作。
- **跨平台驗收**：Windows AMD64 四向固定點（`one == two == three == pinned2`）、Linux AMD64 交叉編譯、`tools/bootstrap_native.py`（`569` 嚴格／`141` 豁免）、以及 Apple Silicon Mac ARM64 `clself`／`clref`（`961,818` B）／`clarm`（`940,452` B）`codesign --verify --strict`。

## 1.429

將五個前端的契約定義表容量上限由 `1,024` 提升至 `1,408`（對齊機器後端既有上限：`parameter` `11272`、`varLo/varHi/extent/lastStore` `27656`、`update*` `22544`、`node*` `45088`、`local` `90176`、`SymbolicView`／`ViewOwner`／`WriteBorrow`／`LoanOffsets` 上界 `905346815`，`mRecords` 本地欄位起點移至 `76808`、總長 `93192`）。`AccessPrefix` 移除對 `WidthText` 的依賴並改以基數 `2000` 格式化四位數 `0..1408`。為維持 `v1.331` 與 `v1.428` 的自舉相容，`entry.cl` 放寬 `mLinkSlot` 檢查為 `size < 1025` 並暫留 `buffer mLinkSlot[1025]`（`self.clproj` 目前有 `986` 份契約 ≤ `1,024`，下一階段擴充 `mLinkSlot` 至 `1409`）。完整驗證步數略降至 `915,167`（`self`，-6）／`971,720`（`1.331` 種子，-6）；四份 `*.limits.json` 位元組完全一致、豁免數量零回退。已完成 Windows／Linux AMD64 四向固定點、C／Python 種子稽核（`569` 嚴格／`141` 豁免，`seed.json` `1,007,910` B ≤ 1 MiB，位元組一致）及 Apple Silicon Mac ARM64 三代 `clself`／`clarm`／`clref` 簽章重建。

## 1.428

將形式驗證步數上限由 `1,000,000` 提升 10 倍至 `10,000,000`，以提供後續消除核心豁免程序的證明餘裕。`PackProof` 與 `RestoreProof`（`compiler/bookkeeping.cl`、`compiler/machine/bookkeeping.cl`）升級為 `<i64>` 並改用基數 `10000001`（上限 `10250001024`，11 位數仍可放入 15 位元組快取欄位）；同步更新 `RemainingSteps`、`ChargeSteps`、`BeginProof`、`TakeHistory`、`WalkStep`、`EnterNode`、`ProbeRead`、`ProofBudgetDigit`、`ProofBudgetStart`、`ProofCost`、`reuseProof`、`machine/cli.cl`、`machine/graph.cl`、`tools/audit_native.py` 與 `README.md`，保留 `-1000000..131056` 快照版本邊界不變。完整驗證步數維持 `915,173`（`self`）／`971,726`（`1.331` 種子）零回退；`--proof-steps 10000000` 通過、`10000001` 被拒（退出碼 2）。已完成 Windows／Linux AMD64 四向固定點、1.331 種子、C／Python 種子稽核（`569` 嚴格／`141` 豁免，位元組一致）及 Apple Silicon Mac ARM64 三代 `clself`／`clarm`／`clref` 簽章重建。

## 1.427

在 `compiler/loops.cl` 新增嚴格契約 `BeginLoopEpoch` 原子推進迴圈標記與時代計數，並將 `proveLoop` 移入 `compiler/paths.cl` 供五個前端共用，全庫豁免定義由 266 份降至 265 份。`proveLoop` 上限在 `self`／`arm64`／`reference` 降至 36/127/126、在 `macos` 降至 36/127/126。已完成 Windows／Linux AMD64 四向固定點、1.331 種子、C／Python 種子稽核及 Apple Silicon Mac ARM64 三代 `clself`／`clarm`／`clref` 簽章重建。[驗收紀錄](AUDIT.md#1427-共用-proveloop-與原子迴圈計數)

## 1.426

新增嚴格契約 `MachinePublishOpen` 並擴充 `MachineSystemCallPrep` 涵蓋固定長度 stderr 寫入參數（`mSystem` 少 4 B）。AMD64 嚴格實作由 984 增至 985，`mPublish` 與 `mSystem` 共減少 5 條豁免敘述、14 個運算式與 7 個依賴欄位。已完成 Windows AMD64 三代與 1.331 種子固定點及 Linux 交叉編譯。[驗收紀錄](AUDIT.md#1426-amd64-成品發布開檔與錯誤寫入參數)

## 1.425

抽出 AMD64 工作階段與系統呼叫準備的 4 個嚴格契約（`MachineSessionOpen`、`MachineSessionCode`、`MachineSessionReadArgs`、`MachineSystemCallPrep`），AMD64 嚴格實作由 980 增至 984，`mSession` 與 `mSystem` 共減少 41 條豁免敘述、94 個運算式與 62 個依賴欄位，並再縮減 `.text` 18 位元組。已完成 Windows AMD64 三代與 1.331 種子固定點及 Linux 交叉編譯。[驗收紀錄](AUDIT.md#1425-amd64-工作階段與系統呼叫準備契約)

## 1.424

將 AMD64 執行期短跳轉迴圈與 SSE2 向量運算抽出 7 個嚴格契約（`MachineTransferFault`、`MachineTransferCode`、`MachineLinuxOpen`、`MachineFileErrorCode`、`MachineStreamDecimal`、`MachineStreamScan`、`MachineVectorOp`），AMD64 嚴格實作由 973 增至 980，`mStream`、`mSystem`、`mTransfer`、`mVector` 共減少 51 條豁免敘述、139 個運算式與 97 個依賴欄位，並縮減 `.text` 42 位元組。已完成 Windows AMD64 三代與 1.331 種子固定點及 Linux 交叉編譯。[驗收紀錄](AUDIT.md#1424-amd64-執行期短跳轉與向量運算契約)

## 1.423

五個前端透過 `compiler/paths.cl` 共用 `bindBranches` 與 `showBlock`，全庫豁免定義由 268 份降至 266 份。統一 `showRange(i, json)` 並新增嚴格契約 `RealRangePair`，使 `showRange`、`showBlock`、`showContract` 上限全數嚴格下降。已完成 Windows／Linux AMD64、1.331 固定種子、C／Python 種子與 Mac ARM64 三代 `clself`／`clarm`／`clref` 簽章重建。[驗收紀錄](AUDIT.md#1423-共用分支綁定與區塊輸出)

## 1.422

在 `compiler/machine/` 新增 8 處 `proof { split ... }`（`readyTag`、`viewFault`、`pop`、`mShaderLine`、`moveHistory`、`realNormalize`、`builtin`、`reportMember`），完整驗證由 915,941 降至 912,866 步（-3,075），1.331 種子由 973,722 降至 969,331 步（-4,391）。契約、效果、豁免上限與執行檔皆維持不變。[驗收紀錄](AUDIT.md#1422-縮減機器前端證明切分成本)

## 1.421

`RealSigned` 新增 `nonzero` 參數統一處理算術歸零與非零常值下溢，`RealLimbStep` 嚴格證明十進位 30 位元 limb 的乘除十進位與餘數守恆。精簡 `realApply`（移除遞迴與重複分支）、`realParse` 及 `realValue`，共減少 26 條未證明敘述、84 個運算式與 66 個依賴欄位，嚴格實作各增 1 個，並完成 AMD64 三代、1.331 種子與 Mac ARM64 簽章重建。[驗收紀錄與限制](AUDIT.md#1421-浮點符號收斂與十進位-limb-契約)

## 1.420

`truncI64` 在編譯期使用的 `realIntegral` 現在從完整的有限浮點值直接驗證截斷、符號和溢位。加減對齊、誤差上限與整數轉換共用 `realQuantum`。`realApply` 的豁免敘述由 75 條減至 68 條。[驗收紀錄與限制](AUDIT.md#1420-浮點數轉整數的邊界與對齊)

## 1.419

寫入歷史的查找現在會保留原始起點，並以嚴格契約驗證前進順序與重查次數。兩套前端共用寫回權限檢查，全庫豁免由 269 份減至 268 份。具名切片的逐項更新限制提前至實際參數綁定時檢查。[驗收紀錄與限制](AUDIT.md#1419-寫入歷史的查找與借用權限)

## 1.418

多筆陣列更新現在由嚴格契約管理求值順序。每筆的索引和值必須先保存到對應位置，存完最後一筆才能開始寫回。另加入逐對排除重疊與比對寫入歷史的順序驗證。全庫豁免維持 269 份。[驗收紀錄與限制](AUDIT.md#1418-多筆寫回的求值順序)

## 1.417

編譯器以四份嚴格契約檢查陣列借用。契約涵蓋參數配對順序、切片起點、整個陣列與切片的重疊，以及寫回權限。兩套前端共用寫入檢查，全庫明列的豁免從 270 份減至 269 份。[驗收紀錄與限制](AUDIT.md#1417-借用配對與寫回權限)

## 1.416

兩套前端共用陣列快照查找流程。每次掃描一格都要先通過範圍和步數驗證。補上擴充時的零值判斷、借用參數的初值和巢狀更新深度的契約。全庫豁免由 271 份降至 270 份，減少的一份來自合併重複實作。[驗收紀錄與限制](AUDIT.md#1416-快照查找的界限與步數)

## 1.415

陣列經過多次移交後，驗證器只需查一次就能找到最初的配置，讀取仍使用當時的寫入版本。若擴充需要新紀錄而歷史表已滿，移交失敗時會保留雙方原有狀態。未新增豁免或緩衝區。[驗收紀錄與限制](AUDIT.md#1415-陣列移交與讀取版本)

## 1.414

驗證陣列讀取沿寫入歷史往回查找時，仍可讀取的紀錄數逐步減少。一般寫入和迴圈可能修改的區間交替出現時，也不能重讀已排除的紀錄。每個前端原有的豁免範圍都縮小，沒有新增豁免。[驗收紀錄與限制](AUDIT.md#1414-陣列寫入歷史的查表界限)

## 1.413

統一五個前端讀取字串與陣列的流程。新增兩份契約，驗證字串常值中可安全讀取的位元組，以及收集前置條件時哪些陣列讀取可登記為新輸入。全庫豁免定義由 272 份降至 271 份，各前端仍有一個較小的 `readCell` 豁免。[驗收紀錄與限制](AUDIT.md#1413-字串位元組和陣列輸入)

## 1.412

五個前端共用陣列讀取的追溯和比較流程。新增四份契約，驗證索引區間、順序證據、讀取紀錄的位置，以及何時能從值的差異推知索引不同。全庫豁免定義由 275 降至 272，各前端的豁免程序數不變。[驗收紀錄與限制](AUDIT.md#1412-陣列讀取與索引比對)

## 1.411

證明切分的兩段各自非空、彼此相鄰，合起來覆蓋原始範圍。第二段從第一段終點加一開始。五個前端共用切分排程，縮小每份排程豁免，全庫豁免定義剩 275 份。[驗收紀錄與限制](AUDIT.md#1411-切分區間的銜接)

## 1.410

調整 31 個實作的證明切分，AMD64 完整自舉少用 44,119 步，1.331 種子的剩餘預算由 7,154 增至 55,101 步。契約、豁免上限與三平台執行檔維持不變。[驗收紀錄與限制](AUDIT.md#1410-自舉的證明切分)

## 1.409

各前端共用依賴清單的查找、綁定與錯誤分類。新增回傳位置與建表起點的證明，失敗或唯讀查詢時保留原標記。合併五份重複的豁免定義，全庫剩 276 份，各前端實際使用的豁免程序數不變。[驗收紀錄與限制](AUDIT.md#1409-依賴清單的查找與綁定)

## 1.408

浮點平方根的編譯時驗證現在能證明每一步的新餘數不超過新根的兩倍。縮小 AMD64、Mac 應用編譯器與參考前端共用的浮點運算豁免，另以整數平方核對 4,195 個正數端點。[驗收紀錄與限制](AUDIT.md#1408-平方根的餘數界線)

## 1.407

Windows 和 Linux AMD64 直接寫入完整落在第一個 MiB 的重定位欄位。編譯時證明四個位元組能還原原位移，並檢查跨界寫入與錯誤時保留的資料。縮小重定位程序的豁免範圍，豁免程序數不變。[驗收紀錄與限制](AUDIT.md#1407-amd64-重定位寫入)

## 1.406

兩套前端共用單位因子的解析與正規化，新增乘號、除號和純倒數格式的字串證明。合併三份重複定義後，全庫剩 281 個豁免，各編譯器的豁免程序數不變。同步更新舊版前端的程式圖及 C 種子，補入 1.403 的範圍推導修正。[驗收紀錄與限制](AUDIT.md#1406-單位因子的正規化)

## 1.405

Windows 和 Linux AMD64 增量建置只改證明切點時，會重驗受影響的函數，通過後可沿用原有機器碼。用上一版的六處切點調整重跑，六個函數都省去重新產碼。快取仍只用原有的 8 MiB 記憶體。另為片段容量、標頭欄位與外部提供者契約加入嚴格驗證。[驗收紀錄與限制](AUDIT.md#1405-分開比對證明與機器碼)

## 1.404

調整六個實作的證明切分，1.331 種子自舉時的剩餘預算從 6,580 增至 20,005 步，本版完整驗證少用 11,101 步。契約、豁免上限與三平台執行檔維持不變。另更正增量報告中輸出檔長度的說明。[驗收紀錄與限制](AUDIT.md#1404-降低自舉驗證成本)

## 1.403

修正 1.398 起擴容範例被誤拒的問題。即使新長度的上限在比較之後才確定，驗證器也能從 `n<=m` 和 `n>=1` 證明舊索引 `n-1` 在新長度內。

AMD64 編譯器在宣告時記錄配置容量的載入指令，離開區塊時依作用域清除紀錄。移除 `mHeapLeave` 的豁免，縮小 `mBlock` 的豁免範圍，全庫豁免定義由 285 降到 284。[驗收紀錄與限制](AUDIT.md#1403-amd64-堆積陣列清理)

## 1.402

一般建置和分模組建置共用已驗證的 AMD64 映像初始化。重複啟動或指定非原生平台時，初始化程序保留四個欄位的原值。整合命令列檢查後，選項衝突會先於增量支援檢查回報。

移除 `mInit` 的豁免，全庫由 286 降至 285。分開證明兩種著色器索引後，新增初始化契約的同時，完整自舉仍少用 776 步。[驗收紀錄與限制](AUDIT.md#1402-amd64-映像初始化)

## 1.401

Windows 和 Linux AMD64 的命令列入口現在以嚴格契約驗證參數計數、啟動指令與 Windows 匯入位移。可變長度陣列在讀取第一格前就會檢查剩餘參數，保留後面固定參數所需的空間。

移除 `mConsoleStart` 的豁免並縮小 `mApplication`。全庫豁免定義由 287 降至 286，沒有新增豁免或放寬個別上限。[驗收紀錄與限制](AUDIT.md#1401-amd64-命令列入口)

## 1.400

驗證器現在可以沿著多個比較推得區域變數的範圍。例如先排除 `wanted>room`，後來才限制 `room<=1048576`，也能證明 `wanted<=1048576`。只有直接範圍與係數推導都不足時，才會查詢同一路徑上的比較紀錄。

三個豁免程序合計減少 1 條敘述、76 個運算式和 8 個依賴位置。全庫仍有 287 個豁免定義。[驗收紀錄與限制](AUDIT.md#1400-透過多次比較推得範圍)

## 1.399

編譯器能證明乘積加減整數倍除數後的商和餘數。例如 `8*room+8` 除以八，商為 `room+1`，餘數為零。除數也可以是分支中已知非零且符號固定的變數。若只有乘積受到範圍限制，驗證器會保留原始被除數給出的商界限。

AMD64 自舉的嚴格實作由 927 增至 929。兩個豁免程序的範圍縮小，全庫仍有 287 個豁免定義。[驗收紀錄與限制](AUDIT.md#1399-有號整除與餘數)

舊版啟動路徑先前失敗的九組程式圖稽核已修復，並同步更新 C 和程式圖種子。Windows、Linux 的兩代重建均一致。[驗收紀錄](AUDIT.md#舊版啟動路徑的獨立稽核)

## 1.398

當分支條件把原先範圍過大的 `i64` 參數限制在有號 32 位元範圍內時，驗證器能追蹤這個參數在不同算式中的值。例如排除過大的容量後，可以直接證明 `8*room+8 == (room+1)*8`。各分支分開驗證，原先的大小關係仍可用來判斷差值的正負。

AMD64 自舉的嚴格實作由 924 增至 927。全庫仍有 287 個豁免定義，四個程序的豁免範圍縮小，所有個別上限均維持或下降。[驗收紀錄、成本與已知限制](AUDIT.md#1398-條件縮小後的整數等式)

## 1.397

AMD64 堆積配置器的三個入口、指令範本與容量檢查已通過嚴格驗證。Windows 匯入表改在連結時一次寫入，並驗證四個配置器系統呼叫的位移。移除或恢復最後一個堆積使用者時，增量產物與完整建置一致。

全庫豁免定義由 288 降至 287，AMD64 自舉版由 185 降至 184，沒有放寬個別上限。[驗收紀錄、成本與信任範圍](AUDIT.md#1397-amd64-堆積配置與匯入表)

## 1.396

AMD64 字串執行期的五個入口改由同一份契約驗證。編譯器檢查完整指令、內部跳轉和五個入口位址。空間不足或有入口已綁定時，五個入口都保留原值。整段程式碼從 255 縮至 207 位元組。連結器也開始驗證程式碼長度、資料對齊與除錯位置編碼。

全庫豁免定義由 289 降至 288。AMD64 自舉版有 920 個嚴格實作和 185 個豁免，沒有放寬任何個別上限。[證明、建置成本及仍須信任的部分](AUDIT.md#1396-amd64-字串入口與連結)

## 1.395

AMD64 的十進位整數讀取器已通過整段產碼驗證。每份讀取器縮小 35 位元組，保留完整的 64 位元帶符號範圍。位元組和 UTF-16 輸入共用同一份短跳轉規則。另以數學模型核對溢位判斷，並縮小跳脫字元與命令列字串處理的豁免範圍。

全庫豁免定義由 290 降到 289，未放寬個別限制。[驗證結果和仍須信任的部分](AUDIT.md#1395-amd64-整數讀取與短跳轉)

## 1.394

AMD64 浮點數讀寫程式的嵌入內容、兩個入口位置及容量檢查已通過嚴格驗證。整數十進位輸出的內部跳躍也有固定編碼契約。選用的組譯比對改用 `sh tools/real_io.sh ./clself`，無須 Python。

全庫的豁免定義從 291 個減至 290 個。AMD64 完整驗證減少 6,239 步，既有契約和驗證上限維持不變。[核對方式及仍需信任的部分](AUDIT.md#1394-amd64-數字輸出的驗證範圍)

## 1.393

GPU 運算核心可以在元素值與索引後宣告[本次派送的有效筆數](stdlib/COMPUTE.md#依派送長度運算)。長度保證大於零，可直接做除法及取餘數。[均分範例](examples/compute_share.cl)示範如何分配餘數。既有一、二參數核心的用法不變。升級宿主後請重新啟動 PowerShell。

標準庫驗證工作群組覆蓋範圍與有效筆數。十組環境各比對 70,157 筆，結果一致。縮小一個程序的豁免範圍，未新增豁免。[驗證和信任範圍](AUDIT.md#1393-gpu-派送長度)

## 1.392

Windows 和 Linux AMD64 的文字寫入器改為先核對整段字串的空間。HLSL 和 Metal 可以用到最後一個位元組，PE 和 ELF 字串保留零結尾。容量不足時會在寫入該字串前拒絕。

四個程序的豁免範圍縮小，合計減少 4 條敘述、8 個運算式與 16 個依賴位置。豁免定義仍有 291 個。[驗證範圍和效能量測](AUDIT.md#1392-文字輸出的容量與零結尾)

## 1.391

Windows 和 Linux AMD64 的 GPU 運算入口可選填[從零起算的元素索引](stdlib/COMPUTE.md#依元素位置運算)。[棋盤格範例](examples/compute_index.cl)使用全域執行緒編號決定像素顏色。Vulkan、OpenGL、DirectX 12、Metal 與 CPU 重播均已比對，原有單參數入口仍可使用。

編譯器未新增豁免，`mApplication` 的運算式上限減少三個。[驗證範圍](AUDIT.md#1391-gpu-元素索引)

## 1.390

Apple Silicon 的 `clarm` 能把 [binary64](examples/f64.cl)、[binary32](examples/f32.cl) 和[混合向量](examples/vectors.cl)直接編成 ARM64 執行檔，支援十進位轉換、平方根、浮點位元轉換、陣列寫回與具名回傳。向量按來源順序逐道執行，乘法和加法分別捨入。

[實機驗收](tests/macos_numbers.sh)核對 1,896 個十進位值與跨平台共用的捨入和重疊案例。豁免定義維持 291 個，三個程序縮減額度。[使用方式](bootstrap/SELF.md#mac-浮點與向量)與[驗證範圍](AUDIT.md#1390-mac-浮點與向量)。

## 1.389

Apple Silicon 的 `clarm` 可直接編譯[整數堆積陣列建構](examples/heap_builder.cl)、[具名回傳](examples/heap_return.cl)和[可失敗的預留與擴容](examples/heap_capacity.cl)。回傳陣列的命令列程式會分批寫出長度與元素。擴容失敗時，原陣列仍可用。

[共用驗證規則](compiler/admission.cl)在 Mac 產碼前拒絕略過驗證的契約實作。`--strict` 同時禁止豁免和多解。三個平台都可由套件內的種子重建。[驗收方式](bootstrap/SELF.md#mac-變長整數切片)與[豁免清單](AUDIT.md#1389-mac-整數堆積回傳與擴容)。

## 1.388

Apple Silicon 套件新增 `clarm`，可把[變長整數切片](examples/dynamic_views.cl)直接編成有簽章的 ARM64 程式。空切片、相鄰借用、逐格寫回及增量驗證共用單檔前端。`clself` 繼續負責專案與自舉。`clarm` 的全部 126 個豁免程序都來自既有來源，五個程序的豁免上限下降。詳見[重建方式](bootstrap/SELF.md#mac-變長整數切片)及[驗證範圍](AUDIT.md#1388-mac-變長整數切片)。

## 1.387

參考前端 `clref` 移除九個無法從入口到達的豁免程序，豁免由 150 降到 141，單檔重建來源減少 16,056 位元組。新增[依賴圖驗收](tests/reference_pack.sh)，每項保留的豁免都必須有從入口到達的依賴路徑。三個原生平台的編譯器豁免數不變。詳見[逐項核對](AUDIT.md#1387-參考前端的可達程序)。

## 1.386

Apple Silicon 的 `clself` 可直接編譯[區域整數堆積陣列的等長移交](examples/heap_move.cl)。移交後，舊名稱失效，新名稱保留資料、寫入紀錄和唯讀權限。移交沿用原配置，無需複製陣列。Mac 自舉版維持 124 個豁免程序，四個程序的豁免上限降低。詳見[驗證範圍](AUDIT.md#1386-mac-區域陣列移交)。

## 1.385

三個原生平台共用切片容量與重疊判斷。用 1.331 種子驗證 Mac 編譯器時，消耗從 993,787 步降至 949,918 步。AMD64 及參考前端各移除 13 個豁免運算式和 3 個依賴位置，沒有提高任何豁免上限。詳見[等價證明與自舉量測](AUDIT.md#1385-切片與長度的驗證成本)。

## 1.384

Mac、AMD64 和參考前端共用[迴圈寫入範圍](compiler/loops.cl)的驗證規則。當迴圈只寫入 1,048,576 格陣列的最後一格時，Mac 現在也能證明倒數第二格的值不變。新增紀錄編碼的還原證明，未增加任何豁免上限。詳見[共同範例](examples/heap_regions.cl)與[驗證範圍](AUDIT.md#1384-迴圈寫入範圍)。

## 1.383

Apple Silicon 版 `clself` 可直接將 [heap.cl](examples/heap.cl) 編譯成獨立執行檔。區域整數陣列最多容納 1,048,576 格，允許零長度，並在 `release`、離開區塊或提早返回時回收。原生浮點、變長參數及堆積所有權移交仍未支援。Mac 自舉版有 614 個嚴格實作，124 個豁免程序，各項豁免上限均未增加。舊版 Mac 種子需自舉兩次後比對[本版摘要](bootstrap/macos-arm64.sha256)。詳見[驗收與證明範圍](AUDIT.md#1383-mac-區域整數堆積陣列)。

## 1.382

Apple Silicon 版 `clself` 可直接驗證固定長度的整數向量並產生 ARM64 執行檔，保留重疊寫入和由左到右的累計順序。向量不需要中間程式圖檔案。Mac 自舉版有 604 個嚴格實作，維持 124 個豁免程序，七個程序的上限縮小。從 Linux 交叉建置 Mac 編譯器時，請使用 [1.331 種子](bootstrap/SELF.md#從-amd64-產生第一顆-mac-種子)或本版種子。詳見[證明範圍](AUDIT.md#1382-mac-整數向量)。

## 1.381

降低編譯器驗證自身運算式比對規則的成本。完整 AMD64 驗證由 922,035 步降至 909,030 步，維持原本的證明上限。四份清單中 `identical` 的豁免運算式均由 65 個降至 58 個。[審查紀錄](AUDIT.md#1381-運算式比對的證明成本)說明如何驗證調整前後的判定一致。

## 1.380

修正編譯器可能把不同型別的 `variant` 建構式判成相同運算式，漏驗契約中資料範圍的問題。若契約與實作使用不同型別的同名分支，請以新版從原始碼重新驗證和建置。共用比對程序的豁免運算式從 79 個降至 65 個。[審查紀錄](AUDIT.md#1380-運算式身分與變體範圍)列出重現條件、驗證成本與仍有豁免的部分。

## 1.379

Windows 和 Linux AMD64 產生的陣列索引指令更短。豁免程序呼叫受檢函數時，若參數和結果都能直接轉交，通過檢查後會沿用原本的參數與返回位址。自舉版嚴格實作增至 927 個，三個豁免程序的額度縮小，豁免仍有 188 個。[審查紀錄](AUDIT.md#1379-amd64-陣列定址與呼叫邊界)列出契約範圍、錯誤順序與完整建置耗時。

## 1.378

自舉版與參考版以嚴格契約檢查浮點型別記錄及轉換。Windows 和 Linux AMD64 的輸出區配置也改用嚴格契約，字串可整段複製。自舉版豁免從 190 降至 188 個程序，參考版從 151 降至 150 個。同步更新 Apple Silicon 參考直譯器。[審查紀錄](AUDIT.md#1378-型別記錄與輸出區配置)列出證明範圍、剩餘豁免和實測成本。

## 1.377

Windows 和 Linux AMD64 程式在同一次受檢呼叫中連續讀取同一個字串時會重用長度，保留每次索引的界限檢查。寫入和事件輸入會更新或清除記錄。新增一個嚴格實作，兩個豁免程序的額度縮小。[審查紀錄](AUDIT.md#1377-amd64-字串長度重用)列出長短字串與完整自舉的實測差異。

## 1.376

Windows 和 Linux AMD64 編譯器在寫入前檢查完整封包與立即值指令的容量，並區分重定位欄位截斷和位移過遠。新增十個嚴格實作，[五個豁免程序的額度縮小](AUDIT.md#1376-amd64-映像寫入與重定位)。完整驗證增加 7,165 步，預設上限維持一百萬步。

## 1.375

Windows 和 Linux AMD64 自舉編譯器將函數返回、程序退出、參數載入與部分執行期指令移入嚴格契約。[豁免程序](AUDIT.md#1375-amd64-呼叫框架與程序退出)從 192 個降到 190 個，沒有提高任何程序的豁免上限。完整自舉驗證從 909,575 步降到 895,853 步。1.331 種子可直接重建。

## 1.374

三個平台的離線套件都附有 `clself` 與 `clref`。[Apple Silicon Mac](tests/BACKENDS.md#在-apple-silicon-執行) 可直接驗證並直譯堆積陣列、浮點與向量，也能把可展開的整數向量建成 ARM64 執行檔。原生 ARM64 產碼仍不支援堆積、浮點及變長參數。

[Mac ARM64 自舉編譯器](AUDIT.md#1374-mac-arm64-豁免縮減)的後端豁免由 75 個降至 9 個，Mac 自舉專案的豁免由 190 個降至 124 個，嚴格實作由 521 個增至 575 個。其中移除 `mProgram` 和 `mApplication`。命令列和程序呼叫共用參數描述，命令列依序檢查輸入，執行後按宣告順序輸出有寫入的陣列。未新增豁免或提高任何既有額度。Linux 1.244.1 種子仍能直接交叉建置，Mac 可在空白 `PATH` 下自舉並內嵌簽章。從 Mac 1.245.1 升級時，連續自舉兩代後再與新版摘要比對。

## 1.373

- Windows 與 Linux AMD64 的 SPIR-V、Metal 和 HLSL 運算著色器可[共用純函數](stdlib/COMPUTE.md#共用純函數)。支援 0 至 8 個無號整數參數、巢狀呼叫和較窄的參數範圍。三個目標都會在編譯時檢查每次呼叫。
- [灰階範例](examples/compute_calls.cl)在 Vulkan、OpenGL、DirectX 12 和 Metal 上與 CPU 逐位元組相同。共用函數的本體只輸出一次，修改本體後可以重用呼叫者的證明。
- [編譯器審查](AUDIT.md#1373-gpu-純函數呼叫)顯示嚴格實作由 870 個增至 900 個，豁免程序仍為 192 個。減少 70 條豁免敘述、77 個運算式和 19 個依賴格。更新兩個 AMD64 平台的[自舉摘要](bootstrap/rebuilt.sha256)。

## 1.372

- Windows 和 Linux AMD64 可透過 [Metal 在 Mac 上繪製動態網格](stdlib/SCENE.md#metal-繪圖)。先重建 [Mac 宿主](stdlib/METAL.md#從-amd64-使用同一套佇列)，再以 `-Backend Metal -MetalCommand $mac` 執行場景。網格與貼圖在 Mac 重用，支援局部修改、深度測試和多畫格提交。
- 新增取樣器與模型資料邊界兩個嚴格契約。GPU 專案的 32 個實作均通過嚴格驗證，主編譯器及豁免未變。詳見[稽核紀錄](AUDIT.md#1372-metal-動態網格繪圖)。

## 1.371

- Windows AMD64 支援 [DirectX 12 離屏繪圖](stdlib/SCENE.md#directx-12-繪圖)。既有場景指定 `-Backend DirectX12` 即可使用動態網格、貼圖局部更新、取樣器、深度遮蔽及多畫格提交。
- 新增三個嚴格契約，檢查 RGBA8 列距、影像傳輸狀態與取樣器設定。GPU 專案的 30 個實作全部通過嚴格驗證，編譯器種子及豁免未變。詳見[稽核紀錄](AUDIT.md#1371-windows-amd64-directx-12-離屏繪圖)。

## 1.370

- [AMD64 自舉驗證](AUDIT.md#1370-amd64-自舉驗證成本)減少 40,755 步。1.331 種子重建的剩餘預算從 2,591 步提高至 46,160 步，預設上限和豁免範圍維持不變。
- 五個改寫的前置條件通過完整輸入範圍的等價證明。快取寫入和 GPU 整數範圍檢查仍符合原契約。

## 1.369

- [運算著色器](stdlib/COMPUTE.md#逐像素條件選值)支援比較、布林運算和巢狀 `?:`。新範例 `chromaKey` 在 Vulkan、OpenGL、DirectX 12 和 Metal 上逐像素去除綠幕。比較可能截斷或任一分支可能除以零時，編譯器會拒絕產碼。
- [Metal 離線驗收](stdlib/METAL.md#離線驗收資料)增加第五個核心。舊驗收資料需重新產生。
- 移除內建函數的 65,536 格查找表。主編譯器有 870 個嚴格實作與 192 個豁免程序，少 11 條豁免敘述、16 個運算式及 27 個依賴格。完整驗證增加 6,828 步，舊種子的[剩餘預算](AUDIT.md#1369-amd64-運算著色器的條件選值)為 2,591 步。

## 1.368

- AMD64 新編譯及重用的機器碼共用[快取寫入契約](AUDIT.md#1368-amd64-機器碼快取的寫入與重讀)。通過檢查才登錄片段，失敗時清空索引並保留游標，讓較小的片段使用剩餘空間。
- 主編譯器仍有 867 個嚴格實作及 192 個豁免程序。豁免範圍減少 1 條敘述、8 個運算式和 6 個依賴格。完整驗證增加 10,099 步至 925,822 步，Windows 和 Linux 的增量自舉都重用全部 867 份證明。

## 1.367

- AMD64 [重用機器碼](AUDIT.md#1367-amd64-機器碼快取的讀取邊界)前會核對快取分區、封包數、輸出空間和可用標號。檢查未通過時重新編譯該函數，保留可用的證明。
- 主編譯器的完整驗證由 925,727 步降至 915,723 步，1.331 種子由 992,525 步降至 979,155 步。新增三個嚴格實作，合計 867 個。仍有 192 個豁免程序，豁免範圍減少 4 條敘述、6 個運算式和 5 個依賴格。

## 1.366

- AMD64 為具名的零初始化記憶體直接配置位置，省去匿名編號與重複繫結。[配置契約](AUDIT.md#1366-amd64-具名記憶體配置)涵蓋對齊、編號及容量邊界，並要求失敗時保留原有繫結和計數器。
- 移除 `mAlias`，主編譯器的豁免程序由 193 個降至 192 個，嚴格實作由 861 個增至 864 個。沒有提高既有豁免額度。完整驗證多用 10,673 步，Linux 增量重建可重用全部 864 份證明。

## 1.365

- 將記錄語法的五項判斷移入嚴格契約。AMD64 主編譯器有 861 個嚴格實作，仍有 193 個豁免程序。豁免範圍縮減 7 條敘述、80 個運算式和 2 個依賴格，未放寬任何額度。
- [記錄語法與敘述接續](AUDIT.md#1365-記錄語法與敘述接續)減少了重複的證明分支。主專案的完整驗證由 927,767 步降至 915,054 步。Windows 與 Linux AMD64 均可從 1.331 種子直接重建。

## 1.364

- [GPU 運算核心](stdlib/COMPUTE.md#每筆資料使用不同的除數)的整數除法和餘數支援依輸入計算的正除數。SPIR-V、HLSL、Metal 共用編譯期上下界檢查。新增 `gridCell` 範例。使用 Metal 的離線 `--verify` 時請[重新產生四個核心的資料](stdlib/METAL.md#離線驗收資料)。
- AMD64 主編譯器有 856 個嚴格實作和 193 個豁免程序。[產碼豁免](AUDIT.md#1364-運算著色器的可變除數)縮減一條敘述、三個運算式和兩個依賴格。沿用現有記憶體，未增加常駐緩衝區或磁碟快取。

## 1.363

- Windows 和 Linux AMD64 編譯器與 [Vulkan 繪圖](stdlib/SCENE.md#vulkan-繪圖)共用經證明的 SPIR-V 指令標頭。繪圖專用契約檢查指令布局、字數及結果編號，兩個著色器可在同一程序中重用。繪圖程式需保留 `compiler/machine/` 下的 `mesh.clproj`、`spirv.cl` 和 `mesh.cl`。
- 三個運算著色器後端共用入口、運算子和左運算元的嚴格規則。主編譯器有 855 個嚴格實作和 193 個豁免程序。縮減了 19 個豁免運算式，沒有放寬任何額度。詳見[驗證範圍](AUDIT.md#1363-著色器指令編碼)。

## 1.362

- Windows 和 Linux AMD64 的[動態網格、貼圖與多畫格繪圖](stdlib/SCENE.md#vulkan-繪圖)可選用 Vulkan。繪圖與傳輸共用序號和延遲釋放，內建頂點和片段著色器直接組成 SPIR-V。新增[三個嚴格實作](AUDIT.md#1362-vulkan-離屏繪圖)檢查可索引範圍、影像同步和取樣設定，沒有新增豁免。場景預設仍使用 OpenGL。

## 1.361

- [比較證明](AUDIT.md#1361-略過沒有起點的反向搜尋)先確認目標能接上關係圖，再啟動反向搜尋。完整 AMD64 自舉驗證由 986,534 步降至 920,183 步，保留原有契約和 9,329 條符號路徑。豁免程序維持 193 個，未證明範圍縮小 4 個運算式和 5 個依賴位置。

## 1.360

- [整數乘法證明](AUDIT.md#1360-乘法證據和係數縮放)先檢查整列係數，再分組寫入。四個新增的嚴格實作涵蓋證明方式的選擇、超限判斷和縮放。主編譯器嚴格實作增至 854，豁免維持 193。`multiply` 的未證明範圍縮小 2 條敘述、5 個運算式和 4 個依賴位置。

## 1.359

- Windows 與 Linux AMD64 的 OpenGL 繪圖佇列支援[局部更新與讀回 RGBA8 貼圖](stdlib/SCENE.md#局部更新貼圖和選擇取樣器)，可為每個物件指定濾波方式及兩軸的環繞方式。保留原本的線性重複取樣預設值。
- 修正畫格容量漏計深度模板附件的問題。`-BufferBudgetBytes` 現在每個畫格像素計入 8 位元組。使用固定預算時，請依同時存活的畫格尺寸調整上限。[三個新增契約](AUDIT.md#1359-貼圖與畫格容量)均通過嚴格驗證，編譯器與豁免額度不變。

## 1.358

- Windows 與 Linux AMD64 的 [原生命令列](AUDIT.md#1358-原生命令列陣列)可以逐項讀入變長整數、`f32` 和 `f64` 陣列，也可以直接接收具名堆積回傳。輸出採用 64 KiB 緩衝區，支援完整的 1,048,576 格回傳。事件入口維持填充值，函式庫維持固定佈局。新增五個嚴格實作，未新增或放寬豁免。

## 1.357

- [單精度編碼與相鄰值](AUDIT.md#1357-單精度編碼與相鄰值)改用嚴格驗證的整數公式。`toF32`、`f32Bits`、`fromBitsF32` 與前提試探共用編解碼規則。主編譯器與參考前端共用的 `realApply` 減少 19 條未證明敘述，豁免程序數及驗證步數上限維持不變。

## 1.356

- [整數倍數判定](AUDIT.md#1356-整數倍數判定的驗證成本)將後十二個係數的商差分組檢查，保留前四個係數的快速判斷。AMD64 主編譯器、參考前端及 Mac 自舉各減少 26,716 個驗證步驟。豁免數量與上限不變。

## 1.355

- [浮點封裝](AUDIT.md#1355-浮點封裝與捨入)的 `realPack` 已改為嚴格驗證，涵蓋指數偏移、次正規間距、最近偶數捨入與進位。AMD64 主編譯器豁免從 194 降至 193，參考前端從 152 降至 151。兩者共用同一份定義，全庫合計減少一個。未提高豁免額度或驗證步數上限。

## 1.354

- GPU 佇列可用 `-BufferBudgetBytes` 設定[容量預算](stdlib/TRANSFERS.md#緩衝區容量預算)。新增嚴格契約，在配置前核對新舊緩衝區同時存活的峰值，並計入非同步暫存與延遲回收。省略選項時不載入額外函式庫。未新增編譯器豁免。

## 1.353

- [AMD64 參考前端](tests/BACKENDS.md)能直接驗證、直譯單檔的整數 `match` 並產生 C 輸出，支援先寫實作再宣告意圖。直譯時跳過 C 輸出分析。新增堆積配置分類的[嚴格證明](AUDIT.md#1353-參考前端直接讀取整數分支)，參考前端仍有 152 個豁免，未提高任何額度。

## 1.352

- [平衡分支的驗證](AUDIT.md#1352-平衡分支的邊界與證明成本)增加左右子樹相接、末列與寬度檢查。先判斷切分點，讓 `mMatchBranch` 少用 4,452 個證明步驟。主編譯器及參考前端的契約、效果和豁免額度均未變。

## 1.351

- [GPU 宿主](stdlib/TRANSFERS.md#選擇佇列數)新增 `-PreferParallel`，允許在原裝置上以單佇列繼續執行，並用 `QueueFallback` 說明原因。`-Parallel` 仍要求雙佇列。Vulkan 清單另列出同族傳輸和運算佇列的配對能力。
- [gpuQueuePlan](stdlib/gpu_schedule.cl) 嚴格驗證最低佇列數與跨佇列同步需求。沒有新增編譯器豁免。更新後請重開 PowerShell，若使用 Metal 的新選項也請更新 [Mac 宿主](stdlib/METAL.md)。

## 1.350

- AMD64 [著色器產碼](AUDIT.md#1350-著色器產碼契約)將 SPIR-V 的運算元編號、結果編號、模組上界、常數階段和完整的 Metal 與 HLSL 敘述納入嚴格契約。三個範例的九份著色器與上一版逐位元組相同。
- `mCompile` 減少 2 條豁免敘述、22 個運算式和 14 個依賴位置，沒有新增豁免或放寬額度。AMD64 編譯器仍有 194 個豁免程序。

## 1.349

- GPU 宿主支援[程序內著色器及函式庫快取](stdlib/COMPUTE.md#著色器快取)，新增 `-BuildInfo`、`-NoCache` 和 `-ClearCache`。首次載入亮度重播範例需建置六份產物，重複載入時可全部重用。著色器不再寫入暫存檔。
- 升級時請重新啟動已載入舊宿主的 PowerShell。[驗收範圍](AUDIT.md#1349-gpu-宿主的建置快取)包含失敗隔離與跨後端比對。編譯器和豁免基準未變。

## 1.348

- [緩衝區介面](stdlib/TRANSFERS.md#非同步上傳與讀回)新增 `UploadAsync`、`ReadAsync`、`Receive` 和 `Discard`。可先排入上傳、運算和讀回，再按需要取走快照。單佇列及雙佇列均沿用既有前序規則。
- [生命週期範例](AUDIT.md#1348-非同步傳輸的生命週期)採嚴格驗證，既有編譯器、豁免基準和所需函式庫數量不變。DirectX 12 非同步傳輸直接映射暫存資源。Metal 的網路收發仍為同步操作。

## 1.347

- Vulkan 1.2、DirectX 12、Metal 及 CPU 重播支援 [`-Parallel` 雙佇列](stdlib/TRANSFERS.md#雙佇列排程)。獨立複製與運算可分開提交，覆寫前會合併兩條佇列的使用紀錄。預設仍使用單佇列，Metal 雙佇列需要同步更新 Mac 宿主。
- 新增兩個嚴格驗證的排程與範例實作。詳見[驗證範圍](AUDIT.md#1347-雙佇列排程)及[實機結果](stdlib/GPU.md#相容性實測)。編譯器和豁免基準未變。

## 1.346

Windows 和 Linux AMD64 的 [Buffers.ps1](stdlib/METAL.md#從-amd64-使用同一套佇列) 現在可以在 Mac 上列舉 Metal 裝置、配置緩衝區、非同步複製與派送、輪詢完成狀態及延遲釋放。可在同一個程式區塊切換 Vulkan、OpenGL、DirectX 12 或 Metal。新增嚴格的 Metal 命令契約，編譯器及豁免額度不變。

## 1.345

Windows 和 Linux AMD64 可將相同的嚴格整數函數編譯為 HLSL。Windows 的 [DirectX 12 後端](stdlib/COMPUTE.md#directx-12)支援裝置列舉、傳輸、非同步派送和延遲釋放，沿用 Vulkan 和 OpenGL 的讀寫前序。已在 NVIDIA RTX 4060 和 Microsoft 軟體驅動實測。AMD64 自舉編譯器增加兩個嚴格實作，豁免仍為 194 個，未證明部分減少 4 條敘述、20 個運算式和 3 個依賴位置。

## 1.344

Windows 和 Linux AMD64 的 `clself` 新增 [Metal 運算目標](stdlib/METAL.md)。三個像素函數在 Apple A18 Pro 和同源 CPU 的兩輪運算完全一致。[相容性表](stdlib/GPU.md#相容性實測)列出已測平台、驅動和未覆蓋的組合。新增三個嚴格編譯器實作和一個嚴格的兩次派送模型，編譯器仍有 194 個豁免程序，既有豁免增加 15 條敘述。

## 1.343

Windows 和 Linux AMD64 新增 [OpenGL 動態網格和多畫格繪圖](stdlib/SCENE.md)。可在執行時修改頂點與索引、共用網格和貼圖，並在完成後回收資源。陶器範例使用受檢的曲線、旋轉曲面、索引和相機計算。公開兩個環境的百萬頂點繪圖、傳輸和容量量測。自舉編譯器和豁免額度不變。

## 1.342

Windows 與 Linux AMD64 的 [Vulkan 與 OpenGL](stdlib/COMPUTE.md) 可直接載入同一份 SPIR-V 運算模組。輸入與輸出分開宣告區塊型別，解決 NVIDIA OpenGL 連結時的綁定衝突。先前產生的模組請重新編譯後用於 OpenGL。新增嚴格的 [OpenGL 屏障與派送條件](stdlib/gpu_gl.cl)，編譯器豁免數量和額度均維持不變。

## 1.341

Windows 和 Linux AMD64 的 `clself` 可直接將嚴格驗證的整數函數編成 [SPIR-V 運算著色器](stdlib/COMPUTE.md)。Vulkan 運算和非同步複製共用讀寫依賴、完成序號及延遲釋放。相同來源的三個 CPU 與 GPU 範例在 Windows RTX 4060 和 Linux 軟體 Vulkan 上逐筆相符。自舉新增七個嚴格實作，豁免仍有 194 個，既有豁免增加 39 條敘述。詳見[審查](AUDIT.md#1341-amd64-運算著色器)。

## 1.340

[GPU 緩衝區](stdlib/TRANSFERS.md)支援 Windows 與 Linux AMD64 的 Vulkan 裝置列舉、選擇、動態配置、非同步複製、讀回和延遲釋放。三個嚴格入口檢查讀寫前序、初始化範圍和生命週期。無 GPU 時可直接用 Codelang 驗證操作順序，或以 CPU 重播資料傳輸。提供百萬頂點網格的傳輸與局部更新量測。

## 1.339

`clref run` 與 `clref emit-c` 支援[命令列的變長陣列與具名堆積回傳](tests/BACKENDS.md#命令列的變長陣列與具名堆積回傳)。可直接執行 `reflect`、`shift` 和 `create`。依宣告順序傳入各個陣列的元素，具名輸出由程式配置。長度為零不消耗輸入元素。Windows 的浮點及變長入口產生的 C 程式統一使用 LF 結尾。

## 1.338

`clref` 的獨立 C 模組可直接[借用變長浮點陣列與取得堆積回傳](tests/BACKENDS.md#借用變長浮點陣列與取得堆積回傳)。呼叫端使用 `float` 或 `double`。具名回傳會把陣列所有權交給呼叫端，須依型別釋放。介面配置失敗回傳狀態碼 3，已配置的暫存空間會被回收。

## 1.337

`clref` 的獨立 C 模組可[直接借用變長整數陣列](tests/BACKENDS.md#直接借用-c-呼叫端的整數陣列)。允許兩份唯讀借用重疊，任一份可寫時須互不重疊。長度、輸入範圍及前置條件通過後才開始寫入。此功能不需要宿主配置器。公開變長浮點參數及具名堆積回傳仍須使用固定入口包裝。

## 1.336

Windows 與 Linux AMD64 的[增量機器碼快取](AUDIT.md#1336-amd64-增量機器碼快取)改為按片段大小共用原有的 8 MiB 記憶體，不新增磁碟快取。未修改來源時，自舉可重用全部 815 個可達的嚴格本體及 833 份證明。豁免程序維持 194 個，未證明敘述增加 23 條。

自舉來源超過 1,024 個實作。持有 1.262 種子者須先[重建 1.331](bootstrap/SELF.md#linux-amd64)，再用本版來源建置。

## 1.335

AMD64 編譯器與參考直譯器改用[分段整數運算](AUDIT.md#1335-amd64-浮點有效數與捨入)對齊浮點有效數，移除四個逐位迴圈。十進位常值、整數轉型、乘除及平方根共用同一套對齊規則。新增四個嚴格實作，未證明敘述淨減 11 條。

## 1.334

`clref` 的[獨立 C 模組](tests/BACKENDS.md#在獨立-c-模組配置堆積陣列)可在固定介面內配置、移動及釋放堆積陣列，支援浮點切片與具名堆積回傳的內部呼叫。標頭只在需要配置時宣告宿主介面。一般配置失敗會呼叫不返回的處理函數，`reserve` 擴容失敗則保留原資料走備援分支。

## 1.333

`clref` 的 [C 模組與標頭](tests/BACKENDS.md#在獨立-c-模組使用浮點數)支援 binary64、binary32、向量、逐道寫回與平方根。C 呼叫端直接使用 `double` 或 `float`。模組不需要標準標頭，會在輸出前拒絕可達的豁免實作與堆積配置。純整數入口的連結名稱保持原樣。

## 1.332

`clref` 的 [獨立 C 模組](tests/BACKENDS.md#在獨立-c-模組借用變長切片)可把變長整數切片借給內部函數或程序。固定長度的公開介面保持原樣。新增 `reflectLocal` 範例，用同一份標頭驗收一般與並行版模組。豁免清單未變。

## 1.331

Windows 和 Linux AMD64 的 `clself` 可在一般專案、單檔及程式圖中[混合最多 1,408 個實作](AUDIT.md#1331-amd64-混合專案容量)。有契約的實作和明列的豁免程序各以 1,024 個為限。編譯器自舉可超過原先的合計限制，仍須核對契約、效果和豁免基準。`--strict` 維持拒絕所有豁免。

## 1.330

AMD64 `clself` 的一般專案、模組與套件在預設模式下可[載入 1,024 份來源](AUDIT.md#1330-amd64-單輪載入-1024-份來源)。合計仍限 2 MiB 和 1,024 個實作。`context --links` 的運算式行號使用與診斷相同的來源頁碼表。無新增豁免或常駐緩衝區。

## 1.329

AMD64 自舉編譯器在[產碼程序中直接驗證指令欄位](AUDIT.md#1329-amd64-直接驗證指令欄位)，省下四個函數位置、一份來源和 310 步證明。五個產碼程序的輸入與輸出契約保持原樣。舊版工具使用的四個欄位函數仍由獨立專案驗證。豁免數量和未證明內容均無變化。

## 1.328

AMD64 編譯器與參考前端驗證[字串常值分派](AUDIT.md#1328-amd64-字串常值分派的驗證成本)時，對不相等的兩種方向只做一次證明。主編譯器全案少用 44,555 步，驗證預算上限不變。未新增豁免程序，既有 `symbolic` 增加 14 條未證明敘述。

## 1.327

AMD64 主編譯器和參考前端使用[已驗證的整數對齊算式](AUDIT.md#1327-amd64-浮點加減的對齊)處理浮點加減，移除逐位移動迴圈。主編譯器豁免由 195 降至 194，參考前端由 153 降至 152。兩者的全案驗證各少 322 步。

## 1.326

AMD64 編譯器與參考前端的[浮點乘除核心](AUDIT.md#1326-amd64-浮點乘除的整數核心)改用已驗證的部分積和七組商與餘數。主編譯器豁免由 197 降至 195，參考前端由 155 降至 153。正規化和最終捨入的銜接仍有豁免。

## 1.325

[參考前端](tests/BACKENDS.md)從入口沿明列的依賴選取 C 函數。混合來源中的整數向量 `halve` 可以直接輸出標頭、獨立模組和並行版模組。一般 `emit-c` 也會略過無關的函數本體和浮點執行期。整份檔案仍須通過驗證及指定的基準比對。

## 1.324

AMD64 主編譯器和參考前端共用[十進位數字契約](AUDIT.md#1324-amd64-十進位數字解析)。驗證整數溢位後轉讀小數、程式圖大整數的引號規則、豁免區拒絕浮點、小數尺度及指數累積。主編譯器豁免由 198 降至 197，參考前端由 156 降至 155。兩者共用同一處修正。

## 1.323

[跨後端驗收](tests/BACKENDS.md)可在 Windows Git Bash 和 Linux 同時核對 AMD64 原生、直譯和 C11 產物。Windows 直接使用 C 執行期提供的數學函數。加入浮點向量重疊寫入及切片寬度錯誤的共同案例。兩平台均實際執行 C 產物，包含堆積配置失敗與回收。編譯器、種子與豁免清單未變更。

## 1.322

[AMD64 參考前端](tests/BACKENDS.md)的 `emit-c` 支援 `f64`、`f32`、轉型、平方根、浮點向量與堆積切片。已在 Linux 執行 C11 產物，另比對 1,900 個十進位輸入。獨立的標頭、模組和並行輸出仍明確拒絕浮點。Apple Silicon 的支援進度見 [#27](https://github.com/jason920612/codelang/issues/27)。

新增 4 個嚴格實作。參考前端維持 156 個豁免，保留原版 C 自舉入口後全庫增加一個未證明定義。詳見[審查紀錄](AUDIT.md#1322-amd64-參考前端的浮點-c-輸出)。

## 1.321

[AMD64 參考前端](tests/BACKENDS.md)的 `emit-c` 支援整數堆積陣列、變長借用、移動、具名回傳和 `reserve`。相同容量可沿用原配置。擴容失敗保留舊資料。Linux 已執行產生的 C11 程式，核對配置失敗、正常回收與提前返回。無配置器的模組介面維持原限制。浮點 C 輸出仍由 [#27](https://github.com/jason920612/codelang/issues/27) 追蹤。

新增 7 個嚴格實作。參考專案豁免從 157 減至 156，全庫新增一個未證明定義。詳見[審查紀錄](AUDIT.md#1321-amd64-參考前端的堆積陣列-c-輸出)。

## 1.320

[AMD64 參考直譯器](tests/BACKENDS.md)可直接執行堆積陣列、定長與變長借用、移動、建構器、具名回傳和 `reserve`。釋放、退出區塊和提前返回都會回收資料列。直譯器按參數判定容量是否足夠，不模擬作業系統配置失敗。浮點及堆積陣列的 C 輸出仍由 [#27](https://github.com/jason920612/codelang/issues/27) 追蹤。

新增 10 個嚴格實作。參考專案引用的豁免從 158 減至 157，保留原版 C 自舉後全庫新增兩個未證明定義。詳見[審查紀錄](AUDIT.md#1320-amd64-參考直譯器的堆積陣列)。

## 1.319

[AMD64 原生參考直譯器](tests/BACKENDS.md)支援 `f64`、`f32`、型別轉換、平方根、浮點向量和定長陣列寫回。浮點計算共用驗證器的捨入邏輯，十進位輸出從捨入區間直接求得最短有效位數。C 浮點輸出和堆積陣列執行仍由 [#27](https://github.com/jason920612/codelang/issues/27) 追蹤。

參考前端新增 12 個嚴格實作及兩個未證明的原始定義，專案引用的豁免淨增 1 個。詳見[審查紀錄](AUDIT.md#1319-amd64-參考直譯器的浮點數)。

## 1.318

Windows 和 Linux AMD64 可直接以 `clself` 建置[原生參考前端](tests/BACKENDS.md)。單一來源的整數向量可以直接直譯及輸出 C。堆積陣列、浮點和變長陣列參數已能驗證，參考後端遇到無法執行的操作會先回報原因。其餘跨後端功能由 [#27](https://github.com/jason920612/codelang/issues/27) 追蹤。

主編譯器豁免數不變。單檔參考前端新增一個未證明的載入程序，限制與統計見[審查紀錄](AUDIT.md#1318-amd64-原生參考前端)。

## 1.317

新增[後端功能對照與共用驗收](tests/BACKENDS.md)。整數向量可透過已展開的程式圖交由直譯器執行或轉成 C。直接讀取向量語法、浮點及堆積陣列的跨後端支援仍由 [#27](https://github.com/jason920612/codelang/issues/27) 追蹤。

AMD64 合併單精度與雙精度的運算子判定，保留各自的捨入規則與快取識別，自舉釋出 3 個函數位置。[審查紀錄](AUDIT.md#1317-amd64-浮點運算子)

## 1.316

AMD64 編譯器用嚴格契約判定命令列的驗證模式，涵蓋旗標衝突、自舉及隱含嚴格模式的選項。依旗標分組檢查適用命令，選項行為維持不變。自舉驗證減少 3,510 步。[審查紀錄](AUDIT.md#1316-amd64-命令列驗證模式) · [#46](https://github.com/jason920612/codelang/issues/46)

## 1.315

整數與浮點常值共用數字讀取流程，移除一次整數前綴掃描。小數點分流改用嚴格契約，範圍端點共用帶符號數字讀取。AMD64 自舉的豁免程序從 200 降為 198。[審查紀錄](AUDIT.md#1315-amd64-數字分流) · [#32](https://github.com/jason920612/codelang/issues/32) · [#40](https://github.com/jason920612/codelang/issues/40)

## 1.314

[TCP 串流事件](stdlib/NETWORK.md)支援連線、監聽、接受連線、非阻塞收發、等待期限、取消與關閉。計數只採用實際收發量。完成 [#26](https://github.com/jason920612/codelang/issues/26)。[審查範圍](AUDIT.md#1314-amd64-tcp-串流與取消)

## 1.313

[分區工作](stdlib/JOBS.md)支援一至四個工作者共用唯讀輸入、寫入獨立區段、取消、匯合與失敗捨棄。可查詢工作範圍及同步點。完成 [#22](https://github.com/jason920612/codelang/issues/22)。[審查範圍](AUDIT.md#1313-amd64-多工作者分區與匯合)

## 1.312

[桌面屬性編輯](tools/INSPECTOR.md)示範選取、中文組字、提交、滑鼠擷取與可調尺寸的 GPU 檢視區。視窗與編輯器共用桌面事件配接。GPU 驗收改為完成所有檢查後才輸出 PNG。完成 [#21](https://github.com/jason920612/codelang/issues/21)。[審查範圍](AUDIT.md#1312-amd64-桌面屬性編輯)

## 1.311

[GPU 資源介面](stdlib/GPU.md)加入帶索引的三角形繪製與相機投影檢查。Windows 選用宿主示範旋轉立方體、深度測試、離屏 PNG 與失敗回收。完成 [#20](https://github.com/jason920612/codelang/issues/20)。[審查範圍](AUDIT.md#1311-amd64-gpu-資源與繪圖)

## 1.310

[視窗事件](tools/WINDOW.md)範例讓 Windows 視窗和 AMD64 無視窗重播共用相機狀態轉移。支援尺寸、焦點、拖曳、按鍵、計時、重繪和關閉。完成 [#19](https://github.com/jason920612/codelang/issues/19)。[審查範圍](AUDIT.md#1310-amd64-視窗事件與相機)

## 1.309

[雙向 C 介面](tools/ABI.md#匯入一個具名的-c-回呼)支援由宿主綁定一個具名讀取回呼。版本 2 在呼叫前核對前置條件和提供者狀態，返回後核對回覆長度和數值。保留版本 1 的匯出呼叫方式。完成 [#17](https://github.com/jason920612/codelang/issues/17) 的具名匯入與匯出。[審查紀錄](AUDIT.md#1309-amd64-外部讀取回呼)

## 1.308

Windows 和 Linux AMD64 新增 [`--library`](tools/ABI.md)。可直接產生具名匯出的 DLL 和共享函式庫。以宿主持有的連續記憶體傳入數值記錄、固定陣列及純量。這是 [#17](https://github.com/jason920612/codelang/issues/17) 的匯出階段，外部函式匯入仍待實作。[審查紀錄](AUDIT.md#1308-amd64-原生函式庫匯出)

## 1.307

Windows 和 Linux AMD64 支援[分段寫入新檔](stdlib/FILES.md#逐段寫入新檔案)。寫入事件明列實際確認量，支援區塊修改、取消、精確長度檢查與換檔重試。保留已存在的目的檔。完成 [#18](https://github.com/jason920612/codelang/issues/18) 的分段檔案傳輸。[審查紀錄](AUDIT.md#1307-amd64-分段寫入新檔)

## 1.306

Windows 和 Linux AMD64 支援[二進位檔案事件](stdlib/FILES.md#直接讀取二進位檔案)。從命令列提供 64 位元起始位置與路徑，以唯讀區塊分段處理。檔尾及開啟、定位、讀取、關閉失敗各有明確終止碼。這是 [#18](https://github.com/jason920612/codelang/issues/18) 的原生輸入階段。[審查紀錄](AUDIT.md#1306-amd64-二進位檔案輸入)

## 1.305

新增[檔案狀態函式庫](stdlib/FILES.md)。11 個嚴格實作涵蓋部分傳輸、檔尾、截斷、取消、關閉失敗與重試。這是 [#18](https://github.com/jason920612/codelang/issues/18) 的契約階段，作業系統讀寫介面仍在開發中。沿用 1.304 編譯器種子。[審查紀錄](AUDIT.md#1305-amd64-分段傳輸契約)

## 1.304

Windows 和 Linux AMD64 的 `fn` 與 `proc` 支援[回傳整筆具名記錄](README.md#函數回傳整筆具名記錄)。第一個記錄參數指定可以修改的單一欄位，回傳時保留其他欄位。契約和依賴查詢保留記錄型別與欄位來源。[審查紀錄](AUDIT.md#1304-amd64-具名記錄回傳)

## 1.303

Windows 和 Linux AMD64 新增 [本機套件鎖定](tools/PACKAGES.md)。多個專案可以共用來源並各自鎖定確切版本。編譯器會列出衝突的兩條依賴路徑，變更公開契約時重新驗證直接使用者。預覽及選用的差異工具支援審查升級。[審查紀錄](AUDIT.md#1303-amd64-本機套件鎖定)

## 1.302

Windows 和 Linux AMD64 建置新增 `--symbols`，可從同一份執行檔查詢函數、來源行、堆疊位置和取樣次數。符號模式重用證明並重新產生機器碼。未啟用時保持原有建置結果。[使用方式](tools/SYMBOLS.md) · [審查紀錄](AUDIT.md#1302-amd64-原生來源位置)

## 1.301

Windows 和 Linux AMD64 新增[映射、集合與前綴索引](stdlib/COLLECTIONS.md)，可依位元組名稱查找材質、去除重複的無向邊，並辨識內容變更前的舊游標。沿用 1.298 編譯器和重建摘要。[審查紀錄](AUDIT.md#1301-amd64-映射與集合)

## 1.300

Windows 和 Linux AMD64 新增[UTF-8 長文字與名稱清單](stdlib/TEXT.md)。支援 Unicode 純量解碼、端點檢查、分段輸入、追加及跨頁編輯。原有位元組字串語意不變。沿用 1.298 編譯器和重建摘要。[審查紀錄](AUDIT.md#1300-amd64-utf-8-長文字)

## 1.299

Windows 和 Linux AMD64 新增[二進位記錄函式庫](stdlib/BINARY.md)，支援無號遮罩、移位、大小端序讀寫及欄位布局檢查。三角形範例證明兩種端序下的 58 個位元組往返一致。沿用 1.298 的編譯器和重建摘要。[審查紀錄](AUDIT.md#1299-amd64-二進位記錄)

## 1.298

Windows 和 Linux AMD64 新增無號範圍 `u8`、`u16`、`u32` 及 binary32 位元轉換。這三個型別名不可再作為記錄名，函數名 `f32Bits` 和 `fromBitsF32` 成為保留名稱。讀取位元值前須證明編碼有限。[範例](examples/word.cl) · [審查紀錄](AUDIT.md#1298-amd64-無號範圍與浮點位元)

## 1.297

Windows 和 Linux AMD64 新增[幾何標準函式庫](stdlib/GEOMETRY.md)，包含矩陣、仿射組合與求逆、四元數旋轉和透視除法。新增兩個小型專案的程式碼快取級距，既有記憶體容量與豁免內容不變。[審查紀錄](AUDIT.md#1297-amd64-矩陣與四元數)

## 1.296

Windows 和 Linux AMD64 新增[二至四維向量庫](stdlib/vector.cl)，包含內積、長度、正規化、外積與逐項運算。驗證器在符合浮點條件時可從平方和推導分量除以長度的界線，最多檢查四層。[審查紀錄](AUDIT.md#1296-amd64-向量正規化)

## 1.295

Windows 和 Linux AMD64 的[標準函式庫](stdlib/trig.clproj)新增弧度制 `sin`、`cos` 和 `atan2(y,x)`。三者都使用雙精度，具明確的定義域、結果範圍和[誤差界推導](stdlib/TRIG.md)。沿用 1.294 的編譯器和重建摘要。[審查紀錄](AUDIT.md#1295-amd64-三角函式庫)

## 1.294

Windows 和 Linux AMD64 新增 `sqrt`，可對非負的 `f32`、`f64` 開平方根並推導單位。函數名 `sqrt` 成為保留名稱。[向量範例](examples/root.cl) · [審查紀錄](AUDIT.md#1294-amd64-平方根)

## 1.293

Windows 和 Linux AMD64 新增 `f32` 純量與陣列運算，支援有界宣告、每步單精度捨入、整數直接轉單精度與跨精度轉換。新增保留函數名 `toF32`，記錄不可命名為 `f32`。數值位置仍為 8 位元組。編譯器也會檢查單精度前置條件確實存在合法輸入，並修正推斷浮點區域變數在迴圈後的值域。[頂點範例](examples/f32.cl) · [審查紀錄](AUDIT.md#1293-amd64-單精度運算)

## 1.292

Windows 和 Linux AMD64 提供保留單位的 `toF64` 和 `truncI64`。編譯器驗證轉換上下界，支援用分支處理超出範圍的輸入，並能證明絕對值不超過 2⁵³ 的整數轉為 binary64 後可精確還原。這兩個函數名成為保留名稱。尚未提供 binary32。[投影範例](examples/project_pixel.cl) · [審查紀錄](AUDIT.md#1292-amd64-整數與浮點轉換)

## 1.291

AMD64 標準函式庫新增[泛型物件池](stdlib/pool.cl)。頂點、邊和面的識別碼包含池編號、位置及版本，刪除重用後原參照失效。版本耗盡時永久停用該格。[網格範例](stdlib/split.cl)檢查分割兩側的相鄰次序和失敗時的原始狀態。編譯器沿用 1.290 的執行檔。[審查紀錄](AUDIT.md#1291-amd64-物件池)

## 1.290

Windows 和 Linux AMD64 支援明列型別的泛型模組。相同的陣列讀寫規則可套用到不同記錄的整數欄位。每個實例保有自己的契約、單位、依賴、診斷及快取。多個實例共用來源詞元，不產生中間檔案。[頂點與材質範例](examples/slots_demo.clproj) · [審查紀錄](AUDIT.md#1290-amd64-泛型模組)

## 1.289

Windows 和 Linux AMD64 支援 `-> ImportResult` 這類具名列舉回傳值。接收後須立即交給完整的處理函數。編譯器檢查各分支的資料界限，拒絕丟棄結果或混用同形異型的值。回傳型別和分支對應會出現在契約、記錄基準和依賴圖。切片展開也保留建構式的型別標記。[標頭讀取範例](examples/handle.clproj) · [審查紀錄](AUDIT.md#1289-amd64-帶資料的列舉回傳值)

## 1.288

Windows 和 Linux AMD64 支援帶一個整數值的 `variant`。可在呼叫時建構，接收函數必須逐一處理所有標籤。契約和依賴圖保留分支及欄位資訊。目前限共用整數型別，尚不能當作獨立回傳型別。[匯入範例](examples/import_result.clproj) · [審查紀錄](AUDIT.md#1288-amd64-帶資料的列舉)

## 1.287

Windows 和 Linux AMD64 支援 `map` 單欄轉換。[平移範例](examples/vertex_map.clproj)將含 12 個數值欄位的具名記錄傳給另一個模組，回傳同型別的新值。欄位順序、巢狀型別和保留狀態可透過 `--require-records` 檢查。一般 `fn` 及 `proc` 仍使用純量或既有堆積陣列的回傳方式。詳見[審查紀錄](AUDIT.md#1287-amd64-記錄單欄轉換)。

## 1.286

Windows 和 Linux AMD64 可依欄位順序直接建立[具名記錄](examples/vertex_copy.cl)，每個初值都有自己的依賴清單。漏填、重複、填錯順序或提前讀取都會被拒絕。整筆複製也會一致拒絕直接拿記錄欄位當索引。詳見[審查紀錄](AUDIT.md#1286-amd64-逐欄建構記錄)。

## 1.285

Windows 和 Linux AMD64 支援[整筆複製具名數值記錄](examples/vertex_copy.cl)，可從指定的陣列元素建立本地值，也可複製到另一個元素。對最多 512 個實作的專案，重用同一塊記憶體快取較長的函數。跨函數仍限八個參數位置。詳見[審查紀錄](AUDIT.md#1285-amd64-整筆複製記錄)。

## 1.284

Windows 和 Linux AMD64 可以建立含 15 個以內數值欄位的本地記錄與固定長度記錄陣列，支援 `mesh[index].position.x` 讀寫與欄位依賴追蹤。傳參仍限八個位置。詳見[頂點範例](examples/vertex.clproj)及[審查紀錄](AUDIT.md#1284-amd64-本地記錄與索引)。

## 1.283

Windows 和 Linux AMD64 的事件專案可以宣告 `reserve cells(capacity,event)`。擴容在處理事件前完成，失敗時保留舊資料和容量，處理函數仍可編輯並讀回資料。詳見[場景範例](examples/grow_scene.clproj)和[審查紀錄](AUDIT.md#1283-amd64-跨事件擴容)。

## 1.282

Windows 和 Linux AMD64 的受檢程序可以用 `-> heap data` 和 `return data` 把新陣列的所有權交給呼叫端。可直接配置或使用呼叫端預留的容量。詳見[範例](examples/heap_return.cl)和[審查紀錄](AUDIT.md#1282-amd64-傳回堆積陣列)。

## 1.281

Windows 和 Linux AMD64 的堆積陣列可用受檢函數直接初始化。呼叫端保有所有權，依賴圖會列出函數的輸出參數與接收寫入的陣列。新增兩個嚴格實作，豁免程序維持 200 個。詳見[建構範例](examples/heap_builder.cl)和[審查紀錄](AUDIT.md#1281-amd64-堆積陣列的建構函數)。

## 1.280

Windows 和 Linux AMD64 的事件入口可以用動態陣列保存跨事件狀態。啟動時傳入長度和填充值，後續呼叫沿用同一份配置。新增一個嚴格實作，豁免程序維持 200 個。詳見[場景範例](examples/scene.clproj)和[審查紀錄](AUDIT.md#1280-amd64-跨事件保存堆積陣列)。

## 1.279

Windows 和 Linux AMD64 的 `reserve` 可分開指定有效長度和容量。預留區在啟用前不能讀寫，容量相同時沿用原有配置。新增兩個嚴格實作，豁免程序維持 200 個。詳見[範例](examples/heap_capacity.cl)和[審查紀錄](AUDIT.md#1279-amd64-堆積陣列的有效長度與容量)。

## 1.278

Windows 和 Linux AMD64 支援 `if (reserve(n))` 與 `if (reserve(data,m))`。配置或擴容失敗時，程式可繼續使用原有資料。成功時舊值保留，新格子初始化為零。新增兩個嚴格實作，豁免程序維持 200 個。詳見[範例](examples/heap_reserve.cl)和[審查紀錄](AUDIT.md#1278-amd64-可復原的配置與擴容)。

## 1.277

Windows 和 Linux AMD64 支援在同一程序內用 `[move n]` 移交堆積陣列。新名稱接手原配置、資料和唯讀狀態，編譯器拒絕透過舊名稱讀寫或再次釋放。新增兩個嚴格實作，豁免程序維持 200 個。詳見[審查紀錄](AUDIT.md#1277-amd64-區域堆積陣列的所有權移交)。

## 1.276

Windows 和 Linux AMD64 會將已證明互相獨立的 binary64 整段更新編成 SSE2 迴圈。每次處理兩格，剩餘一格沿用純量運算。[乘加範例](examples/simd_slice.cl)在這次量測中約加速 1.4 倍。新增三個嚴格實作，豁免程序維持 200 個。詳見[驗收與量測](AUDIT.md#1276-amd64-動態切片的-simd-迴圈)。

## 1.275

Windows 和 Linux AMD64 支援以參數指定借用長度，並用一條 `updates data[each]` 描述逐格寫回。[範例](examples/dynamic_views.cl) 以歸納法驗證 0 到 100,000 格的原地轉換，呼叫端也證明切片前後的資料不變。新增九個嚴格實作，豁免程序維持 200 個。詳見[審查紀錄](AUDIT.md#1275-amd64-動態切片與整段寫回)。

## 1.274

Windows 和 Linux AMD64 的 `--separate` 現可在同一專案驗證和連結 4,096 個實作。超過 1,024 個實作時，每批載入一個模組和它直接使用的公開契約。增量模式沿用 8 MiB 機器碼快取，依專案大小調整每段的容量。新增九個嚴格實作，豁免程序維持 200 個。詳見[審查紀錄](AUDIT.md#1274-amd64-分批載入公開契約)。

## 1.273

AMD64 分模組建置將公開函數的連結編號與私有函數的順序分開。增減私有函數時，可重用無關的公開函數證明及機器碼。新增兩個嚴格實作，豁免程序維持 200 個。詳見[審查紀錄](AUDIT.md#1273-amd64-公開函數的連結編號)。

## 1.272

Windows 和 Linux AMD64 執行檔上限提高至 8 MiB。沿用原有兩個輸出緩衝區，不新增暫存檔。新增兩個嚴格實作，豁免程序維持 200 個。詳見[審查紀錄](AUDIT.md#1272-amd64-執行檔容量與重定位)。

## 1.271

AMD64 `--separate` 支援 1,024 份模組來源、合計 64 MiB。每個模組可用 16,383 條程序敘述，完成後會回收敘述及本體依賴。函數與程序合計仍限 1,024 個，輸出仍限 2 MiB。新增 10 個嚴格實作，豁免程序維持 200 個。詳見[審查紀錄](AUDIT.md#1271-amd64-分模組來源與敘述回收)。

## 1.270

AMD64 新增 `--proof-costs` 和 `--proof-steps N`，可顯示函數驗證成本、快取命中和失敗位置。配合 `--separate` 可按模組設定驗證額度。預設維持整輪一百萬步。新增四個嚴格實作，豁免程序維持 200 個。詳見[審查紀錄](AUDIT.md#1270-amd64-驗證預算與成本報告)。

## 1.269

AMD64 可以證明有限浮點數的平方非負與同值相減得零，並保留捨入誤差來收緊內插及位移量的範圍。[誤差契約範例](examples/float_bounds.cl)同時指定唯一答案和容差。新增 3 個嚴格實作，豁免程序維持 200 個。詳見[審查紀錄](AUDIT.md#1269-amd64-浮點關係與誤差界)。

## 1.268

Windows 與 Linux AMD64 新增 `[n] var data[heap n]: 0..9 = 0;`，支援長度上限 1,048,576 格的區域陣列。切片借用、迴圈更新及釋放均納入檢查。C 參考版、直譯器及 Mac 尚未支援此語法。

AMD64 原生編譯器增加有限的 binary64 數值、浮點事件與向量敘述。程式圖用帶引號的十進位文字儲存浮點常數。動態索引依序求值，常數索引在符合相依條件時可使用成對的 SSE2 運算。

修正極小浮點值被當成整數切片寬度、列舉值或輸入狀態的問題。向量指派會核對兩側寬度，超過整數上限的常數索引回報 `index-range`。合法的超長浮點常數可經程式圖還原。

AMD64 自舉專案有 691 個嚴格實作和 200 個豁免程序。合併堆積陣列與浮點功能後移除兩個豁免，相較於 1.267 淨增 24 個。詳見[審查紀錄](AUDIT.md#1268-amd64-浮點型別與切片寬度)。

## 1.267

AMD64 讓指令、資料和重定位共用同一個位元組寫入程序，並驗證單一位元組、32 位元數值和十六進位輸入的編碼。移除三個豁免程序，剩餘 176 個。現有 663 個嚴格實作，緩衝區維持 306 個。詳見[審查紀錄](AUDIT.md#1267-amd64-位元組寫入)。

## 1.266

Windows 和 Linux AMD64 支援巢狀記錄。可以把送貨單內的包裹及貨架分別傳給既有程序。依賴、更新與查詢使用完整欄位名。記錄基準保留每一層型別，避免同形資料誤用。見[送貨單範例](examples/shipment.cl)。

嚴格實作由 656 增至 661 個。豁免程序仍為 179 個，緩衝區仍為 306 個。既有豁免內的敘述增加 88 條。詳見[審查紀錄](AUDIT.md#1266-amd64-巢狀記錄)。

## 1.265

AMD64 自舉來源的完整符號推導減少 44,618 步，約 4.95%。編譯器用 `match` 檢查命令列選項並選取診斷文字。Windows 匯入表會主動寫入兩列的全部位元組，原有內容也會被正確覆寫。

現有 656 個嚴格實作、179 個豁免程序和 306 個緩衝區。豁免內的敘述、運算式與依賴數均未增加。詳見[審查紀錄](AUDIT.md#1265-amd64-自舉驗證成本)。

## 1.264

Windows 和 Linux AMD64 的事件宣告可引用記錄欄位。[入場計數器](examples/admission.clproj)用 `input.line`、`input.status` 接收每筆輸入，以 `state.count` 和 `state.capacity` 維持人數上限。編譯器也會拒絕用 `--events` 把記錄的一部分當作啟動引數。

自舉編譯器新增整數讀入指令、跳脫字元及診斷訊息的契約。移除一個豁免程序，豁免內減少 40 條敘述。現有 655 個嚴格實作、179 個豁免程序和 306 個緩衝區。兩平台均可逐位元組重建 1.263。詳見[審查紀錄](AUDIT.md#1264-amd64-事件欄位與記錄邊界)。

## 1.263

Windows 和 Linux AMD64 可在專案清單宣告具名記錄。函數以 `item:Parcel` 接收記錄，以 `Parcel{item}` 跨函數傳遞。編譯器對每個欄位分別檢查型別、依賴與寫回。`records` 和 `--require-records` 可核對欄位名稱與次序。詳見[收貨範例](examples/parcel.clproj)。

原始碼合計已超過 1 MiB。若使用 1.248 種子，請先[重建 1.262 再升級](bootstrap/SELF.md)。自舉編譯器有 644 個嚴格實作、180 個豁免程序及 306 個緩衝區，既有豁免增加 184 條敘述。詳見[審查紀錄](AUDIT.md#1263-amd64-具名記錄參數)。

## 1.262

Windows 和 Linux AMD64 自舉編譯器為 69 組相對指令加入編碼契約。寫入前會檢查指令及四位元組位移的空間，拒絕未知或重複命中的指令名稱。兩平台均能逐位元組重建 1.261。

移除三個豁免程序，豁免內減少 62 條敘述。現有 626 個嚴格實作、180 個豁免程序和 305 個緩衝區。指令選用、實際寫入與連結仍有部分豁免。詳見[審查紀錄](AUDIT.md#1262-amd64-相對指令編碼與容量檢查)。

## 1.261

AMD64 專案可在契約及運算式使用 `Phase.Running` 這類具名列舉常數。常數保留型別和編號。替換成編號相同的其他列舉，仍須通過單位檢查。完整專案的 `context --links` 會以 `enumConstants` 標出名稱及節點編號。[工作看板](examples/task_board.clproj)示範跨模組呼叫、具名索引及寫回。

增量建置會重新核對名稱和型別。已證明的數值語義相同時可沿用證明及機器碼。自舉編譯器現有 621 個嚴格實作、183 個豁免程序及 305 個緩衝區。既有豁免增加 58 條敘述。詳見[審查紀錄](AUDIT.md#1261-amd64-具名列舉常數)。

## 1.260

**1.259 AMD64 增量建置修正。** 同一編譯程序內將含字串的 `match` 換成等價的 `proc` 或展開的程式圖，或反方向改寫時，兩份程式可以使用同一份證明，字串位置卻可能不同。舊版重用機器碼時可能報 `invalid cached resource`，也可能建置成功卻回傳錯誤字串。已在 1.259 重現應回傳 `B` 卻回傳 `Z` 的情形。若可能受影響，請升級、重啟增量程序並從原始碼重新建置相關產物。新版會重編切換寫法的函數，保留可重用的證明。

AMD64 專案清單新增 `enum`。可在 `match` 使用名稱、限定名稱和連續名稱區間。漏列時會指出下一個應處理的名稱。[階段切換範例](examples/phase.clproj)用 `enums` 固定成員順序，也可用 `--require-enums` 核對。名稱只在編譯時解析，契約和命令列保留數值表示。

嚴格實作增至 614 個，豁免程序維持 183 個。既有豁免增加 77 條敘述及兩個全域緩衝區。詳見[審查紀錄](AUDIT.md#1260-amd64-具名列舉與增量字串修正)。

## 1.259

AMD64 原生編譯器支援 `match` 實作。單值及含兩端的整數區間必須完整覆蓋所選形參，且不可重疊。[輸入結果範例](examples/input_result.cl)明列全部六種狀態。漏列時，診斷會指出位置、選擇的參數及下一個應處理的值。

執行時依平衡比較樹分派。每個分支的值域斷言保留在匯出的來源及程式圖中，支援分模組和增量建置。自舉編譯器有 609 個嚴格實作、183 個豁免程序，既有豁免內增加 66 條敘述。詳見[審查範圍](AUDIT.md#1259-amd64-完整整數分支)。

## 1.258

AMD64 編譯器將 Windows 匯入表的位置、名稱、兩張表的同步寫入及六位元組呼叫位移移入受驗證程式。移除 1 個可變緩衝區。嚴格實作增至 601 個，豁免程序仍有 183 個，其中減少 28 條敘述。Windows 與 Linux 都可自舉及交叉產生相同的 AMD64 成品。詳見[審查範圍](AUDIT.md#1258-amd64-匯入表與呼叫位移)。

## 1.257

Windows 和 Linux AMD64 的事件專案可用 `events summarize(line, status)` 接收完整行、正常結束、不完整行、非法內容、行長超限及讀取失敗。最後兩個參數須為 `string` 和 `0..5 @InputStatus`。最後一次呼叫可檢查已收到的前綴，失敗仍以狀態 2 退出。[逐行統計](examples/line_summary.clproj)示範如何避免把殘行算入總數。原有單參數宣告及單檔 `--events` 保持原來行為。

事件基準包含狀態欄和六種結果，變更輸入模式會重驗處理函數。自舉編譯器增至 596 個嚴格實作。移除一個豁免程序，餘 183 個，豁免內淨增 23 條敘述。[驗收及證明範圍](AUDIT.md#1257-amd64-事件輸入結果)區分已證明的編碼與仍須驗收的原生讀寫行為。

## 1.256

Windows 和 Linux AMD64 的 `clself context` 現在能直接查詢函數、緩衝區和變數。用 `--locals` 看宣告與讀寫位置，用 `--links` 看運算式、呼叫及形參對應。模組選取和各項專案基準會先核對。查詢沿用原始檔位置，無須先匯出專案圖。

自舉專案有 590 個嚴格實作。為共用開發前端的查詢實作，AMD64 自舉納入 10 個既有豁免程序，從 174 個增至 184 個。自舉豁免內增加 360 條敘述，兩份前端合計未新增豁免程序名稱。詳見[查詢驗收與範圍](AUDIT.md#1256-amd64-原生依賴查詢)。

## 1.255

Windows 和 Linux AMD64 的暫存器指令、入棧與出棧、布林值轉換及區域變數存取改由契約檢查。條件跳躍、相對定址和立即數的編碼也加入驗證，涵蓋 64 位元有號整數的兩端。

嚴格實作增至 575 個。五個編碼程序移出豁免，新增一個共用寫入迴圈的豁免，總數從 178 降至 174。豁免內少 22 條敘述，多 22 個運算式和 24 個依賴位置。詳見[指令編碼驗收](AUDIT.md#1255-amd64-指令編碼)。

## 1.254

Windows 和 Linux AMD64 的增量編譯可以重用含字串常值、字串操作和區域陣列的機器碼。前一個模組改變字串或配置大小時，未改動的呼叫者可重用原有片段，連結時依當輪配置更新位址。兩個映像區都能快取。快取仍使用固定的 8 MiB 記憶體保存機器碼，不寫入磁碟。

自舉第二輪重用的機器碼片段從 457 增至 534，嚴格實作從 557 增至 565。豁免程序維持 178 個，豁免內少 1 條敘述、多 53 個運算式及 31 個依賴位置。詳見[快取驗收與證明範圍](AUDIT.md#1254-amd64-字串與區域儲存快取)。

## 1.253

Windows 和 Linux AMD64 的 `clself` 可讀取 2 MiB 的程式圖或單一來源。專案每輪選取的來源合計也提高至 2 MiB。新自舉編譯器分時使用既有的讀寫空間，兩平台各減少 1,048,520 位元組的零初始化區。從 1.248 至 1.252 的種子升級時，需重建兩代才取得新的讀取能力。

自舉專案有 557 個嚴格實作、178 個豁免程序，豁免內增加 11 條敘述。詳見[容量與升級驗收](AUDIT.md#1253-amd64-輸入容量與行號)。

## 1.252

Windows 和 Linux AMD64 專案可用 `events` 宣告入口、標準輸入與輸出，以及狀態不變式的直接依賴。編譯器檢查每條正常回傳路徑，包含轉交其他模組寫回的路徑。初始狀態只需在讀取第一筆資料前檢查一次。`clself events` 匯出契約和依賴，`--require-events` 比對已審查的基準。單獨指定 `--events` 仍逐筆檢查前置條件。

自舉專案有 554 個嚴格實作，豁免維持 178 個程序，豁免內增加 76 條敘述。詳見[證明範圍與驗收](AUDIT.md#1252-amd64-事件狀態歸納)。

## 1.251

Windows 和 Linux AMD64 的一般及分模組建置共用名稱綁定和證明排程。每個函數先核對直接依賴及模組權限，完成檢查或有效的快取重用後才登記位置。移除暫時改寫函數總數和搬移排程的步驟。兩種模式對後列模組的私有函數都會優先回報 `private-function`。

自舉專案由 544 增至 550 個嚴格實作。豁免程序從 179 降至 178 個，豁免內減少 84 條敘述、286 個運算式及 255 個依賴欄位。詳見[驗收與證明範圍](AUDIT.md#1251-amd64-共用證明排程)。

## 1.250

Windows 和 Linux AMD64 新增 [`--separate`](README.md#逐個模組編譯)。相依模組可輪流使用同一份運算式空間，在記憶體內連結成一個執行檔。保留增量驗證、增量產碼、模組權限和三種審查基準。一般建置方式不變。

自舉專案增至 544 個嚴格實作。命令列說明改用嚴格契約，新增的模組編譯流程仍有豁免。豁免程序維持 179 個，豁免內合計增加 195 條敘述。詳見[驗收與證明範圍](AUDIT.md#1250-amd64-逐模組編譯)。

## 1.249

Windows 和 Linux AMD64 可[按模組建置](README.md#按模組驗證與建置)。`project modules` 強制嚴格驗證，`--module` 只讀取指定模組和必要的來源。`modules` 輸出可審查的公開清單，`--require-modules` 能固定這份清單。跨模組存取在每輪建置都要重新核對。增加九個嚴格實作，豁免程序維持 179 個，豁免內增加 165 條敘述。詳見[驗收與證明範圍](AUDIT.md#1249-amd64-模組選取與公開範圍)。

AMD64 自舉來源已超過舊種子的容量。從 1.244.1 升級時請先使用 1.248 的來源重建，再使用新種子編譯本版。

## 1.248

Windows 和 Linux AMD64 現在能編譯含 131,071 個運算式的專案。原始碼與程式圖使用相同的容量限制。更新索引、分支重播、前置條件、依賴查詢及直譯器的契約，豁免數量及其規模不變。編譯器多保留 8.5 MiB 零初始化空間，發行執行檔大小不變。[審查紀錄](AUDIT.md#1248-amd64-運算式容量)包含邊界、自舉及增量建置結果。

## 1.247

Windows 和 Linux AMD64 支援 [`--events` 持續處理事件](README.md#持續處理事件)。程式每收到一行輸入就呼叫一次受檢函數，保留明列的陣列更新，並在下一次呼叫前重新檢查前置條件。新增[工作確認範例](examples/delivery.cl)及[通用語言設計方向](DESIGN.md)。編譯器增加一項嚴格契約，豁免程序仍為 179 個，豁免範圍內增加 56 條敘述。[審查紀錄](AUDIT.md#1247-amd64-事件處理)列出證明邊界與驗收結果。

## 1.246

Windows 與 Linux AMD64 的[符號和重定位](AUDIT.md#1246-amd64-符號與重定位)增加九項嚴格契約。標籤分配、符號繫結及重定位記錄三個程序移除豁免，剩 179 個。AMD64 自舉不再載入 19 個只供直譯器及追蹤使用的實作。完整前端和嚴格核心仍保留這些功能。舊專案仍可重建，部分內部無效參數會改由契約檢查回報。

## 1.245.1

Windows 及 Linux AMD64 的 `clself build --incremental` 可在記憶體重用[受檢函數的機器碼](AUDIT.md#12451-amd64-函數級增量編譯)。直接呼叫會依新位置重新連結。自舉共 687 個可達函數，未修改時可重用 423 個。新增一項儲存位置契約，豁免程序仍為 182 個。從先前種子升級時請連續自舉兩次。

## 1.245

[Apple Silicon 原生自舉](AUDIT.md#1245-apple-silicon-建置流程)。Mac 上的 `clself` 直接以 Codelang 產生 ARM64 指令、連結 Mach-O 並寫入 SHA-256 ad hoc 簽章。支援 `--incremental` 與 `--self`，建置無須 Apple Clang 或外部簽章工具。[驗收](AUDIT.md#1245-macos-arm64-自舉驗收)

Mac 套件內的摘要清單可直接驗證解壓後的 `clself`。統一 `matchFile` 的錯誤優先順序，拒絕不支援的布林條件碼。選用的 CMake 參考測試沿用指定的 macOS SDK，修復五項未能正確修改待驗證實作的反例測試。字串範例的 `welcome("")` 現在回傳 `Guest`。測試保留原有 UTF-8 位元組案例。

## 1.244

**1.244.2**　[恢復舊版自舉相容性](AUDIT.md#12442-自舉介面相容性)。修正 1.244.1 把增量驗證欄位當成所有編譯器必要條件的問題。舊專案可重建出與原版相同的 Windows 和 Linux 種子，選用增量介面的專案仍須提供完整欄位。

**1.244.1**　[自舉版增量驗證](AUDIT.md#12441-自舉版增量驗證)。Windows 和 Linux AMD64 的 `clself check` 和 `clself build` 可在同一程序重用上一輪成功的證明。修復嚴格核心來源清單遺漏三個格式化模組的問題。每輪建置仍會產碼和連結。從 1.244 種子升級時請連續自舉兩次，第二代才有新的執行期。

[由 Codelang 建置整個原生編譯器](AUDIT.md#1244-全程由-codelang-建置)。從單一種子直接驗證、組譯、連結和重建 Windows 及 Linux AMD64 執行檔。自舉新增逐程序豁免基準，兩平台三代及交叉產物一致。[驗收](AUDIT.md#1244-自舉及跨平台驗收)

## 1.243

[獨立原生建置工具](AUDIT.md#1243-獨立原生建置工具)。用原生 clbuild 從文字種子建立 Windows 和 Linux 的 AMD64 前端，日常建置與自舉不依賴 Python 或 GCC。[驗收](AUDIT.md#1243-無外部工具的自舉驗收)

## 1.242

[原生執行檔標頭與對齊](AUDIT.md#1242-原生執行檔標頭與對齊)。以 16 個嚴格程序指定 PE32+ 與 ELF64 標頭、區段及對齊規則，保留兩個平台的原有輸出。[驗收](AUDIT.md#1242-標頭與區段配置驗收)

## 1.241

[從文字程式圖啟動編譯器](AUDIT.md#1241-從文字程式圖啟動編譯器)。由固定摘要的文字程式圖啟動 AMD64 編譯器，首次建置無須現成 clc 或 C 工具鏈。[驗收](AUDIT.md#1241-文字種子與首次建置驗收)

## 1.240

[原生編譯器自舉](AUDIT.md#1240-原生編譯器自舉)。以原生程序後端直接重建 Windows 和 Linux 的 AMD64 編譯器，保留逐項豁免上限。[驗收](AUDIT.md#1240-原生自舉與程序驗收)

## 1.239

[原生編碼欄位自舉](AUDIT.md#1239-原生編碼欄位自舉)。由四個獨立的嚴格契約函數產生 AMD64 暫存器與條件碼欄位，使用產物重建同一張表。[驗收](AUDIT.md#1239-編碼表自舉與反解驗收)

## 1.238

[原生函數增量編譯](AUDIT.md#1238-原生函數增量編譯)。讓 Windows 與 Linux 的 AMD64 產碼按函數重用，完全命中時跳過重新連結。[驗收](AUDIT.md#1238-原生重定位與快取驗收)

## 1.237

[AMD64 直接產碼](AUDIT.md#1237-amd64-直接產碼)。以驗證後的程式圖直接產生 Windows 和 Linux 的 AMD64 執行檔，自舉時需明列 `--cc gcc`。[驗收](AUDIT.md#1237-雙平台原生執行驗收)

## 1.236

[常數平方與區間推導](AUDIT.md#1236-常數平方與區間推導)。推導常數平方根與零的唯一性，合併區間證明中的重複算式，縮小 C 本體的快取鍵。[驗收](AUDIT.md#1236-平方推導與快取驗收)

## 1.235

[整數雙位輸出與直接比較](AUDIT.md#1235-整數雙位輸出與直接比較)。整數每次輸出兩位，縮小堆疊及五個豁免程序，保留直接相等判定。[驗收](AUDIT.md#1235-整數堆疊與比較驗收)

## 1.234

[整數證明及契約排序](AUDIT.md#1234-整數證明及契約排序)。簡化整數和格式化證明，契約排序暫存減半，同一命令重用排序結果。[驗收](AUDIT.md#1234-格式化與契約排序驗收)

## 1.233

[十進位輸出與係數檢查](AUDIT.md#1233-十進位輸出與係數檢查)。整數輸出改由嚴格契約涵蓋全部十進位數字，移除 `showNumber` 豁免，加減法共用係數檢查。[驗收](AUDIT.md#1233-整數輸出與自舉驗收)

## 1.232

[乘積、切片與寫入權限](AUDIT.md#1232-乘積、切片與寫入權限)。從固定因子反推整數範圍，在運算紀錄滿載時驗證切片，更換編譯器可沿用相同的原生物件。[驗收](AUDIT.md#1232-運算與快取驗收)

## 1.231

[整數運算與試算](AUDIT.md#1231-整數運算與試算)。試算與直譯共用受契約約束的整數運算，區間座標和參數列共用已驗證的配置規則，豁免少 10 條敘述。[驗收](AUDIT.md#1231-整數與座標驗收)

## 1.230

[契約讀取與形參輸出](AUDIT.md#1230-契約讀取與形參輸出)。共用契約讀取與 C 形參走訪，將關係圖節點的角色和候選值比對納入嚴格契約，豁免少 35 條敘述。[驗收](AUDIT.md#1230-契約與形參驗收)

## 1.229

[十進位與單位因子的契約](AUDIT.md#1229-十進位與單位因子的契約)。以整數運算表示十進位數位長度，簡化單位因子的前置條件，嚴格核心少 74,957 步。[驗收](AUDIT.md#1229-十進位與單位因子驗收)

## 1.228

[程序讀取與引數輸出](AUDIT.md#1228-程序讀取與引數輸出)。共用文字和程式圖的區塊解析，合併引數走訪，移除 `readProof`、`emitGuards`，豁免減少 58 條敘述。[驗收](AUDIT.md#1228-程序讀取與引數驗收)

## 1.227

[共用方程式計算](AUDIT.md#1227-共用方程式計算)。合併方程式消元，移除 `pinEquations`，豁免減少 60 條敘述。[驗收](AUDIT.md#1227-方程式與座標驗收)

## 1.226

[字串運算子判定](AUDIT.md#1226-字串運算子判定)。由 `StringRule` 直接判斷字串運算子及輸出標記，豁免減少 37 個運算式節點。[驗收](AUDIT.md#1226-字串運算子驗收)

## 1.225

[名稱與陣列引數的綁定](AUDIT.md#1225-名稱與陣列引數的綁定)。共用運算式與引數的綁定流程，移除 `bind`，豁免減少 22 條敘述。[驗收](AUDIT.md#1225-名稱與陣列綁定驗收)

## 1.224

[可寫參數的輸出](AUDIT.md#1224-可寫參數的輸出)。共用可寫參數的 C 布局和輸出契約，兩個豁免程序減少 19 條敘述。[驗收](AUDIT.md#1224-可寫參數輸出驗收)

## 1.223

[界限與順序判斷](AUDIT.md#1223-界限與順序判斷)。以符號和平方差簡化七項嚴格判斷，驗證減少 15,546 步及 113 條路徑。[驗收](AUDIT.md#1223-界限與順序驗收)

## 1.222

[直接回傳的證明條件](AUDIT.md#1222-直接回傳的證明條件)。把直接回傳的證明條件移入兩份嚴格契約，`checkBox` 減少 2 條豁免敘述。[驗收](AUDIT.md#1222-直接回傳驗收)

## 1.221

[共用解析與更新目標](AUDIT.md#1221-共用解析與更新目標)。原始碼和依賴圖共用實作解析，移除 `readUpdate`，用嚴格契約查找寫入目標，豁免減少 22 條敘述。[驗收](AUDIT.md#1221-共用解析驗收)

## 1.220

[區間加減的溢位方向](AUDIT.md#1220-區間加減的溢位方向)。簡化區間加減的端點與溢位方向判定，嚴格核心減少 5,230 步及 55 條路徑。[驗收](AUDIT.md#1220-區間加減驗收)

## 1.219

[依賴清單與直接效果](AUDIT.md#1219-依賴清單與直接效果)。依賴清單共用一次走訪，移除 `showEdges`，豁免減少 16 條敘述。[驗收](AUDIT.md#1219-依賴清單驗收)

## 1.218

[參數布局與快取鍵](AUDIT.md#1218-參數布局與快取鍵)。將參數型別、可寫標記和寬度交給 `LayoutKey` 驗證，兩個豁免程序合計減少 7 條敘述。[驗收](AUDIT.md#1218-參數布局驗收)

## 1.217

[十進位前綴判定](AUDIT.md#1217-十進位前綴判定)。十進位前綴改用商判定，執行時維持整數比較，嚴格核心減少 9,668 步。[驗收](AUDIT.md#1217-十進位前綴驗收)

## 1.216

[整合區域依賴紀錄](AUDIT.md#1216-整合區域依賴紀錄)。共用契約與程式本體的依賴紀錄流程，移除 `traceContract`，豁免減少 21 條敘述。[驗收](AUDIT.md#1216-區域依賴紀錄驗收)

## 1.215

[共用引數檢查](AUDIT.md#1215-共用引數檢查)。四種入口共用引數檢查，移除 `emitInput`，豁免減少 47 條敘述。[驗收](AUDIT.md#1215-共用引數驗收)

## 1.214

[索引與區間判定](AUDIT.md#1214-索引與區間判定)。合併索引、區間重疊和餘項符號的重複判定，嚴格核心減少 37,977 步。[驗收](AUDIT.md#1214-索引與區間驗收)

## 1.213

[字串與常值的相容性](AUDIT.md#1213-字串與常值的相容性)。字串判斷先於常值單位轉換，`unitPair` 減少三條豁免敘述。[驗收](AUDIT.md#1213-型別配對驗收)

## 1.212

[命令選擇與快取提交](AUDIT.md#1212-命令選擇與快取提交)。`commandMode` 一次判定命令和格式，合併成功出口並移除 `complete`。[驗收](AUDIT.md#1212-命令選擇驗收)

## 1.211

[共用入口輸出](AUDIT.md#1211-共用入口輸出)。獨立程式與模組共用入口輸出，移除 `emitPure`，豁免減少 103 條敘述。[驗收](AUDIT.md#1211-入口輸出驗收)

## 1.210

[比較規則的等價化簡](AUDIT.md#1210-比較規則的等價化簡)。嚴格核心驗證減少 20,380 步，豁免清單不變。[驗收](AUDIT.md#1210-比較規則驗收)

## 1.209

[程序與緩衝區的讀取](AUDIT.md#1209-程序與緩衝區的讀取)。合併兩種輸入的參數登記，移除 `readBuffer`，內建名稱衝突指向宣告位置。[驗收](AUDIT.md#1209-程序讀取驗收)

## 1.208

[節點比對契約](AUDIT.md#1208-結構比對的適用條件)直接排除函數呼叫和超過三個運算元的節點。嚴格定義維持 503 個，153 個豁免程序合計少了 6 個運算式。證明步數上限不變。[驗收](AUDIT.md#1208-結構比對驗收) · [驗證成本與增量編譯](AUDIT.md#1208-結構比對與增量編譯)

## 1.207

[有號整數除法](AUDIT.md#1207-有號除法的界限)在編譯期直接選取上下界的兩個端點，移除一般區間除法對共用暫存區的讀寫。嚴格驗證定義增至 503 個，剩餘 153 個豁免程序。未增加任何豁免上限。[驗收](AUDIT.md#1207-除法驗收) · [增量編譯](AUDIT.md#1207-除法與增量編譯)

## 1.206

[統一報告和契約的輸出流程](AUDIT.md#1206-輸出共用的走訪與契約)，移除 `effects`、`showUpdate` 兩個豁免程序。嚴格驗證定義共 502 個，剩餘 153 個豁免程序，豁免敘述減少 72 條。[驗收](AUDIT.md#1206-輸出驗收) · [增量編譯](AUDIT.md#1206-輸出與增量編譯)

## 1.205

[算式綁定](AUDIT.md#1205-算式綁定的分類)以嚴格契約驗證字面值範圍、算式分類、比較順序需求和字串登記。嚴格驗證定義增至 492 個，155 個豁免程序合計少了 5 條敘述和 54 個運算式節點。[驗收](AUDIT.md#1205-算式綁定驗收) · [增量編譯](AUDIT.md#1205-綁定與增量編譯)

## 1.204

[手寫 C 參考證明器](AUDIT.md#1204-參考證明器的局部規則)新增契約代入、符號求值、合法輸入、分支重播和分割的局部檢查。參考編譯器的明列豁免從 5 降到 0。原生稽核不再接受清單授予的 C 豁免。自舉編譯器維持 491 個嚴格驗證定義和 155 個豁免程序。[驗收與限制](AUDIT.md#1204-參考證明器驗收)

## 1.203

[手寫 C 參考編譯器](AUDIT.md#1203-參考編譯器的輸出和入口)修正深層算式輸出後讀不回來的問題。原始碼剖析深度對齊自舉版，算式樹高度仍為 64。合併原始碼與 C 的算式輸出，新增九項局部檢查，剩餘豁免由 15 降至 5。關閉輸入檔失敗時停止處理。自舉編譯器未改動。[驗收](AUDIT.md#1203-輸出和入口驗收)

## 1.202

[手寫 C 參考編譯器](AUDIT.md#1202-參考編譯器的剖析規則)移除最後六個剖析豁免，總豁免由 21 降至 15。同步程式圖的前置註解、空白、負號與前導零規則，修正重複稽核時的宣告累積。自舉編譯器維持 491 個嚴格驗證定義和 155 個豁免程序。[驗收](AUDIT.md#1202-剖析規則驗收)

## 1.201

[字串常值輸出](AUDIT.md#1201-字串常值的串流輸出)改由嚴格契約決定原文切片、三位八進位跳脫和結尾引號，直接寫出時不再將中間片段存入字串表。移除 `emitBytes`，自舉豁免由 156 降至 155，未驗證的敘述少了 22 條。嚴格實作增至 491 個。語法與快取格式維持不變。[驗收](AUDIT.md#1201-字串輸出驗收) · [增量編譯](AUDIT.md#1201-字串輸出與增量編譯)

## 1.200

[手寫 C 參考編譯器](AUDIT.md#1200-參考編譯器的依賴排序與求值)移除 `bind_expr`、`visit`、`order_fn`、`resolve`、`lookup`、`eval` 六項豁免。局部檢查增至 42 個函數，剩餘豁免由 27 降至 21。自舉編譯器、語法和快取格式不變。[驗收](AUDIT.md#1200-依賴排序與求值驗收)

## 1.199

[區間驗證](AUDIT.md#1199-整數倍數與前提方向)將首個非零係數的倍數方向和兩個前提的權重順序納入嚴格契約。合併兩個端點輔助程序後，核心驗證少用 14,990 步。自舉豁免仍為 156 個，`inRange` 少了 4 條豁免敘述。沒有新增語法或緩衝區。[驗收](AUDIT.md#1199-區間驗證的驗收) · [增量編譯](AUDIT.md#1199-區間驗證與增量編譯)

## 1.198

[手寫 C 參考編譯器](AUDIT.md#1198-參考編譯器的讀檔與詞元)移除 `parse`、`next`、`ident`、`list` 及 `operator_name` 五項豁免。受局部檢查的函數增至 36 個，豁免降至 27 個。六項既有檢查的讀詞前提明列檔尾可停在原位。自舉編譯器、語言規則和快取格式維持不變。[驗收](AUDIT.md#1198-讀檔與詞元驗收)

## 1.197

將[單位因子的掃描與插入](AUDIT.md#1197-單位因子的排序與相消)移入嚴格驗證，移除 `factor`。正負次方相消時，搬移名稱會同時保留其對應的次方。自舉編譯器從 157 個豁免程序降至 156 個，豁免敘述少了 24 條。[驗收](AUDIT.md#1197-單位因子驗收) · [增量編譯](AUDIT.md#1197-單位因子與增量編譯)

## 1.196

[分支合流](AUDIT.md#1196-分支合流的位置)的兩個既有契約現在同時保證每次前進一格，且不超過可見範圍。兩條繼續執行的路徑若留下不同的陣列權限，契約保證回報的名稱位置屬於當前函數與變數。豁免程序維持 157 個，豁免敘述減少 2 條。[驗收](AUDIT.md#1196-分支合流驗收) · [增量編譯](AUDIT.md#1196-分支合流與增量編譯)

## 1.195

將 [`transition` 的目標選擇與權限變更](AUDIT.md#1195-區域變數的目標和權限)移入嚴格驗證。自舉編譯器從 158 個豁免程序減至 157 個，豁免敘述少了 29 條。呼叫端仍檢查每條必要依賴，完成後才建立權限錯誤訊息。[驗收](AUDIT.md#1195-區域變數驗收) · [增量編譯](AUDIT.md#1195-區域變數與增量編譯)

## 1.194

手寫 C 參考編譯器新增[讀取符號、十進位整數和區間端點的局部檢查](AUDIT.md#1194-參考編譯器的整數與區間)。解除 `take`、`need`、`field`、`number`、`bounds` 和 `graph_range` 六項豁免。受檢函數增至 31 個，豁免降至 32 個。自舉編譯器、語言規則與快取格式維持不變。

## 1.193

編譯器產生 C 字串常值時，現在由[兩個嚴格契約](compiler/format.cl)決定哪些位元組須跳脫，並計算跳脫碼的三位數字與補零前綴。輸出程序 `emitBytes` 仍有豁免，敘述從 19 條減至 17 條。自舉編譯器有 482 個嚴格實作和 158 個豁免程序。[驗證範圍](AUDIT.md#1193-c-字串常值的跳脫碼) · [增量編譯](AUDIT.md#1193-字串跳脫與增量編譯)

## 1.192

手寫 C 交叉比對器為[名稱查找、槽位和依賴登記](AUDIT.md#1192-手寫-c-的名稱查找與依賴檢查)加入局部檢查，移除 `same`、`find_fn`、`slot_name`、`require_edge` 和 `exact` 的豁免。受檢函數增至 25 個，豁免從 43 個降至 38 個。

自舉編譯器維持 481 個嚴格實作和 158 個豁免程序。語法、編譯器實作與快取格式均未改動。

## 1.191

自舉驗證器的[運算式比對](AUDIT.md#1191-運算式比對的左右邊界)增加了兩側游標的範圍保證。每次比對後，剩餘列數必須能放進左右兩側的表格。未使用的子節點位置不影響結果，失配後不會恢復成功。

嚴格實作維持 481 個，豁免程序維持 158 個。豁免範圍減少 2 條敘述、1 個運算式和 2 個依賴位置。語法、執行期及快取格式不變。

## 1.190

自舉編譯器共用[迴圈入口的比較](AUDIT.md#1190-迴圈入口的比較)與一般運算式的求值流程，移除 `emptyLoop`。字串排序仍按原條件求值，逐次驗證寫回的迴圈仍以 16 次為上限。

嚴格驗證的實作維持 481 個，豁免程序從 159 降至 158 個，少了 13 條敘述、71 個運算式與 61 個依賴位置。語法、執行期和快取格式不變。

## 1.189

自舉編譯器共用[詞元讀取入口](AUDIT.md#1189-詞元讀取與失敗位置)，移除 `take` 豁免。名稱檢查出錯時，契約保證游標與當前詞元保持原值。空字串、語法比對失敗和檔案尾端沿用原有行為。

嚴格實作從 480 增至 481 個，豁免程序從 160 降至 159 個。豁免範圍減少 11 條敘述、20 個運算式與 37 個依賴位置。語法、執行期及快取格式不變。

## 1.188

自舉編譯器的原始碼和程式圖共用[子節點寫入](AUDIT.md#1188-自舉解析器的子節點寫入)。新增兩個嚴格契約，移除 `append` 豁免。嚴格實作從 478 增至 480 個，豁免程序從 161 降至 160 個。豁免範圍少了 16 條敘述、45 個運算式和 47 個依賴位置。

子樹高度超限時，寫入契約保證父節點和連接位置保持原值。語法、執行期及快取格式維持原樣。

## 1.187

手寫 C 交叉比對器的運算式配置和子節點寫入通過[局部規則](AUDIT.md#1187-手寫-c-的運算式配置與子節點寫入)，豁免從 45 降至 43 個。自舉編譯器仍有 161 個豁免程序。語法、編譯器本體及執行期均未變更。

## 1.186

手寫 C 交叉比對器的變數引用搜尋、算式結構比對和回傳定義判定通過[局部規則](AUDIT.md#1186-手寫-c-的算式結構與回傳定義)，豁免從 48 降至 45 個。自舉編譯器仍有 478 個嚴格實作和 161 個豁免程序。語法、執行期與編譯器本體都未變更。

## 1.185

索引查找現在用三個嚴格契約驗證每次選取的配對、短路順序和位移扣費，移除 `distinctIndices` 豁免。每次只檢查當前一筆的兩個列號，查找仍從最新記錄開始。

自舉編譯器的嚴格實作從 475 增至 478 個，豁免程序從 162 降至 161 個。豁免部分共減少 13 條敘述、40 個運算式節點和 36 個依賴位置。語法、執行期及增量快取格式維持原樣。

## 1.184

手寫 C 交叉比對器的範圍檢查、比較判定與分支推進通過[局部規則](AUDIT.md#1184-手寫-c-的範圍比較與下一個分支)，豁免由 51 降至 48 個。自舉編譯器仍有 475 個嚴格實作和 162 個豁免程序。語法、執行期、快取與 C 種子保持不變。

## 1.183

手寫 C 交叉比對器的 `add` 與 `multiply` 通過區間和仿射係數檢查，未證明函數從 53 降至 51 個。檢查涵蓋負乘數、四個端點乘積與比較所需的完整差值。各項輸入前提見 [AUDIT.md](AUDIT.md#1183-手寫-c-的加減與乘積)。

自舉編譯器維持 475 個嚴格實作和 162 個豁免程序。語法、執行期與增量快取格式均未改動。

## 1.182

產生 C 定義時，完整建置和增量建置共用 `showC`，移除 `emitDefinition` 豁免。五個契約涵蓋函數開頭、形參、區域綁定、暫存與常值陣列。語法、程式圖與快取格式維持原樣。

嚴格實作由 470 增至 475 個，豁免程序由 163 降至 162 個。豁免本體減少 30 條敘述、44 個運算式節點與 55 個依賴位置。沿用上一版快取可重用全部 470 份證明。

## 1.181

早期手寫 C 交叉比對器的豁免從 63 個降至 53 個。原生稽核直接檢查 10 個函數的 C 語法樹，包括符號、區間交集、乘法的係數上限及正負方向的仿射投影。每個依賴呼叫端的前提都列在原生依賴圖。

自舉編譯器仍有 470 個嚴格實作、163 個豁免程序。沒有修改語法、執行期、C 啟動版或快取格式。

## 1.180

簡化證明器中七個已有明確等式契約的程序。驗證整個嚴格核心從 700,960 步降至 686,585 步，減少約 2.05%。編譯器少了 62 條敘述、5 個運算式和 117 個依賴位置。單一增量快取減少 560 位元組。

470 個嚴格實作的契約保持原樣。163 個豁免程序的本體與上限均未變更。

## 1.179

參數和區域變數共用陣列宣告解析，移除 `readView` 豁免。新增的契約涵蓋參數位置、陣列所屬宣告、型別字詞判定，以及長度和累計容量的更新。陣列過大時，編譯器會保留原來的長度和容量。原始碼和程式圖格式都不變。

嚴格驗證實作由 466 增至 470 個，豁免由 164 降至 163 個。豁免部分少了 20 條敘述、57 個運算式節點和 58 個依賴位置。沿用 1.178 快取時，466 份舊證明都能重用。

## 1.178

證明器共用等式判定，區間推導的正負兩次投影共用運算。入口檢查與執行器按相同規則決定下一個要讀的子運算式。沒有新增語法或豁免。

嚴格驗證實作維持 466 個，豁免仍為 164 個。四個豁免程序合計減少 4 條敘述、44 個運算式節點、17 個依賴位置。以 1.177 快取編譯本版只重驗 1 份證明、重編 5 個本體。

## 1.177

成功診斷與副作用報告共用清單走訪，移除 `diagnosticOK` 豁免。清單範圍、項目篩選、讀寫標記和名稱格式都經契約驗證。診斷仍按宣告順序列出豁免與多解函數，沒有多解函數時省略 `relations`。

嚴格驗證實作由 462 增至 466 個。豁免程序由 165 減至 164 個，未證明部分減少 27 條敘述、63 個運算式節點和 63 個依賴位置。未增加語法、快取檔或任何程序的豁免上限。

## 1.176

自舉直譯器移除 `loadFrame` 豁免。入口與巢狀呼叫共用參數檢查，執行節點前須成功扣除一步。步數用盡時，計數器和返回位置保持原狀。陣列初始化與單格寫入共用位址檢查。

嚴格驗證實作由 461 增至 462 個。豁免程序由 166 減至 165 個，未證明部分減少 29 條敘述、87 個運算式節點和 108 個依賴位置。所有保留豁免的上限均未提高。語法和快取格式不變。

## 1.175

迴圈入口只對數字或識別字組成的運算元對使用區間捷徑。依賴查詢與副作用分析依照呼叫端是否有契約，區分意圖名稱與直接宣告的函數名稱。這兩項既有規則現在都有嚴格契約。

嚴格驗證實作由 459 增至 461 個。豁免程序仍為 166 個，未證明部分減少 2 條敘述、21 個運算式節點及 3 個依賴位置。未增加語法、快取檔或豁免上限。

## 1.174

編譯器在同一處推導字串長度的上下界，涵蓋長度運算、拼接、切片、位元組讀取與前綴比較。語法、契約與證明步數不變。

保留 459 個嚴格實作和 166 個豁免程序。3 個豁免程序都縮小，合計減少 3 條敘述、67 個運算式節點和 42 個依賴位置。另修復 6 個已失效的編譯器拒絕案例。

## 1.173

`context` 與 `emit-parallel` 共用節點分層，循序和平行 C 共用宣告及回傳邏輯。外部介面、層內順序及字串儲存方式不變。

移除 `showWaves`，自舉豁免從 167 降至 166 個，未證明的敘述減少 26 條、運算式減少 83 個、依賴位置減少 78 個。原有 459 個嚴格實作全部保留。

## 1.172

從未驗證程序呼叫有契約的函數時，編譯器依實際呼叫產生一般入口、直接輸出入口，或同時產生兩者。只在契約程式碼內使用的函數保留其本體。增量編譯重用本體時仍會按本次呼叫圖選擇入口。

自舉少產生 46 個未使用的包裝函數，省下 13,561 位元組的 C 輸出。沿用既有緩衝區，豁免仍為 167 個，合計減少 3 條敘述、6 個運算式和 5 個依賴位置。

## 1.171

將運算元選擇與替換時的遞減檢查合併到同一份嚴格契約。算式快取、比較消去和字串前綴共用直接相等判斷，只有需要進一步證明時才查詢關係。

嚴格實作由 460 合併為 459 個。豁免仍為 167 個，未證明的敘述少了 1 條，運算式少了 134 個，依賴位置少了 24 個。整份自舉圖減少 164 個運算式。

## 1.170

命令列選項、指令所需的引數數量、符號與變數查詢的選擇改由嚴格契約驗證。查詢和程式入口共用函數查找，移除豁免程序 `variableContext`。

嚴格實作增至 460 個，豁免降至 167 個。未證明的敘述減少 26 條，運算式減少 84 個，依賴位置減少 43 個。

## 1.169

增量驗證只儲存一份契約。以同一份自舉來源比對，證明鍵由 665,463 減至 407,537 位元組。原本因重複資料而超出快取上限的大型契約也能重用。C 快取略過純量的陣列寬度輸出，並依各函數的字串使用情形決定是否查找字串來源。

嚴格實作維持 458 個，豁免維持 168 個。契約與實作之間的分隔符納入嚴格驗證，未證明內容減少 1 條敘述、2 個運算式和 2 個依賴位置。

## 1.168

合併依賴查找與核對，移除豁免程序 `requireEdge`。反向查詢保留已使用標記，結束檢查依宣告順序回報第一個未使用的名稱。索引的選擇、區間檢查和發布由嚴格契約約束。

實作總數由 627 減至 626，嚴格實作維持 458 個。豁免減至 168 個，未證明內容少了 10 條敘述、29 個運算式和 31 個依賴位置。

## 1.167

形參解析重用已證明的計數和容量規則。第九個參數仍會被拒絕。讀取陣列長度時先檢查剩餘容量，累積長度恰好為 1,024 可以通過。參數清單與陣列解析共減少 3 條未證明的敘述和 13 個運算式，實作數與豁免數均不變。

## 1.166

精簡依賴清單、節點與敘述的字串拼接。對同一份 1.165 原始碼輸出程式圖時，拼接次數從 162,167 降到 96,343，輸出的每個位元組都相同。這是拼接次數的變化，整體編譯耗時另見[編譯器審查](AUDIT.md)。

三個格式化實作仍有嚴格契約。未增加語法、豁免、暫存表或快取檔案。

## 1.165

移除豁免程序 `bindLength`，把動態長度的參數位置、錯誤順序和寬度更新納入 `SetExtent`。新增的 `PrepareLocal` 契約驗證區域宣告的預設範圍和位置限制。賦值、封存和釋放共用名稱查找。

實作總數仍為 627 個，嚴格驗證增至 458 個，豁免減至 169 個。未證明內容少了 18 條敘述、73 個運算式及 82 個依賴位置。C 介面稽核現在也核對同時回傳字串和多個陣列更新的核心程序。

## 1.164

編譯器的十進位輸出共用 0 到 1,024 的轉換規則。1,000 到 1,024 的前兩位固定為 `10`，其餘值最多只需要處理一個百位。零個緩衝區直接套用同一規則。

嚴格核心少用 7,827 個證明步驟。自舉少了 3 條敘述、111 個運算式和 9 個依賴位置。實作數量、豁免清單和對外格式維持不變。

## 1.163

程式圖的讀取和輸出共用已證明的標籤分類。依賴、呼叫、參數、更新與緩衝區清單重用現有的名稱格式契約，維持原本的順序和分隔方式。

四個豁免程序合計少了 14 條敘述、23 個運算式與 22 個依賴位置。沒有新增實作或契約，亦未調整語法、輸出格式和快取格式。

## 1.162

原始碼與程式圖共用運算式入口，移除豁免程序 `expr`。程式圖的字串、呼叫、索引、切片和短運算子標籤由嚴格契約分類。兩種格式的運算式高度上限同為 64。

自舉的實作總數仍為 627 個，嚴格驗證的實作增至 457 個。未證明程序降至 170 個，合計減少 4 條敘述、25 個運算式節點與 21 個依賴位置。

## 1.161

區域名稱檢查改用既有的內建函數查詢結果，移除另一份列出 21 個名稱的判定規則。查不到名稱才回傳 −1，零參數函數仍占用名稱。稽核同時核對兩個分支都會執行檢查。

整個自舉專案少了 161 個運算式節點，嚴格核心少用 21,787 個證明步驟。未增加實作、豁免或緩衝區。

## 1.160

改寫仿射係數的整數倍數判斷。商差和餘數各自轉成非負整數，兩組係數分開判斷，避免誤差抵消或直接相乘溢位。`ZeroMultiple` 的證明從 39,281 步降至 4,391 步，嚴格核心從 724,992 步降至 690,102 步。

移除兩個呼叫端總是傳入零的常數參數。實作數、豁免數、緩衝區和效果清單不變。豁免本體少了 4 個運算式。

## 1.159

陣列偏移與字串長度共用加法和運算元登記。由嚴格契約 `SumShape` 判定何時能沿用運算元、嘗試保留仿射表示或只保留區間。移除豁免程序 `shiftIndex`。

實作總數維持 627，豁免程序從 172 降至 171。豁免本體合計減少 3 條敘述、40 個運算式和 20 個依賴位置。

## 1.158

將九處判斷字串編號的邏輯合併到 `LiteralId`。編譯器會證明從合法編碼能還原原來的編號和位元組長度。使用候選編號前，仍須核對實際字串長度。

新增一個嚴格契約，未增加豁免或緩衝區。三個豁免程序合計減少 6 條敘述、122 個運算式和 7 個依賴位置。

## 1.157

把直接依賴清單轉用索引的條件和排程時的雙向名稱比對移入原有的兩份嚴格契約。查詢長清單仍先檢查前 8 項，檢查未使用的依賴則保留完整的宣告順序。

實作總數、豁免數、效果清單和緩衝區容量都維持原樣。未證明部分少了 2 條敘述、16 個運算式及 5 個依賴位置。

## 1.156

刪除豁免程序 `showProof`。原始碼和程式圖共用敘述輸出，迴圈的不變式及遞減式也共用一段走訪。兩份嚴格契約規定兩種子句與敘述的開頭。稽核工具現在也能逐一核對純函數的字串中間值、讀取位置和回傳值。

嚴格實作增至 454 個。豁免由 173 降至 172 個，未證明部分少了 21 條敘述、45 個運算式和 48 個依賴位置。語法、圖格式及快取格式均維持原樣。

## 1.155

仿射驗證改用一份嚴格契約檢查常數及 16 個係數。加減法共用殘差的逐欄運算，沒有前提的上下界也共用原有投影規則。移除三個重複的實作，新增兩個有證明的實作。嚴格核心共有 452 個實作，豁免維持 173 個，少了 7 條未證明的敘述、24 個運算式及 25 個依賴位置。

## 1.154

**修正字串排序迴圈可能通過錯誤契約的問題。** 請用新版從原始碼重新驗證並建置受影響的程式，替換舊的 C 輸出與執行檔。Windows 版會自動捨棄舊編譯器的證明快取。

1.95 引入字串排序後，直到 1.153，若歸納驗證的 `while` 條件直接用 `<`、`<=`、`>` 或 `>=` 比較兩個字串變數，入口判斷可能使用依長度和名稱編號排列的內部值。例如 `a = "aa"`、`b = "z"` 時，`a < b` 成立，舊版卻可能把迴圈判為零次。實際執行與編譯時的驗證結果可能不同。

`LoopPredicate` 將這四種字串比較交給完整的字串推導。數值比較與相等性判斷保留原有的區間規則。嚴格實作增至 453 個，豁免維持 173 個，豁免內少了 2 條敘述和 14 個運算式。

## 1.153

原始碼和程式圖共用同一段型別宣告走訪。契約清單、符號查詢和增量驗證也使用這段程式碼。三份新契約規定契約標頭、豁免程序標頭和參數名稱的格式。

刪除 `showProc` 後，豁免程序從 174 個降至 173 個。豁免本體合計少了 46 條敘述、97 個運算式與 138 個依賴位置。嚴格實作增至 452 個。

## 1.152

驗證器尋找滿足前提的整數座標時，由兩個嚴格契約決定移動量及更新後的殘差。等式保留餘數給下一軸，嚴格不等式在整除時也要跨過零。座標調整後仍會重播完整前提。

嚴格實作增至 449 個。174 個豁免程序中，`entryWitness` 減少 4 條敘述、25 個運算式和 8 個依賴位置，其餘上限不變。

## 1.151

原始碼、程式圖、符號查詢和增量證明共用同一段實作走訪。三份新契約規定實作開頭、節點名稱與單位、分割證明的變數如何輸出。兩種版本的程式圖與快取格式均保持相容。

刪除 `showGraph`，豁免程序從 175 個降至 174 個，合計少了 44 條敘述、88 個運算式和 112 個依賴位置。嚴格實作從 444 個增至 447 個。Windows 更換編譯器執行檔後，第一次建置仍會重新驗證。

## 1.150

C 宣告、定義和增量編譯共用同一個參數走訪程序。`SignatureHead` 和 `ModuleArgument` 驗證開頭、空參數清單及純量、字串、陣列的參數型別。內部程序與外部模組保留既有的 C 介面。

刪除 `signature` 後，豁免程序從 176 個降至 175 個。豁免本體合計少了 16 條敘述、38 個運算式和 39 個依賴位置。嚴格實作增至 444 個。快取格式維持相同，Windows 版更換編譯器執行檔後仍會重新驗證。

## 1.149

直譯純函數時，`PublishPure` 證明每筆結果寫入指定位置、進度前進一次，以及下一筆排程屬於目前函數。最後一筆直接結束。每一步只需檢查下一個節點，省去對其餘排程格的掃描。

嚴格實作增至 442 個，仍有 176 個豁免程序。`nextRoot` 少了一條豁免敘述、兩個運算式和三個依賴位置。語法、依賴圖與快取格式不變。

## 1.148

區域變數圖共用同一個編號輸出迴圈。讀取清單保留讀寫狀態，寫入清單輸出時清空狀態，被篩掉的位置也會清除自己的紀錄。`TraceHeader` 和 `TraceFields` 驗證函數標頭及綁定欄位的內容與順序。

移除 `traceAccess`，明列豁免的程序從 177 個減為 176 個。豁免本體少了 19 條敘述、32 個運算式和 32 個依賴位置。嚴格實作增至 441 個。命令列和依賴圖格式維持相同。

## 1.147

重播證明路徑時，`Advance` 現在證明遇到不完整的前綴會回報失敗並保留原狀態。入口試算和直譯執行共用 `NextOperand` 的短路判斷。嚴格核心以等價的整數界限減少分支，證明成本從 779,670 步降到 705,911 步。步數上限維持一百萬。

仍有 177 個豁免程序。合計減少 2 條豁免敘述、16 個運算式和 8 個依賴位置，沒有新增豁免或擴充暫存表。使用者程式的語法和重播失敗診斷不變。

## 1.146

驗證多個等式組成的候選集合時，`SelectPeers` 同時證明共同運算元的選擇、候選值的順序和尾端資料的保留。`collectChoices` 移除未證明的複製迴圈，少了 5 條豁免敘述、11 個運算式與 9 個依賴位置。實作數、緩衝區和語法都不變。[證明與限制](AUDIT.md#1146-候選集合的選擇與寫回)

## 1.145

刪除重複走訪函數清單的 `report`，兩種程式圖、原始碼和驗證報告共用一次排程走訪。陣列長度判斷、分支狀態的保存與合併、驗證報告的標籤和數量格式改由嚴格契約檢查。分支共用一張表，少用 3,200 格。豁免從 178 個減至 177 個，保留程序的三項上限均未提高。[證明與限制](AUDIT.md#1145-陣列長度分支狀態與報告輸出)

## 1.144.1

自舉稽核逐程序限制豁免敘述、運算式與依賴位置。即使全體總數持平或下降，也不得增加單一程序的任何一項。清單格式改為逐程序記錄三個欄位，歷史比對仍接受舊格式。編譯器來源與 C 種子未改動。[比對方式與限制](AUDIT.md#跨版本豁免比對)

## 1.144

嚴格契約直接回傳缺寫參數的完整位置、查找起點及命中紀錄中的符號值。`proveUpdate` 的豁免敘述、運算式及依賴位置都已低於合併 `findStore` 前的同名程序。[證明與限制](AUDIT.md#1144-寫入查找的起點與命中值)

## 1.143

將八個參數的寫入紀錄保存、入口還原與首個缺寫位置交給嚴格契約。缺寫按參數順序報告，與更新子句的順序無關。`proveUpdate` 減少 3 條豁免敘述、16 個運算式及 10 個依賴位置。[證明與限制](AUDIT.md#1143-寫入完成與入口還原)

## 1.142

用嚴格契約決定運算式何時結束、何時讀取條件分支及二元運算的右端。保留運算子優先順序與結合方式，將 `prec` 的證明從 21,210 步減至 5,428 步。`parseExpr` 減少 3 條豁免敘述。[證明與限制](AUDIT.md#1142-運算式的結合順序)

## 1.141

用兩份嚴格契約清空極值證據，再按候選順序讀取各參數的界限方向。完整驗證和快取命中時都會清掉前一份證明留下的符號列號。`verify` 減少 6 條豁免敘述，未新增豁免或緩衝區。[證明與限制](AUDIT.md#1141-極值判定的候選位置)

## 1.140

更新契約的寫入查找改用三項嚴格契約，驗證宣告順序、列號和每次查找的進度。移除 `findStore` 的 10 條豁免敘述。保留先檢查重疊、再查已知相等、最後才分支的順序。[證明與限制](AUDIT.md#1140-更新契約的寫入查找)

## 1.139.1

自舉稽核會拒絕豁免本體的運算式或依賴位置總數回升，即使敘述數維持不變。各程序的敘述數改放在同一份清單的 `procedures` 欄位。編譯器和 C 種子未改動。[稽核方式與限制](AUDIT.md#跨版本豁免比對)

## 1.139

以嚴格契約驗證每個定義的拒絕順序與四個基準檔的選擇規則。移除 `compareLock` 的 7 條豁免敘述，剩餘 179 個豁免程序。專案基準、命令列要求、預覽和快取命中的行為維持相容。[驗證範圍與限制](AUDIT.md#1139-嚴格模式與基準檔選擇)

## 1.138

名稱檢查和區域變數圖共用已證明的程序邊界判斷，移除兩段遞迴走訪。豁免從 182 個程序降至 180 個，少 19 條敘述。保留名稱的診斷順序與變數編號不變。[驗證範圍與限制](AUDIT.md#1138-宣告順序與程序邊界)

## 1.137

原始碼、程式圖和增量編譯的本體快取鍵共用運算式及分支輸出。以關鍵字作為名稱時，是否需要括號由嚴格契約判斷。`showBlock` 減少 17 條豁免敘述，三種格式維持相容。[驗證範圍與限制](AUDIT.md#1137-敘述與分支的輸出)

## 1.136

迴圈將切片傳給只寫 `v[i]` 的程序時，驗證器可以同時利用實參與形參的索引範圍。即使傳入算式，也能保留在形參範圍之外的舊值。呼叫仍須通過引數範圍、前置條件和借用檢查。新增一項嚴格契約，豁免敘述減少兩條。[驗證範圍與限制](AUDIT.md#1136-實參和形參的索引範圍)

## 1.135

驗證器處理 `v == a || b == v` 這類條件時，現在由嚴格契約檢查分支展開、共同值的保留與淘汰，以及對應欄的選擇。沿用原有的暫存空間。嚴格實作增加兩個，`collectChoices` 減少 12 條豁免敘述。[驗證範圍與限制](AUDIT.md#1135-候選集合的共同值)

## 1.134

產生 C 時沿用解析器已驗證的運算子分類。合併字串比較、串接與取段的引數輸出，以及字串和陣列索引的輸出。`showExpr` 減少 25 條豁免敘述，未變更語法或契約。[驗證範圍與限制](AUDIT.md#1134-字串與陣列運算式的輸出)

## 1.133

`effects` 和 `context` 共用讀寫清單的輸出邏輯。編譯器也會驗證內建操作與豁免清單的 JSON 欄位開頭。移除一個豁免程序，豁免敘述減少 13 條。依賴鎖和查詢格式保持相容。[驗證範圍與限制](AUDIT.md#1133-依賴清單的輸出)

## 1.132

迴圈透過切片寫入區域陣列時，驗證器會合併切片起點和相對索引的範圍。即使兩者都會變動，只要能證明某格不在寫入範圍內，就能沿用該格的舊值。沿用現有契約與表格，豁免敘述減少一條。[驗證範圍與限制](AUDIT.md#1132-迴圈內的相對索引)

## 1.131

原始碼和程式圖共用 `#`、`!`、`-` 的分類和運算元數量規則，字串長度也使用既有的型別契約。精簡解析與型別檢查中的 7 條豁免敘述，保留字串常值、負整數及切片的既有寫法。[驗證範圍與限制](AUDIT.md#1131-前綴運算子)

## 1.130

編譯器以嚴格契約驗證整倍數和餘數的區間端點，以及加減法中哪些運算元可用來消項。移除 `multipleRange` 的 18 條豁免敘述，沿用既有的兩格暫存空間。[驗證範圍與限制](AUDIT.md#1130-整倍數和餘數的範圍)

## 1.129

`showView` 改由嚴格契約驗證陣列寬度和索引單位的輸出，移除 8 條豁免敘述。原始碼和契約保留單位，C 本體快取鍵只保留寬度。陣列宣告與 C 切片檢查共用十進位格式化程序。[驗證範圍與限制](AUDIT.md#1129-陣列寬度與單位的輸出)

## 1.128

依賴查找和清單結束檢查共用掃描程序。即使長清單已經有名稱索引，也要按宣告順序找出第一個未使用的依賴。移除 `exact` 的豁免，豁免程序從 186 降至 185，敘述從 6,350 降至 6,345。[驗證範圍與限制](AUDIT.md#1128-依賴名稱與使用標記)

## 1.127

迴圈中的呼叫若以整數字面值指定 `updates x[i]` 的索引，驗證器可保留切片內其他格的舊值。原始索引和經條件縮小範圍的索引共用一份判定契約。未新增定義或豁免，豁免敘述從 6,354 降至 6,350。[驗證範圍與限制](AUDIT.md#1127-迴圈內的指定索引)

## 1.126

直接寫入和經由切片轉交的寫入共用一次版本分配與配額檢查。歷史表已滿或配額耗盡時，兩條路徑都保留原狀。移除 `planUpdates` 的豁免，豁免程序從 187 降至 186，敘述從 6,368 降至 6,354。[驗證範圍與限制](AUDIT.md#1126-共用寫入驗證)

## 1.125

陣列寫入版本高於所有已保存的版本時，驗證器可以略過舊快照。連續改寫並讀取 1,024 次的案例從耗盡一百萬步改為 18,465 步完成證明。表格總容量、豁免名單與敘述上限都維持不變。MinGW x64 GCC 的 Release 編譯器改用 32 位元組函數對齊。[驗證範圍與限制](AUDIT.md#1125-讀取快照的版本上界)

## 1.124

讀取陣列舊值和比較舊值共用追查流程。每次回溯都要到更早的紀錄，縮小讀值範圍前先判斷是否需要複製。移除 `savedValue` 的 9 條豁免敘述，其餘程序上限維持不變。豁免從 188 個降至 187 個。[驗證範圍與限制](AUDIT.md#1124-追查陣列舊值)

## 1.123.1

自舉稽核會與 Git 的 `HEAD` 核對豁免清單，即使程式和清單一起修改，也能指出新增或擴大的豁免。可用 `--exemptions-since` 指定較早提交。編譯器本身沒有變更。[核對範圍與限制](AUDIT.md#跨版本豁免比對)

## 1.123

讀寫清單沿用已宣告的依賴位置，省去替每個緩衝區反覆搜尋名稱的工作。合併讀寫紀錄、取出讀寫狀態及清空欄位都有嚴格契約。移除 `accessSummary`，豁免從 189 個降至 188 個，豁免本體共少 7 條敘述。沒有新增豁免或放寬個別上限。[驗證範圍與限制](AUDIT.md#1123-讀寫依賴的合併與輸出)

## 1.122

規劃暫存空間和產生 C 共用已驗證的 `saveOperands`。函數呼叫和一般二元運算共用求值流程，最常用的兩個暫存位置直接輸出固定文字。豁免仍為 189 個，豁免本體減少 20 條敘述和 65 個運算式。[驗證範圍與限制](AUDIT.md#1122-運算元的求值順序)

## 1.121

產生 C 暫存位置和切片端點比較式的 `tmp`、`emitBefore` 通過嚴格驗證。豁免從 191 個降至 189 個，共少 11 條敘述。獨立翻譯核對工具新增區域字串與巢狀字串呼叫的檢查。[驗證範圍與限制](AUDIT.md#1121-暫存位置與切片端點)

## 1.120

單位輸出 `showUnit` 移入嚴格核心，`storeBounds` 驗證輸入與回傳宣告的上下界及單位寫入。合併兩個重複的解析程序，豁免從 194 個降至 191 個，豁免內減少 31 條敘述。[驗證範圍與限制](AUDIT.md#1120-宣告範圍與單位輸出)

## 1.119

自舉稽核會逐一限制豁免程序及其敘述數。豁免名單維持 194 個，敘述從 6,452 減至 6,446。驗證器會合併正負相反的固定除數所給的條件，修正調換順序或巢狀取餘數時漏掉合法輸入的情形。[檢查方式與限制](AUDIT.md#1119-豁免限制與同一被除式的商餘關係)

## 1.118

前提驗證支援負除數的巢狀進位，也會保留單變數線性條件推導出的下界。入口試算的陣列讀值 `sampleCell` 移入嚴格核心，豁免程序減至 194 個。[契約與限制](AUDIT.md#1118-前提重播的讀值與有號進位)

## 1.117

驗證器可從固定除數的商與餘數建立符合 `requires` 的輸入，支援巢狀進位和相等參數。新增[宣告解碼範例](examples/declaration.cl)。反推只在編譯時進行，完整前提與函數本體仍分別檢查。[適用範圍與限制](AUDIT.md#1117-用商與餘數確認前提有解)

## 1.116

變數圖的宣告登記已通過嚴格契約驗證。名稱、類別和來源位置合併存放，靜態容量減少 270,480 位元組，查詢格式不變。新增跨檔宣告、兄弟分支重用槽位及同名篩選的驗收。[契約與資料來源](AUDIT.md#1116-宣告編號與來源位置)

## 1.115

變數依賴圖的 `traceRef` 已由豁免移入嚴格核心，同時驗證首次登記、重複引用去重與讀寫合併。查詢沿用原有格式和表格大小。[契約與容量](AUDIT.md#1115-變數圖的讀寫合併)

## 1.114

依賴清單的結尾檢查、名稱比對及首個未用名稱的查找步驟納入嚴格契約。新增原始碼與程式圖共用快取時的拒絕與復原驗收。沿用原有緩衝區及快取格式。[證明範圍](AUDIT.md#1114-依賴清單的精確性)

## 1.113

全專案程序敘述上限從 8,191 提高至 16,383。原始碼和程式圖共用已驗證的編號配置程序。陣列寫入改從已綁定的引數取得目標，移除一張重複表。單條路徑的證明預算維持原值。[容量、成本與驗收](AUDIT.md#1113-敘述與參數編號)

## 1.112

字串串接可以共用長度上限。`key + "=" + value + "\n"` 只需 `#key + #value <= 4094`，也可將固定的兩個位元組寫進合計長度。保留原括號可推得的剩餘容量，字串仍依原順序產生。[範例](examples/stream.cl) · [驗證範圍](AUDIT.md#1112-合併字串長度上限)

## 1.111

新增 `stream put(f(...))`，將已驗證函數的字串結果直接寫出，免去永久文字代號。自舉編譯器的 `cname` 已通過嚴格驗證，豁免程序降至 197 個。Windows 增量工具為使用 `arg` 的原生程式嵌入 UTF-8 資源。舊編譯器可從隨附的 C 種子升級。[直接輸出範例](examples/stream.cl) · [驗證範圍](AUDIT.md#1111-直接寫出字串)

## 1.110

自舉編譯器用字串切片檢查專案成員的副檔名，並以嚴格契約判斷每個位元組能否出現在當前位置。每份清單只計算一次所在目錄，保留原有的路徑規則。豁免本體減少五條敘述。[證明與限制](AUDIT.md#1110-專案成員的路徑檢查)

## 1.109

串接後可用原文的相對位置證明局部切片的內容、長度與位元組。即使標記長度到執行時才知道，編譯器也能驗證 `joined[#tag+begin:#tag+end] == message[begin:end]`。自舉契約已使用這項能力，可由隨附的 C 種子升級。[訊息片段範例](examples/message_segment.cl) · [證明與限制](AUDIT.md#1109-串接後的局部切片)

## 1.108

字串後置條件可用 `result[i]` 和 `result[begin:end]` 檢查回傳內容。編譯器能證明從多段串接中取回原來的完整片段，包括加上前後標記後再移除的情形。新的自舉契約也會檢查串接的每一段，從舊版升級可使用隨附的 C 種子。[標籤範例](examples/label.cl) · [證明與限制](AUDIT.md#1108-回傳字串與串接分段)

## 1.107

原始碼、程式圖和單位字串共用同一份識別字契約。契約規定首位與後續位元組可以使用哪些字元、何時結束，以及何時必須拒絕超長名稱。單位中的 `1/`、`*`、`/` 和字串結尾也有獨立契約。語法和長度上限不變。通過嚴格驗證的實作增至 376 個，豁免程序仍有 198 個，豁免敘述減少 7 條。[證明與限制](AUDIT.md#1107-識別字與單位名稱)

## 1.106

原始碼和程式圖解析器共用的 `pop` 已移入嚴格驗證。契約同時約束回傳值、游標與目前詞元。引號內的文字不能充當語法符號，讀到空字串仍要前進，比對失敗或遇到檔尾時保留原位。明列豁免的程序從 199 個減到 198 個。[證明與限制](AUDIT.md#1106-詞元讀取與比對)

## 1.105

編譯器能證明 `s[i:j] + s[j:k] == s[i:k]`。每段的界限、來源內容和交接位置都必須有證據。相同起點的切片也能由終點順序推導前綴順序。編譯器自己的 `spanText` 契約新增還原原文的要求，從舊版升級可直接用隨附的 C 種子重建。[範例](examples/reassemble.cl) · [證明與限制](AUDIT.md#1105-相鄰切片重組)

## 1.104

前置條件可使用已知切片內容建立一份具體輸入。例如 `#text >= 4 && text[0:4] == "TXT:"` 現在可以通過入口驗證。重疊切片或位元組要求仍須在同一份輸入上同時成立。[範例](examples/tagged.cl) · [推導與限制](AUDIT.md#1104-以切片建立入口輸入)

## 1.103

新增字串切片 `text[begin:end]`，以位元組為單位，終點不包含在內。支援動態端點、空切片、長度證明、跨函數取值及依賴圖。自舉編譯器使用同一條切片契約求值。舊編譯器無法解析新語法，可由隨附的 C 種子重建。[範例](examples/excerpt.cl) · [驗證範圍](AUDIT.md#1103-字串切片)

## 1.102

驗證器會略過同一長度加上不同常數時的相等查詢。重複寫出連加 60 次的長度算式，現在能在原有額度內同時證明精確結果和嚴格下界。每條路徑重用同一份 1,536 位元組的記憶體，沒有新增磁碟快取檔。[適用條件與限制](AUDIT.md#1102-略過位移不同的算式)

## 1.101

字串長度算式現在可以合併分散的常數，並證明相等、大小及其否定。`"[" + name + "]"` 的長度可以寫成 `#name + 2`。各次串接與整數中間值仍要先通過原來的安全檢查。[標籤範例](examples/label.cl) · [證明與限制](AUDIT.md#1101-長度算式中的常數位移)

嚴格實作與豁免程序仍為 367 個及 199 個。`shiftPair` 擴充既有契約。傳遞比較方向的豁免敘述增加 8 條，合計 6,198 條。[增量建置](AUDIT.md#1101-常數位移的增量編譯)

## 1.100

`indent` 和 `argType` 已改用嚴格契約，分別計算原始碼縮排和 C 模組陣列型別的完整名稱。`literalDigit` 決定哪些位元組可以直接寫進 C 字串常值，其他位元組一律用三位八進位表示。[輸出規則](compiler/format.cl) · [證明與限制](AUDIT.md#1100-輸出格式與字串跳脫)

嚴格實作增至 367 個，豁免程序由 201 個降至 199 個，豁免本體敘述由 6,195 條降至 6,190 條。輸出原始碼時每個區塊只計算一次敘述縮排，無須跳脫的常值直接寫出。[增量建置與量測](AUDIT.md#1100-輸出格式的增量編譯)

## 1.99

編譯器能證明 `a + b >= a`，也能根據後段長度證明嚴格順序或相等。若 `b` 可能為空，編譯器會拒絕沒有其他依據的 `a + b > a`。[前綴範例](examples/prefix.cl) · [證明與限制](AUDIT.md#199-字串與其前綴的順序)

新增嚴格程序 `prefixOrder`，嚴格實作增至 364 個。豁免名單維持 201 個，銜接符號資料的 19 條新敘述仍在豁免範圍內。[增量建置](AUDIT.md#199-前綴比較的增量編譯)

## 1.98

編譯器本身開始用 `+` 串接字串。[直譯器](compiler/run.cl)、[常值折疊](compiler/verify.cl)和[入口檢查](compiler/entry.cl)的五處串接不再配置暫存輸出緩衝區。[量測與增量建置](AUDIT.md#198-自舉串接的增量編譯)

產生 C 複製迴圈的 `emitJoin` 已通過嚴格契約，另由獨立檢查器核對兩個迴圈的讀寫範圍和結尾位置。嚴格實作增至 363 個，豁免程序由 202 個降至 201 個，豁免本體由 6,200 條敘述降至 6,176 條。[證明與限制](AUDIT.md#198-編譯器自身的字串串接)

## 1.97

兩個字串可用 `a + b` 串接。編譯器檢查每一步是否容得下，保留內容的左右順序，並沿著函數契約證明接合處的索引安全。產生的 C 在字串指派和回傳時保存完整內容。[串接範例](examples/join.cl) · [證明原理與限制](AUDIT.md#197-字串串接與索引分界)

[增量建置](AUDIT.md#197-字串串接的增量編譯)的本體快取會區分字串儲存方式。嚴格實作增至 360 個。產生 C 複製迴圈的 `emitJoin` 仍需豁免，豁免程序增至 202 個，本體敘述由 6,078 增至 6,200 條。

## 1.96

`text > ""` 現在能證明 `text[0]` 可以安全讀取。即使事先存下長度，分支內也能證明它大於零。`a <= b` 加上 `a != b` 可推得 `a < b`，進而保證 `b` 非空。[首位元組範例](examples/first_byte.cl) · [推導原理與限制](AUDIT.md#196-從字串順序推導非空)

[增量編譯](AUDIT.md#196-字串非空推導的增量編譯)沿用 355 份證明，新增 3 個嚴格程序。嚴格實作共 358 個。豁免仍有 201 個，豁免本體敘述由 6,043 增至 6,078 條。

## 1.95

字串支援 `<`、`<=`、`>` 和 `>=`，依無號位元組比較。驗證器可以沿著等式、大小關係及被呼叫函數的契約推導順序。[比較範例](examples/text_order.cl) · [驗證原理與限制](AUDIT.md#195-字串的位元組順序)

[增量編譯](AUDIT.md#195-字串比較的增量編譯)修正了走訪字串依賴時可能卡住的問題。升級時重用原有的 353 份證明。編譯器用來排序名稱的 `precedes` 改由嚴格契約驗證。嚴格實作增至 355 個，豁免程序由 202 降至 201 個，豁免本體敘述由 6,003 增至 6,043 條。

## 1.94

[索引推導](AUDIT.md#194-索引中的常數位移)能合併連續加減的常數，涵蓋負號和常數在左側的減法。現在可以從 `#text >= 2` 證明 `text[(#text - 2) + 1]` 是末位。實際運算的每一步仍須通過溢位檢查。

嚴格實作由 349 增至 353 個，豁免程序維持 202 個，豁免本體敘述由 5,967 增至 6,003 條。升級時重用全部 349 份既有證明。[增量編譯紀錄](AUDIT.md#194-位移推導的增量編譯)

## 1.93

修正[走訪字串](examples/scan.cl)時無法證明最後一個位元組的問題。已知 `i == #text` 時，可證明 `text[i - 1]` 和 `text[#text - 1]` 的位置相同。陣列索引也能使用同一條推導規則。[證明範圍與限制](AUDIT.md#193-相等索引的推導)

嚴格實作由 348 增至 349 個，豁免程序維持 202 個，豁免本體敘述由 5,951 增至 5,967 條。升級時沿用全部 348 份既有證明。[增量編譯紀錄](AUDIT.md#193-索引推導的增量編譯)

## 1.92

[字串](README.md#字串) 支援 `#text` 取得位元組數，並可用 `text[index]` 讀取單一無號位元組。編譯器必須能證明索引非負且小於長度。原始碼、程式圖、直譯、C 輸出、一般模組與平行模組均支援這兩項操作。[讀取範例](examples/bytes.cl) · [證明範圍](AUDIT.md#192-字串長度與位元組索引)

嚴格實作由 344 增至 348 個，豁免程序維持 202 個，豁免本體敘述由 5,848 增至 5,951 條。升級時沿用全部 344 份既有證明。[增量編譯紀錄](AUDIT.md#192-長度與索引的增量編譯)

## 1.91

加入可在契約、函數與程序中使用的 [`string` 型別](README.md#字串)。支援字串常值、傳參、回傳、區域變數、條件選擇和內容相等比較。每個字串上限為 4,096 位元組。程式圖、診斷、直譯、C 輸出、獨立模組與增量編譯均辨識字串。[驗證與原生邊界](AUDIT.md#191-字串的相等與邊界)

嚴格實作由 343 增至 344 個，豁免程序維持 202 個，豁免內的敘述由 5,698 增至 5,848 條。升級時沿用原有的 343 份證明。[增量編譯紀錄](AUDIT.md#191-字串與增量編譯)

## 1.90

[陣列來源與切片起點](AUDIT.md#190-陣列來源與切片起點)共用一筆經驗證的編碼。移除獨立的起點表，編譯器靜態資料區減少 64 KiB。借用檢查仍會比較同一陣列上兩段切片的完整範圍。

`symbolicView` 改用嚴格契約。嚴格實作由 339 增至 343 個，豁免程序由 203 降至 202 個，豁免內的敘述由 5,700 降至 5,698 條。既有證明全部重用，新增四份契約合計需要 373 步。[驗證成本與快取](AUDIT.md#190-切片驗證的成本)

## 1.89

驗證函數自己的 `requires` 時，編譯器可以提前排除會直接結束前提求值的拒絕結果。原本超過 1,024 條路徑上限的十欄輸入案例，現在保留全部 256 種合法組合並通過驗證。呼叫端仍須證明前提，短路運算中可能執行的除法和陣列存取仍須證明安全。[前置條件與路徑](AUDIT.md#189-前置條件的短路與路徑)

嚴格實作由 337 增至 339 個。豁免仍為 203 個，豁免內的敘述由 5,693 增至 5,700 條。完整核心自驗的計費步數由 613,765 降至 579,381。[成本與快取](AUDIT.md#189-前置條件的驗證成本)

## 1.88

編譯器建立常數與數值區間時共用同一組契約，移除豁免程序 `constVal`。嚴格實作由 336 增至 337 個，豁免程序由 204 降至 203 個，豁免內的敘述由 5,694 降至 5,693 條。[區間初始化與識別碼](AUDIT.md#188-常數與區間的初始化)

調整運算子辨識的判斷順序後，完整核心自驗由 632,176 步降至 613,765 步。增量升級只重驗 3 份契約。[成本與快取](AUDIT.md#188-區間與運算子辨識的成本)

## 1.87

[非零條件判斷](AUDIT.md#187-非零條件的短路判斷)會略過不影響結論的分支，條件未知時仍會檢查兩邊。新增 4 個嚴格程序，嚴格實作共 336 個。豁免程序仍有 204 個，豁免內的敘述由 5,701 降至 5,694 條。

編譯器自身的完整證明成本增加 30,717 步。增量升級只需驗證 4 份新契約。[走訪次數與快取量測](AUDIT.md#187-條件走訪的成本與快取)

## 1.86

編譯器能從否定、合取、析取和條件運算式判斷共同乘數是否必定非零，並把消項後的等式傳給呼叫端。[庫存範例](examples/net_change.cl)用 `after != before` 排除零差額。[證明條件](AUDIT.md#186-乘數為零時的條件判斷)

嚴格實作由 330 增至 332 個。豁免程序仍有 204 個，豁免本體內的敘述由 5,685 增至 5,701 條。[增量驗證與建置](AUDIT.md#186-消項驗證與快取)

## 1.85

嚴格模式、診斷、模組輸出與依賴查詢共用[豁免判定](AUDIT.md#185-可達依賴與豁免判定)。走訪循環依賴時，佇列的契約保證已見過的函數不會再次入列。內建操作改用變數圖的去重表，保留第一次遇到的順序。

嚴格實作由 329 增至 330 個。移除 `remember` 後，豁免程序由 205 減至 204 個，豁免內的敘述由 5,694 減至 5,685 條。[驗證與增量成本](AUDIT.md#185-可達性驗證與快取)

## 1.84

豁免程序把同一緩衝區的多個切片傳給有寫入契約的程序時，編譯器會利用固定起點或同一變數的相對位移，省去已證明分離的配對檢查。保留每個切片的邊界、運算溢位和引數求值順序。[借用規則](AUDIT.md#184-可寫切片的分離判斷)

嚴格實作由 326 增至 329 個。豁免程序仍有 205 個，豁免內的敘述由 5,690 增至 5,694 條。[快取與驗證成本](AUDIT.md#184-切片檢查與快取)

## 1.83

[運算式與名稱檢查](AUDIT.md#183-運算式型別與名稱綁定)新增六份契約，驗證運算子分類、運算元數量與型別、名稱可見範圍、依賴標記和陣列宣告選擇。變數、陣列與函數呼叫共用同一處敘述依賴檢查。

嚴格實作由 320 增至 326 個。豁免程序由 206 減至 205 個，豁免內的敘述由 5,705 減至 5,690 條。[建置與快取量測](AUDIT.md#183-型別驗證成本與增量建置)

## 1.82

[分詞器](compiler/syntax.cl)會拒絕程式圖中的行註解和與數字分離的負號。Codelang 原始碼仍可使用行註解及獨立的負號。非法字串跳脫與超過解碼長度上限的字串會在分詞時回報來源位置。程式圖的名稱有誤時，診斷會指向該名稱。

新增六個有嚴格契約的純函數。嚴格實作由 314 增至 320 個，豁免程序由 207 減至 206 個。新增分詞檢查與合併名稱讀取後，豁免內的敘述由 5,701 條增至 5,705 條。[分詞規則與驗證範圍](AUDIT.md#182-分詞與名稱檢查)

## 1.81

修正程式圖的版本號會接受 `01` 和 `02` 的問題。版本欄位只接受 `1` 或 `2`。Codelang 原始碼仍可寫 `-0001`。

[整數讀取](compiler/syntax.cl)共用同一個流程，由嚴格契約辨認正負號和引號、檢查前置零、逐位累積並還原正負號。嚴格實作由 311 增至 314 個，豁免程序由 210 減至 207 個，豁免本體由 5,709 條減至 5,701 條。[讀取規則與驗證範圍](AUDIT.md#181-整數讀取與程式圖版本)

## 1.80

原始碼、JSON 程式圖與 C 輸出共用[整數格式契約](compiler/numbers.cl)。契約涵蓋完整的有號 64 位元範圍，包括 JSON 大整數的引號和 C 最小負數的寫法。原生稽核也核對 10 個程序裡的 18 處呼叫。

移除 `emitLiteral` 後，豁免程序由 211 減至 210 個，豁免本體由 5,711 條減至 5,709 條。嚴格實作由 310 增至 311 個。[保證範圍與輸出驗收](AUDIT.md#180-整數輸出的契約)

## 1.79

驗證器比對線性算式時，先檢查表示是否精確、常數項是否符合要求，再取用兩列係數。收窄整數區間時，新的契約決定比較方向與可排除的候選端點，省去搜尋佇列的暫存讀寫。

嚴格實作由 308 增至 310 個。豁免程序仍有 211 個，豁免本體由 5,712 條減至 5,711 條。[比較規則與驗證範圍](AUDIT.md#179-線性式比對與固定端點)

## 1.78

[完整範圍的整數比較](examples/fits.cl) 可以辨認重新計算、交換加數和變更分組後仍相同的線性式。當兩個算式的係數完全相同，驗證器也能判斷常數相差一格時原有條件是否足夠。

嚴格實作從 307 增至 308 個，豁免程序維持 211 個。共用比較方向判斷省下 2 條豁免敘述，新增查找邏輯增加 5 條，合計 5,712 條。[推導規則及驗證限制](AUDIT.md#178-線性算式與完整整數範圍)

## 1.77

動態長度陣列的讀取、寫入與切片共用邊界檢查。[範例](examples/windows.cl) 使用平方作為起點，分支條件證明有足夠空間後，可安全寫入第二格並借用兩格。證明只在編譯時執行。

嚴格實作從 303 增至 307 個。合併 `proveIndex` 與 `bindStart` 後，豁免程序從 212 減至 211 個。剩餘空間的推導仍有部分由豁免程序執行，豁免本體從 5,691 增至 5,709 條。[推導規則及剩餘豁免](AUDIT.md#177-動態陣列的邊界證明)

## 1.76

[64 位元計數](examples/count_wide.cl) 可在任意非負 `i64` 上證明迴圈終止及結果正確。驗證器能從 `i < n` 推出 `1 + i <= n`。證明 `n - 1` 或 `-1 + n` 小於 `n` 時直接核對運算元，即使先前已有 96 筆算式記錄仍可成立。

嚴格實作從 299 增至 303 個。移除 `strictlyLess`，豁免程序從 213 減至 212 個。加入整數邊界推導後，豁免本體從 5,688 增至 5,691 條。[推導規則及剩餘豁免](AUDIT.md#176-整數步長與迴圈終止)

## 1.75

意圖、函數及緩衝區的名稱登記契約現在涵蓋來源位置。遇到重名時，正反向索引、總數和預留的來源位置都保持原樣。意圖和函數可共用名稱，仍各自查表。

合併兩段重複的宣告讀取流程，豁免程序從 214 減至 213 個，豁免本體從 5,694 條減至 5,688 條。嚴格實作維持 299 個，其中一份契約擴大了驗證範圍。[名稱登記的證明與稽核](AUDIT.md#175-名稱與來源位置登記)

## 1.74

當沒有寫入契約的程序只回傳一個算式，且後置條件直接指定相同算式時，編譯器可以直接證明結果相等與唯一。原本會收到 `proof-required` 的 128 項陣列加總範例現在可通過嚴格驗證。越界、溢位和可能除以零仍會被拒絕。

修正巢狀呼叫目標編號超過 512 時，`check` 成功但 `emit-c` 在輸出途中停止的問題。可用的函數編號仍為 1 到 1,024。若曾遇到這種 `runtime: argument-range` 錯誤，請從原始碼重新產生完整的 C，勿沿用失敗時的輸出。

嚴格實作從 297 增至 299 個。豁免程序仍為 214 個，豁免本體從 5,697 條減至 5,694 條。[證明條件與剩餘範圍](AUDIT.md#174-單一回傳與引數暫存)

## 1.73

編譯器在依賴排序時一併計算呼叫路徑上的陣列用量，移除原本會再掃一遍依賴圖的豁免程序 `resources`。沿用既有表格與快取檔。共用子函數、呼叫順序與最深 1,024 層呼叫的峰值都已核對。

嚴格實作增加到 297 個。豁免程序從 215 減至 214 個，豁免本體從 5,709 條減至 5,697 條。完整自驗用 558,427 步，比前一版多 3,851 步。[計算規則與驗證範圍](AUDIT.md#173-依賴排序與呼叫峰值)

## 1.72

驗證器能跨越相等關係，從相接的整數區間證明 `≤` 或 `≥`，並保留後續找到的嚴格關係。當正反兩個方向都成立時，能推出相等。[時間差範例](examples/elapsed.cl) 展示如何證明差值非負，並允許兩個時間相同。

嚴格核心增加四個實作，共 296 個。豁免程序仍為 215 個，豁免本體的敘述從 5,723 條降到 5,709 條。完整自驗從 561,871 步降至 554,576 步，沿用既有的佇列和快取檔案。[搜尋規則與驗證範圍](AUDIT.md#172-相接區間與搜尋方向)

## 1.71

大小關係查詢略過無法接上任何關係的反向搜尋。陣列讀取新增固定大小的記憶體索引，只有確認陣列、寫入版本和位置相同才使用提示。預設驗證預算不變，沒有新增磁碟快取。

`projectFact` 的證明從 102,035 步降至 28,982 步。嚴格核心增加五份契約後共 292 個實作，完整驗證從 683,519 步降至 561,871 步。豁免仍為 215 個程序，豁免本體增加 5 條敘述。[查詢規則與驗證範圍](AUDIT.md#171-關係搜尋與讀取快照)

## 1.70

`projectFact` 移出豁免清單。依據兩個前提的方向和 16 個係數更新區間兩端的運算，現在由嚴格契約驗證。`projectionFactor` 另行證明選取的係數組合。豁免程序從 216 降至 215，豁免本體減少 5 條敘述。

嚴格實作共 287 個。完整驗證核心增加 103,362 步，未修改的證明可從增量快取重用。[解法、成本與驗證範圍](AUDIT.md#170-仿射投影的端點更新)

## 1.69

範圍與唯一性驗證共用整數倍數推導。由 `x+y < 50` 可直接證明 `2*x+2*y+1` 適合索引 100 格陣列。支援負倍數與反向整數取整。合併兩條嚴格不等式時，略過無法收緊端點的兩種方向。[索引範例](examples/scaled_index.cl)

新增五份嚴格證明，合計 285 個嚴格實作。豁免仍為 216 個程序，豁免本體淨減 2 條敘述。[推導規則與限制](AUDIT.md#169-整數倍數與範圍驗證)

## 1.68

有契約的 `proc` 可以在最外層末尾加入 `proof { split x at 2; }`，將一個整數參數分成兩段驗證。原始碼、程式圖和變數依賴查詢都保留切分資訊。只改切點時重驗該實作，重用原本的 C 本體。[陣列索引範例](examples/split_index.cl)

輸入範圍初始化和切分端點新增四份嚴格證明，合計 280 個嚴格實作。豁免程序維持 216 個，豁免敘述淨減 6 條。[分段驗證的保證範圍](AUDIT.md#168-程序的分段驗證)

## 1.67

呼叫摘要將名稱編號減一，再依低五個位元算出每個名稱在列中的位置。去重表由 64 KiB 縮至 16 KiB。`callMask` 和 `traceCall` 的證明合計從 22,097 步降至 1,587 步，其他 274 份證明的步數不變。豁免維持 216 個。[算式與保證範圍](AUDIT.md#167-呼叫名稱的位元位置)

## 1.66

`context --locals` 和 `--links` 用每個名稱的一個位元記錄同一位置出現過的呼叫，省去重複掃描清單。摘要保留第一次出現的順序，運算式圖仍列出每次呼叫。

`callMask` 和 `traceCall` 通過嚴格驗證。嚴格實作增至 276 個，豁免降至 216 個。走訪運算式和清理跨位置的狀態仍有豁免。[呼叫清單的驗證範圍](AUDIT.md#166-呼叫清單去重)

## 1.65

單位相容性、整數常數的型別、乘除、指數相消和因子計數已納入嚴格核心。新增的稽核會檢查單位判定是否依賴某個特定名稱編號，並核對引數、索引、陣列更新和回傳值的單位來源。

嚴格實作由 269 增至 274 個。豁免由 218 降至 217 個，豁免內敘述淨減 5 條。文字解析與正規化輸出仍有豁免。[驗證範圍與限制](AUDIT.md#165-單位相容性與乘除)

## 1.64

資料流節點的編號分配、行號寫入和額滿處理已通過嚴格驗證。每個函數可有 32 個節點，含回傳。第 33 個節點會被拒絕，已登記的行號保持不變。嚴格實作增至 269 個，豁免從 219 降至 218 個。[節點配置的驗證範圍](AUDIT.md#164-資料流節點的配置)

## 1.63

每個專案可容納 1,024 個實作，直譯器可用 1,024 層有契約的呼叫。讀寫記錄沿用函數宣告的依賴位置，緩衝區上限維持 512 個。增量快取可容納 3,072 筆，仍以 2 MiB 為限，檔案數不變。[容量與驗證範圍](AUDIT.md#163-定義容量與讀寫依賴)

嚴格實作由 267 增至 268 個。豁免名單維持 219 個，豁免內敘述淨減 8 條。[自舉及增量建置量測](AUDIT.md#163-擴容成本與快取)

## 1.62

解析器的詞元位置、字串識別、向前預讀和游標更新已通過嚴格契約驗證。預讀遇到檔案結尾或表格最後一格時必須停住。嚴格實作增至 267 個，豁免從 221 降至 219 個，豁免內敘述減少 3 條。[游標驗證範圍](AUDIT.md#162-解析器的詞元游標)

## 1.61

判斷區域名稱是否和緩衝區、函數或內建操作衝突的 `globalName` 已通過嚴格契約驗證。編譯器的嚴格實作增至 263 個，豁免由 222 降至 221 個。豁免本體的敘述維持 5,750 條。[驗證範圍與限制](AUDIT.md#161-區域名稱與全域依賴的衝突)

## 1.60

Windows 編譯器會在記憶體內壓縮較大的增量快取，保留既有的使用者與編譯器綁定，不增加檔案數。同一專案的完整快取縮小 76.6%，重用證明和 C 本體的本機中位數從 127.2 降至 74.0 毫秒。[量測和驗證範圍](AUDIT.md#160-快取容量和增量耗時)

啟用快取的編譯器需要 Windows 8 或 Windows Server 2012 以上版本，建置時需連結 `cabinet`。升級後第一次使用會重建快取。兩個新增的原生函數已通過指定規則檢查。自舉編譯器仍有 262 個嚴格實作、222 個豁免程序。

## 1.59

相等比較在適用時只區分「相等」和「不同」。[查找範例](examples/lookup.cl)在 12 個編號中找出第一個相符位置，從超出 1,024 條路徑的預算降到只需 13 條。同一組不等關係也能在其中一方後來確定時，排除另一方不可能的端點。

[嚴格核心](AUDIT.md#豁免數量的變化)新增四個程序，嚴格實作從 258 增至 262 個。豁免仍有 222 個，豁免內的敘述增加 27 條。驗證自身的步數從 553,512 降到 533,665，未增加快取檔案數。

本機 Windows 量測中，重用完整快取輸出 C 時，開啟受保護快取的耗時增加。[分段量測](AUDIT.md#159-相等分支的成本)記錄了可重現的差距。

## 1.58

自舉編譯器的內建函數查詢和算術運算子選擇改用嚴格契約，新增名稱表初始化的逐格寫入保證。嚴格實作從 255 增至 258 個，豁免從 224 減至 222 個，[豁免本體的敘述](AUDIT.md#豁免數量的變化)淨減少 25 條。

原生稽核從執行期定義核對全部 21 個內建名稱、5 個算術運算子與呼叫端傳入的資料。增量建置也會追蹤三個嚴格實作及各自的入口，沿用現有兩份快取檔。

## 1.57

編譯器能從和差的比較反推兩個輸入的範圍。[出庫範例](examples/withdrawal.cl) 以期初與剩餘庫存的差計算實際出庫量，編譯時證明它等於申報量。即使個別輸入的最小值組合起來不符合前提，編譯器也能沿著已知關係調整候選值，再以原前提確認。

新增三個嚴格程序，分別驗證反推端點、空區間與候選值調整。嚴格實作從 252 增至 255 個。豁免仍有 224 個，[豁免內的敘述](AUDIT.md#豁免數量的變化)增加 39 條，主要用於走訪比較和調整候選值。

## 1.56

自舉編譯器從豁免程序呼叫有契約的實作時，會省去完整 i64 範圍的重複檢查。這讓編譯器本身少了 42 個陣列迴圈和 122 個純量檢查，仍保留全部 88 個前置條件。只要宣告的範圍排除一個端點，仍會檢查每個元素。

新增嚴格契約 `RangeGuard`。嚴格實作共 252 個，豁免維持 224 個，豁免內增加 2 條負責決定是否輸出檢查的敘述。[增量驗收](tests/incremental.py)也修正了同名函數造成快取容量案例在 1.55 被跳過的問題，已用兩版補驗。

## 1.55

編譯器可以從剩餘容量證明加法安全，並保留總量與當次容量的關係。[庫存範例](examples/capacity.cl) 的兩個加數各自都能取到 i64 最大值。只要入庫量不超過剩餘空間，就能證明總量不會溢位或超出容量。差值也能沿用移項前的比較，嚴格不等式會保留一個整數的差距。

加減法的端點處理、比較規則與資料列選取已納入嚴格驗證。嚴格實作從 246 個增加至 251 個。移出兩個豁免，新增一個查找已知比較的豁免，[豁免程序](AUDIT.md#豁免數量的變化)從 225 個降至 224 個，豁免內的敘述從 5,694 條增至 5,707 條。

## 1.54

編譯器能根據除數範圍和餘數上限，證明乘積的正下界或負上界。若比較嚴格，還能證明乘積越過原被除數至少一個整數。[裝箱範例](examples/packed_units.cl) 示範如何用除法規格證明最少出貨件數。

乘法和除法共用的四端點程序 `hull` 已通過嚴格驗證。合併原先分散的乘積裁切與初始化契約後，嚴格實作維持 246 個。豁免由 226 個程序減至 225 個，[豁免內的敘述](AUDIT.md#豁免數量的變化)由 5,697 條減至 5,694 條。編譯器驗證自身核心的步數減少約 5.4%。

## 1.53

可以用除法寫出有號乘法的安全條件。即使兩個參數都有完整的 64 位元範圍，編譯器也能根據除數的正負與商的比較，證明[乘積在指定範圍內](examples/bounded_product.cl)。上下界分別證明，運算元交換順序也適用。驗證器用這條規則證明自己的係數縮放。

乘積端點處理 `productEnd` 已通過嚴格驗證。嚴格實作由 240 個增至 246 個，豁免程序由 227 個減至 226 個。尋找先前的除法與組合證據仍在豁免的 `multiply` 內，[豁免敘述](AUDIT.md#豁免數量的變化)合計由 5,691 條增至 5,697 條。

## 1.52

驗證器直接為符號值配置副本，省去建立零值再覆寫 16 個係數的步驟。配置契約要求來源仍然有效，並區分兩種用途。新增副本取得新的位置，保存條件只能使用預留的位置。配置失敗不會推進計數。每次重用位置都要清除舊的操作及兩個運算元。

移除原有的 `clone`，嚴格驗證實作由 238 個增加到 240 個，豁免程序由 228 個減至 227 個。[豁免內的敘述](AUDIT.md#豁免數量的變化)由 5,695 條減至 5,691 條。選取欄位與執行複製的 `copyVal` 仍有豁免。

## 1.51

編譯器只查相等關係時，若起點與任何有效等式都沒有連接，就能省去反向搜尋。處理 64 個無關餘數之後，現在仍能在原有預算內證明 `a == b` 時 `a%7 - b%7` 必定為零。只知道 `a <= b` 仍不足以證明這個結果。

雙向查詢改用同一張表記錄走訪狀態，少用 776 位元組。合併查詢結果與佇列寫入有嚴格契約。整段走訪仍有豁免，豁免程序維持 228 個，[豁免內的敘述](AUDIT.md#豁免數量的變化)從 5,701 條減至 5,695 條。

## 1.50

借入陣列可在[有界迴圈](README.md#在迴圈中寫回陣列)中直接更新，也可以交給另一個程序更新。寫入仍須與 `updates` 指定的入口值及位置逐項相符。每次進入這類迴圈，驗證器最多追蹤 16 次迭代，之後還要證明會退出。只寫區域陣列的迴圈繼續用歸納法。

自舉編譯器已用迴圈取代四組各 16 行的賦值。改用依實際寫入次序分配的紀錄後，靜態緩衝容量減少 786,296 位元組。`requireWrite` 納入契約驗證，豁免程序由 229 個降至 228 個。處理迴圈的驗證流程仍有豁免，[豁免內的敘述](AUDIT.md#豁免數量的變化)由 5,690 條增至 5,701 條。

從 1.49 升級時，請重新執行 CMake 設定。舊編譯器不接受借入陣列的迴圈寫入，CMake 會自動改用隨附的 C 種子。

## 1.49

將 `arbitrary`、`entryValue`、`remainderRange` 納入嚴格驗證。**豁免由 232 個降到 229 個，豁免本體的敘述由 5,694 條降到 5,690 條。** [逐版統計](AUDIT.md#豁免數量的變化) 列出各程序的增減。

編譯器現在可證明[按份數取用整數商](README.md#按份數取用整數商)不會溢位。驗證器先比對相同的運算元，再查詢已知的等式。每條路徑最多記錄 96 個算式，連同座標欄位共增加 1,152 位元組靜態容量。驗證的步數上限仍為一百萬。

**從 1.48 自舉**時，舊編譯器無法證明新版使用的乘積界限。用 CMake 重新設定專案會自動選用本版附帶的 C 種子。若要手動指定從種子建置，可在設定時加上 `-DCL_HOST_COMPILER=`。

## 1.48

將 `recordWrite` 和 `maskWrite` 納入嚴格驗證。**豁免從 234 個降到 232 個，豁免內的敘述仍有 5,694 條。** 這兩個程序移出 20 條敘述，其餘豁免程序合計增加 20 條。[逐版統計](AUDIT.md#豁免數量的變化) 列出各項增減。現在即使迴圈的寫入位置隨輸入改變，只要能從索引範圍證明某格不會被寫入，就能[保留該格的舊值](README.md#哪些陣列值會保留)。寫入紀錄改用單一整數保存三個欄位，編譯器的靜態緩衝容量減少約 2.12 MiB。

## 1.47

將 `mentions`、`executable`、`planFlow` 和 `initBody` 納入嚴格驗證。自舉編譯器的豁免從 238 個降到 234 個，豁免本體中的敘述從 5,716 條減到 5,694 條。新的契約記錄運算式是否含 `result`、證明敘述之後的第一條可執行指令，以及分支和迴圈的返回位置。直譯、C 輸出及增量編譯共用這些位置，無需另建跳轉表。[審查紀錄](AUDIT.md#147-運算式比對與執行順序) 說明仍依賴豁免程序的部分。

## 1.46

**曾使用 1.45 的專案，請用 1.46 或更新版本重新驗證及建置。** 已確認 1.45 即使用 `--strict`，也可能放行宣告只能回傳 `0`、實際卻能回傳 `1` 的程式。舊版會依照同一函數先前路徑消耗的步數，決定是否嘗試證明兩個值相等。這會改變後續分支的順序，兩次呼叫相同函數時可能漏驗其中一條路徑。

相等推理只看當前路徑的狀態，重播時會核對呼叫位置與運算式。總步數用完就拒絕驗證。換用新編譯器後，增量建置會捨棄舊版證明並重新計算。若已有生成的 C 或執行檔，請從原始碼重新建置。自舉編譯器的豁免從 240 個降到 238 個，豁免本體內的敘述從 5,744 條降到 5,716 條。[審查紀錄](AUDIT.md#146-驗證器的分支重播) 列出重現條件及剩餘的驗證邊界。

## 1.45

將 `addLocal`、`localIndex`、`linkView` 改為有契約的程序。編譯器先核對作用域和名稱，再依已記錄的位置排列資料流節點。自舉編譯器的豁免從 243 個降到 240 個，豁免本體內的敘述卻從 5,721 條增到 5,744 條。[逐版統計](AUDIT.md#豁免數量的變化) 分開追蹤兩者。

## 1.44

能直接證明 [相鄰整數相乘](examples/adjacent.cl) 的結果非負，並能驗證 [六十億件物品的跨組配對數](examples/cross_pairs.cl) 不會超出 64 位元帶符號整數。兩個例子都只用一條符號路徑，不需要列舉輸入或手動切分範圍。

## 1.43

新增 [`context --links`](README.md#追蹤每次呼叫的引數)。即使同一行兩次呼叫相同函數，AI 也能分辨每次傳入哪個變數、對應到哪個參數，以及哪個陣列可能被改寫。可以只查單一變數，不需要展開整個呼叫樹。

## 1.42

能在同一份契約中驗證多層編碼與解碼。編譯器已用這項能力證明每個詞元的來源位置、種類和文字編號都能還原。驗證器也能利用已證明相等的除數重組商和餘數，或消去互逆的加減運算。內層算式仍須先通過溢位檢查。

## 1.41

讓原始碼和 JSON 程式圖共用運算元的讀取與登記規則。每個運算元都要先完成，才能連到新節點。詞元表容量提高到 1,048,576 格，編譯器的全部靜態緩衝區合計減少 1,044,504 位元組。乘法消項現在能辨認 `-1` 與 `-(1)` 表示同一個係數。

## 1.40

修正兩個會讓相同程式得到不同驗證結果的問題。移動無關函數時，先前函數花掉的步數不再決定後一份證明能否嘗試相等推導。調換 `let` 的宣告位置時，編譯器依目前綁定的值識別候選集合。另修正從不同工作目錄執行增量建置時可能引用不同 C 標頭的問題。

## 1.39

將 Windows 版增量快取的 10 個函數納入建置檢查。載入時驗證每筆記錄的欄位和長度，遇到重複的群組與名稱就捨棄整份索引。快取開啟失敗不能寫回，已提交的快取也不能再次提交。[審查紀錄](AUDIT.md) 列出檢查範圍與前提。

## 1.38

加入 C 執行期的檔案讀寫邊界、輸出緩衝區所有權及文字轉換檢查。

## 1.37

讓每處文字常值在首次執行時取得編號，後續直接重用。[本機量測](AUDIT.md#137-文字常值)中，完整檢查編譯器自身的中位數由 135.6 ms 降至 108.5 ms，來源不變的增量檢查由 56.4 ms 降至 42.7 ms。當時編譯器為文字常值配置 14,128 位元組的靜態儲存空間，磁碟快取檔數不變。

## 1.36

依陣列分別核對宣告和實際寫入次數，驗證更新紀錄。

## 1.35

驗證命令列的引數配置，運算式節點上限提高到 65,535。

## 1.34

驗證仿射式的完整倍數關係，明列相等判斷所用的運算元。

## 1.33

從目前路徑的仿射等式證明輸入的固定範圍。

## 1.32

以聯立仿射等式尋找整數輸入，核對入口條件確有解。

## 1.31

依名稱為依賴清單建立索引。

## 1.30

以有限的路徑證據核對算術運算式相等。

## 1.29

以 C 啟動自舉編譯器，具備契約驗證、增量編譯和跨檔案的依賴圖。

## 舊專案升級

從 1.21 升級時，若有契約的呼叫者宣告在被呼叫者之前，舊的副作用基準可能因排序不同而報 `effect-mismatch`。可用 `preview-effects` 另存候選內容，按名稱核對每筆讀寫、呼叫與豁免，再決定是否更新。編譯器不會自行覆蓋舊基準。
