# 分區工作、取消與匯合

[工作專案](jobs.clproj)提供兩個受檢入口。用一至四個工作者對共用唯讀的矩陣與頂點快照做相同變換，每個工作者只寫自己負責的索引範圍。模型只在整批成功後更新。兩個 AMD64 平台都能直接建置，不需外部原生工具鏈。

```sh
./clself context stdlib/jobs.clproj jobGate done --links
./clself context stdlib/jobs.clproj jobVertex index --links
./clself build stdlib/jobs.clproj jobGate --strict --separate --library -o gate.so
./clself build stdlib/jobs.clproj jobVertex --strict --separate --library -o vertex.so
sh tests/amd64_jobs.sh ./clself
```

選用的 [PowerShell 7 示範](../tools/Jobs.ps1)在 Windows AMD64 用下列指令查詢實際工作範圍、同步點，並比較一個和四個工作者。

```powershell
pwsh -File tools/Jobs.ps1 -Compiler .\clself.exe -Count 262147 -Plan
pwsh -File tools/Jobs.ps1 -Compiler .\clself.exe -Count 262147
```

[.NET 介面](../tools/Jobs.cs)提供 `Partition` 和接受自訂分區的建構式。`Describe()` 列出同一份計畫的來源、寫入範圍和完成依賴。`Transform(input,matrix,token)` 接受依 XYZ 排列的頂點和 12 個逐列排列的仿射矩陣元素，回傳完整新陣列。建立快照期間呼叫者須保持資料不變。用其他執行緒的 `CancellationTokenSource.Cancel()` 取消。呼叫端應保留舊引用直到成功回傳。

## 契約與布局

- [jobGate](jobs.cl) 用[版本 1](../tools/ABI.md)的 18 個整數格。依序為階段、四個完成位元、操作、工作編號、是否成功、四個起點、四個終點、頂點數及結果。初態與完成位元均為零。工作編號為 0 至 3，頂點數為 1 至 1,048,576。回傳新階段。
- 起點包含在範圍內，終點排除。第一個起點為零，最後一個終點等於頂點數。各段可以是空的，每段終點必須等於下一段起點。由此拒絕重疊、缺口與越界。空段無須建立執行緒，由協調者回報完成。
- [jobVertex](job_vertex.cl) 有 23 格。前四個整數是 Start 的結果、分區起點、分區終點和索引。隨後是 12 格矩陣、3 格輸入及 3 格輸出，均為 binary64。末格為整數零。索引必須落在該分區，計算呼叫 [transformPoint](matrix.cl)。每個工作者單獨持有一個呼叫框架。
- 在受檢程式內呼叫上述函數須證明前置條件。從原生宿主呼叫時由入口先檢查參數，拒絕時不寫回。程式可用 `enums stdlib/jobs.clproj` 核對編號。

| 操作 | 允許的階段與效果 |
| --- | --- |
| 0 Start | 0 Fresh，檢查完整分區，進入 1 Running |
| 1 Stop | 1 或 2，進入 2 Stopping，仍須等待工作者 |
| 2 Arrive | 1 或 2，工作結束後回報一次。失敗會進入 2 |
| 3 Join | 1 或 2，四個完成位元都為 1 才能匯合。成功轉 3 Published，停止則轉 4 Discarded |
| 4 Read | 只允許在 3 讀取完成的結果 |
| 5 Drop | 3 或 4 且全部完成，轉 5 Released。成功的結果已交給呼叫端 |

## 保證與限制

編譯器檢查分區條件、工作點索引、數值算式、完成紀錄與狀態轉移。原生執行緒、分配實際儲存空間、維持計畫不變、如實配對索引和記憶體、取消訊號以及回報真正的執行緒退出由宿主負責。任意原生宿主自行偽造狀態或共用可寫框架時，契約無法保證沒有資料競爭。

協調者獨占狀態，等待所有已啟動的執行緒退出後才逐一回報。工作者在頂點之間檢查取消，最後一次取消檢查在 Join 之前。晚於此判定的取消可能收到已完成的結果。工作失敗、取消或協調者等待時被中斷都不得發布半成品。關閉函式庫前須等待所有呼叫結束。

## 直接驗收

[重播](../tests/amd64_jobs.sh)先檢查分區、過早讀取、重複完成、匯合和釋放，再把受檢呼叫的第二段起點往前移一格，要求編譯器拒絕重疊。Linux 如已有 Clang，可另用 `sh tests/amd64_jobs.sh ./clself clang` 執行[獨立 pthread 驗收](../tests/amd64_jobs.c)。Clang 只用於這個選用的 C 呼叫端。

下表為 262,147 個頂點的一次本機觀察，單位為毫秒。均核對每個座標與全部位元，在第一個頂點後從主執行緒取消，另向一個工作者注入非有限值。兩次都保留原場景。

| 環境 | 1 工作者 | 4 工作者 |
| --- | ---: | ---: |
| Windows AMD64，.NET | 49.54 | 13.74 |
| Linux AMD64，WSL，pthread | 34.41 | 9.54 |

兩個宿主的計時均包含建立及匯合執行緒。.NET 另含資料快照與暫存輸出配置，pthread 使用預先配置的陣列。結果會受資料量、排程和硬體影響。
