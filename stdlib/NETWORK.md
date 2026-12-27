# 可取消的 TCP 串流事件

[事件專案](network.clproj)將一個 TCP 資源綁定為具名外部來源 `tcpStream`。一份狀態對應一個 socket。監聽端每接受一條連線，就為新連線建立獨立的狀態。兩個 AMD64 平台都能建置、重播和查詢。

```sh
./clself events stdlib/network.clproj --separate
./clself context stdlib/network.clproj --links
./clself context stdlib/network.clproj socketEvent total --links
./clself enums stdlib/network.clproj
./clself build stdlib/network.clproj socketEvent --strict --separate --library -o tcp.so
./clself build stdlib/network_replay.clproj socketEvent --separate -o replay
./replay 3 7 4 6 10 6
# 6 3 7 10 0 0
sh tests/amd64_network.sh ./clself
```

上例已連線、收過 7 個位元組、送過 4 個。本次要求送 10 個，實際只送出 6 個。輸出依序為結果、階段、累計接收量、累計送出量、清空後的操作與請求長度。下一次從尚未送出的後綴繼續。

## 綁定方式

[處理函數](network.cl)採用[版本 2 介面](../tools/ABI.md)。傳入六個整數格。前五格是階段、累計接收與送出量、操作、請求長度。最後一格接收結果。初態全零，兩個累計量各自上限為 9,000,000,000,000,000,000。資料傳輸的請求長度為 1 至 1,048,576 個位元組，其餘操作必須為零。

每次先檢查事件不變式。操作不符目前階段、大小不合或計數空間不足時，在呼叫提供者之前拒絕。提供者同步讀取前五格的副本，嘗試一次非阻塞操作，填入一格帶正負號的結果並回傳格數 1。回呼的回傳值和回覆格是兩個不同的欄位。入口的 ABI 狀態為零才可採用結果。若外部副作用已發生而 ABI 回覆失敗，應捨棄連線，不能盲目重送。

| 操作 | 起始階段 | 成功後 |
| --- | --- | --- |
| 0 Idle | 任意 | 不改動 |
| 1 Listen | 0 Fresh | 1 Listening |
| 2 Connect | 0 或 2 Connecting | 3 Open，尚未完成時為 2 |
| 3 Accept | 1 | 保留監聽端，用獨立狀態接管新連線 |
| 4 Adopt | 0 | 3 |
| 5 Receive | 3 | 更新接收量，收到 EOF 後為 4 Ended |
| 6 Send | 3 或 4 | 更新送出量，允許對端結束傳送後回寫 |
| 7 Cancel | 0 至 4 | 5 Cancelled |
| 8 Close | 任意 | 7 Closed，重複關閉有效 |

| 回覆格 | 含義與下一步 |
| --- | --- |
| 正數 | 本次實際傳輸量。僅移動對應游標，禁止超過請求長度 |
| 0 | 非資料操作成功。讀寫收到零被視為錯誤，正常讀取結束應用 −2 |
| −1 | 尚未就緒。輪到此連線時再試 |
| −2 | 正常讀取結束 |
| −3 | 本次期限已到。保留連線與游標，應用可更換期限重試 |
| −4 | 取消。停止傳輸並關閉 |
| −5 | 操作失敗或回覆不合法，進入 6 Failed，僅做清理 |

所有回覆都會消耗當次請求。取消、失敗及關閉後拒絕再次收發。關閉本身若失敗，回傳 −5 並維持關閉狀態。超出 ABI 回覆型別範圍時由入口直接拒絕。

## 選用的 .NET 宿主

[IPv4 TCP 配接](../tools/Tcp.cs)以 `socketEvent` 匯出位址建立 `CodelangTcp`。每個資源使用單一擁有執行緒，禁止並行或巢狀呼叫。每次呼叫傳回上表的結果。接收和送出接受陣列、偏移及長度。使用者須保留未送出的後綴，只有接收量指定的前綴有效。

- `Listen` 與 `Accept(out child)` 管理監聽端。`Connect` 若回覆 −1，使用相同端點繼續輪詢。已連線後用 `Receive` 與 `Send`。
- 可傳入 `CancellationToken` 與 `CodelangTcp.After(ms)` 建立的單調時鐘絕對期限。同一筆等待沿用同一個期限。每次派送先檢查取消，再檢查期限。進行中的一次傳輸若已成功，先記下實際進度。外部執行緒可要求取消，擁有者須繼續派送才能觀察到它。
- 每條連線在每輪只做有界的工作。回覆 −1 時先服務其他連線。宿主負責排程、公平性與重試。用 `Cancel` 停止，`Close` 關閉，`Dispose` 釋放回呼與資源。最後一條連線釋放後才卸載函式庫。

## 保證與驗收

依賴圖中的 `foreign(tcpStream)` 表示向宿主讀取操作結果。可追蹤階段、操作、長度、計數與回覆。網路實際收發、緩衝區內容、計時器、端點、回覆是否真實與資料是否送達都在此圖及證明之外。程式驗證的是合法的派送條件、特定回覆下的計數及生命週期。TCP 為位元組串流，應用仍需自行處理訊息邊界。

```powershell
pwsh -NoProfile -File tests/amd64_network.ps1 -Compiler .\clself.exe
```

[Windows 驗收](../tests/amd64_network.cs)及 [Linux 呼叫端](../tests/amd64_network.c)都只在回送介面開啟臨時埠。Linux 若有 Clang，可用 `sh tests/amd64_network.sh ./clself clang` 加跑獨立 C 宿主。兩個用戶端同時連線，第一條傳輸到 3 個位元組後暫時不給送出額度，第二條先完成。恢復後核對分段資料、結束、取消與關閉前後的回呼次數。背壓用額度模擬。Windows 使用實際時鐘與排程取消，Linux 另注入逾時和取消回覆。[純重播](../tests/amd64_network.sh)核對不合法的回覆、操作順序、半關閉與計數上限。
