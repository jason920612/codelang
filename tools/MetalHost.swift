// Optional macOS host for clself --target metal-compute.
// Use only trusted, compiler-generated Metal source.
import Foundation
import Metal

struct Failure: Error, CustomStringConvertible {
    let description: String
    init(_ message: String) { description = message }
}

let maxLanes = 4_194_240

func read(_ url: URL, limit: Int) throws -> Data {
    let file = try FileHandle(forReadingFrom: url)
    defer { try? file.close() }
    var data = Data()
    while let chunk = try file.read(upToCount: min(65536, limit + 1 - data.count)), !chunk.isEmpty {
        data.append(chunk)
        if data.count > limit { throw Failure("File too large: \(url.lastPathComponent)") }
    }
    return data
}

func compileKernel(_ device: MTLDevice, _ source: String) throws -> MTLComputePipelineState {
    let library = try device.makeLibrary(source: source, options: nil)
    guard let kernel = library.makeFunction(name: "codelang_compute") else {
        throw Failure("Missing codelang_compute")
    }
    let pipeline = try device.makeComputePipelineState(function: kernel)
    guard pipeline.maxTotalThreadsPerThreadgroup >= 64 else {
        throw Failure("Need 64 threads per group")
    }
    return pipeline
}

func dispatch(_ encoder: MTLComputeCommandEncoder, _ pipeline: MTLComputePipelineState,
              _ src: MTLBuffer, _ dst: MTLBuffer, _ constants: SIMD4<UInt32>, _ groups: Int) {
    var bounds = constants
    encoder.setComputePipelineState(pipeline)
    encoder.setBytes(&bounds, length: MemoryLayout.size(ofValue: bounds), index: 2)
    encoder.setBuffer(src, offset: 0, index: 0)
    encoder.setBuffer(dst, offset: 0, index: 1)
    encoder.dispatchThreadgroups(MTLSize(width: groups, height: 1, depth: 1),
                                 threadsPerThreadgroup: MTLSize(width: 64, height: 1, depth: 1))
}

// One trusted child process per Buffers.ps1 queue. Only the explicitly
// selected shader and uploaded bytes cross stdin. No host paths on the wire.
private let magic = 0x31474c43
private func words(_ values: [Int]) -> Data {
    values.map { UInt32($0).littleEndian }.withUnsafeBytes { Data($0) }
}
private func receive(_ n: Int, allowEOF: Bool = false) throws -> Data {
    var data = Data()
    while data.count < n {
        guard let part = try FileHandle.standardInput.read(upToCount: min(n - data.count, 65536)),
              !part.isEmpty else {
            if data.isEmpty && allowEOF { return data }
            throw Failure("Truncated Metal request")
        }
        data.append(part)
    }
    return data
}
private func reply(_ sequence: Int, _ status: Int, _ data: Data) throws {
    let output = FileHandle.standardOutput
    try output.write(contentsOf: words([magic, sequence, status, data.count]))
    if !data.isEmpty { try output.write(contentsOf: data) }
}

private final class Region {
    let buffer: MTLBuffer
    let storage: Bool
    var initialized = 0, lastUse = 0, lastWrite = 0
    var uses = [0, 0]
    init(_ buffer: MTLBuffer, _ role: Int) {
        self.buffer = buffer
        storage = role & 32 != 0
    }
    func check(_ offset: Int, _ bytes: Int, write: Bool) throws {
        guard bytes > 0, offset <= initialized,
              offset + bytes <= (write ? buffer.length : initialized) else {
            throw Failure("Metal buffer range")
        }
    }
}

private final class MetalQueue {
    private let devices = MTLCopyAllDevices()
    private var queue: MTLCommandQueue?
    private var second: MTLCommandQueue?
    private var events = [MTLEvent]()
    private var kernel: MTLComputePipelineState?
    private var copyBytes: MTLComputePipelineState?
    private var regions = [Int: Region]()
    private var pending = [Int: MTLCommandBuffer]()
    private var submitted = 0, completed = 0
    private func describe(_ device: MTLDevice) -> String {
        "Metal \(device.name) unified=\(device.hasUnifiedMemory) maxBufferBytes=\(device.maxBufferLength) " +
        "recommendedBytes=\(device.recommendedMaxWorkingSetSize)"
    }
    private func region(_ id: Int) throws -> Region {
        guard let item = regions[id] else { throw Failure("Unknown Metal buffer") }
        return item
    }

    // macOS blits require all three byte values to be multiples of four.
    // Use disjoint, strided byte lanes for unaligned regions. The 31-bit
    // length plus the capped grid stride cannot overflow a uint.
    private func bytePipeline(_ device: MTLDevice) throws -> MTLComputePipelineState {
        if let copyBytes { return copyBytes }
        let state = try compileKernel(device, """
        #include <metal_stdlib>
        using namespace metal;
        kernel void codelang_compute(device const uchar* src [[buffer(0)]],
             device uchar* dst [[buffer(1)]], constant uint4& span [[buffer(2)]],
             uint lane [[thread_position_in_grid]]) {
            for (uint i = lane; i < span.z; i += span.w)
                dst[span.y + i] = src[span.x + i];
        }
        """)
        copyBytes = state
        return state
    }

    private func submit(_ op: Int, _ p: [Int], _ queue: MTLCommandQueue) throws {
        let source = try region(p[0]), target = try region(p[1])
        let groups = p[5], tick = p[7]
        let hazards = (source.lastWrite > 0 ? 1 : 0) |
                      (target.lastUse > target.lastWrite ? 2 : 0) |
                      (target.lastWrite > 0 ? 4 : 0)
        guard source !== target, tick == submitted + 1, hazards == p[6],
              (1...65535).contains(groups) else { throw Failure("Metal dependency mismatch") }
        let lane = second == nil ? 0 : submitted % 2
        let peer = 1 - lane
        var waitFor = 0
        if second != nil {
            let writer = source.lastWrite
            waitFor = max(writer % 2 == submitted % 2 ? writer : 0, target.uses[peer])
            guard p.count == 9, p[8] == waitFor else { throw Failure("Metal wait mismatch") }
        }
        let src = source.buffer, dst = target.buffer
        let start = op == 9 ? 0 : p[2], offset = op == 9 ? 0 : p[3]
        let bytes = op == 9 ? p[2] * 4 : p[4]
        try source.check(start, bytes, write: false)
        try target.check(offset, bytes, write: true)
        // Drop finished command objects during long bursts. This never waits
        // or advances the public AMD64 completion counter.
        if pending.count >= 64 { try advance(to: 0) }
        let selected = lane == 0 ? queue : second
        guard let command = selected?.makeCommandBuffer() else { throw Failure("No Metal command buffer") }
        if waitFor > 0 { command.encodeWaitForEvent(events[peer], value: UInt64(waitFor)) }
        if op == 9 {
            guard source.storage, target.storage, let kernel,
                  p[3] == src.length, p[4] == dst.length, groups == (p[2] + 63) / 64,
                  let encoder = command.makeComputeCommandEncoder() else {
                throw Failure("Invalid Metal dispatch")
            }
            dispatch(encoder, kernel, src, dst, SIMD4(UInt32(p[2]), UInt32(p[3]), UInt32(p[4]), 0), groups)
            encoder.endEncoding()
        } else {
            let aligned = (start | offset | bytes) & 3 == 0
            guard groups == min(65535, (bytes + 63) / 64), aligned == (op == 7) else {
                throw Failure("Invalid Metal copy plan")
            }
            if aligned {
                guard let encoder = command.makeBlitCommandEncoder() else { throw Failure("No blit encoder") }
                encoder.copy(from: src, sourceOffset: start, to: dst, destinationOffset: offset, size: bytes)
                encoder.endEncoding()
            } else {
                let copy = try bytePipeline(queue.device)
                guard let encoder = command.makeComputeCommandEncoder() else { throw Failure("No copy encoder") }
                let span = SIMD4(UInt32(start), UInt32(offset), UInt32(bytes), UInt32(groups * 64))
                dispatch(encoder, copy, src, dst, span, groups)
                encoder.endEncoding()
            }
        }
        if second != nil { command.encodeSignalEvent(events[lane], value: UInt64(tick)) }
        command.commit()
        source.uses[lane] = tick
        target.uses[lane] = tick
        target.uses[peer] = 0
        pending[tick] = command
        submitted = tick
        source.lastUse = tick
        target.lastUse = tick
        target.lastWrite = tick
        target.initialized = max(target.initialized, offset + bytes)
    }

    // Retire only a contiguous prefix. Never report an errored command
    // as completed, even when a later command already finished.
    private func advance(to wanted: Int) throws {
        guard wanted <= submitted else { throw Failure("Unknown Metal serial") }
        while completed < submitted {
            guard let command = pending[completed + 1] else { throw Failure("Missing Metal command") }
            if completed < wanted { command.waitUntilCompleted() }
            switch command.status {
            case .completed:
                completed += 1
                pending.removeValue(forKey: completed)
            case .error:
                throw command.error ?? Failure("Metal command failed")
            default:
                guard completed >= wanted else { throw Failure("Incomplete Metal command") }
                return
            }
        }
    }

    private func execute(_ op: Int, _ p: [Int], _ size: Int) throws -> Data {
        guard size == 0 || op == 2 || op == 5 else { throw Failure("Unexpected payload") }
        if op == 1 && queue == nil {
            return Data(devices.map(describe).joined(separator: "\n").utf8)
        }
        if op == 2 && queue == nil {
            guard devices.indices.contains(p[0]), devices[p[0]].hasUnifiedMemory,
                  size <= 8_388_608 else { throw Failure("Invalid Metal device or shader size") }
            let device = devices[p[0]]
            guard let selected = device.makeCommandQueue() else { throw Failure("No Metal queue") }
            if size != 0 {
                guard let text = String(data: try receive(size), encoding: .utf8) else {
                    throw Failure("Invalid Metal shader text")
                }
                kernel = try compileKernel(device, text)
            }
            queue = selected
            return Data(describe(device).utf8)
        }
        guard let queue else { throw Failure("No selected Metal device") }
        let id = p[0]
        switch op {
        case 12, 13:
            guard second == nil, submitted == 0, regions.isEmpty else { throw Failure("Invalid queue negotiation") }
            guard let other = queue.device.makeCommandQueue(),
                  let firstEvent = queue.device.makeEvent(), let secondEvent = queue.device.makeEvent()
            else {
                if op == 13 { return words([1]) }
                throw Failure("Metal parallel queues unavailable")
            }
            second = other
            events = [firstEvent, secondEvent]
            if op == 13 { return words([2]) }
        case 3:
            guard id > 0, regions[id] == nil, p[1] > 0, p[1] <= queue.device.maxBufferLength,
                  p[2] & ~240 == 0,
                  let buffer = queue.device.makeBuffer(length: p[1],
                      options: [.storageModeShared, .hazardTrackingModeTracked]),
                  buffer.length == p[1] else { throw Failure("Invalid Metal allocation") }
            regions[id] = Region(buffer, p[2])
        case 4:
            let item = try region(id)
            guard item.lastUse <= completed else { throw Failure("Metal buffer in use") }
            regions.removeValue(forKey: id)
        case 5, 6:
            let item = try region(id)
            let offset = p[1], bytes = p[2], writing = op == 5
            try item.check(offset, bytes, write: writing)
            guard (writing ? item.lastUse : item.lastWrite) <= completed else {
                throw Failure("Metal host access before completion")
            }
            let address = item.buffer.contents().advanced(by: offset)
            if !writing {
                // The allocation stays live and immutable until reply returns.
                return Data(bytesNoCopy: address, count: bytes, deallocator: .none)
            }
            guard size == bytes else { throw Failure("Metal upload length") }
            var done = 0
            while done < bytes {
                let chunk = try receive(min(65536, bytes - done))
                chunk.copyBytes(to: address.advanced(by: done).assumingMemoryBound(to: UInt8.self), count: chunk.count)
                done += chunk.count
            }
            item.initialized = max(item.initialized, offset + bytes)
        case 7...9:
            try submit(op, p, queue)
        case 10:
            try advance(to: id)
            return words([completed])
        case 11:
            try advance(to: submitted)
            regions.removeAll()
        default:
            throw Failure("Unknown Metal operation")
        }
        return Data()
    }

    func serve() throws {
        defer { for command in pending.values { command.waitUntilCompleted() } }
        var sequence = 1
        while true {
            let header = try receive(48, allowEOF: true)
            if header.isEmpty { return }
            let values = header.withUnsafeBytes { raw in
                (0..<12).map { Int(UInt32(littleEndian: raw.loadUnaligned(fromByteOffset: $0 * 4, as: UInt32.self))) }
            }
            guard values[0] == magic, values[1] == sequence, values.allSatisfy({ $0 <= 2147483647 }) else {
                throw Failure("Invalid Metal frame")
            }
            let op = values[2]
            do {
                try autoreleasepool {
                    var arguments = Array(values[4...])
                    if second != nil && (7...9).contains(op) {
                        let extra = try receive(4)
                        let wait = extra.withUnsafeBytes { UInt32(littleEndian: $0.loadUnaligned(as: UInt32.self)) }
                        arguments.append(Int(wait))
                    }
                    let data = try execute(op, arguments, values[3])
                    try reply(sequence, 0, data)
                }
            } catch {
                try? reply(sequence, 1, Data(String(describing: error).utf8.prefix(4096)))
                throw error
            }
            if op == 1 || op == 11 { return }
            sequence = sequence == 2147483647 ? 1 : sequence + 1
        }
    }
}

struct Kernel {
    let device: MTLDevice
    let queue: MTLCommandQueue
    let pipeline: MTLComputePipelineState

    init(_ device: MTLDevice, _ url: URL) throws {
        guard let text = String(data: try read(url, limit: 8_388_608), encoding: .utf8),
              let queue = device.makeCommandQueue() else { throw Failure("Invalid source or no queue") }
        let pipeline = try compileKernel(device, text)
        self.device = device
        self.queue = queue
        self.pipeline = pipeline
    }

    // On the second pass, read the first result and overwrite the original.
    // Serial dispatch and tracked buffers enforce the RAW and WAR in gpuPair.
    func run(_ input: Data, groups: Int, twice: Bool) throws -> (Data, Data?) {
        let bytes = input.count
        let lanes = bytes / 4
        guard bytes % 4 == 0, (1...maxLanes).contains(lanes),
              groups == (lanes + 63) / 64, bytes + 256 <= device.maxBufferLength else {
            throw Failure("Invalid word count or group plan")
        }
        let options: MTLResourceOptions = [.storageModeShared, .hazardTrackingModeTracked]
        guard let a = device.makeBuffer(length: bytes + 256, options: options),
              let b = device.makeBuffer(length: bytes + 256, options: options),
              let command = queue.makeCommandBuffer(),
              let encoder = command.makeComputeCommandEncoder() else {
            throw Failure("Unable to allocate Metal resources")
        }
        input.copyBytes(to: a.contents().assumingMemoryBound(to: UInt8.self), count: bytes)
        memset(a.contents().advanced(by: bytes), 0x5a, 256)
        memset(b.contents(), 0xa5, bytes + 256)
        func encode(_ src: MTLBuffer, _ dst: MTLBuffer) {
            let bounds = SIMD4<UInt32>(UInt32(lanes), UInt32(src.length), UInt32(dst.length), 0)
            dispatch(encoder, pipeline, src, dst, bounds, groups)
        }
        encode(a, b)
        if twice { encode(b, a) }
        encoder.endEncoding()
        command.commit()
        command.waitUntilCompleted()
        guard command.status == .completed else {
            throw command.error ?? Failure("Metal command failed")
        }
        func tail(_ buffer: MTLBuffer) -> Data {
            Data(bytes: buffer.contents().advanced(by: bytes), count: 256)
        }
        guard tail(a) == Data(repeating: 0x5a, count: 256),
              tail(b) == Data(repeating: 0xa5, count: 256) else {
            throw Failure("Dispatch changed the inactive tail")
        }
        return (Data(bytes: b.contents(), count: bytes),
                twice ? Data(bytes: a.contents(), count: bytes) : nil)
    }
}

func verify(_ device: MTLDevice, _ folder: URL) throws {
    let sizes = [1, 63, 64, 65, 1_048_579]
    let bytes = 4 * 1_048_579
    func file(_ name: String) -> URL { folder.appendingPathComponent(name) }
    let input = try read(file("input.bin"), limit: bytes)
    let plan = try read(file("groups.txt"), limit: 128)
    let groups = String(decoding: plan, as: UTF8.self).split(separator: " ").map { Int($0) }
    guard input.count == bytes, groups.count == sizes.count else { throw Failure("Incomplete fixture") }
    for name in ["luminance", "swapRB", "invertWord", "gridCell", "chromaKey"] {
        let kernel = try Kernel(device, file(name + ".metal"))
        let expected = try read(file(name + ".bin"), limit: 2 * bytes)
        guard expected.count == 2 * bytes else { throw Failure("Incomplete reference") }
        var total = 0
        for (n, group) in zip(sizes, groups) {
            try autoreleasepool {
                let (first, second) = try kernel.run(input.prefix(n * 4), groups: group ?? 0, twice: true)
                guard first == expected.prefix(n * 4),
                      second == expected[bytes..<(bytes + n * 4)] else {
                    throw Failure("\(name) CPU mismatch at size \(n)")
                }
                total += n * 2
            }
        }
        print("\(device.name) Metal \(name) checked=\(total) maxUnsignedError=0")
    }
}

func main(_ args: [String]) throws {
    if args.count == 2 && args[1] == "--queue" {
        try MetalQueue().serve()
        return
    }
    guard let device = MTLCreateSystemDefaultDevice() else { throw Failure("No Metal device") }
    func url(_ index: Int) -> URL { URL(fileURLWithPath: args[index]) }
    if args.count == 3 && args[1] == "--verify" {
        try verify(device, url(2))
    } else if args.count == 4 {
        let input = try read(url(2), limit: maxLanes * 4)
        let kernel = try Kernel(device, url(1))
        let result = try kernel.run(input, groups: (input.count / 4 + 63) / 64, twice: false)
        try result.0.write(to: url(3), options: .withoutOverwriting)
    } else {
        throw Failure("Usage: swift MetalHost.swift KERNEL.metal INPUT.bin NEW.bin | --verify BUNDLE | --queue")
    }
}

do { try main(CommandLine.arguments) }
catch {
    FileHandle.standardError.write(Data("Metal: \(error)\n".utf8))
    exit(1)
}
