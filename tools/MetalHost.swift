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

struct Kernel {
    let device: MTLDevice
    let queue: MTLCommandQueue
    let pipeline: MTLComputePipelineState

    init(_ device: MTLDevice, _ url: URL) throws {
        guard let text = String(data: try read(url, limit: 8_388_608), encoding: .utf8),
              let queue = device.makeCommandQueue() else { throw Failure("Invalid source or no queue") }
        let library = try device.makeLibrary(source: text, options: nil)
        guard let kernel = library.makeFunction(name: "codelang_compute") else {
            throw Failure("Missing codelang_compute")
        }
        let pipeline = try device.makeComputePipelineState(function: kernel)
        guard pipeline.maxTotalThreadsPerThreadgroup >= 64 else {
            throw Failure("Need 64 threads per group")
        }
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
        encoder.setComputePipelineState(pipeline)
        // x = active words, y/z = actual bound lengths in bytes, w = reserved.
        // Upload again when the roles of the two allocations are reversed.
        func dispatch(_ src: MTLBuffer, _ dst: MTLBuffer) {
            var bounds = SIMD4<UInt32>(UInt32(lanes), UInt32(src.length), UInt32(dst.length), 0)
            encoder.setBytes(&bounds, length: MemoryLayout.size(ofValue: bounds), index: 2)
            encoder.setBuffer(src, offset: 0, index: 0)
            encoder.setBuffer(dst, offset: 0, index: 1)
            encoder.dispatchThreadgroups(MTLSize(width: groups, height: 1, depth: 1),
                                         threadsPerThreadgroup: MTLSize(width: 64, height: 1, depth: 1))
        }
        dispatch(a, b)
        if twice { dispatch(b, a) }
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
    for name in ["luminance", "swapRB", "invertWord"] {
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
        throw Failure("Usage: swift MetalHost.swift KERNEL.metal INPUT.bin NEW.bin | --verify BUNDLE")
    }
}

do { try main(CommandLine.arguments) }
catch {
    FileHandle.standardError.write(Data("Metal: \(error)\n".utf8))
    exit(1)
}
