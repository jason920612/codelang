// Same fixed material and column-major camera as mesh.vert and mesh.frag.
cbuffer Scene : register(b0) {
    column_major float4x4 camera;
    float4 transform;
    float3 albedo;
};
Texture2D<float4> surface : register(t0);
SamplerState filterState : register(s0);

struct SurfacePoint {
    float4 clip : SV_Position;
    float3 normal : NORMAL;
    float3 toEye : TEXCOORD0;
    float2 uv : TEXCOORD1;
    float distanceToEye : TEXCOORD2;
};

SurfacePoint vertexMain(float3 vertex : POSITION, float3 normal : NORMAL, float2 uv : TEXCOORD) {
    SurfacePoint p;
    float3 position = vertex * transform.w + transform.xyz;
    p.clip = mul(camera, float4(position, 1.0));
    // The queue returns row zero at the bottom. D3D's viewport inverts Y.
    p.clip.y = -p.clip.y;
    p.clip.z = (p.clip.z + p.clip.w) * 0.5;
    p.normal = normal;
    p.toEye = -5.0 * camera[3].xyz - position;
    p.uv = uv;
    p.distanceToEye = p.clip.w;
    return p;
}

float4 pixelMain(SurfacePoint p) : SV_Target {
    float3 n = p.normal * rsqrt(max(dot(p.normal, p.normal), 1e-12));
    float3 sun = normalize(float3(-0.55, 0.85, 0.6));
    float3 sky = lerp(float3(0.09, 0.10, 0.17), float3(0.38, 0.48, 0.62), 0.5 + 0.5*n.y);
    float3 illumination = sky + float3(1.2, 1.04, 0.82) * max(dot(n, sun), 0.0);
    float4 texel = surface.Sample(filterState, p.uv);
    float3 rgb = texel.rgb * albedo * sqrt(illumination);
    float3 view = normalize(p.toEye);
    float3 halfVector = normalize(view + sun);
    float shine = pow(max(0.0, dot(n, halfVector)), 54.0);
    float rim = pow(1.0 - saturate(dot(n, view)), 3.0);
    rgb += texel.a * (0.42 * shine + float3(0.11, 0.14, 0.17) * rim);
    float fog = 0.25 * smoothstep(4.5, 8.0, p.distanceToEye);
    return float4(lerp(rgb, float3(0.43, 0.56, 0.71), fog), 1.0);
}
