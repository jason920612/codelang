#version 430 core
layout(binding=0) uniform sampler2D surface;
layout(location=5) uniform vec3 albedo;
in vec3 worldNormal;
in vec3 toEye;
in vec2 texcoord;
in float distanceToEye;
layout(location=0) out vec4 pixel;
void main() {
    vec3 n = worldNormal * inversesqrt(max(dot(worldNormal, worldNormal), 1e-12));
    vec3 sun = normalize(vec3(-0.55, 0.85, 0.6));
    vec3 sky = mix(vec3(0.09, 0.10, 0.17), vec3(0.38, 0.48, 0.62), 0.5 + 0.5*n.y);
    vec3 illumination = sky + vec3(1.2, 1.04, 0.82) * max(dot(n, sun), 0.0);
    vec4 texel = texture(surface, texcoord);
    vec3 base = texel.rgb * albedo;
    vec3 rgb = base * sqrt(illumination);
    vec3 view = normalize(toEye);
    vec3 halfVector = normalize(view + sun);
    float shine = pow(max(0.0, dot(n, halfVector)), 54.0);
    float rim = pow(1.0 - clamp(dot(n, view), 0.0, 1.0), 3.0);
    rgb += texel.a * (0.42 * shine + vec3(0.11, 0.14, 0.17) * rim);
    float fog = 0.25 * smoothstep(4.5, 8.0, distanceToEye);
    pixel = vec4(mix(rgb, vec3(0.43, 0.56, 0.71), fog), 1.0);
}
