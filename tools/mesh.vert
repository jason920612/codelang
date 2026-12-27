#version 430 core
layout(location=0) in vec3 vertex;
layout(location=1) in vec3 normal;
layout(location=2) in vec2 uv;
layout(location=0) uniform mat4 camera;
layout(location=4) uniform vec4 transform;
out vec3 worldNormal;
out vec3 toEye;
out vec2 texcoord;
out float distanceToEye;
void main() {
    vec3 position = vertex * transform.w + transform.xyz;
    gl_Position = camera * vec4(position, 1.0);
    worldNormal = normal;
    toEye = -5.0 * vec3(camera[0].w, camera[1].w, camera[2].w) - position;
    texcoord = uv;
    distanceToEye = gl_Position.w;
}
