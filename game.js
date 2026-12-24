// Three-Spot in the browser. The rules, computer players, coach and screens are
// C++ compiled to WebAssembly (core.js); this file is everything that program
// needs from the page: WebGL 2, input, background workers and networking.
"use strict";

const canvas = document.getElementById("table"), typing = document.getElementById("typing");
let wasm, mem;                                        // the running program and its memory
const bytes = (p, n) => new Uint8Array(mem.buffer, p, n);
const text = (p, n) => String.fromCharCode(...bytes(p, n));
const now = () => performance.now() / 1000;

// ============================================================================
//  1. RUNNING THE PROGRAM
// ============================================================================

//  The few system calls the C++ library makes. Also sent to the workers as source.
function system(memory) {
  const view = () => new DataView(memory().buffer);
  const no = () => 52;                                // "not supported"
  const calls = {
    clock_time_get(id, precision, at) {
      const ms = id === 0 ? Date.now() : performance.now();
      view().setBigUint64(at, BigInt(Math.round(ms * 1e6)), true); return 0;
    },
    random_get(at, n) { crypto.getRandomValues(new Uint8Array(memory().buffer, at, n)); return 0; },
    fd_write(fd, list, count, wrote) {
      let s = "", n = 0;
      for (let i = 0; i < count; ++i) {
        const p = view().getUint32(list + i * 8, true), len = view().getUint32(list + i * 8 + 4, true);
        s += String.fromCharCode(...new Uint8Array(memory().buffer, p, len)); n += len;
      }
      view().setUint32(wrote, n, true); if (s.trim()) console.log(s.trimEnd()); return 0;
    },
    environ_sizes_get(a, b) { view().setUint32(a, 0, true); view().setUint32(b, 0, true); return 0; },
    environ_get: () => 0,
    fd_prestat_get: () => 8,                          // no files
    proc_exit(code) { throw new Error("The game stopped with code " + code); },
  };
  return new Proxy(calls, { get: (t, k) => t[k] || no });
}

// ============================================================================
//  2. THINKING IN THE BACKGROUND
// ============================================================================
//
//  Slot 0 plays the computer's seats, slot 1 is the coach. Each worker runs its
//  own copy of the program. Dropping a question means ending its worker.

const thinkers = (() => {
  const source = `const system = ${system};
    let run;
    onmessage = async ({ data }) => {
      if (data.module) {
        let e; const none = () => 0;
        const names = WebAssembly.Module.imports(data.module), imports = { js: {}, wasi_snapshot_preview1: {} };
        const sys = system(() => e.memory);
        for (const i of names) imports[i.module][i.name] = i.module === "js" ? none : sys[i.name];
        run = WebAssembly.instantiate(data.module, imports).then(x => { e = x.exports; e._initialize(); return e; });
        return;
      }
      const e = await run, m = data.view;
      const at = e.inbox_at(m.length); new Uint8Array(e.memory.buffer, at, m.length).set(m);
      const p = e.think(m.length, data.level, data.teach), n = e.think_size();
      postMessage({ id: data.id, answer: new Float64Array(e.memory.buffer, p, n).slice() });
    };`;
  let url = null, broken = false, module = null, ids = 0;
  const slots = [{}, {}];
  function worker(slot) {
    const s = slots[slot];
    if (s.worker || broken) return s.worker;
    try {
      url ||= URL.createObjectURL(new Blob([source], { type: "text/javascript" }));
      s.worker = new Worker(url);
      s.worker.onmessage = ({ data }) => { if (data.id === s.id) s.answer = data.answer; };
      //  If a worker can't run here, poll says so and the program thinks for itself.
      s.worker.onerror = e => { console.warn("Three-Spot: no background worker", e.message); broken = true; };
      s.worker.postMessage({ module });
    } catch (e) { broken = true; s.worker = null; }
    return s.worker;
  }
  return {
    prepare(m) { module = m; worker(0); worker(1); },
    start(slot, p, n, level, teach) {
      const s = slots[slot], w = worker(slot);
      if (!w || broken) return 0;
      s.id = ++ids; s.answer = null;
      w.postMessage({ id: s.id, view: bytes(p, n).slice(), level, teach });
      return 1;
    },
    poll(slot, out, cap) {
      const a = slots[slot].answer;
      if (!a) return broken ? -1 : 0;
      new Float64Array(mem.buffer, out, cap).set(a.subarray(0, cap)); slots[slot].answer = null;
      return a.length;
    },
    cancel(slot) {
      const s = slots[slot]; s.id = 0; s.answer = null;
      if (s.worker) { s.worker.terminate(); s.worker = null; worker(slot); }
    },
  };
})();

// ============================================================================
//  3. DRAWING  (WebGL 2)
// ============================================================================
//
//  Everything on screen is one instanced draw call: each shape is six vec4
//  attributes, and the fragment shader draws rounded boxes, letters and
//  cross-stitch. Letters come from a distance-field atlas that a shader builds
//  from the font outlines when the game starts.

const CELL = 96, COLS = 16, ROWS = 13, CELL_EM = 1.4, CELL_X = 0.15, CELL_TOP = 1.1;   // as in three-spot.cpp
const SHAPE_BYTES = 96, NEAR = 0.12;                  // NEAR: the distance range kept when only 8 bits are available

const VERT = `#version 300 es
precision highp float;
layout(location = 0) in vec4 aM; layout(location = 1) in vec4 aBox;      // aBox: position, half size
layout(location = 2) in vec4 aC0; layout(location = 3) in vec4 aC1;
layout(location = 4) in vec4 aP; layout(location = 5) in vec4 aUv;
uniform vec2 uView; uniform float uScale;
out vec2 vAt; flat out float vPx; flat out vec2 vSize; flat out vec4 vC0, vC1, vP, vUv;
void main() {
    vPx = 1.0 / (uScale * max(length(aM.zw), 1e-4));                 // one pixel, in the shape's own units
    vec2 corner = vec2(gl_VertexID & 1, gl_VertexID >> 1) * 2.0 - 1.0;
    float pad = int(aP.w) == 0 ? aP.z + vPx * 1.5 : 0.0;
    vAt = corner * (aBox.zw + pad);
    vSize = aBox.zw; vC0 = aC0; vC1 = aC1; vP = aP; vUv = aUv;
    vec2 at = mat2(aM.xy, aM.zw) * vAt + aBox.xy;
    gl_Position = vec4(at.x / uView.x * 2.0 - 1.0, 1.0 - at.y / uView.y * 2.0, 0.0, 1.0);
}`;

const FRAG = `#version 300 es
precision highp float; precision highp usampler2D;
uniform sampler2D uAtlas; uniform usampler2D uStitch; uniform vec2 uCode;   // uCode turns a texel back into a distance
in vec2 vAt; flat in float vPx; flat in vec2 vSize; flat in vec4 vC0, vC1, vP, vUv;
out vec4 color;
const vec3 THREAD[10] = vec3[10](vec3(0), vec3(.69,.11,.16), vec3(.13,.12,.12), vec3(.84,.60,.14), vec3(.15,.31,.50),
                               vec3(.95,.81,.69), vec3(.45,.27,.15), vec3(.97,.95,.90), vec3(.25,.43,.24), vec3(.77,.32,.30));
void main() {
    int kind = int(vP.w);
    vec4 c = mix(vC0, vC1, clamp(vAt.y / max(vSize.y, 1e-3) * 0.5 + 0.5, 0.0, 1.0));
    vec2 t = vUv.xy + (vAt / vSize * 0.5 + 0.5) * vUv.zw;
    float glyph = (texture(uAtlas, t).r - uCode.y) * uCode.x;            // sampled outside the branches, for its mip level
    if (kind == 0) {                                                 // rounded box, ring or soft shadow
        vec2 q = abs(vAt) - vSize + vP.x;
        float d = length(max(q, 0.0)) + min(max(q.x, q.y), 0.0) - vP.x;
        if (vP.y > 0.0) d = abs(d + vP.y * 0.5) - vP.y * 0.5;
        if (vP.z > 0.0) { float k = clamp(0.5 - d / (2.0 * vP.z), 0.0, 1.0); c.a *= k * k * (3.0 - 2.0 * k); }
        else c.a *= clamp(0.5 - d / vPx, 0.0, 1.0);
    } else if (kind == 1) {                                          // letter
        c.a *= clamp(0.54 - glyph * vSize.x * 2.0 / vPx, 0.0, 1.0);
    } else {                                                         // cross-stitch
        vec2 q = vUv.xy + clamp(vAt / vSize * 0.5 + 0.5, 0.0, 0.99999) * vUv.zw;
        uint id = texelFetch(uStitch, ivec2(q), 0).r;
        if (id == 0u) discard;
        if (vP.x > 0.5) id = id == 1u ? 4u : id == 4u ? 1u : id;     // black suits wear blue
        vec2 f = fract(q) - 0.5;
        float px = vSize.x * 2.0 / vUv.z / vPx;                      // pixels per stitch
        float d1 = abs(f.x - f.y) * 0.7071, d2 = abs(f.x + f.y) * 0.7071;
        float a1 = clamp(0.5 - (d1 - 0.19) * px, 0.0, 1.0), a2 = clamp(0.5 - (d2 - 0.19) * px, 0.0, 1.0);
        float crisp = smoothstep(3.0, 6.0, px);
        vec3 th = THREAD[id] * (a2 > a1 ? 1.06 : 0.90);
        color = vec4(mix(THREAD[id], th, crisp), c.a * mix(0.93, max(a1, a2), crisp));
        return;
    }
    if (c.a <= 0.002) discard;
    color = c;
}`;

const FULL_VERT = `#version 300 es
void main() { gl_Position = vec4(vec2(gl_VertexID & 1, gl_VertexID >> 1) * 4.0 - 1.0, 0.0, 1.0); }`;

const LINEN_FRAG = `#version 300 es
precision highp float;
uniform vec2 uPixels; uniform float uScale;
out vec4 color;
float hash(vec2 p) { p = fract(p * vec2(123.34, 456.21)); p += dot(p, p + 45.32); return fract(p.x * p.y); }
float noise(vec2 p) { vec2 i = floor(p), f = fract(p); f = f * f * (3.0 - 2.0 * f);
    return mix(mix(hash(i), hash(i + vec2(1, 0)), f.x), mix(hash(i + vec2(0, 1)), hash(i + vec2(1, 1)), f.x), f.y); }
void main() {
    vec2 p = gl_FragCoord.xy / uScale, c = (gl_FragCoord.xy / uPixels - vec2(0.5, 0.56)) * vec2(1.0, 0.9);
    float T = max(3.0, 3.0 / uScale);                                // thread spacing
    vec2 g = p / T, id = floor(g), f = fract(g) - 0.5;
    bool over = mod(id.x + id.y, 2.0) < 1.0;
    float warp = hash(vec2(id.x, 7.0)) * 0.6 + noise(vec2(id.x * 3.1, p.y * 0.05)) * 0.6;
    float weft = hash(vec2(3.0, id.y)) * 0.6 + noise(vec2(p.x * 0.05, id.y * 3.7)) * 0.6;
    float t = over ? warp : weft, ridge = over ? f.x : f.y;
    float shade = 0.955 + (t - 0.6) * 0.085 - ridge * ridge * 0.30;
    shade *= 1.05 - dot(c, c) * 0.62;
    color = vec4(vec3(0.745, 0.712, 0.612) * shade, 1.0);
}`;

const COPY_FRAG = `#version 300 es
precision highp float;
uniform sampler2D uBack; out vec4 color;
void main() { color = vec4(texelFetch(uBack, ivec2(gl_FragCoord.xy), 0).rgb, 1.0); }`;

//  Distance from each atlas texel to the glyph outline. Outlines arrive as
//  straight pieces in a texture; a piece with x > 1e5 closes one part of a glyph.
//  The desktop version did this in a compute shader, which WebGL doesn't have.
const GLYPH_FRAG = `#version 300 es
precision highp float; precision highp int; precision highp usampler2D; precision highp sampler2D;
uniform sampler2D uLines; uniform usampler2D uSpans;
uniform int uCell, uCols, uGlyphs; uniform vec3 uBox; uniform vec2 uCode;    // uBox: em per cell, left, top
out vec4 color;
void main() {
    ivec2 px = ivec2(gl_FragCoord.xy), cell = px / uCell;
    int g = cell.y * uCols + cell.x, wide = textureSize(uLines, 0).x;
    float best = 1e9;
    if (g < uGlyphs) {
        vec2 f = (vec2(px - cell * uCell) + 0.5) / float(uCell) * uBox.x, p = vec2(f.x - uBox.y, uBox.z - f.y);
        float d = 1e9; int wind = 0;
        uvec2 span = texelFetch(uSpans, ivec2(g, 0), 0).rg;
        int from = int(span.x), to = from + int(span.y);
        for (int i = from; i < to; ++i) {
            vec4 l = texelFetch(uLines, ivec2(i % wide, i / wide), 0);
            vec2 a = l.xy, b = l.zw;
            if (a.x > 1e5) { best = min(best, wind != 0 ? -sqrt(d) : sqrt(d)); d = 1e9; wind = 0; }
            else {
                vec2 e = b - a, w = p - a, n = w - e * clamp(dot(w, e) / max(dot(e, e), 1e-12), 0.0, 1.0);
                d = min(d, dot(n, n));
                float side = e.x * w.y - e.y * w.x;
                if (a.y <= p.y) { if (b.y > p.y && side > 0.0) ++wind; } else if (b.y <= p.y && side < 0.0) --wind;
            }
        }
    }
    color = vec4(min(best, 1.0) / uBox.x / uCode.x + uCode.y, 0.0, 0.0, 1.0);
}`;

const gfx = (() => {
  let gl, shapes, linen, copy, vao, blank, buffer, room = 0, atlas, stitch, back, backFbo, backKey = "", art, code;

  function program(vert, frag, names) {
    const p = gl.createProgram();
    for (const [type, src] of [[gl.VERTEX_SHADER, vert], [gl.FRAGMENT_SHADER, frag]]) {
      const s = gl.createShader(type);
      gl.shaderSource(s, src); gl.compileShader(s); gl.attachShader(p, s);
      if (!gl.getShaderParameter(s, gl.COMPILE_STATUS) && !gl.isContextLost()) throw new Error("Shader error: " + gl.getShaderInfoLog(s));
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS) && !gl.isContextLost()) throw new Error("Shader link error: " + gl.getProgramInfoLog(p));
    const u = {}; for (const n of names) u[n] = gl.getUniformLocation(p, n);
    return { p, u };
  }
  function texture(unit, format, w, h, levels = 1, filter = gl.NEAREST) {
    const t = gl.createTexture();
    gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, t);
    gl.texStorage2D(gl.TEXTURE_2D, levels, format, w, h);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, levels > 1 ? gl.LINEAR_MIPMAP_LINEAR : filter);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, filter);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
    gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
    return t;
  }
  function target(t) {
    const f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0);
    return f;
  }
  function buildAtlas() {
    const w = COLS * CELL, h = ROWS * CELL;
    const deep = gl.getExtension("EXT_color_buffer_float") || gl.getExtension("EXT_color_buffer_half_float");
    code = deep ? [1, 0] : [2 * NEAR, 0.5];
    atlas = texture(0, deep ? gl.R16F : gl.RGBA8, w, h, 5, gl.LINEAR);
    const lines = texture(3, gl.RGBA32F, 1024, Math.ceil(art.lines.length / 4096));
    const padded = new Float32Array(4096 * Math.ceil(art.lines.length / 4096)); padded.set(art.lines);
    gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, 1024, padded.length / 4096, gl.RGBA, gl.FLOAT, padded);
    const spans = texture(4, gl.RG32UI, art.spans.length / 2, 1);
    gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, art.spans.length / 2, 1, gl.RG_INTEGER, gl.UNSIGNED_INT, art.spans);
    const { p, u } = program(FULL_VERT, GLYPH_FRAG, ["uLines", "uSpans", "uCell", "uCols", "uGlyphs", "uBox", "uCode"]);
    const f = target(atlas);
    gl.useProgram(p); gl.bindVertexArray(blank);
    gl.uniform1i(u.uLines, 3); gl.uniform1i(u.uSpans, 4);
    gl.uniform1i(u.uCell, CELL); gl.uniform1i(u.uCols, COLS); gl.uniform1i(u.uGlyphs, art.spans.length / 2);
    gl.uniform3f(u.uBox, CELL_EM, CELL_X, CELL_TOP); gl.uniform2f(u.uCode, ...code);
    gl.viewport(0, 0, w, h);
    gl.enable(gl.SCISSOR_TEST);                       // a row at a time, so a slow phone isn't asked for it all at once
    for (let r = 0; r < ROWS; ++r) { gl.scissor(0, r * CELL, w, CELL); gl.drawArrays(gl.TRIANGLES, 0, 3); }
    gl.disable(gl.SCISSOR_TEST);
    gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.deleteFramebuffer(f);
    gl.activeTexture(gl.TEXTURE0); gl.bindTexture(gl.TEXTURE_2D, atlas); gl.generateMipmap(gl.TEXTURE_2D);
    gl.deleteTexture(lines); gl.deleteTexture(spans); gl.deleteProgram(p);
  }
  function build() {
    backKey = ""; back = null; room = 0;
    shapes = program(VERT, FRAG, ["uView", "uScale", "uAtlas", "uStitch", "uCode"]);
    linen = program(FULL_VERT, LINEN_FRAG, ["uPixels", "uScale"]);
    copy = program(FULL_VERT, COPY_FRAG, ["uBack"]);
    blank = gl.createVertexArray();
    vao = gl.createVertexArray(); gl.bindVertexArray(vao);
    buffer = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
    for (let i = 0; i < 6; ++i) { gl.enableVertexAttribArray(i); gl.vertexAttribPointer(i, 4, gl.FLOAT, false, SHAPE_BYTES, i * 16); gl.vertexAttribDivisor(i, 1); }
    buildAtlas();
    stitch = texture(1, gl.R8UI, art.w, art.h);
    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
    gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, art.w, art.h, gl.RED_INTEGER, gl.UNSIGNED_BYTE, art.stitch);
    gl.useProgram(shapes.p);
    gl.uniform1i(shapes.u.uAtlas, 0); gl.uniform1i(shapes.u.uStitch, 1); gl.uniform2f(shapes.u.uCode, ...code);
    gl.useProgram(copy.p); gl.uniform1i(copy.u.uBack, 2);
    gl.disable(gl.DEPTH_TEST);
    gl.blendFuncSeparate(gl.SRC_ALPHA, gl.ONE_MINUS_SRC_ALPHA, gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
  }
  function draw(p, n, vw, vh, scale) {
    if (!n) return;
    gl.useProgram(shapes.p); gl.bindVertexArray(vao);
    gl.uniform2f(shapes.u.uView, vw, vh); gl.uniform1f(shapes.u.uScale, scale);
    gl.bindBuffer(gl.ARRAY_BUFFER, buffer);
    if (n > room) room = Math.max(1024, n * 2);
    gl.bufferData(gl.ARRAY_BUFFER, room * SHAPE_BYTES, gl.STREAM_DRAW);
    gl.bufferSubData(gl.ARRAY_BUFFER, 0, bytes(p, n * SHAPE_BYTES));
    gl.enable(gl.BLEND);
    gl.drawArraysInstanced(gl.TRIANGLE_STRIP, 0, 4, n);
    gl.disable(gl.BLEND);
  }
  return {
    scene: 0,                                         // what the program last drew: 0 title, 1 table, 2 setup, 3 how to play
    open() {
      gl = canvas.getContext("webgl2", { alpha: false, antialias: false, depth: false, powerPreference: "low-power" });
      if (!gl) return false;
      canvas.addEventListener("webglcontextlost", e => e.preventDefault());
      canvas.addEventListener("webglcontextrestored", () => { build(); wasm.app_tick(1, 1); });
      return true;
    },
    init(lines, nLines, spans, nSpans, st, w, h) {   // kept, in case the browser drops the graphics and we start over
      art = { lines: new Float32Array(mem.buffer, lines, nLines * 4).slice(), spans: new Uint32Array(mem.buffer, spans, nSpans * 2).slice(), stitch: bytes(st, w * h).slice(), w, h };
      build();
    },
    needBackdrop(scene, w, h, scale) { this.scene = scene; return gl.isContextLost() || backKey === [scene, w, h, scale].join() ? 0 : (this.want = [scene, w, h, scale].join(), 1); },
    makeBackdrop(p, n, vw, vh, scale) {
      const W = canvas.width, H = canvas.height;
      if (back) { gl.deleteTexture(back); gl.deleteFramebuffer(backFbo); }
      back = texture(2, gl.RGBA8, W, H); backFbo = target(back);
      gl.viewport(0, 0, W, H); gl.useProgram(linen.p); gl.bindVertexArray(blank);
      gl.uniform2f(linen.u.uPixels, W, H); gl.uniform1f(linen.u.uScale, scale);
      gl.drawArrays(gl.TRIANGLES, 0, 3);
      draw(p, n, vw, vh, scale);
      gl.bindFramebuffer(gl.FRAMEBUFFER, null);
      backKey = this.want;
    },
    frame(p, n, vw, vh, scale) {
      if (gl.isContextLost()) return;
      gl.viewport(0, 0, canvas.width, canvas.height);
      gl.useProgram(copy.p); gl.bindVertexArray(blank); gl.drawArrays(gl.TRIANGLES, 0, 3);
      draw(p, n, vw, vh, scale);
    },
  };
})();

// ============================================================================
//  4. NETWORKING
// ============================================================================
//
//  A "bus" passes small JSON notes to every other page that is open, with no
//  promise that they arrive. There are three: the room of a page shared in
//  Claude, a WebSocket relay (server.js), and tabs of this browser.
//
//  On top of it, `net` finds tables and gives the program ordered two-way byte
//  streams. Each stream is encrypted between its two pages, because everyone on
//  the bus hears every note and the hands are secret.

const bus = {
  mode: 0, send() {}, hear() {},
  async open() {
    const relay = new URLSearchParams(location.search).get("relay");
    if (!relay && window.claude && window.claude.use) {
      const room = await window.claude.use("room").catch(() => null);
      if (room) {
        const lost = () => { this.mode = 4; };
        room.on("net", m => { if (!m.sameTab && m.kind === "viewer") this.hear(m.data, m.peer); }, lost);
        this.send = note => room.emit("net", note).catch(e => { if (e && e.code === "not_permitted") lost(); });
        this.mode = 1; return;
      }
    } else if (relay || /^http/.test(location.protocol)) {
      const url = relay || location.origin.replace(/^http/, "ws") + "/ws";
      if (await this.relay(url)) return;
    }
    try {
      const b = new BroadcastChannel("three-spot");
      b.onmessage = e => this.hear(e.data, e.data && e.data.fr);
      this.send = note => b.postMessage(note);
      this.mode = 3;
    } catch { this.mode = 4; }
  },
  relay(url, again = false) {
    return new Promise(done => {
      let ws; try { ws = new WebSocket(url); } catch { done(false); return; }
      const slow = setTimeout(() => { ws.close(); done(false); }, 6000); let up = false;
      ws.onopen = () => { clearTimeout(slow); up = true; this.mode = 2; this.send = note => { if (ws.readyState === 1) ws.send(JSON.stringify(note)); }; done(true); };
      ws.onmessage = e => { try { const { src, note } = JSON.parse(e.data); this.hear(note, src); } catch {} };
      ws.onclose = () => { clearTimeout(slow); if (up || again) setTimeout(() => this.relay(url, true), 1500); if (!up) done(false); };
    });
  },
};

const net = (() => {
  const id = () => Array.from(crypto.getRandomValues(new Uint8Array(9)), b => (b % 36).toString(36)).join("");
  const b64 = b => btoa(String.fromCharCode(...new Uint8Array(b)));
  const un64 = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
  const EC = { name: "ECDH", namedCurve: "P-256" }, PIECE = 2400;
  const me = id(), links = new Map(), byName = new Map(), tables = new Map();
  let handles = 0, keys = null, pub = "", table = null, waiting = [], finding = false, asked = -9, told = -9;

  async function ourKeys() {                          // one pair for this page's life
    if (!keys) keys = crypto.subtle.generateKey(EC, false, ["deriveKey"]).then(async k => { pub = b64(await crypto.subtle.exportKey("raw", k.publicKey)); return k; });
    return keys;
  }
  async function secret(theirs) {
    const k = await ourKeys(), other = await crypto.subtle.importKey("raw", un64(theirs), EC, false, []);
    return crypto.subtle.deriveKey({ name: "ECDH", public: other }, k.privateKey, { name: "AES-GCM", length: 256 }, false, ["encrypt", "decrypt"]);
  }
  //  A fresh pair of nonce prefixes per link, so a key is never used twice with the same nonce.
  const nonce = (l, mine, n) => { const v = new Uint8Array(12); v.set(l.salt, 0); v[7] = (l.caller === mine) ? 1 : 2; new DataView(v.buffer).setUint32(8, n); return v; };

  function link(peer, cid, caller) {
    const l = { h: ++handles, peer, cid, caller, src: null, salt: un64(cid), state: 0, key: null, inbox: [], got: 0, early: new Map(), ended: false,
      pending: [], out: [], sent: 0, closing: 0, ackDue: 0, heard: now() };
    links.set(l.h, l); if (cid) byName.set(peer + cid, l);
    return l;
  }
  const drop = l => { links.delete(l.h); byName.delete(l.peer + l.cid); };
  const note = (l, t, more) => bus.send({ t, to: l.peer, fr: me, c: l.cid, ...more });

  function queue(l, data) {                           // an empty piece means "that's all"
    const n = l.sent++, item = { n, wire: null, at: 0, wait: 0.7 }; l.out.push(item);
    l.key.then(k => crypto.subtle.encrypt({ name: "AES-GCM", iv: nonce(l, true, n) }, k, data)).then(c => { item.wire = b64(c); post(l, item); }).catch(() => { l.ended = true; });
  }
  function post(l, item) { item.at = now(); note(l, "d", { n: item.n, p: item.wire }); }
  function flush(l) {
    if (!l.pending.length || l.state !== 1) return;
    const all = new Uint8Array(l.pending.reduce((s, b) => s + b.length, 0)); let i = 0;
    for (const b of l.pending) { all.set(b, i); i += b.length; }
    l.pending = [];
    for (i = 0; i < all.length; i += PIECE) queue(l, all.slice(i, i + PIECE));
  }
  function describe() { if (table && pub && now() - told > 0.4) { told = now(); bus.send({ t: "t", fr: me, code: table.code, pub, ad: table.ad }); } }

  bus.hear = async (m, src) => {
    if (!m || typeof m !== "object" || typeof m.fr !== "string" || m.fr === me || m.fr.length > 24) return;
    if (m.t === "f") { describe(); return; }
    if (m.t === "t") {
      if (/^[A-Z]{4}$/.test(m.code) && typeof m.pub === "string" && typeof m.ad === "string" && m.ad.length < 200 && (tables.size < 50 || tables.has(m.fr)))
        tables.set(m.fr, { code: m.code, pub: m.pub, ad: m.ad, src, at: now() });
      return;
    }
    if (m.to !== me || typeof m.c !== "string" || m.c.length !== 8) return;
    let l = byName.get(m.fr + m.c);
    if (m.t === "s") {                                // someone calls our table
      if (!table || typeof m.pub !== "string" || (!l && links.size > 40)) return;
      if (!l) { try { l = link(m.fr, m.c, false); } catch { return; } l.src = src; l.key = secret(m.pub); l.key.catch(() => drop(l)); l.state = 1; waiting.push(l.h); }
      if (l.src === src) note(l, "y"); return;
    }
    if (!l || (l.src && l.src !== src)) return;
    l.heard = now();
    if (m.t === "y") { l.state = 1; l.src = src; flush(l); }
    else if (m.t === "a") { if (Number.isInteger(m.n)) l.out = l.out.filter(o => o.n >= m.n); }
    else if (m.t === "d" && Number.isInteger(m.n) && typeof m.p === "string") {
      l.ackDue ||= now() + 0.05;
      if (m.n < l.got || m.n > l.got + 200 || l.early.has(m.n)) return;
      let data; try { data = new Uint8Array(await crypto.subtle.decrypt({ name: "AES-GCM", iv: nonce(l, false, m.n) }, await l.key, un64(m.p))); } catch { return; }
      if (m.n < l.got) return;
      l.early.set(m.n, data);
      while (l.early.has(l.got)) { const d = l.early.get(l.got); l.early.delete(l.got++); if (d.length) l.inbox.push(d); else l.ended = true; }
    }
  };

  return {
    listen(on, at) {
      if (!on) { table = null; return 1; }
      if (bus.mode === 0 || bus.mode === 4 || !crypto.subtle) return 0;
      const L = "BCDFGHJKLMNPRSTVWXZ", code = Array.from(crypto.getRandomValues(new Uint8Array(4)), b => L[b % L.length]).join("");
      table = { code, ad: "" }; ourKeys().then(describe);
      bytes(at, 4).set([...code].map(c => c.charCodeAt(0)));
      return 1;
    },
    describe(p, n) { if (table) { const ad = b64(bytes(p, n)); if (ad !== table.ad) { table.ad = ad; told = -9; describe(); } } },
    accept() { return waiting.length ? waiting.shift() : -1; },
    dial(code) { const l = link("", "", true); l.code = code; l.asked = -9; ourKeys(); return l.h; },
    state(h) { const l = links.get(h); return l ? l.state : 2; },
    send(h, p, n) { const l = links.get(h); if (l && !l.closing) { l.pending.push(bytes(p, n).slice()); if (l.pending.length === 1) queueMicrotask(() => flush(l)); } },
    recv(h, p, cap) {
      const l = links.get(h); if (!l) return 0;
      if (!l.inbox.length) return l.ended ? 0 : -1;
      const d = l.inbox[0], n = Math.min(cap, d.length); bytes(p, n).set(d.subarray(0, n));
      if (n === d.length) l.inbox.shift(); else l.inbox[0] = d.subarray(n);
      return n;
    },
    close(h) {                                        // whatever was sent before still gets there
      const l = links.get(h); if (!l || l.closing) return;
      if (l.state !== 1) { drop(l); return; }
      flush(l); queue(l, new Uint8Array(0)); l.closing = now();
    },
    find(on) { finding = !!on; asked = -9; if (on) ourKeys(); },
    tables(p, cap) {
      let i = 0; const out = bytes(p, cap);
      for (const t of tables.values()) {
        let ad; try { ad = un64(t.ad); } catch { continue; }
        if (ad.length > 255 || i + 6 + ad.length > cap) continue;
        out[i++] = 4; for (const c of t.code) out[i++] = c.charCodeAt(0);
        out[i++] = ad.length; out.set(ad, i); i += ad.length;
      }
      return i;
    },
    tick() {                                          // resend, acknowledge, look for tables
      const t = now();
      for (const [k, x] of tables) if (t - x.at > 4.5) tables.delete(k);
      let seek = finding;
      for (const l of links.values()) {
        if (l.code && l.state === 0) {                // still looking for the table we were asked to call
          if (!l.cid) {
            const hit = [...tables].find(([, x]) => x.code === l.code);
            if (hit && pub) { l.peer = hit[0]; l.src = hit[1].src; l.cid = b64(crypto.getRandomValues(new Uint8Array(6))); l.salt = un64(l.cid); l.key = secret(hit[1].pub); l.key.catch(() => { l.state = 2; }); byName.set(l.peer + l.cid, l); }
            else seek = true;
          }
          if (l.cid && t - l.asked > 0.8) { l.asked = t; note(l, "s", { pub }); }
          continue;
        }
        if (l.ackDue && t > l.ackDue) { l.ackDue = 0; note(l, "a", { n: l.got }); }
        for (const o of l.out) if (o.wire && t - o.at > o.wait) { o.wait = Math.min(o.wait * 1.6, 4); post(l, o); }
        if (l.closing && (!l.out.length || t - l.closing > 4)) drop(l);
      }
      if (seek && t - asked > 1.2) { asked = t; bus.send({ t: "f", fr: me }); }
    },
  };
})();

// ============================================================================
//  5. THE PAGE
// ============================================================================

const PREFS = "three-spot-prefs";
const js = {
  net_mode: () => bus.mode, net_listen: net.listen, net_describe: net.describe, net_accept: net.accept,
  net_dial: (p, n) => net.dial(text(p, n)), net_state: net.state, net_send: net.send, net_recv: net.recv, net_close: net.close,
  net_find: net.find, net_tables: net.tables,
  job_start: thinkers.start, job_poll: thinkers.poll, job_cancel: thinkers.cancel,
  gfx_init: gfx.init, gfx_need_backdrop: (...a) => gfx.needBackdrop(...a), gfx_make_backdrop: (...a) => gfx.makeBackdrop(...a), gfx_frame: gfx.frame,
  save_prefs(p, n) { try { localStorage.setItem(PREFS, btoa(text(p, n))); } catch {} },
};

function say(message) { const e = document.getElementById("message"); e.textContent = message; e.hidden = false; }

function size() {                                     // canvas pixels follow the window and the screen's density
  const d = Math.min(window.devicePixelRatio || 1, 2.5), box = canvas.getBoundingClientRect();
  const w = Math.max(1, Math.round(box.width * d)), h = Math.max(1, Math.round(box.height * d));
  if (canvas.width !== w || canvas.height !== h) { canvas.width = w; canvas.height = h; return true; }
  return false;
}

function listen() {
  const RULES = 3;                                    // the How to play screen, as in gfx.scene
  let touch = false, leaving = false;                 // leaving: this press began on How to play, so its release closes it
  const send = (kind, e) => { const r = canvas.getBoundingClientRect(); wasm.app_pointer(kind, (e.clientX - r.left) * canvas.width / r.width, (e.clientY - r.top) * canvas.height / r.height); };
  canvas.addEventListener("pointerdown", e => {
    if (e.button || !e.isPrimary) return;
    e.preventDefault(); canvas.setPointerCapture(e.pointerId); touch = e.pointerType !== "mouse";
    leaving = gfx.scene === RULES; if (leaving) return;
    send(1, e); wasm.app_tick(1, 1);
  });
  canvas.addEventListener("pointermove", e => { if (e.isPrimary) send(0, e); });
  canvas.addEventListener("pointerup", e => {
    if (e.button || !e.isPrimary) return;
    if (leaving) { leaving = false; wasm.app_key(27); } else send(2, e);   // Escape goes back to wherever it was opened from
    draw(true);                           // now, so a phone still sees this as the tap that opens its keyboard
    if (wasm.app_typing()) { typing.value = "\u00a0"; typing.focus({ preventScroll: true }); } else typing.blur();
    if (touch) wasm.app_pointer(3, 0, 0);             // a finger doesn't hover
  });
  canvas.addEventListener("pointercancel", () => { leaving = false; wasm.app_pointer(3, 0, 0); });
  canvas.addEventListener("pointerleave", e => { if (!e.buttons) wasm.app_pointer(3, 0, 0); });

  const type = s => { for (const c of s) { const k = c.charCodeAt(0); if (k >= 32 && k < 127) wasm.app_key(k); } };
  const SPECIAL = { Enter: 13, Backspace: 8, Escape: 27, ArrowLeft: 1001, ArrowRight: 1002 };
  addEventListener("keydown", e => {
    if (e.ctrlKey || e.metaKey || e.altKey || e.isComposing) return;
    if (/^f$/i.test(e.key) && !wasm.app_typing()) {
      if (document.fullscreenElement) document.exitFullscreen(); else document.documentElement.requestFullscreen?.().catch(() => {});
    } else if (SPECIAL[e.key]) wasm.app_key(SPECIAL[e.key]);
    else if (e.key.length === 1) type(e.key);
    else return;
    e.preventDefault();
  });
  addEventListener("paste", e => { if (wasm.app_typing()) { type(e.clipboardData.getData("text")); e.preventDefault(); } });
  typing.addEventListener("input", e => {             // on-screen keyboards, which don't report keys
    if (e.inputType === "deleteContentBackward") wasm.app_key(8); else if (e.data) type(e.data);
    typing.value = "\u00a0";                          // something to delete, so the next backspace is reported too
  });
  new ResizeObserver(() => { if (size()) { wasm.app_resize(canvas.width, canvas.height); draw(true); } }).observe(canvas);
  canvas.addEventListener("contextmenu", e => e.preventDefault());
}

let stopped = false;
function draw(force) {
  if (stopped) return;
  try {
    net.tick();
    const hot = wasm.app_tick(1, force ? 1 : 0);
    if (hot >= 0) canvas.style.cursor = hot ? "pointer" : "default";
  } catch (e) { stopped = true; console.error(e); say("The game ran into a problem and stopped. Reload the page to start again."); }
}
function loop() { draw(false); if (!stopped) requestAnimationFrame(loop); }

//  A hidden tab gets no animation frames and only slow timers, but a host still
//  has to run the table. A worker's timer keeps going.
function keepTime() {
  const beat = () => { if (document.hidden && !stopped) { net.tick(); wasm.app_tick(0, 0); } };
  try {
    const w = new Worker(URL.createObjectURL(new Blob(["setInterval(() => postMessage(0), 200)"], { type: "text/javascript" })));
    w.onmessage = beat; w.onerror = () => setInterval(beat, 500);
  } catch { setInterval(beat, 500); }
}

async function main() {
  if (!gfx.open()) { say("Three-Spot needs WebGL 2, which this browser doesn't offer. Try a current version of Chrome, Edge, Firefox or Safari."); return; }
  const raw = Uint8Array.from(atob(window.THREE_SPOT_WASM), c => c.charCodeAt(0));
  const module = await WebAssembly.compile(raw);
  const run = await WebAssembly.instantiate(module, { js, wasi_snapshot_preview1: Object.fromEntries(
    WebAssembly.Module.imports(module).filter(i => i.module !== "js").map(i => [i.name, system(() => mem)[i.name]])) });
  wasm = run.exports; mem = wasm.memory; wasm._initialize();
  thinkers.prepare(module);
  bus.open();

  //  ?solo, ?tutorial, ?host, ?join and ?pass=0-2 do what the command line did; #solo and so on work too.
  const ask = new URLSearchParams(location.search), hash = location.hash.slice(1);
  const mode = ["solo", "tutorial", "host", "join"].findIndex(m => ask.has(m) || hash === m) + 1;
  const pass = /^[012]$/.test(ask.get("pass") || "") ? Number(ask.get("pass")) : -1;
  let prefs = ""; try { prefs = atob(localStorage.getItem(PREFS) || ""); } catch {}
  if (ask.get("name")) prefs = (prefs.slice(0, 4) || "\x06\x00\x03\x01") + ask.get("name");
  prefs = prefs.slice(0, 64);
  bytes(wasm.inbox_at(64), prefs.length).set([...prefs].map(c => c.charCodeAt(0) & 255));
  size();
  wasm.app_start(prefs.length, mode, pass, canvas.width, canvas.height);
  document.getElementById("loading").remove();
  listen(); keepTime(); loop();
}
main().catch(e => { console.error(e); say("The game couldn't start: " + e.message); });