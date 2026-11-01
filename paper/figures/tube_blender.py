"""Panel (b) of the space-time lift figure: the periodic orbit of spacetime_ca.py wrapped
around a tube.  Space runs along the tube; time runs around it, so generation p is glued to
generation 0 along the orange seam.
usage: /Applications/Blender.app/Contents/MacOS/Blender -b -P tube_blender.py -- ca_orbit.json tube.png"""
import json
import math
import os
import sys

import bmesh
import bpy
import numpy as np
from mathutils import Vector

src, out = sys.argv[sys.argv.index("--") + 1:][:2]
data = json.load(open(src))
rows, P, L = data["rows"], data["period"], data["width"]
NC = L + L // 2                    # 1.5 spatial periods along the tube
R = P / (2 * math.pi)              # circumference = P unit cells
PHI0 = -0.42                       # angle of the seam (0 = facing the camera)

LIVE, DEAD, GRIDC = "#26324a", "#fbfaf7", "#b9b6ae"
ORANGE, BLUE = "#eb6834", "#2a78d6"


def rgb(h, a=1.0):
    h = h.lstrip("#")
    # sRGB hex -> linear, as Blender expects for colour sockets and float images
    c = [int(h[i:i + 2], 16) / 255 for i in (0, 2, 4)]
    return [((v + 0.055) / 1.055) ** 2.4 if v > 0.04045 else v / 12.92 for v in c] + [a]


def pos(x, phi, r=R):
    return Vector((x, -r * math.cos(phi), r * math.sin(phi)))


bpy.ops.wm.read_factory_settings(use_empty=True)
scene = bpy.context.scene

# ---------------------------------------------------------------- texture: one cell = S px
S = 48
img_w, img_h = NC * S, P * S
pix = np.zeros((img_h, img_w, 4), dtype=np.float32)
live, dead, grid, orange = (np.array(rgb(c)) for c in (LIVE, DEAD, GRIDC, ORANGE))
for t in range(P):
    for i in range(NC):
        pix[t * S:(t + 1) * S, i * S:(i + 1) * S] = live if rows[t][i % L] else dead
for k in range(NC + 1):
    pix[:, max(0, k * S - 1):k * S + 1] = grid
for k in range(P + 1):
    pix[max(0, k * S - 1):k * S + 1, :] = grid
pix[:4], pix[-4:] = orange, orange           # the seam t = 0 = p
img = bpy.data.images.new("orbit", img_w, img_h, alpha=False, float_buffer=True)
img.pixels.foreach_set(pix.ravel())
img.pack()

# ---------------------------------------------------------------- tube mesh with UVs
SEG = P * 8
me = bpy.data.meshes.new("tube")
bm = bmesh.new()
ring0 = [bm.verts.new(pos(0, PHI0 + 2 * math.pi * j / SEG)) for j in range(SEG)]
ring1 = [bm.verts.new(pos(NC, PHI0 + 2 * math.pi * j / SEG)) for j in range(SEG)]
uv = bm.loops.layers.uv.new("UVMap")
for j in range(SEG):
    k = (j + 1) % SEG
    f = bm.faces.new((ring0[j], ring1[j], ring1[k], ring0[k]))
    v0, v1 = j / SEG, (j + 1) / SEG
    for loop, (u, v) in zip(f.loops, ((0, v0), (1, v0), (1, v1), (0, v1))):
        loop[uv].uv = (u, v)
    f.smooth = True
bm.normal_update()
for f in bm.faces:                  # outward normals
    if f.normal.dot(f.calc_center_median() - Vector((f.calc_center_median().x, 0, 0))) < 0:
        f.normal_flip()
bm.to_mesh(me)
bm.free()
tube = bpy.data.objects.new("tube", me)
scene.collection.objects.link(tube)

mat = bpy.data.materials.new("orbit")
mat.use_nodes = True
nt = mat.node_tree
nt.nodes.clear()
tex = nt.nodes.new("ShaderNodeTexImage")
tex.image, tex.interpolation = img, "Closest"
outer = nt.nodes.new("ShaderNodeBsdfPrincipled")
outer.inputs["Roughness"].default_value = 0.6
nt.links.new(tex.outputs["Color"], outer.inputs["Base Color"])
inner = nt.nodes.new("ShaderNodeBsdfDiffuse")
inner.inputs["Color"].default_value = rgb("#8d8a83")
geo = nt.nodes.new("ShaderNodeNewGeometry")
mix = nt.nodes.new("ShaderNodeMixShader")
nt.links.new(geo.outputs["Backfacing"], mix.inputs["Fac"])
nt.links.new(outer.outputs["BSDF"], mix.inputs[1])
nt.links.new(inner.outputs["BSDF"], mix.inputs[2])
mo = nt.nodes.new("ShaderNodeOutputMaterial")
nt.links.new(mix.outputs["Shader"], mo.inputs["Surface"])
me.materials.append(mat)


def solid(name, colour):
    m = bpy.data.materials.new(name)
    m.use_nodes = True
    b = m.node_tree.nodes["Principled BSDF"]
    b.inputs["Base Color"].default_value = rgb(colour)
    b.inputs["Roughness"].default_value = 0.5
    return m


# ---------------------------------------------------------------- time arrow around the tube
XA, RA = NC + 1.2, R * 1.1
a0, a1 = PHI0 + 0.05, PHI0 + 4.7
cu = bpy.data.curves.new("arc", "CURVE")
cu.dimensions, cu.bevel_depth, cu.bevel_resolution = "3D", 0.11, 6
sp = cu.splines.new("POLY")
n = 80
sp.points.add(n - 1)
for k in range(n):
    sp.points[k].co = (*pos(XA, a0 + (a1 - a0) * k / (n - 1), RA), 1)
arc = bpy.data.objects.new("arc", cu)
cu.materials.append(solid("arrow", BLUE))
scene.collection.objects.link(arc)
tip = pos(XA, a1, RA)
tangent = Vector((0, math.sin(a1), math.cos(a1)))
bpy.ops.mesh.primitive_cone_add(vertices=24, radius1=0.26, depth=0.7,
                                location=tip + tangent * 0.3)
cone = bpy.context.active_object
cone.rotation_mode = "QUATERNION"
cone.rotation_quaternion = Vector((0, 0, 1)).rotation_difference(tangent)
cone.data.materials.append(bpy.data.materials["arrow"])
# seam marker at the arrow's start: a small orange bead where t = 0 = p
bpy.ops.mesh.primitive_uv_sphere_add(radius=0.17, location=pos(XA, PHI0, RA))
bpy.context.active_object.data.materials.append(solid("seam", ORANGE))

# ---------------------------------------------------------------- camera and light
centre = Vector((NC / 2 + 1.0, 0, 0))
cam_data = bpy.data.cameras.new("cam")
cam_data.lens = 50
cam = bpy.data.objects.new("cam", cam_data)
cam.location = centre + Vector((30.0, -40.0, 24.0))
cam.rotation_mode = "QUATERNION"
cam.rotation_quaternion = (centre - cam.location).to_track_quat("-Z", "Y")
scene.collection.objects.link(cam)
scene.camera = cam

key = bpy.data.lights.new("key", "AREA")
key.energy, key.size = 9000, 14
key_o = bpy.data.objects.new("key", key)
key_o.location = centre + Vector((-10, -16, 22))
key_o.rotation_mode = "QUATERNION"
key_o.rotation_quaternion = (centre - key_o.location).to_track_quat("-Z", "Y")
scene.collection.objects.link(key_o)
world = bpy.data.worlds.new("w")
world.use_nodes = True
world.node_tree.nodes["Background"].inputs["Color"].default_value = (1, 1, 1, 1)
world.node_tree.nodes["Background"].inputs["Strength"].default_value = 0.55
scene.world = world

r = scene.render
r.engine = "CYCLES"
scene.cycles.device = "CPU"        # the GPU is left to other jobs
scene.cycles.samples = 96
scene.cycles.use_denoising = True
r.resolution_x, r.resolution_y, r.resolution_percentage = 2400, 1400, 100
r.film_transparent = True
r.image_settings.file_format = "PNG"
r.image_settings.color_mode = "RGBA"
scene.view_settings.view_transform = "Standard"
# a subtle drop shadow: a shadow-catcher plane just below the tube.  The tube is rendered without
# and with the plane; the difference in alpha is the shadow, which is scaled by SHADOW and placed
# under the tube image.
SHADOW = 0.45
bpy.ops.mesh.primitive_plane_add(size=400, location=(NC / 2, 0, -R - 0.25))
plane = bpy.context.active_object
plane.is_shadow_catcher = True


def render_rgba(path, with_plane):
    plane.hide_render = not with_plane
    r.filepath = path
    bpy.ops.render.render(write_still=True)
    img = bpy.data.images.load(path)
    w, h = img.size
    return np.array(img.pixels[:], dtype=np.float32).reshape(h, w, 4)


base = os.path.abspath(out)
tube_px = render_rgba(base.replace(".png", "_tube.png"), False)
shad_px = render_rgba(base.replace(".png", "_shadow.png"), True)
ta = tube_px[:, :, 3:4]
sh = np.clip(shad_px[:, :, 3:4] - ta, 0, 1)
sh = np.clip((sh - 0.06) / 0.94, 0, 1) * SHADOW     # drop the faint haze over the whole plane
# keep only the contact shadow: fade with the distance d (pixels) from the tube's silhouette
FADE, CUT = 45.0, 140
inside = ta[:, :, 0] > 0.5
dist = np.full(inside.shape, CUT + 1, dtype=np.float32)
dist[inside] = 0
cur = inside.copy()
for d in range(1, CUT + 1):
    grown = cur.copy()
    grown[1:, :] |= cur[:-1, :]; grown[:-1, :] |= cur[1:, :]
    grown[:, 1:] |= cur[:, :-1]; grown[:, :-1] |= cur[:, 1:]
    dist[grown & ~cur] = d
    cur = grown
sh = sh * np.exp(-dist / FADE)[:, :, None] * (dist <= CUT)[:, :, None]
out_a = ta + sh * (1 - ta)
rgb = np.where(out_a > 0, tube_px[:, :, :3] * ta / np.maximum(out_a, 1e-6), 0)
a = np.concatenate([rgb, out_a], axis=2)
r.filepath = base
for tmp in (base.replace(".png", "_tube.png"), base.replace(".png", "_shadow.png")):
    os.remove(tmp)

# crop the transparent margin (keeping 12 px) and report the crop for the LaTeX overlay
h, w = a.shape[:2]
ys, xs = np.nonzero(a[:, :, 3] > 0.01)
x0, x1 = max(0, xs.min() - 12), min(w, xs.max() + 13)
y0, y1 = max(0, ys.min() - 12), min(h, ys.max() + 13)
crop = bpy.data.images.new("crop", x1 - x0, y1 - y0, alpha=True)
crop.pixels.foreach_set(np.ascontiguousarray(a[y0:y1, x0:x1]).ravel())
crop.filepath_raw, crop.file_format = r.filepath, "PNG"
crop.save()
print(f"cropped to {x1 - x0} x {y1 - y0}")
