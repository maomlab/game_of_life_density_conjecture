"""Render a period-2 orbit as two stacked layers (phase x below, phase F(x) above), as in
paper/figures/stack_blender.py: live cells are raised cubes on a thin plate.  The plate cell under
the centre of every glue window is tinted orange: on the lower layer the window (x, F x), on the
upper layer the window (F x, x).  Orthographic camera from an oblique angle; the PNG is cropped to
its content.
usage: Blender -b -P glue_stack_blender.py -- in.json out.png
in.json: {"phases": [P x P 0/1 grid, P x P grid], "glue": [P x P, P x P], "gap": g, "ortho": o}"""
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
phases, glue = data["phases"], data["glue"]
T, P = len(phases), len(phases[0])
GAP = data.get("gap", 5.0)
LIVE, PLATE, GLUE, EDGE = "#26324a", "#ece9e1", "#f08a5d", "#b9b6ae"


def rgb(h, a=1.0):
    h = h.lstrip("#")
    c = [int(h[i:i + 2], 16) / 255 for i in (0, 2, 4)]
    return [((v + 0.055) / 1.055) ** 2.4 if v > 0.04045 else v / 12.92 for v in c] + [a]


bpy.ops.wm.read_factory_settings(use_empty=True)
scene = bpy.context.scene


def material(name, colour, rough=0.6):
    m = bpy.data.materials.new(name)
    m.use_nodes = True
    b = m.node_tree.nodes["Principled BSDF"]
    b.inputs["Base Color"].default_value = rgb(colour)
    b.inputs["Roughness"].default_value = rough
    return m


m_live, m_plate, m_glue, m_edge = (material("live", LIVE), material("plate", PLATE),
                                   material("glue", GLUE, 0.7), material("edge", EDGE))


def box(bm, x0, y0, z0, x1, y1, z1):
    vs = [bm.verts.new((x, y, z)) for z in (z0, z1) for y in (y0, y1) for x in (x0, x1)]
    for f in ((0, 1, 3, 2), (4, 6, 7, 5), (0, 4, 5, 1), (2, 3, 7, 6), (0, 2, 6, 4), (1, 5, 7, 3)):
        bm.faces.new([vs[i] for i in f])


def add_mesh(name, build, mat):
    me = bpy.data.meshes.new(name)
    bm = bmesh.new()
    build(bm)
    bm.to_mesh(me)
    bm.free()
    ob = bpy.data.objects.new(name, me)
    ob.data.materials.append(mat)
    scene.collection.objects.link(ob)
    return ob


H, CELL = 0.55, 0.86                     # cube height and width (cells are unit squares)
for t, g in enumerate(phases):
    z = t * GAP
    add_mesh(f"plate{t}", lambda bm: box(bm, 0, 0, z - 0.18, P, P, z), m_plate)
    add_mesh(f"rim{t}", lambda bm: [box(bm, -0.04, -0.04, z - 0.2, P + 0.04, 0.0, z + 0.01),
                                   box(bm, -0.04, P, z - 0.2, P + 0.04, P + 0.04, z + 0.01),
                                   box(bm, -0.04, 0, z - 0.2, 0.0, P, z + 0.01),
                                   box(bm, P, 0, z - 0.2, P + 0.04, P, z + 0.01)], m_edge)

    def tiles(bm, gl=glue[t], z=z):
        for y in range(P):
            for x in range(P):
                if gl[y][x]:
                    box(bm, x + 0.03, P - 1 - y + 0.03, z, x + 0.97, P - y - 0.03, z + 0.012)
    if any(map(any, glue[t])):
        add_mesh(f"glue{t}", tiles, m_glue)

    def cubes(bm, g=g, z=z):
        for y in range(P):
            for x in range(P):
                if g[y][x]:
                    o = (1 - CELL) / 2
                    box(bm, x + o, P - 1 - y + o, z + 0.012, x + o + CELL, P - 1 - y + o + CELL, z + H)
    add_mesh(f"cells{t}", cubes, m_live)

centre = Vector((P / 2, P / 2, (T - 1) * GAP / 2))
az, el = math.radians(-45), math.radians(data.get("elev", 30))
d = 80
cam_data = bpy.data.cameras.new("cam")
cam_data.type = "ORTHO"
cam_data.ortho_scale = data.get("ortho", max(P * 1.6, (T - 1) * GAP * 1.12 + P * 0.9))
cam = bpy.data.objects.new("cam", cam_data)
cam.location = centre + d * Vector((math.cos(el) * math.sin(az), -math.cos(el) * math.cos(az),
                                    math.sin(el)))
cam.rotation_mode = "QUATERNION"
cam.rotation_quaternion = (centre - cam.location).to_track_quat("-Z", "Y")
scene.collection.objects.link(cam)
scene.camera = cam

sun = bpy.data.lights.new("sun", "SUN")
sun.energy, sun.angle = 3.2, math.radians(25)
sun_o = bpy.data.objects.new("sun", sun)
sun_o.rotation_euler = (math.radians(40), math.radians(-25), math.radians(-30))
scene.collection.objects.link(sun_o)
world = bpy.data.worlds.new("w")
world.use_nodes = True
world.node_tree.nodes["Background"].inputs["Color"].default_value = (1, 1, 1, 1)
world.node_tree.nodes["Background"].inputs["Strength"].default_value = 0.65
scene.world = world

r = scene.render
r.engine = "CYCLES"
scene.cycles.device = "CPU"
scene.cycles.samples = data.get("samples", 48)
scene.cycles.use_denoising = True
r.resolution_x, r.resolution_y = data.get("res", [1400, 1700])
r.film_transparent = True
r.image_settings.file_format = "PNG"
r.image_settings.color_mode = "RGBA"
scene.view_settings.view_transform = "Standard"
r.filepath = os.path.abspath(out)
bpy.ops.render.render(write_still=True)

full = bpy.data.images.load(r.filepath)
w, h = full.size
a = np.array(full.pixels[:], dtype=np.float32).reshape(h, w, 4)
ys, xs = np.nonzero(a[:, :, 3] > 0.01)
x0, x1 = max(0, xs.min() - 12), min(w, xs.max() + 13)
y0, y1 = max(0, ys.min() - 12), min(h, ys.max() + 13)
crop = bpy.data.images.new("crop", x1 - x0, y1 - y0, alpha=True)
crop.pixels.foreach_set(np.ascontiguousarray(a[y0:y1, x0:x1]).ravel())
crop.filepath_raw, crop.file_format = r.filepath, "PNG"
crop.save()
print("wrote", r.filepath, x1 - x0, y1 - y0)
