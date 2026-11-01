"""Render an oscillator as a stack of layers, one per generation (time runs upward), viewed
with an orthographic camera from an oblique angle.  Live cells are raised cubes on a thin plate;
plates of phases denser than 1/2 are tinted orange.  Writes the PNG (cropped) and a JSON file
with, for every layer, the image position just right of the plate, for LaTeX labels.
usage: Blender -b -P stack_blender.py -- stack.json out.png
stack.json: {"phases": [[[0/1,...],...],...], "gap": g}  (each phase a P x P patch)"""
import json
import math
import os
import sys

import bmesh
import bpy
import numpy as np
from mathutils import Vector
from bpy_extras.object_utils import world_to_camera_view

src, out = sys.argv[sys.argv.index("--") + 1:][:2]
data = json.load(open(src))
phases = data["phases"]
T, P = len(phases), len(phases[0])
GAP = data.get("gap", 5.0)
DENS = data.get("dens") or [sum(map(sum, g)) / (P * P) for g in phases]
LIVE, PLATE, PLATE_HOT, EDGE = "#26324a", "#ece9e1", "#f6c9b3", "#b9b6ae"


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


m_live, m_plate, m_hot, m_edge = (material("live", LIVE), material("plate", PLATE),
                                  material("hot", PLATE_HOT), material("edge", EDGE))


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
    dens = DENS[t]
    add_mesh(f"plate{t}", lambda bm: box(bm, 0, 0, z - 0.18, P, P, z), m_hot if dens > 0.5 else m_plate)
    add_mesh(f"rim{t}", lambda bm: [box(bm, -0.04, -0.04, z - 0.2, P + 0.04, 0.0, z + 0.01),
                                   box(bm, -0.04, P, z - 0.2, P + 0.04, P + 0.04, z + 0.01),
                                   box(bm, -0.04, 0, z - 0.2, 0.0, P, z + 0.01),
                                   box(bm, P, 0, z - 0.2, P + 0.04, P, z + 0.01)], m_edge)

    def cubes(bm, g=g, z=z):
        for y in range(P):
            for x in range(P):
                if g[y][x]:
                    o = (1 - CELL) / 2
                    box(bm, x + o, P - 1 - y + o, z, x + o + CELL, P - 1 - y + o + CELL, z + H)
    add_mesh(f"cells{t}", cubes, m_live)

# orthographic camera from an oblique angle
centre = Vector((P / 2, P / 2, (T - 1) * GAP / 2))
az, el = math.radians(-45), math.radians(24)
d = 60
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
scene.cycles.samples = 64
scene.cycles.use_denoising = True
r.resolution_x, r.resolution_y = 1400, 2000
r.film_transparent = True
r.image_settings.file_format = "PNG"
r.image_settings.color_mode = "RGBA"
scene.view_settings.view_transform = "Standard"
r.filepath = os.path.abspath(out)
bpy.ops.render.render(write_still=True)

# label anchors: just right of the right-hand corner of each plate, in full-frame pixels
anchors = []
for t in range(T):
    v = world_to_camera_view(scene, cam, Vector((P + 0.6, 0.0, t * GAP)))
    anchors.append((v.x * r.resolution_x, v.y * r.resolution_y))
# crop the transparent margin and convert anchors to fractions of the cropped image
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
rel = [(float((ax - x0) / (x1 - x0)), float((ay - y0) / (y1 - y0))) for ax, ay in anchors]
json.dump({"anchors": rel, "size": [int(x1 - x0), int(y1 - y0)]},
          open(os.path.splitext(r.filepath)[0] + "_anchors.json", "w"))
print("anchors", rel)
