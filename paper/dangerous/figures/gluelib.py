"""Shared helpers for the figure scripts: the allowed set, pair-window codes, glue maps and the
configurations of the figures (all from the JSON files written by extract_data.py)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
_A = json.load(open(os.path.join(HERE, "allowed33.json")))
ALLOWED = set(_A["codes"])
CELLS = [tuple(c) for c in _A["cells"]]          # bit n of a code = cell (dx, dy, t)


def code(x, i, j, tau):
    """Code of the pair window centred at (i, j) with phases (tau, tau + 1); x[t][j][i] periodic."""
    H, L = len(x[0]), len(x[0][0])
    return sum(int(x[(t + tau) % 2][(j + dy) % H][(i + dx) % L]) << n for n, (dx, dy, t) in enumerate(CELLS))


def glue_map(x):
    H, L = len(x[0]), len(x[0][0])
    return [[[int(code(x, i, j, tau) not in ALLOWED) for i in range(L)] for j in range(H)] for tau in (0, 1)]


def family_config(name):
    """The kappa* minimizer of family name = 'a,b' on an L x L periodic patch, x(i, j) = w[(b i - a j) mod L]."""
    c = json.load(open(os.path.join(HERE, "crystals.json")))[name]
    a, b, L = c["a"], c["b"], len(c["w0"])
    return [[[int(w[(b * i - a * j) % L]) for i in range(L)] for j in range(L)] for w in (c["w0"], c["w1"])]


def orbit41():
    o = json.load(open(os.path.join(HERE, "orbit41.json")))
    a, s, row = o["a"], o["s"], o["row"]
    return [[[row[t][(i - s * j) % a] for i in range(a)] for j in range(a)] for t in (0, 1)]


def halforbit():
    return json.load(open(os.path.join(HERE, "halforbit.json")))["torus"]


def patch(x, P, i0=0, j0=0):
    """A P x P patch of the periodic configuration x (both phases)."""
    H, L = len(x[0]), len(x[0][0])
    return [[[x[t][(j0 + j) % H][(i0 + i) % L] for i in range(P)] for j in range(P)] for t in (0, 1)]
