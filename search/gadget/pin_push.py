"""U2c follow-up for one window class: the smallest torus a + b containing it (mode torus), or its
closing radius into dead and stripes for R0 <= R <= R1 (mode close; logs/gadget/d947_close.log).
usage (from search/gadget): python3 pin_push.py CODE_HEX torus | close R0 R1"""
import sys
import time
sys.path.insert(0, '..')
import p2sat as ps
from close_radius import pin

c = int(sys.argv[1], 16)
mode = sys.argv[2]
P = pin(c)

class Torus(ps.Model):
    def __init__(self, a, b):
        super().__init__()
        self.a, self.b = a, b
    def lit(self, t, x, y):
        return super().lit(t, x % self.a, y % self.b)

if mode == 'torus':
    found = False
    for n in range(6, 41):
        for a in range(3, n):
            b = n - a
            if b < a:
                continue
            for flip in ((a, b), (b, a)) if a != b else ((a, b),):
                m = Torus(*flip)
                m.free([(x, y) for x in range(flip[0]) for y in range(flip[1])])
                m.constrain([(x, y) for x in range(flip[0]) for y in range(flip[1])])
                ok = m.solve({(t, x % flip[0], y % flip[1]): v for (t, x, y), v in P.items()})
                if ok:
                    W = m.pattern(0, flip[0] - 1, 0, flip[1] - 1)
                    assert ps.check_torus(W)
                    print(f"torus {flip[0]}x{flip[1]}: contains it; live {int(W[0].sum())} + {int(W[1].sum())} of {flip[0]*flip[1]}", flush=True)
                    for t in (0, 1):
                        print("\n".join("  " + "".join('#' if v else '.' for v in row) for row in W[t]))
                        print()
                    found = True
                m.close()
                if found:
                    sys.exit(0)
        print(f"  no torus with a + b = {n}", flush=True)
else:
    for R in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
        for name in ('dead', 'vstripes', 'hstripes'):
            G = ps.BACKGROUNDS[name]
            for oy in range(G.shape[1]):
                for ox in range(G.shape[2]):
                    t0 = time.time()
                    m = ps.Model()
                    m.free(ps.Q(R))
                    m.fix_background(G, ps.ring(R, R + 2), ox, oy)
                    m.constrain(ps.Q(R + 1))
                    ok = m.solve(P)
                    print(f"  R = {R} {name} ({ox},{oy}): {'closes' if ok else 'no'} ({time.time() - t0:.0f}s)", flush=True)
                    if ok:
                        W = m.pattern(-R - 2, R + 2, -R - 2, R + 2)
                        assert ps.check_patch(W, 1)
                        for t in (0, 1):
                            print("\n".join("    " + "".join('#' if v else '.' for v in row) for row in W[t]))
                            print()
                        sys.exit(0)
                    m.close()
