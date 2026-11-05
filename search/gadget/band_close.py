"""Can a finite piece of a double-stripe band (strip_wire, w = 4, rigid period-12 defect across the
double stripes) be closed off?  The pin: LEN columns of the band (4 rows) with ROWS rows of double
stripes above and below; closing into a background at radius R as in close_radius.py.
CONTROL=1 pins plain double stripes of the same size instead (is the band the obstruction?).
usage (from search/gadget): [LEN=12] [ROWS=2] [RMAX=12] [CONTROL=1] python3 band_close.py BG [BG ...]"""
import os
import sys
import time
sys.path.insert(0, '..')
import p2sat as ps
import strip_wire as sw

LEN = int(os.environ.get('LEN', '12'))
ROWS = int(os.environ.get('ROWS', '2'))
RMAX = int(os.environ.get('RMAX', '12'))


def main():
    good = sw.good_table()
    bot, top = sw.parse_bg('dvstripes:0,0'), sw.parse_bg('dvstripes:0,0')
    w = 4
    S = sw.structures(w, bot, top, good)
    G = ps.BACKGROUNDS['dvstripes']
    bands = [(cols, pos) for size, cols, pos, q in S if size == 12]
    cols, pos = bands[0]
    x0, y0 = -(LEN // 2), -(w // 2)
    pin = {}
    for k in range(LEN):
        x = x0 + k
        # strip column at absolute x = pos + k (mod 4) in the band's frame; shift the frame so that
        # the pinned column at x has background phase (x - x0 + pos) mod 4
        X = pos + k
        for y in range(-ROWS, w + ROWS):
            for t in (0, 1):
                band = 0 <= y < w and not os.environ.get('CONTROL')
                v = (cols[k % len(cols)] >> (2 * y + t)) & 1 if band else int(G[t, 0, X % 4])
                pin[(t, x, y + y0)] = v
    print(f"{'control (plain double stripes)' if os.environ.get('CONTROL') else 'band'} pin: "
          f"{LEN} columns x {w + 2 * ROWS} rows", flush=True)
    for name in sys.argv[1:]:
        B = ps.BACKGROUNDS[name]
        res = None
        for R in range(max(LEN // 2, w // 2 + ROWS), RMAX + 1):
            t0 = time.time()
            ok = False
            for oy in range(B.shape[1]):
                for ox in range(B.shape[2]):
                    m = ps.Model()
                    m.free(ps.Q(R))
                    m.fix_background(B, ps.ring(R, R + 2), ox, oy)
                    m.constrain(ps.Q(R + 1))
                    if m.solve(pin):
                        W = m.pattern(-R - 2, R + 2, -R - 2, R + 2)
                        assert ps.check_patch(W, 1)
                        ok = True
                    m.close()
                    if ok:
                        break
                if ok:
                    break
            print(f"  {name}: radius {R}: {'closes' if ok else 'no'} ({time.time() - t0:.0f}s)", flush=True)
            if ok:
                res = R
                for t in (0, 1):
                    print("\n".join("    " + "".join('#' if v else '.' for v in row) for row in W[t][1:-1, 1:-1]))
                    print()
                break
        print(f"{name}: closing radius {res}", flush=True)


if __name__ == '__main__':
    main()
