"""U2d: no finite defect in vertical stripes has negative deficit inside Q(R).

Variables on Q(R), stripes fixed on Q(R + 2) minus Q(R), both equations on Q(R + 1) (as in
close_radius.py), and a cardinality constraint: live cell-phases in Q(R) at least the stripes' own
count + 1.  UNSAT means every closure has deficit >= 0.  A SAT answer would be a counterexample: the
closed box tiles a torus of period 2R + 5 rounded up to even with stripes in between.  Both box
alignments; horizontal stripes are the rotation.  The double stripes need no test (a width-2
collar forces the interior, close_candidates.log).
usage (from search/gadget): python3 deficit_sign.py R0 R1"""
import sys
import time
from pysat.card import CardEnc, EncType
sys.path.insert(0, '..')
import p2sat as ps


def main():
    r0, r1 = int(sys.argv[1]), int(sys.argv[2])
    G = ps.BACKGROUNDS['vstripes']
    for R in range(r0, r1 + 1):
        for ox in range(G.shape[2]):
            t0 = time.time()
            m = ps.Model()
            m.free(ps.Q(R))
            m.fix_background(G, ps.ring(R, R + 2), ox, 0)
            m.constrain(ps.Q(R + 1))
            cells = sorted(ps.Q(R))
            bg = sum(int(G[t, y % G.shape[1], (x + ox) % G.shape[2]]) for (x, y) in cells for t in (0, 1))
            live = [m.var[(t, x, y)] for (x, y) in cells for t in (0, 1)]
            enc = CardEnc.atleast(lits=live, bound=bg + 1, top_id=m.nv, encoding=EncType.seqcounter)
            m.nv = max(m.nv, enc.nv)
            for cl in enc.clauses:
                m.add(cl)
            ok = m.solve({})
            print(f"R = {R}, alignment {ox}: {2 * len(cells)} cell-phases, stripes {bg} live; "
                  f"closure with more live: {'FOUND' if ok else 'none'} ({time.time() - t0:.0f}s)", flush=True)
            if ok:
                W = m.pattern(-R - 2, R + 2, -R - 2, R + 2)
                assert ps.check_patch(W, 1)
                for t in (0, 1):
                    print("\n".join("  " + "".join('#' if v else '.' for v in row) for row in W[t]))
                    print()
            m.close()


if __name__ == '__main__':
    main()
