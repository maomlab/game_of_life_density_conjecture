"""U3b: can every rigid strip structure end in (and start from) the main component, given more room?
For each background pair and width w, every cyclic SCC of the strip graph other than the largest is
tested with strip_wire.terminate (margins up to M rows on each side, boxes up to 20 columns).
usage (from search/gadget): python3 u3_terminate.py W [W ...] > ../logs/gadget/strip_terminate.log"""
import sys
import time
import strip_wire as sw

CASES = [('dead', 'dead'), ('vstripes:0,0', 'vstripes:0,0'), ('vstripes:0,0', 'vstripes:1,0'),
         ('dead', 'vstripes:0,0'), ('dead', 'hstripes:0,0'), ('dead', 'hstripes:0,1')]


def hcases(w):
    out = []
    for oy in (0, 1):
        out.append((f'hstripes:0,{oy}', f'hstripes:0,{(w + oy) % 2}'))        # continue
        out.append((f'hstripes:0,{oy}', f'hstripes:0,{(w + oy + 1) % 2}'))    # shifted
    return out


if __name__ == '__main__':
    good = sw.good_table()
    for w in (int(a) for a in sys.argv[1:]):
        for b, t in CASES + hcases(w):
            t0 = time.time()
            res = sw.terminate(w, sw.parse_bg(b), sw.parse_bg(t), good)
            bad = [k + 1 for k, r in enumerate(res) if r['out'] is None or r['in'] is None]
            print(f"  -> {len(res)} non-base SCCs, not connected to the base up to margin 6: {bad} "
                  f"({time.time() - t0:.0f}s)", flush=True)
