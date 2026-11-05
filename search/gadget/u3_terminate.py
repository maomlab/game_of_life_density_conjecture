"""U3b: can every rigid strip structure end in (and start from) the main component, given more room?
For each background pair and width w, every cyclic SCC of the strip graph other than the largest is
tested with strip_wire.terminate (margins up to M rows on each side, boxes up to 20 columns).
usage (from search/gadget): python3 u3_terminate.py [double] W [W ...] > ../logs/gadget/strip_terminate.log
  double: the double-stripe backgrounds (complementary period-2 oscillators) instead"""
import sys
import time
import strip_wire as sw

CASES = [('dead', 'dead'), ('vstripes:0,0', 'vstripes:0,0'), ('vstripes:0,0', 'vstripes:1,0'),
         ('dead', 'vstripes:0,0'), ('dead', 'hstripes:0,0'), ('dead', 'hstripes:0,1')]
DOUBLE = [('dvstripes:0,0', 'dvstripes:0,0'), ('dvstripes:0,0', 'dvstripes:1,0'),
          ('dvstripes:0,0', 'dvstripes:2,0')]


def hcases(w):
    out = []
    for oy in (0, 1):
        out.append((f'hstripes:0,{oy}', f'hstripes:0,{(w + oy) % 2}'))        # continue
        out.append((f'hstripes:0,{oy}', f'hstripes:0,{(w + oy + 1) % 2}'))    # shifted
    return out


def dhcases(w):
    """Along horizontal double stripes (y-period 4): continue, and the three shifts."""
    return [('dhstripes:0,0', f'dhstripes:0,{(w + k) % 4}') for k in range(4)]


DBL = False

if __name__ == '__main__':
    good = sw.good_table()
    if sys.argv[1] == 'double':
        DBL = True
        sys.argv.pop(1)
    for w in (int(a) for a in sys.argv[1:]):
        cases = DOUBLE + dhcases(w) if DBL else CASES + hcases(w)
        for b, t in cases:
            t0 = time.time()
            res = sw.terminate(w, sw.parse_bg(b), sw.parse_bg(t), good)
            bad = [k + 1 for k, r in enumerate(res) if r['out'] is None or r['in'] is None]
            print(f"  -> {len(res)} non-base SCCs, not connected to the base up to margin 6: {bad} "
                  f"({time.time() - t0:.0f}s)", flush=True)
