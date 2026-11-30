import sys, time
ARGV = list(sys.argv)
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, '.')
import hb_p2_data_rule as D
from hb_repair import least_k
if __name__ == '__main__':
    nmax = int(ARGV[1]); mode = ARGV[2]
    t0 = time.time()
    if mode == 'all':
        todo = [(A, B, 6) for A, B in D.configs(nmax) if A.size <= 900]
    else:
        todo = [(A, B, 4) for A, B in D.configs(30, half_only=True) if A.size > 800]
    dist = Counter()
    with Pool(int(ARGV[3])) as pool:
        for K, shape, tot in pool.imap_unordered(least_k, todo, chunksize=4):
            dist[K] += 1
    print(f"{mode}: {len(todo)} period-2 orbits ({'tori <= %d cells and the 12 kinds' % nmax if mode == 'all' else 'the two largest kinds'}), least repair length K with capacities: {dict(sorted(dist.items(), key=str))} ({time.time() - t0:.0f}s)", flush=True)
