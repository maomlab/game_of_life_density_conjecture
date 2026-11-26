"""Can a cell next to a finite block of double stripes be a stator or a dead cell? (track S, S5)

The m x m block is forced complementary (B = not A, so double stripes by Complementary.lean); Life
(both directions) holds on the (m + 2g) x (m + 2g) region around it, the outer ring is free.  Asks
for a stator or dead cell at distance `dist` from the middle of some side.  Compare
`interface_sat.py`: with vertical periodicity a band of double stripes forces its neighbours.
usage (from search/): python3 dstripe_block_sat.py"""
import sys, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
def life(c,n): return int(n==3 or (c and n==2))
def test(m, g, dist):
    pool=IDPool(); W=m+2*g+2
    x={(i,j,t):pool.id((i,j,t)) for i in range(W) for j in range(W) for t in (0,1)}
    cl=[]
    for i in range(1,W-1):
        for j in range(1,W-1):
            nb=[(i+a,j+b) for a in (-1,0,1) for b in (-1,0,1) if a or b]
            for t in (0,1):
                for mask in range(512):
                    c,n=mask&1,bin(mask>>1).count('1')
                    for nx in (0,1):
                        if life(c,n)!=nx:
                            cl.append([(-1 if c else 1)*x[(i,j,t)]]+[(-1 if (mask>>(k+1))&1 else 1)*x[(a,b,t)] for k,(a,b) in enumerate(nb)]+[(-1 if nx else 1)*x[(i,j,1-t)]])
    o=g+1
    for i in range(o,o+m):
        for j in range(o,o+m):
            cl+=[[x[(i,j,0)],x[(i,j,1)]],[-x[(i,j,0)],-x[(i,j,1)]]]
    # some cell at Chebyshev distance `dist` from the block (along the middle of each side) is S or D
    cand=[]
    mid=o+m//2
    for (i,j) in [(o-dist,mid),(o+m-1+dist,mid),(mid,o-dist),(mid,o+m-1+dist)]:
        e=pool.id(('e',i,j)); cand.append(e)
        cl+=[[-e, pool.id(("eq",i,j))]]
        q=pool.id(('eq',i,j))  # q -> A==B
        cl+=[[-q,-x[(i,j,0)],x[(i,j,1)]],[-q,x[(i,j,0)],-x[(i,j,1)]]]
    cl.append(cand)
    s=Cadical153(bootstrap_with=cl); t0=time.time(); r=s.solve()
    return r, time.time()-t0
for m in (4,5,6,8):
    for dist in (1,2):
        r,dt=test(m,3,dist)
        print(f"complementary {m}x{m} block, Life on 3 cells around it: a non-rotor cell at distance {dist} from the middle of a side {'EXISTS' if r else 'impossible'} ({dt:.1f}s)",flush=True)
