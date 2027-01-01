"""70 074 windows, the table that the loop with small steps closed (ladder/u2_step12, round 4, 277e6 rows): exact stage, all rows in integers, independent check (2027-01-01); start again the same way after a break"""
import os, sys
sys.path[:0] = ['src', 'search']
import numpy as np
import marked_lp as ML, marked_work as MW, marked_unit as U
g, x = sys.argv[1:3]; p = g[:g.rindex('/')] + '/p' + g[g.rindex('/g') + 2:] + '.npz'
last = os.path.dirname(x) + '/last.npz'
if not os.path.exists(last):
    Z, key = np.load(p), np.fromfile(g + '.key', dtype=np.uint64)
    assert np.array_equal(Z['key'], key)
    K = int(np.load(g + '.table.npz')['tab'].shape[0])
    pt = MW.Point(len(key), K)
    pt.eta, pt.h, pt.phi, pt.core = 0.0, Z['h'].astype(np.float64), Z['phi'].ravel().astype(np.float64), np.ones(len(key), dtype=bool)
    cos, im = Z['cosets'], ML.images(Z['cosets'])
    pt.u[cos] = pt.u[im[1]] = Z['u']; pt.theta[Z['pairs']] = Z['theta']
    assert int(Z['wide_n']) == MW.FOUR; pt.wide = Z['wide'].astype(np.float64)
    pt.save(last, key=key); print('state written', flush=True)
U.finish('results/strip-marked-70074-exact/sector.npy', g, p, x)
