"""Write a unit for the truncated-cascade loop: solve (strip_implicit_lp.py), sample and refine (strip_refine.py), repeat.

usage: python3 search/make_loop_unit.py UNIT.json ID CLASSES.json DEPTH KEEP0 ROUNDS THRESHOLD WHY [key=value ...]
       KEEP0 is "out:..." or "unit:..."; key=value: maxit, mem, hours, log2cap, list_from, walkers, steps, forbid, omega0, omega_min, deep, parts, marks
"""
import json
import sys

out, uid, cls, depth, keep0, rounds, thr, why = sys.argv[1:9]
o = dict(maxit='30000', mem='60', hours='8', log2cap='27', list_from='2', walkers='100000', steps='80', forbid='6', omega0='1e-3', omega_min='2e-5')
o.update(a.split('=', 1) for a in sys.argv[9:])
A, C = 'unit:data/all_admissible_3103.json', f'unit:data/{cls}'
cache = dict(EXT_CACHE_DIR='out:../extcache')
if 'deep' in o:                                  # deep=classes.json:J (CASCADE_DEEP)
    cache['CASCADE_DEEP'] = f'unit:data/{o["deep"]}'
if 'parts' in o:                                 # parts=a.json:da,b.json:db (CASCADE_PARTS; DEPTH = da + db + ..)
    cache['CASCADE_PARTS'] = ','.join(f'hpc/units/data/{x}' for x in o['parts'].split(','))
if 'marks' in o:                                 # marks=classes.json: marked strips (strip_marked.py), needs list_from=1
    assert o['list_from'] == '1'
    cache['MARKS'] = f'unit:data/{o["marks"]}'
jobs = []
for i in range(int(rounds)):
    k = f'out:keep{i}_{float(thr):g}.npz' if i else keep0
    jobs.append(dict(key=f'r{i}', depth=int(depth), script='strip_implicit_lp.py', args=[depth], env=dict(
        cache, BASE_CLASSES=A, SKEL_CLASSES=C, FORBID=o['forbid'], CASCADE_KEEP=k, TOL='3e-5', MAXIT=o['maxit'], DTYPE='f8', LOG2CAP=o['log2cap'],
        LOG_EVERY='300', OMEGA0=o['omega0'], OMEGA_MIN=o['omega_min'], CKPT=f'out:ckpt_r{i}.npz', CKPT_EVERY='1800', EDGES=f'out:edges_r{i}', SAVE=f'out:cert_r{i}.npz')))
    if i < int(rounds) - 1:
        jobs.append(dict(key=f'refine{i}', depth=int(depth), script='strip_refine.py', args=[f'out:edges_r{i}', f'out:ckpt_r{i}.npz', f'out:keep{i + 1}', thr], env=dict(
            cache, BASE_CLASSES=A, NEW_CLASSES=C, NEW_DEPTH=depth, WALKERS=o['walkers'], STEPS=o['steps'], BURN='80', SEED=str(i), LIST_FROM=o['list_from'], UNION=k)))
json.dump(dict(id=uid, kind='strip-coupled-eta', why=why, params=dict(jobs=jobs),
               resources=dict(partition='gpu', gpus=1, cpus=8, mem_gb=int(o['mem']), hours=int(o['hours']))), open(out, 'w'), indent=1)
