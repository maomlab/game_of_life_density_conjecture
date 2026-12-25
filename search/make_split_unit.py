"""Write a unit that alternates search/strip_implicit_lp.py and search/strip_split.py (2026-12-25).

usage: python3 search/make_split_unit.py hpc/units/NNN_name.json ID DEPTH "why" key=value ..
keys: rounds (12), start (- : solve the plain skeleton first, else RUNFOLDER:SUFFIX of a solved point, files edgesSUFFIX,
ckptSUFFIX.npz, certSUFFIX.npz), skel (class file in data/), split (FORBID_SPLIT 0/1), keep (CASCADE_KEEP file in data/),
base (class file, all_admissible_3103.json), maxit, tol, maxnew, share, grow (rows added per round; splits ranked by separated mass per row), hours, mem, log2cap, omega0, omega_min, every, gpus (1; the LP is sharded over them)"""
import json
import sys

out, uid, depth, why = sys.argv[1:5]
o = dict(rounds='12', start='-', skel='Gplus_135_classes.json', split='0', keep='', base='all_admissible_3103.json', maxit='20000', tol='2e-5', maxnew='100000',
         share='0.95', hours='12', mem='100', log2cap='28', omega0='1e-3', omega_min='1e-4', every='300', grow='0.1', gpus='1')
for a in sys.argv[5:]:
    k, v = a.split('=', 1)
    assert k in o, k
    o[k] = v
com = dict(EXT_CACHE_DIR='out:../extcache', BASE_CLASSES='unit:data/' + o['base'], SKEL_CLASSES='unit:data/' + o['skel'], FORBID='6')
if o['split'] == '1':
    com['FORBID_SPLIT'] = '1'
if o['keep']:
    com['CASCADE_KEEP'] = 'unit:data/' + o['keep']


def lp(k, **x):
    return dict(key=k, depth=int(depth), script='strip_implicit_lp.py', args=[depth],
                env=dict(com, TOL=o['tol'], MAXIT=o['maxit'], DTYPE='f8', LOG2CAP=o['log2cap'], LOG_EVERY=o['every'], OMEGA0=o['omega0'], OMEGA_MIN=o['omega_min'],
                         CKPT=f'out:ckpt_{k}.npz', CKPT_EVERY='1800', EDGES=f'out:edges_{k}', SAVE=f'out:cert_{k}.npz', **x))


jobs = []
if o['start'] == '-':
    jobs.append(lp('r0'))
    prev = ('out:edges_r0', 'out:ckpt_r0.npz', 'out:cert_r0.npz')
else:
    f, s = o['start'].split(':')
    prev = (f'out:../{f}/edges{s}', f'out:../{f}/ckpt{s}.npz', f'out:../{f}/cert{s}.npz')
for i in range(1, int(o['rounds']) + 1):
    jobs.append(dict(key=f'split{i}', depth=int(depth), script='strip_split.py', args=[prev[0], prev[1], f'out:split{i}.npz', o['maxnew'], o['share'], o['grow']], env=dict(com)))
    jobs.append(lp(f'r{i}', SKEL_TABLE=f'out:split{i}.npz', WARM=f'{prev[2]}:{depth}', WARM_EDGES=prev[0], WARM_MU=prev[1]))
    prev = (f'out:edges_r{i}', f'out:ckpt_r{i}.npz', f'out:cert_r{i}.npz')
json.dump(dict(id=uid, kind='strip-coupled-eta', why=why, params=dict(jobs=jobs),
               resources=dict(partition='gpu', gpus=int(o['gpus']), cpus=8 * int(o['gpus']), mem_gb=int(o['mem']), hours=int(o['hours']))), open(out, 'w'), indent=1)
