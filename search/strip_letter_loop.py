"""The split loop with letter memory (hpc/tools/mixl.sh) as one restartable program, for a unit on another cluster (2026-12-26).

usage: strip_letter_loop.py DIR SEED ROUNDS     (env BASE_CLASSES, SKEL_CLASSES, EXT_CACHE_DIR and the solver's settings as in mixl.sh)

SEED holds a finished round: split.npz, cert.npz, ckpt.npz and edges.{c,deg,dst,key,meta,sig,tab,wl,done}.  Round r: split where the dual breaks the flip
(GROW), give every state the last n letters (LSCHED="rows:n ...", by the rows of the round before), forbid the words of the dual (SHARE, MAXWORDS), number the
states for locality (strip_table_local.py; LOCAL=0: not), solve from the last point.  A round whose cert_r*.npz exists is not run again; a solve that was cut off goes on from its checkpoint.  Edges and checkpoints older than two
rounds are removed (KEEP_ALL=1: kept).
MERGE=x (2026-12-26, needs FAST=1): every solved round is merged (search/strip_coarsen.py) giving up the share x of what its memory is used for, and the next round splits the merged table,
from the merged point; MERGE_PASSES=8.  A merge gives up at most MERGE_ETA (0.02) of the dual value (without that cap the 379 classes stalled at 0.00009).  LPERIOD=p: the letters are given back to all states only in every p-th round (1: always).  Stops at eta <= ETA_STOP (primal and dual), above MAXROWS, or when DIR/stop exists.
"""
import fcntl, glob, os, re, subprocess, sys
import numpy as np


def run(cmd, env, tag, keep=None, must=True):
    val = None
    with subprocess.Popen(cmd, env={**os.environ, 'PYTHONUNBUFFERED': '1', **env}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as p:
        for ln in p.stdout:
            if keep is None or re.search(keep, ln):
                print(f"{tag}: {ln.rstrip()[:400]}", flush=True)
            m = re.match(r"eta (?:~=|=|~)? ?([-0-9.e]+)", ln)
            val = float(m.group(1)) if m else val
    if must and p.returncode:
        sys.exit(f"{tag}: {os.path.basename(cmd[1] if len(cmd) > 1 else cmd[0])} failed with code {p.returncode}")
    return val


def climb(D, levels):
    """LEVELS="table1.npz:MAXIT table2.npz:MAXIT ...": makes the seed instead of reading one (2026-12-27).  The first, coarsest table is solved from nothing on the loop's window set; every
    next one refines the table before and starts from its point, whose rows all stay satisfied.  A point carried to more windows violates rows by 10 and more, and at 10^9 rows the solver
    does not repair that.  Each level is a folder D/level{i} that can serve as a seed; levels already solved are kept, an unfinished one goes on from its checkpoint."""
    E, py, prev = os.environ, sys.executable, None
    for i, x in enumerate(levels.split(), 1):
        table, its = x.rsplit(':', 1)
        L = f"{D}/level{i}"
        os.makedirs(L, exist_ok=True)
        if not os.path.exists(f"{L}/cert.npz"):
            if not os.path.exists(f"{L}/split.npz"):
                run([py, 'search/strip_over.py', table, f"{prev}/split.npz" if prev else '-', f"{L}/tmp.npz"], {}, f"level {i} table")
                os.replace(f"{L}/tmp.npz", f"{L}/split.npz")
            env = {'SKEL_TABLE': f"{L}/split.npz", 'EDGES': f"{L}/edges", 'CKPT': f"{L}/ckpt.npz", 'MAXIT': its}
            if prev:
                env.update({'WARM_EDGES': f"{prev}/edges", 'WARM_MU': f"{prev}/ckpt.npz", 'WARM': f"{prev}/cert.npz:1"})
            lock = open(E['GPU_LOCK'], 'w') if E.get('GPU_LOCK') else None
            if lock:
                run([py, 'search/strip_implicit_lp.py', '1'], {**env, 'EDGES_ONLY': '1'}, f"level {i} edges")
                fcntl.flock(lock, fcntl.LOCK_EX)
            run([py, 'search/strip_implicit_lp.py', '1'], {**env, 'SAVE': f"{L}/tmp_cert.npz"}, f"level {i}")
            if lock:
                lock.close()
            if not os.path.exists(f"{L}/tmp_cert.npz"):
                sys.exit(f"level {i}: the solve left no point")
            os.replace(f"{L}/tmp_cert.npz", f"{L}/cert.npz")
            for f in [f"{L}/edges.mu0.npy"] + (glob.glob(f"{prev}/edges.*") + [f"{prev}/ckpt.npz"] if prev and E.get('KEEP_ALL') != '1' else []):
                if os.path.exists(f):
                    os.remove(f)
        prev = L
    return prev


def main(D, seed, rounds):
    os.makedirs(D, exist_ok=True)
    E = os.environ
    if E.get('LEVELS'):
        seed = climb(D, E['LEVELS'])
    grow, share, maxw = E.get('GROW', '0.12'), E.get('SHARE', '0.35'), E.get('MAXWORDS', '100')
    sched = [tuple(map(int, x.split(':'))) for x in E.get('LSCHED', '0:4').split()]
    py = sys.executable
    at = lambda kind, r: (f"{seed}/{kind}" if r == 0 else f"{D}/{kind}_r{r}")
    share_m, period = float(E.get('MERGE', '0')), int(E.get('LPERIOD', '1'))

    def base(q):
        """cert, ckpt and edges that round q + 1 starts from: round q, merged if MERGE is set."""
        f = at('cert', q) + '.npz', at('ckpt', q) + '.npz', at('edges', q)
        if not share_m or q == 0:
            return f
        g = f"{D}/mcert_r{q}.npz", f"{D}/mckpt_r{q}.npz", f"{D}/medges_r{q}"
        if not os.path.exists(f"{D}/merged{q}.npz"):
            run([py, 'search/strip_coarsen.py', f"{D}/split{q}.npz", f[0], f"{D}/tmp_merged{q}.npz", repr(1 - share_m), E.get('MERGE_PASSES', '8')], {'CARRY': ' '.join((f[2], f[1], g[2], g[0], g[1]))}, f"r{q} merge", "round|merged|wrote|image|multipliers|Error")
            os.replace(f"{D}/tmp_merged{q}.npz", f"{D}/merged{q}.npz")
        return g
    have = [r for r in range(1, rounds + 1) if os.path.exists(at('cert', r) + '.npz') and os.path.exists(at('ckpt', r) + '.npz')]
    for r in range(max(have, default=0) + 1, rounds + 1):          # the rounds before the last finished one have lost their checkpoints
        q = r - 1
        cert, ck, ed = at('cert', r) + '.npz', at('ckpt', r) + '.npz', at('edges', r)
        if os.path.exists(cert) and os.path.exists(ck):
            continue
        if os.path.exists(f"{D}/stop"):
            print("stopped by file", flush=True)
            return
        pc, pk, pe = base(q)
        rows = int(np.fromfile(pe + '.meta', dtype=np.int64)[1])
        eta = float(np.load(pc)['eta']) if 'eta' in np.load(pc).files else None
        dual = float(np.load(pk)['dual']) if 'dual' in np.load(pk).files else None
        if eta is not None and dual is not None:         # the primal value of an unfinished solve lies below the true one (its rows are violated): both must be small
            eta = max(eta, dual)
        print(f"r{r}: after {rows} rows, eta {eta} (the larger of primal and dual)", flush=True)
        if rows > int(float(E.get('MAXROWS', '9e8'))) or (eta is not None and eta <= float(E.get('ETA_STOP', '1e-6'))):
            print("done: value or size reached", flush=True)
            return
        n = max((k for m, k in sched if rows >= m), default=0) if (r - 1) % period == 0 else 0
        table = f"{D}/split{r}.npz"
        if not os.path.exists(table):
            run([py, 'search/strip_split.py', pe, pk, f"{D}/s{r}.npz", '10000000', '0.99', grow], {'LETTERS': str(n)}, f"r{r} split", "flip defect|splitting|LETTER|Error")
            np.load(pk)['mu'].astype(np.float64).tofile(f"{D}/mu.bin")      # single precision from FAST=1
            run(['bin/orbit_sample', pe, f"{D}/mu.bin", str(r), '100', '40000', '8000', '400'], {'WORDS': f"{D}/words{r}.txt"}, f"r{r} words", "walks|forbidden")
            tmp = f"{D}/tmp_split{r}.npz"                # whole or absent: a cut-off step must not leave half a table
            run([py, 'search/strip_words.py', f"{D}/s{r}.npz", f"{D}/words{r}.txt", tmp, share, maxw], {}, f"r{r} words")
            if E.get('LOCAL', '1') == '1':               # neighbouring states step to neighbours: faster sweeps, the same LP
                run([py, 'search/strip_table_local.py', tmp, f"{D}/tmp_local{r}.npz"], {}, f"r{r} local")
                os.replace(f"{D}/tmp_local{r}.npz", tmp)
            os.replace(tmp, table)
        lock = open(E['GPU_LOCK'], 'w') if E.get('GPU_LOCK') else None      # one process at a time on an exclusive GPU: other runs hold the same file
        if lock:
            run([py, 'search/strip_implicit_lp.py', '1'], {'SKEL_TABLE': table, 'EDGES': ed, 'EDGES_ONLY': '1', 'WARM_EDGES': pe, 'WARM_MU': pk, 'CKPT': ck}, f"r{r} edges")      # also the lifted multipliers: all that needs no GPU

            fcntl.flock(lock, fcntl.LOCK_EX)
        run([py, 'search/strip_implicit_lp.py', '1'], {'WARM': pc + ':1', 'WARM_EDGES': pe, 'WARM_MU': pk, 'SKEL_TABLE': table, 'CKPT': ck, 'EDGES': ed, 'SAVE': cert}, f"r{r}")
        if lock:
            lock.close()
        if not os.path.exists(cert):
            sys.exit(f"r{r}: the solve left no point")
        if os.path.exists(ed + '.mu0.npy'):
            os.remove(ed + '.mu0.npy')
        if E.get('KEEP_ALL') != '1' and r > 2:
            for f in glob.glob(f"{D}/edges_r{r - 2}.*") + glob.glob(f"{D}/medges_r{r - 2}.*") + [f"{D}/ckpt_r{r - 2}.npz", f"{D}/mckpt_r{r - 2}.npz"]:
                if os.path.exists(f):
                    os.remove(f)
    print("finished", flush=True)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]))
