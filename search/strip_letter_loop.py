"""The split loop with letter memory (hpc/tools/mixl.sh) as one restartable program, for a unit on another cluster (2026-12-26).

usage: strip_letter_loop.py DIR SEED ROUNDS     (env BASE_CLASSES, SKEL_CLASSES, EXT_CACHE_DIR and the solver's settings as in mixl.sh)

SEED holds a finished round: split.npz, cert.npz, ckpt.npz and edges.{c,deg,dst,key,meta,sig,tab,wl,done}.  Round r: split where the dual breaks the flip
(GROW), give every state the last n letters (LSCHED="rows:n ...", by the rows of the round before), forbid the words of the dual (SHARE, MAXWORDS), solve
from the last point.  A round whose cert_r*.npz exists is not run again; a solve that was cut off goes on from its checkpoint.  Edges and checkpoints older than two
rounds are removed (KEEP_ALL=1: kept).  Stops at eta <= ETA_STOP, above MAXROWS, or when DIR/stop exists.
"""
import glob, os, re, subprocess, sys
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


def main(D, seed, rounds):
    os.makedirs(D, exist_ok=True)
    E = os.environ
    grow, share, maxw = E.get('GROW', '0.12'), E.get('SHARE', '0.35'), E.get('MAXWORDS', '100')
    sched = [tuple(map(int, x.split(':'))) for x in E.get('LSCHED', '0:4').split()]
    py = sys.executable
    at = lambda kind, r: (f"{seed}/{kind}" if r == 0 else f"{D}/{kind}_r{r}")
    for r in range(1, rounds + 1):
        q = r - 1
        cert, ck, ed = at('cert', r) + '.npz', at('ckpt', r) + '.npz', at('edges', r)
        pc, pk, pe = at('cert', q) + '.npz', at('ckpt', q) + '.npz', at('edges', q)
        if os.path.exists(cert) and os.path.exists(ck):
            continue
        if os.path.exists(f"{D}/stop"):
            print("stopped by file", flush=True)
            return
        rows = int(np.fromfile(pe + '.meta', dtype=np.int64)[1])
        eta = float(np.load(pc)['eta']) if 'eta' in np.load(pc).files else None
        print(f"r{r}: after {rows} rows, eta {eta}", flush=True)
        if rows > int(float(E.get('MAXROWS', '9e8'))) or (eta is not None and eta <= float(E.get('ETA_STOP', '1e-6'))):
            print("done: value or size reached", flush=True)
            return
        n = max((k for m, k in sched if rows >= m), default=0)
        table = f"{D}/split{r}.npz"
        if not os.path.exists(table):
            run([py, 'search/strip_split.py', pe, pk, f"{D}/s{r}.npz", '10000000', '0.99', grow], {'LETTERS': str(n)}, f"r{r} split", "flip defect|splitting|LETTER|Error")
            np.load(pk)['mu'].tofile(f"{D}/mu.bin")
            run(['bin/orbit_sample', pe, f"{D}/mu.bin", str(r), '100', '40000', '8000', '400'], {'WORDS': f"{D}/words{r}.txt"}, f"r{r} words", "walks|forbidden")
            tmp = f"{D}/tmp_split{r}.npz"                # whole or absent: a cut-off step must not leave half a table
            run([py, 'search/strip_words.py', f"{D}/s{r}.npz", f"{D}/words{r}.txt", tmp, share, maxw], {}, f"r{r} words")
            os.replace(tmp, table)
        run([py, 'search/strip_implicit_lp.py', '1'], {'WARM': pc + ':1', 'WARM_EDGES': pe, 'WARM_MU': pk, 'SKEL_TABLE': table, 'CKPT': ck, 'EDGES': ed, 'SAVE': cert}, f"r{r}")
        if not os.path.exists(cert):
            sys.exit(f"r{r}: the solve left no point")
        if E.get('KEEP_ALL') != '1' and r > 2:
            for f in glob.glob(f"{D}/edges_r{r - 2}.*") + [f"{D}/ckpt_r{r - 2}.npz"]:
                if os.path.exists(f):
                    os.remove(f)
    print("finished", flush=True)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], int(sys.argv[3]))
