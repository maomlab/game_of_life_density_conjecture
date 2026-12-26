#!/bin/bash
# unit.sh UNIT.json: runs one unit in the current session, no job (lean-blocks: finished modules are kept in partial.json, so it can be started again); output below $RUNS/<id>
T=$(cd $(dirname $0) && pwd); R=/scratch/maom_root/maom/$USER/gol-density/runs; J=$(realpath $1)
exec ${RUNNER:-$T/run.sh} python3 -u -c "
import json, os, sys, pathlib
from gol_density import units as U
u = json.load(open('$J')); o = pathlib.Path('$R') / u['id']; o.mkdir(parents=True, exist_ok=True)
f = {'strip-lean-export': U.unit_strip_lean_export, 'lean-blocks': U.unit_lean_blocks}[u['kind']]
q = o / 'partial.json'; p = dict(u['params'], _save_partial=lambda d: q.write_text(json.dumps(d)), _previous=json.loads(q.read_text()) if q.exists() else {})
if os.environ.get('SLURM_JOB_END_TIME'): p['_deadline'] = float(os.environ['SLURM_JOB_END_TIME'])
r = f(p if u['kind'] == 'lean-blocks' else u['params'], o, lambda m: print(m, flush=True)); (o / 'result.json').write_text(json.dumps(r, indent=1, default=str)); print('all_ok', r.get('all_ok'))"
