"""Write an hpc unit (kind lean-blocks) that kernel-checks an exported strip certificate on the cluster,
JOBS blocks at a time (roadmap H.1, 2026-12-09).  NAME is the certificate prefix (e.g. SUHd4), ALIVE
the skeleton-simulation prefix (e.g. SUHa); the modules are those written by strip_lean_export2.py,
strip_lean_alive_export.py and strip_lean_sector_gen.py.
usage: python3 search/strip_lean_unit.py NAME ALIVE UNIT_NUMBER [JOBS] [THEOREM]"""
import glob
import json
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(__file__), '..')


def blocks(prefix):
    fs = glob.glob(os.path.join(ROOT, 'GolDensity', f'Strip{prefix}Blk*.lean'))
    return [f'GolDensity.Strip{prefix}Blk{i}' for i in sorted(int(re.search(r'Blk(\d+)', f).group(1)) for f in fs)]


def main(name, alive, number, jobs='20', theorem=None):
    theorem = theorem or f'StripRegular.{name}_sector_density_half'
    bl = blocks(name) + blocks(alive)
    unit = {
        'id': f'lean-blocks-{name}',
        'kind': 'lean-blocks',
        'why': f'Kernel-check the exported certificate {name} (with the skeleton simulation {alive}): '
               f'{len(bl)} block modules, {jobs} at a time (20-26 GB each), then the sector theorem; '
               f'axioms audited. Roadmap H.1: the laptop builds one block at a time.',
        'params': {
            'pre': [f'GolDensity.Strip{name}', f'GolDensity.Strip{alive}Data'],
            'blocks': bl,
            'tops': [f'GolDensity.Strip{name}Edges', f'GolDensity.Strip{alive}Sound', f'GolDensity.Strip{name}Density',
                     f'GolDensity.Strip{name}Classes', f'GolDensity.Strip{name}Sector'],
            'jobs': int(jobs), 'threads': 1, 'axioms': [theorem],
        },
        'resources': {'partition': 'bigmem', 'cpus': int(jobs) + 4, 'mem_gb': min(1400, 30 * int(jobs) + 60),
                      'hours': 8, 'image': 'lean'},
    }
    path = os.path.join(ROOT, 'hpc', 'units', f'{number}_lean_blocks_{name}.json')
    with open(path, 'w') as f:
        json.dump(unit, f, indent=1)
        f.write('\n')
    print(f'wrote {path}: {len(bl)} blocks')


if __name__ == '__main__':
    main(*sys.argv[1:])
