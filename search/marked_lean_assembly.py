"""Do the last modules of a marked export fit their blocks?  (2026-12-28, ROADMAP L.4; as search/strip_lean_assembly.py for the older format)

Writes to OUT/GolDensity: the main module without its data (the five tables read 0; numbers and window masks stay), the statements of all block modules, word for word, with `sorry` for their proofs, in
PARTS files, and the final module as exported, with `#print axioms` and `#check`.  If that compiles, only the blocks themselves are left for the cluster.  This proves no density bound: the axiom list has
`sorryAx`, as it must.

usage: marked_lean_assembly.py MANIFEST.json OUT      env PARTS=4
then, for the main module, the parts and the final one: lean --root=OUT -o LIB/GolDensity/X.olean OUT/GolDensity/X.lean"""
import json
import os
import re
import sys


def main(manifest, out, parts=4):
    M = json.load(open(manifest))
    src, to = os.path.dirname(os.path.abspath(manifest)), out + '/GolDensity'
    os.makedirs(to, exist_ok=True)
    rd = lambda m: open(f'{src}/{m.split(".")[-1]}.lean').read()              # noqa: E731
    name = M['main'][len('Strip'):]
    t = re.sub(rf'import GolDensity\.Strip{name}D\d+\n', '', rd(M['main']))
    t = re.sub(rf'noncomputable def {name}(SA|SB|V|E|B|T) : NTree := .*\n', '', t)
    for f in 'SVEBT':
        t, n = re.subn(rf'\n  {f} := fun \w+ => .*', f'\n  {f} := fun _ => 0', t)
        assert n == 1, f
    t, n = re.subn(rf'(theorem {name}_start .*?:= )by decide \+kernel', r'\1sorry', t)
    assert n == 1
    open(f'{to}/{M["main"]}.lean', 'w').write(t)
    body = []
    for b in M['blocks']:
        x = rd(b)
        assert f'import GolDensity.{M["main"]}\n' in x
        body.append(x[x.index('namespace StripRegular') + 22:x.rindex('end StripRegular')].replace('by decide +kernel', 'sorry'))
    names = [f'{name}Part{i}' for i in range(parts)]
    for i, p in enumerate(names):
        open(f'{to}/{p}.lean', 'w').write(f'import GolDensity.{M["main"]}\nimport GolDensity.StripMarkedAll\nset_option warn.sorry false\nnamespace StripRegular\n' + ''.join(body[i::parts]) + '\nend StripRegular\n')
    x = rd(M['final'])
    assert set(re.findall(r'^import (\S+)', x, re.M)) == set(M['blocks']), 'the final module does not import every block'
    x = re.sub(r'(import .*\n)+', ''.join(f'import GolDensity.{p}\n' for p in names), x, count=1)
    open(f'{to}/{M["final"]}.lean', 'w').write(x + ''.join(f'\n#print axioms {a}\n#check @{a}\n' for a in M['axioms']))
    print(' '.join([M['main']] + names + [M['final']]))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], int(os.environ.get('PARTS', '4')))
