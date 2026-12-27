"""Do the last modules of an exported strip certificate fit its blocks?  A test before the blocks are built (2026-12-27).

    hpc/tools/runlean.sh python3 search/strip_lean_assembly.py NAME DIR        # e.g. Half /tmp/x ; DIR outside the checkout

The last modules (`Strip{NAME}Edges`, `Strip{NAME}Final`) combine theorems of thousands of block modules, so a mistake there shows only after all
blocks have been built (unit 290: a wrong name, after 36 CPU-hours).  Here the statements of the block modules' theorems are copied into one file in DIR
with placeholders for their proofs, and the real last modules are compiled against that file.  `Strip{NAME}` and its data must have been built.
Passing says that every name and statement fits and that the theorem follows from the blocks.  It proves nothing about the blocks: the axiom list
names the placeholder.  Nothing is written into the checkout."""
import glob
import os
import re
import subprocess
import sys
import time

name, out = sys.argv[1], os.path.abspath(sys.argv[2])
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if os.path.commonpath([root, out]) == root:
    sys.exit('DIR must be outside the checkout: the placeholders do not belong there')
os.makedirs(out, exist_ok=True)
mod = f'GolDensity.Strip{name}'
last = ('Edges', 'Final')
read = lambda m: open(os.path.join(root, m.replace('.', '/') + '.lean')).read()  # noqa: E731
imports = lambda t: re.findall(r'^import (\S+)', t, re.M)  # noqa: E731
built = lambda m: os.path.exists(os.path.join(root, '.lake/build/lib/lean', m.replace('.', '/') + '.olean'))  # noqa: E731

text = {k: read(mod + k) for k in last}
blocks = sorted({i for t in text.values() for i in imports(t) if i.startswith(mod) and i not in [mod + k for k in last] and not built(i)})
stub, need = [], set()
words = set(re.findall(r'[^\s,()\[\]⟨⟩]+', '\n'.join(text.values())))      # the names the last modules mention
for m in blocks:
    t = read(m)
    need |= set(imports(t))
    b = t[t.index('namespace StripRegular') + 22:t.rindex('end StripRegular')]
    used = [x for x in re.finditer(r'^theorem (\S+)(.*?):= ', b, re.M | re.S) if x.group(1) in words]
    stub += [f'theorem {x.group(1)}{x.group(2)}:= ' + 'sor' + 'ry' for x in used]
missing = [i for i in need if i.startswith(mod) and not built(i)]
if missing:
    sys.exit(f'build these first: {missing[:5]}')
print(f'{len(blocks)} unbuilt block modules, {len(stub)} statements', flush=True)
drop = re.compile(r'^import (' + '|'.join(re.escape(b) for b in blocks) + r')\n', re.M) if blocks else None
files = {'Blocks': '\n'.join(f'import {i}' for i in sorted(need)) + '\nnamespace StripRegular\n' + '\n'.join(stub) + '\nend StripRegular\n'}
for k in last:
    t = drop.sub('', text[k]) if drop else text[k]
    files[k] = 'import AssemblyBlocks\n' + t.replace(f'import {mod}Edges\n', 'import AssemblyEdges\n')
thms = re.findall(r'^theorem (\S+)', text['Final'], re.M)
files['Final'] += f'\n#check @StripRegular.{thms[-1]}\n#print axioms StripRegular.{thms[-1]}\n'
for k in ('Blocks',) + last:
    f = os.path.join(out, f'Assembly{k}')
    open(f + '.lean', 'w').write(files[k])
    t0 = time.time()
    r = subprocess.run(['lake', 'env', 'bash', '-c', f'cd {out}; LEAN_PATH=$LEAN_PATH:{out} lean --root={out} -o {f}.olean {f}.lean'], cwd=root, capture_output=True, text=True)
    say = [ln for ln in (r.stdout + r.stderr).split('\n') if 'declaration uses' not in ln and 'local changes' not in ln and '.lake/packages' not in ln and ln.strip()]
    print(f'{k}: {"ok" if r.returncode == 0 else "FAILED"}, {time.time() - t0:.0f} s', flush=True)
    if r.returncode or k == 'Final':
        print('\n'.join(say[:40]))
    if r.returncode:
        sys.exit(1)
