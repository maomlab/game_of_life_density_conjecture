import re,sys
for f in sys.argv[1:]:
    rows={}; print('==',f.split('/')[-2])
    for l in open(f,errors='replace'):
        m=re.match(r'r(\d+): LP: (\d+) rows',l)
        if m: rows[m[1]]=int(m[2])
        m=re.match(r'r(\d+): eta = ([-\d.e]+) \(dual ([-\d.]+), kkt (\S+) after (\d+).*\((\d+)s\)',l)
        if m: print(f'  r{m[1]:3s}{rows[m[1]]/1e6:8.2f} M  {float(m[2]):.6f} / {float(m[3]):.6f}  kkt {m[4]} it {m[5]} {m[6]}s')
