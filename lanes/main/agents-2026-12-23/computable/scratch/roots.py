import sys,re
t=[l for l in open(sys.argv[1],errors='ignore') if 'libleansh' not in l and not l.startswith('backtrace') and not l.startswith('PANIC')]
n=int(sys.argv[2]) if len(sys.argv)>2 else 5
out=[];cur=None
for l in t:
    if l.startswith('FAIL'): cur=[l];out.append(cur)
    elif l[:3] in('OK ','SKI') : cur=None
    elif cur is not None: cur.append(l)
bad={c[0].split()[1] for c in out}
kn=0
for c in out:
    name=c[0].split()[1]
    if 'repr' in name: continue
    body=''.join(c[2:]); parts=[p for p in re.split(r'(?m)^(?=\[comp)',body) if p.strip()]
    deps=[re.search(r'no rule for (\S+) in',p) for p in parts]
    if parts and all(d and (d.group(1).replace('decide.','') in bad) and d.group(1)!=name for d in deps): kn+=1; continue
    # prefer a part which is not 'no rule for bad'
    ps=[p for p,d in zip(parts,deps) if not(d and d.group(1) in bad)] or parts
    print('*',name.replace('LogicUnity.CrossRepo.','').replace('RoadCrossRoot.','')); 
    for p in ps[-1:]: print('\n'.join('    '+x[:230] for x in p.split('\n')[:n] if x.strip()))
print('knock-on:',kn,'roots:',len(out)-kn)
