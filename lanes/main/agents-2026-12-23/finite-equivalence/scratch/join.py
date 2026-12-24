import sys,re
# join.py OUT FILE...: the files in one, imports once
out,*fs=sys.argv[1:]
imp=[];body=[]
mods=[f.split('/')[-1][:-5] for f in fs]
for f in fs:
    for l in open(f):
        if l.startswith('import '):
            m=l.split()[1].split('.')[-1]
            if m not in mods and l not in imp: imp.append(l)
        elif re.match(r'universe u\s*$',l) and any(x.startswith('universe u') for x in body): pass
        else: body.append(l)
open(out,'w').write(''.join(imp)+''.join(body))
