"""idx.py build | idx.py q name… (exact last component) | idx.py f Module name…: index of all statements in the library"""
import sys,json,glob,os,re
from st import decls,R
P='idx.json'
if sys.argv[1]=='build':
    out=[]
    for f in glob.glob(R+'LogicUnity/**/*.lean',recursive=True)+glob.glob(R+'../../inverse/alexander-open-problems-results/alexander-dissertation-lean/Alexander313/Carlson/*.lean'):
        ds,_=decls(f)
        out+=[(os.path.basename(f)[:-5],ln,k,n,d,t) for ln,k,n,d,t in ds]
    json.dump(out,open(P,'w')); print(len(out))
else:
    I=json.load(open(P)); w=sys.argv[2:]
    if sys.argv[1]=='f': S=[x for x in I if x[0]==w[0] and (len(w)==1 or x[3].split('.')[-1] in w[1:] or x[3] in w[1:])]
    else: S=[x for x in I if x[3] in w or x[3].split('.')[-1] in w]
    for m,ln,k,n,d,t in S: print(f'-- {m}:{ln} {d[:350]}\n{t[:1500]}')
