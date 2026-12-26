"""python3 loops/run.py [--lean] [--formula] [--seconds N] [name parts ...]: runs proveorder on the collection and prints one line for each loop; the full output goes to loops/log/, Lean files to loops/lean/"""
import sys,os,subprocess,re,time,resource
resource.setrlimit(resource.RLIMIT_AS,(4<<30,4<<30))     # at most 4 GB for each run
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from collection import L,RANK
a=sys.argv[1:]; lean='--lean' in a; form='--formula' in a; sec='120'
if '--seconds' in a: i=a.index('--seconds'); sec=a[i+1]; del a[i:i+2]
a=[x for x in a if x not in('--lean','--formula')]
for d in('sys','log','lean'): os.makedirs(f'{H}/{d}',exist_ok=True)
for n,(v,b,r) in L.items():
    if a and not any(x in n for x in a): continue
    if form and n not in RANK: continue
    m='Loop_'+re.sub(r'\W','_',n); f=f'{H}/sys/{m}.py'
    open(f,'w').write(f'# {n}  {r}\nfrom loopdsl import loop\nVARS,step,elements,order = loop({v!r},{b!r},{(RANK.get(n) if form else None)!r})\n'); t=time.time()
    try: p=subprocess.run([sys.executable,H+'/../proveorder.py',f,'--seconds',sec]+(['--lean',f'{H}/lean/{m}.lean'] if lean else []),capture_output=True,text=True,env={**os.environ,'PYTHONPATH':H+'/..','OPENBLAS_NUM_THREADS':'2'},timeout=2*float(sec)+60)
    except subprocess.TimeoutExpired: print(f'{n:42} TIME IS UP (inside a check) {time.time()-t:.0f} s',flush=True); continue
    o=p.stdout+p.stderr; open(f'{H}/log/{m}.txt','w').write(o)
    k=re.search(r'with (\d+) states',o); q=[x.strip() for x in o.strip().split('\n')]
    if form and n not in RANK: continue
    print(f'{n:42}',f'PROVED {k.group(1)} states' if 'PROVED' in o and 'NOT PROVED' not in o else next((x for x in q if 'comes back' in x or 'NOTHING' in x or 'TIME' in x),None) or next((x for x in reversed(q) if 'not yet' in x),q[-1])[:110],f'{time.time()-t:.0f} s','| '+next((x.split('checks:')[-1].strip() for x in q if 'Lean file' in x or '--lean' in x),'') if lean else '', 'BUT '+next(x for x in q if 'the given' in x) if form and 'not the order' in o else '',flush=True)
