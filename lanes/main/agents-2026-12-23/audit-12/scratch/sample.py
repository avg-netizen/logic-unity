# sample.py ROWS NUMBER LIMIT SEED: random sample (uniform, without repetition) of the tapes with ROWS rows, answers of Sample.lean against the class files of the census
import sys,random,subprocess,os,selectors,time,collections
n,num,lim,seed=map(int,sys.argv[1:5]); S='/tmp/claude-1002/s/862958720427/scratchpad/'
T=[l.strip() for l in open(S+f'e{n}.txt')]; T.sort(); pick=random.Random(seed).sample(T,num)
V={}
for l in open('../../census/scratch/k%d.all'%n):
    p=l.split(' -> ')[0].split()
    if len(p)<7: continue
    t=' '.join(p[6:])
    if t not in V or '?' in V[t]: V[t]=p[0]+p[1]
env=dict(os.environ,LEAN_PATH=open(os.path.expanduser('~/.cache/logic-unity-tape-path')).read().strip())
def start(): return subprocess.Popen(['prlimit','--as=%d'%(22<<30),'--core=1','/home/other/.elan/toolchains/leanprover--lean4---v4.32.0-rc1/bin/lean','--run','Sample.lean'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,env=env,bufsize=0)
def ask(p,t,lim):
    p.stdin.write((t+'\n').encode()); buf=b''; end=None
    s=selectors.DefaultSelector(); s.register(p.stdout,selectors.EVENT_READ)
    first=time.time()+300
    while True:
        r=s.select(max(0,(end or first)-time.time()))
        if not r: p.kill(); p.wait(); return buf.decode().split('\n'),False
        d=os.read(p.stdout.fileno(),65536)
        if not d: p.wait(); return buf.decode().split('\n')+['dead'],False
        buf+=d; end=end or time.time()+lim
        if buf.endswith(b'\n.\n'): return buf.decode().split('\n')[:-2],True
p=start(); C=collections.Counter(); bad=0
for t in pick:
    a,ok=ask(p,t,lim if '?' not in V[t] else 5)
    if not ok: p=start()
    a=[x for x in a if x]
    mine='in' if any(x in('in Z','in C') for x in a) else 'out' if any(x.startswith('out A') or x.startswith('out C') for x in a) else 'inA' if 'in A' in a else 'open'
    if mine=='open' and 'outFour' in a: mine='outFour'
    v=V[t]; cen='in' if '1' in v else 'out' if v[:5]=='00000' else 'open'
    z='in Z' in a
    clash=(mine in('in','inA') and cen=='out') or (mine in('out','outFour') and cen=='in') or (z and v[1]!='1') or a[0]!='valid true' or (mine=='in' and not z and v[1]=='1')
    C[(mine,cen)]+=1; bad+=clash
    print('CLASH' if clash else 'ok',mine,cen,v,'|',';'.join(a),'|',t,flush=True)
p.stdin.close(); p.kill()
print('sample',num,'of',len(T),'seed',seed,'limit',lim,'s, 5 s for the tapes that are open in the census; (Lean functions, census):',dict(C),'clashes',bad)
