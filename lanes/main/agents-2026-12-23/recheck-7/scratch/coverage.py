"""Family modules (Road*) added or changed since 5792576: which have a leanchecker run with exit 0 in a log of their lane that names them, made after their compiled file.
Writes todo.txt (module per line) and coverage.txt."""
import subprocess,re,os,glob,time
R='/home/other/storage/projects/palace2/projects/logic-unity/';A=R+'lanes/main/agents-2026-12-23/'
o=subprocess.run(['git','-C',R,'diff','--name-status','5792576','HEAD','--','lean/'],capture_output=True,text=True).stdout
M=[(l.split()[0],l.split()[1].split('/')[-1][:-5]) for l in o.splitlines() if '/Road' in l]
S={m:s for s,m in M}
run={}  # module -> list of (log, time of log)
def add(m,f):
    if m in S: run.setdefault(m,[]).append((f,os.path.getmtime(f)))
for f in glob.glob(A+'*/scratch/kernel*.log'):
    for l in open(f):
        x=re.match(r'leanchecker (.*): exit 0$',l)
        if x:
            for m in x[1].split(): add(m,f)
C='RoadCrossRootMainCoit'
for lane,p in (('small-levels','Ctb'),('small-levels-2','Tru'),('small-levels-3','Sam'),('level-stages','Stage')):
    f=A+lane+'/scratch/'+('replay.log' if lane=='level-stages' else 'replay-summary.log')
    for l in open(f):
        x=re.match(r'(.*) EXIT 0$',l)
        if x:
            for w in x[1].split(): add(C+p+w,f)
for lane,p in (('successor-step','Step'),('stage-agree','Agree')):
    f=A+lane+'/scratch/replay.log'
    for l in open(f):
        x=re.match(r'EXIT 0 (.+)$',l)
        if x:
            for w in x[1].split(): add(C+p+w,f)
f=A+'inner-measure-2/scratch/replay.log';L=open(f).read().split('== ')[1:]
for b in L:
    if 'bigrun: exit 0' in b:
        for w in b.split('\n')[0].split(): add(C+'Lit'+w,f)
f=A+'disagree-plain/scratch/replay-summary.log'
for l in open(f):
    x=re.match(r'(.*) EXIT 0$',l)
    if x:
        for w in x[1].split(): add('RoadCrossRootMain'+w,f)
f=A+'recheck-7/scratch/run.log'  # the runs of this round (the list order.txt was made before them)
for l in open(f):
    x=re.match(r'(\w+): exit 0, .*, (\d\d):(\d\d)$',l)
    if x and x[1] in S: run.setdefault(x[1],[]).append((f,time.mktime((2026,12,23,int(x[2]),int(x[3]),59,0,0,-1))))
out=[];todo=[];n=[0,0,0]
for s,m in M:
    ol=R+'lean/.lake/build/lib/lean/LogicUnity/CrossRepo/'+m+'.olean'
    t=os.path.getmtime(ol) if os.path.exists(ol) else None
    h=lambda x:time.strftime('%H:%M:%S',time.localtime(x))
    r=run.get(m)
    if t is None: st='NO BUILD'
    elif r is None: st='no run named'
    else:
        f,q=max(r,key=lambda z:z[1]); st=('done ' if q>t else 'compiled again after the run ')+f[len(A):]+' '+h(q)
    n[0 if st[:4]=='done' else 1 if st[:4]=='comp' else 2]+=1
    if st[:4]!='done': todo.append(m)
    out.append(f"{s} {m} compiled {h(t) if t else '-'}: {st}")
d=A+'recheck-7/scratch/'
open(d+'coverage.txt','w').write('\n'.join(out)+'\n');open(d+'todo.txt','w').write('\n'.join(todo)+'\n')
print(len(M),'modules: done',n[0],', compiled again after the run',n[1],', no run named',n[2])
