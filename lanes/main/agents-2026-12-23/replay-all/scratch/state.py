"""state.py [list]: how far the replay is (replay.sh, then worker.sh 1 to 3; all parts together). A module counts only if its last line in done.tsv is OK and the olean is still the one that was replayed. Exit 0 only if all modules of list.txt count or stand in big.txt."""
import os,sys,glob
B='/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean/'
os.chdir(os.path.dirname(os.path.abspath(__file__)))
L=open(sys.argv[1] if sys.argv[1:] else 'list.txt').read().split(); last={}
for l in sorted((l for p in ['done.tsv']+sorted(glob.glob('w?/done.tsv')) for l in open(p)),key=lambda l:l.split('\t')[1]!='FAIL' and l.split('\t')[1]=='OK'):
    f=l.rstrip('\n').split('\t')
    if f[0] in last and last[f[0]][1]=='OK'==f[1]:   # two accepted replays: the one of the present compiled file counts, in whichever worker folder it stands
        s=os.stat(B+f[0].replace('.','/')+'.olean')
        if f'{s.st_size}:{int(s.st_mtime)}'!=f[6]: continue
    last[f[0]]=f
big={m for p in ['big.txt']+glob.glob('w?/big.txt') for m in open(p).read().split()}; ok=[];ch=[];fail=[];empty=[]
for m in L:
    f=last.get(m)
    if not f: continue
    s=os.stat(B+m.replace('.','/')+'.olean'); k=f'{s.st_size}:{int(s.st_mtime)}'
    if f[1]=='FAIL': fail.append(m)
    elif f[1]=='OK' and f[6]!=k: ch.append(m)
    elif f[1]=='OK':
        ok.append(m)
        if f[5]=='0': empty.append(m)
d=[last[m] for m in ok]
print('modules',len(L),'accepted',len(ok),'too big',len(big),'failed',fail,'compiled again since, to be replayed',len(ch),'accepted without a line "replaying"',len(empty))
if d: print('seconds in all',sum(int(x[3]) for x in d),'longest',max((int(x[3]),x[0]) for x in d),'largest MB',max((int(x[4] or 0),x[0]) for x in d))
for p in sorted(glob.glob('w?/run.out')): print(p,'says:',open(p).read().strip().split('\n')[-1])
sys.exit(0 if len(ok)+len(big)==len(L) else 1)
