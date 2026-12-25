"""state.py: how far replay.sh is. A module counts only if its last line in done.tsv is OK and the olean is still the one that was replayed. Exit 0 only if all modules of list.txt count or stand in big.txt."""
import os,sys,re
B='/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean/'
os.chdir(os.path.dirname(os.path.abspath(__file__)))
L=open('list.txt').read().split(); last={}
for l in open('done.tsv'):
    f=l.rstrip('\n').split('\t'); last[f[0]]=f
big=set(open('big.txt').read().split()); ok=[];ch=[];fail=[];empty=[]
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
print('replay.sh says:',open('run.out').read().strip() or 'still running (or ended from outside: start it again)')
sys.exit(0 if len(ok)+len(big)==len(L) else 1)
