"""which notes (and pages) mention a name: who.py NAME...  prints note, line, context"""
import sys,glob,re
B='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/'
fs=sorted(glob.glob(B+'agents-2026-12-23/*/NOTE.md'))+[B+'weak-base/EXPOSITION.md',B+'stage-3/STATE.md']
for n in sys.argv[1:]:
    print('#####',n)
    for f in fs:
        try: ls=open(f).read().split('\n')
        except OSError: continue
        for i,l in enumerate(ls,1):
            k=l.find(n)
            if k>=0: print('  ',f[len(B):].replace('agents-2026-12-23/',''),i,'|',l[max(0,k-110):k+170]); break
