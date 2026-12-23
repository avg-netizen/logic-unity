"""print the statements of the named declarations: st.py name ..."""
import re,sys,glob,os
R="/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity"
names=sys.argv[1:]
want={n.split('.')[-1] for n in names}
pat=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:protected |private |noncomputable |partial )*(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s:({\[]+)')
hits={}
for f in sorted(glob.glob(R+"/**/*.lean",recursive=True)):
    L=open(f,encoding='utf8').read().split('\n')
    for i,l in enumerate(L):
        m=pat.match(l)
        if m and m.group(2).split('.')[-1] in want:
            hits.setdefault(m.group(2),[]).append((f,i,L,m.group(1)))
for n in names:
    fs=[h for k,v in hits.items() if k==n or k.endswith('.'+n) or (n.startswith('Plain.') and k==n[6:]) for h in v]
    if n.startswith('Plain.'): fs=[h for h in fs if 'RoadCrossRootPlain' in h[0]]
    print('=====',n, '' if fs else 'NOT FOUND')
    for f,i,L,kind in fs[:4]:
        j=i
        while j>0 and L[j-1].strip() and not re.match(r'^(theorem|lemma|def|end|namespace|open|variable|section|inductive|structure|\s)',L[j-1]) : 
            j-=1
            if L[j].startswith('/--'): break
        k=i; out=[]
        while k<len(L) and k<i+(40 if kind in('inductive','structure') else 14):
            out.append(L[k])
            if kind not in('inductive','structure') and ':=' in L[k]: break
            if k>i and not L[k].strip(): break
            k+=1
        print(os.path.basename(f)+':'+str(i+1)); print('\n'.join(L[j:i]+out)[:1500])
