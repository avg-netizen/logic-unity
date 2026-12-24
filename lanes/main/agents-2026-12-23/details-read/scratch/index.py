# index of all declarations in lean/LogicUnity/CrossRepo and of the scratch files of the notes: name -> (file, line, doc, statement)
import re,os,glob,pickle
R='/home/other/storage/projects/palace2/projects/logic-unity/'
K=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |nonrec |unsafe |partial )*(theorem|lemma|def|structure|class|abbrev|inductive|instance)\s+([^\s:({\[]+)')
ix={}
def scan(f):
    L=open(f,errors='replace').read().split('\n'); ns=[]
    for i,l in enumerate(L):
        m=re.match(r'^namespace (\S+)',l)
        if m: ns.append(m.group(1)); continue
        if re.match(r'^end( \S+)?$',l) and ns and l.split()[1:]==[ns[-1]]: ns.pop(); continue
        m=K.match(l)
        if not m: continue
        j=i-1; doc=[]
        while j>=0 and L[j].startswith('@['): j-=1
        if j>=0 and L[j].rstrip().endswith('-/'):
            while j>=0:
                doc.insert(0,L[j])
                if '/--' in L[j]: break
                j-=1
        s=[]
        for q in range(i,min(i+40,len(L))):
            s.append(L[q])
            if m.group(1) in('theorem','lemma') and (':= by' in L[q] or re.search(r':=\s*$|:= \S',L[q]) and q>=i and not re.search(r'\(\w+ := ',L[q])): break
            if q>i and L[q].strip()=='' : break
        full='.'.join(ns+[m.group(2)])
        ix.setdefault(m.group(2).split('.')[-1],[]).append((full,os.path.basename(f) if 'CrossRepo' in f else f.split('2026-12-23/')[-1],i+1,m.group(1),'\n'.join(doc),'\n'.join(s)))
for f in sorted(glob.glob(R+'lean/LogicUnity/CrossRepo/*.lean')): scan(f)
n=len(ix)
for f in sorted(glob.glob(R+'lanes/main/agents-2026-12-23/*/scratch/*.lean')): scan(f)
S='/tmp/claude-1002/s/862958720427/scratchpad/ix.pkl'
pickle.dump(ix,open(S,'wb')); print(n,len(ix))
