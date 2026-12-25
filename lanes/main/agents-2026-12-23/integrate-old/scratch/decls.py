"""decls.py: index of all Lean declarations (name, normalized statement) in lean/ and lanes/; compares the old inbox Lean files with it."""
import re,sys,os,pickle,glob,collections
R='/home/other/storage/projects/palace2/projects/logic-unity/'
I='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/'
C='/tmp/claude-1002/s/862958720427/scratchpad/decls.pkl'
def strip(s):
    s=re.sub(r'/-.*?-/',' ',s,flags=re.S); return re.sub(r'--.*','',s)
H=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([^\s:({\[]+)(.*?)(?=^(?:@\[|(?:(?:private|protected|noncomputable|partial|nonrec)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|end|namespace|section|open|variable|#print|set_option|example)\b)|\Z)',re.S|re.M)
def decls(p):
    s=strip(open(p,errors='replace').read()); out=[]
    for m in H.finditer(s):
        k,n,b=m.groups()
        if k in('theorem','lemma'): st=re.split(r':=|\n\s*\|',b,1)[0]
        else: st=b
        out.append((k,n,' '.join(st.split())))
    return out
if not os.path.exists(C):
    ix=collections.defaultdict(list); n=0
    for root in ('lean/LogicUnity','lanes'):
        for d,ds,fs in os.walk(R+root):
            ds[:]=[x for x in ds if x not in('.lake','.git')]
            for f in fs:
                if f.endswith('.lean') and f!='JointPinsClosureNativeSweep.lean':
                    p=os.path.join(d,f); n+=1
                    for k,nm,st in decls(p): ix[nm.split('.')[-1]].append((nm,k,st,p[len(R):]))
    pickle.dump(dict(ix),open(C,'wb')); print('files',n)
if __name__=='__main__':
    ix=pickle.load(open(C,'rb')); st_ix=collections.defaultdict(list)
    for v in ix.values():
        for nm,k,st,p in v:
            if len(st)>25: st_ix[st].append((nm,p))
    fs=sys.argv[1:] or sorted(glob.glob(I+'processed/2026-12-1[5-8]-*.lean')+glob.glob(I+'processed/not-filed-2026-12-18/*.lean'))
    for f in fs:
        ds=decls(f); same=0; ren=0; diff=[]; new=[]; pl=collections.Counter()
        for k,n,st in ds:
            hit=[x for x in ix.get(n.split('.')[-1],[]) if x[2]==st]
            if hit:
                same+=1
                for p in {x[3] for x in hit}: pl[p]+=1
            elif st in st_ix:
                ren+=1
                for p in {x[1] for x in st_ix[st]}: pl[p]+=1
            elif n.split('.')[-1] in ix: diff.append(n)
            else: new.append(n)
        src=open(f).read()
        print('##',f[len(I):] if f.startswith(I) else f,'decls',len(ds),'same',same,'renamed',ren,'same-name-other-statement',len(diff),'new',len(new),'| native_decide' if re.search('native_decide',strip(src)) else '','sorry' if re.search(r'\bsorry\b',strip(src)) else '')
        print('   best:',[(os.path.basename(p),c) for p,c in pl.most_common(3)])
        print('   diff:',' '.join(diff[:12])); print('   new:',' '.join(new[:40]))
