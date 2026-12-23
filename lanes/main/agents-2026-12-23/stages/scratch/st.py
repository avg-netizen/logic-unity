"""st.py Module[:name,name…] …  statements (no proofs); defs/structures with bodies. st.py -d name …: every declaration of that name in the library."""
import re,sys,glob,os
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/'
KW=r'(?:theorem|lemma|def|abbrev|structure|inductive|instance|class|axiom|opaque)'
HEAD=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |partial |unsafe )*('+KW+r')\s+([^\s:({\[]+)')
STOP=re.compile(r'^(?:@\[|private |protected |noncomputable |partial |theorem|lemma|def |abbrev|structure|inductive|instance|class |/-|end\b|namespace|section|open|variable|#|local|set_option|attribute|omit|include|mutual|example|--)')
def decls(f):
    L=open(f).read().split('\n'); out=[]; i=0; var=[]; doc=''
    while i<len(L):
        l=L[i]
        if l.startswith('/--'):
            j=i
            while '-/' not in L[j]: j+=1
            doc=' '.join(x.strip() for x in L[i:j+1]); i=j+1; continue
        if l.startswith(('variable','namespace','section','end')):
            j=i+1
            while j<len(L) and L[j].startswith(' '): j+=1
            var.append((i,'\n'.join(L[i:j]))); i=j; continue
        m=HEAD.match(l)
        if m and m.group(2)=='O' and 'abbrev' in l: i+=1; continue
        if m:
            j=i+1
            while j<len(L) and not STOP.match(L[j]): j+=1
            t='\n'.join(L[i:j]).rstrip(); k=m.group(1)
            if k in('theorem','lemma'):
                d=0
                for q in range(len(t)):
                    c=t[q]
                    if c in '([{⟨': d+=1
                    elif c in ')]}⟩': d-=1
                    elif d==0 and t.startswith(':=',q): t=t[:q]; break
                    elif d==0 and re.match(r'\n\s*\|',t[q:]): t=t[:q]; break
            out.append((i+1,k,m.group(2),doc,t.rstrip())); doc=''; i=j; continue
        if l.strip() and not l.startswith('@'): doc=''
        i+=1
    return out,var
def path(m):
    for d in('LogicUnity/CrossRepo/','LogicUnity/','LogicUnity/Lanes/',''):
        if os.path.exists(R+d+m+'.lean'): return R+d+m+'.lean'
    for d in ['../../inverse/alexander-open-problems-results/alexander-dissertation-lean/Alexander313/Carlson/']:
        if os.path.exists(R+d+m+'.lean'): return R+d+m+'.lean'
    g=glob.glob(R+'LogicUnity/**/'+m+'.lean',recursive=True)
    return g[0] if g else None
if __name__=='__main__':
    if sys.argv[1]=='-d':
        for f in glob.glob(R+'LogicUnity/**/*.lean',recursive=True):
            s=open(f).read()
            if not any(re.search(r'\b'+re.escape(n.split('.')[-1])+r'\b',s) for n in sys.argv[2:]): continue
            for ln,k,n,doc,t in decls(f)[0]:
                if any(n==x or n.endswith('.'+x) for x in sys.argv[2:]): print(f'-- {os.path.basename(f)}:{ln}',doc[:300]); print(t[:1800])
    else:
        for a in sys.argv[1:]:
            m,_,ns=a.partition(':'); ns=[x for x in ns.split(',') if x]; f=path(m)
            print('########',m,'' if f else 'NOT FOUND')
            if not f: continue
            ds,var=decls(f)
            if ns: print('\n'.join(v for _,v in var if v.startswith('variable')))
            for ln,k,n,doc,t in ds:
                if not ns or n in ns or n.split('.')[-1] in ns: print((doc[:400]+'\n' if doc else '')+t[:2500])
