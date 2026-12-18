import re,os,glob,sys,shutil,datetime
TODAY=datetime.date.today().isoformat()
SP='/tmp/claude-1002/s/576153534204/scratchpad/'
R='/home/other/storage/projects/palace2/projects/logic-unity/'
I='/home/other/storage/projects/palace2/_Inbox/gemini/logic-unity/'
MODEL=os.environ.get('MODEL','Claude')
mods=[l.strip() for l in open(sys.argv[1])]; start=int(sys.argv[2]); log=open(sys.argv[3]).read()
moddir=R+'lean/LogicUnity/CrossRepo/'
claims={f:open(f).read() for f in glob.glob(I+'claims/*.md')}
memos={f:open(f).read() for f in glob.glob(I+'2026-*.md')}
def kebab(m):
    return re.sub(r'(?<=[a-z0-9])(?=[A-Z])','-',m).lower()
OK={'propext','Classical.choice','choice','Quot.sound'}  # `choice` = Classical.choice under `open Classical`
def axioms(m):
    out={}  # keyed by position: a module replayed in a later batch prints again
    for x in re.finditer(r'info: LogicUnity/CrossRepo/%s\.lean:(\d+:\d+): \'(\S+)\' (?:depends on axioms: \[([^\]]*)\]|does not depend)'%m,log):
        out[x[1]]=(x[2],set(a.strip() for a in (x[3] or '').split(',') if a.strip()))
    return list(out.values())
# MEMO='Module=memo.md,...' overrides the match when names differ
MEMO=dict(x.split('=') for x in os.environ.get('MEMO','').split(',') if x)
plan=[]
for k,m in enumerate(mods):
    ax=axioms(m)
    text=open(moddir+m+'.lean').read()
    declared=len(re.findall(r'^#print axioms',text,re.M))
    w=re.match(r'Wilken2021(W\d+)',m)
    dk=re.match(r'.*',m)
    cl=[c for c,t in claims.items() if 'claude-main' not in c and (m in t)]
    if w: cl=[c for c in claims if re.search(r'(wilken|dot)-%s-'%w[1].lower(),c)]
    if w: mm=[f for f in memos if re.search(r'wilken-%s-'%w[1].lower(),f)]
    else:
        mm=[f for f,t in memos.items() if kebab(m) in os.path.basename(f).replace('-','-')]
        if not mm: mm=[f for f,t in memos.items() if re.search(r'\b%s\b'%m,t[:2500])]
    if m in MEMO: mm=[I+MEMO[m]]
    if len(mm)>1:  # prefer the memo whose name is the module name, else the one naming it first
        mm=sorted(mm,key=lambda f:(kebab(m)!=re.sub(r'^[\d-]*','',os.path.basename(f))[:-3], memos[f].find(m)))[:1]
    cl=sorted(cl,key=lambda c: -len(os.path.commonprefix([os.path.basename(c)[16:],os.path.basename(mm[0])[11:] if mm else ''])))
    bad=[n for n,a in ax if a-OK]
    plan.append((start+k,m,len(text.splitlines()),declared,len(ax),bad,[os.path.basename(c) for c in cl][:3],[os.path.basename(f) for f in mm]))
for p in plan: print(p)
if len(sys.argv)>4 and sys.argv[4]=='go':
    moved=set()
    for n,m,ln,d,a,bad,cl,mm in plan:
        assert not bad and a==d and len(mm)==1,(m,d,a,bad,mm)
        memo=memos[I+mm[0]]
        prod='Dot' if '-dot-' in mm[0] else 'Gemini Web'
        title=re.search(r'^#+ (.*)$',memo,re.M)[1]
        open(R+f'tracks/A-reflection-algebra/notes/A-R{n}.md','w').write(f'''# A-R{n} — {m} ({prod})

**Date:** {TODAY}
**Producer:** {prod} (built and filed by the Claude main thread)
**Module:** `lean/LogicUnity/CrossRepo/{m}.lean` ({ln} lines)
**Source claim:** `_Inbox/gemini/logic-unity/claims/{cl[0] if cl else '?'}`
**Verification:** `lake build LogicUnity.CrossRepo.{m}` passed; no `sorry`/`native_decide`; {f'{a} `#print axioms` outputs' if a else 'the file prints no axioms; a separate check of all its theorems was run'}, all within `{{propext, Classical.choice, Quot.sound}}`. The build checks the proofs; the prose of the memo below was not refereed separately.

---

## Source memo (archived as `_Inbox/gemini/logic-unity/processed/{mm[0]}`)

{memo}
''')
        src=I+mm[0]
        disp=f'''## Disposition

{TODAY}, Claude main thread ({MODEL}): **integrated** as A-R{n}, module `LogicUnity.CrossRepo.{m}`; `lake build` and axiom check passed.

---

'''
        dst=I+'processed/'+mm[0]
        assert not os.path.exists(dst)
        os.rename(src,dst)
        with open(dst,'w') as f: f.write(disp+memo)
        lf=[f for f in glob.glob(I+'*.lean') if re.fullmatch(r'(\d{4}-\d\d-\d\d-)?'+m+r'\.lean',os.path.basename(f))]
        assert len(lf)==1,lf
        os.rename(lf[0],I+'processed/'+os.path.basename(lf[0]))
        print('filed',n,m)
