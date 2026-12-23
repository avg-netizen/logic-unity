# emit.py: writes the proved statements of live.txt and the blocks into modules
import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
items=[];cur=None
for l in (open('live-full.txt').read()+'\n'+open('live4.txt').read()).split('\n'):
    if l.startswith('BLOCK '): items.append(('B',l.split()[1],open(l.split()[1]+'.lean').read())); cur=None
    elif l.startswith('OK '): cur=[l[3:]]; items.append(('T','',cur))
    elif re.match(r'(FAIL|SKIP|TIME)',l): cur=None
    elif cur is not None and l.startswith('  '): cur.append(l)
def short(s):
    s=s.replace('LogicUnity.CrossRepo.RoadCrossRoot.','').replace('LogicUnity.CrossRepo.','').replace('LogicUnity.TrackA.Raw.Pat','Pat').replace('LogicUnity.','LogicUnity.')
    for _ in range(3): s=re.sub(r'\(([A-Za-z][A-Za-z.]*|ℕ)\)',r'\1',s)
    return s.rstrip()
mods=[('Tab','The tapes and the table','Rows, copies, walks, comparison of normal terms, writers, and the table `tabS`.',None),
('Syn','The syntax of the recursive class','Trees, insertions and words: their tapes and their descriptions.','b4'),
('Read','The readers','The reader of the recursive class, the readers of terms, and the clause `clauseK` for the leaves.','b7'),
('Name','The names','Operations on names, canonical names, and the translator `nameCl`.','b5'),
('Search','The searches','The terms `Ot` as a coded type, the search `askF` for a term, the search `askB` for a class with any computable leaf test, the leaf tests of `OrdK` and `OrdC`, the comparison `cmpT`, one step `rstep` of the runs.','b8')]
parts=[[]]
for k,n,x in items:
    if k=='B' and any(m[3]==n for m in mods): parts.append([])
    parts[-1].append(x if k=='B' else short('\n'.join(x)))
assert len(parts)==len(mods),len(parts)
prev='Hand'
for (m,t,d,_),p in zip(mods,parts):
    n='RoadCrossRootMainComp'+m
    open(L+n+'.lean','w').write(f'''import LogicUnity.CrossRepo.RoadCrossRootMainComp{prev}
/-!
# {t}: the programs are computable

{d}
The statements `c_…`, `r_…`, `m_…` are generated, one for each definition on which the translator depends, and proved by the tactics of `RoadCrossRootMainCompTac`. `c_f` says that `f` is `Computable`; `r_f`, for an `f` with functions or budgeted searches among its arguments, is a rule for `RC`; `m_f` is a mutual recursion. The parts with a heading are written by hand.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA.Raw
variable {{β γ τ : Type}} [Primcodable β] [Primcodable γ] [Primcodable τ] {{F : β → τ}} {{I : γ → Prop}} {{R : γ → β → Prop}}

'''+'\n'.join(p)+'\nend LogicUnity.CrossRepo.RoadCrossRoot.Comp\n')
    prev=m
    print(n,len(p))
