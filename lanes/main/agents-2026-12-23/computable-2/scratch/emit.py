# emit.py: writes the proved statements of live-full.txt and the blocks into RoadCrossRootMainCompWideProg.lean
import re
L='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
items=[];cur=None
for l in open('live-full.txt').read().split('\n'):
    if l.startswith('BLOCK '): items+=[open('w0.lean').read(),open('w1.lean').read()]; cur=None
    elif l.startswith('OK '): cur=[l[3:]]; items.append(cur)
    elif re.match(r'(FAIL|SKIP|TIME)',l): cur=None
    elif cur is not None and l.startswith('  '): cur.append(l)
def short(s):
    s=s.replace('LogicUnity.CrossRepo.RoadCrossRoot.','').replace('LogicUnity.CrossRepo.','').replace('LogicUnity.TrackA.Raw.Pat','Pat')
    for _ in range(3): s=re.sub(r'\(([A-Za-z][A-Za-z.]*|ℕ)\)',r'\1',s)
    return s.rstrip()
p=[x if isinstance(x,str) else short('\n'.join(x)) for x in items]
open(L+'RoadCrossRootMainCompWideProg.lean','w').write('''import LogicUnity.CrossRepo.RoadCrossRootMainCompWidePlain
/-!
# The wide reader and the comparisons: the programs are computable

First the types of the word parser (`Co`, `St`) and some rules for lists, by hand. The statements `c_…`, `r_…`, `m_…` are generated, as in the other `MainComp` files: one for each definition on which `Wide.leafA`, `Wide.leafWB`, `cmpC` and `Wide.cmpJ` depend in the plain form of `MainCompWidePlain`.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.TrackA.Raw
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

'''+'\n'.join(p)+'\nend LogicUnity.CrossRepo.RoadCrossRoot.Comp\n')
print(len(p))
