# ot.py: the type `Ot` of `RoadCrossRootGenOrd` as a Primcodable type (block b8)
exec(open('gen.py').read())
ls=open('rec.py').read().split('\n')
def grab(n):
    i=next(k for k,l in enumerate(ls) if l.startswith('def '+n+'(')); j=i+1
    while j<len(ls) and (ls[j]=='' or ls[j].startswith(' ')): j+=1
    return '\n'.join(ls[i:j])
src=open('rec.py').read()
for n in ('code','simple','kind','both'):
    a=src.index('def '+n+'(')
    if n=='code': e=src.index("\nT",a)
    elif n=='simple': e=src.index("def kind(")
    elif n=='kind': e=src.index("def both(")
    else: e=src.index("T+=both(")
    exec(src[a:e])
t=both('Calc.Gen.Ot','ot',[('z',[]),('ep',[('D','Calc.Gen.Desc'),('r','r')]),('pw',[('e','r'),('r','r')])],None)
t+='''
def otSz : Calc.Gen.Ot → ℕ
  | .z => 1
  | .ep _ r => otSz r+1
  | .pw e r => otSz e+otSz r+1
instance : Sz Calc.Gen.Ot := ⟨otSz⟩
@[simp] theorem otSz_z : tsz (Calc.Gen.Ot.z) = 1 := rfl
@[simp] theorem otSz_ep (D : Calc.Gen.Desc) (r : Calc.Gen.Ot) : tsz (Calc.Gen.Ot.ep D r) = tsz r+1 := rfl
@[simp] theorem otSz_pw (e r : Calc.Gen.Ot) : tsz (Calc.Gen.Ot.pw e r) = tsz e+tsz r+1 := rfl
@[rcomp] theorem c_otSz : Computable fun t : Calc.Gen.Ot => otSz t := by comp_rec fun t => tsz t
@[reducible] noncomputable instance : Primcodable Calc.Gen.Ans := inferInstanceAs (Primcodable (Option (Option Calc.Gen.Ot)))
@[reducible] noncomputable instance : Primcodable Calc.Gen.Ans3 := inferInstanceAs (Primcodable (Option Bool))
'''
open('b8.lean','w').write('section\nopen Encodable\nvariable {σ : Type} [Primcodable σ]\n'+t+'end\n')
