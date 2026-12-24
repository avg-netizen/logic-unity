from mk import *
import re
# Iter: the part with hE
s=rd('DirIter')
b=s[s.index('variable (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]'):s.index('end Iterate')]
b=b.replace('noncomputable def kp (V : Set ZFSet.{u}) (c : A)','noncomputable def kp (V : Set ZFSet.{u}) (c : A)')
b=b.replace('image_normal hE (typein_lt_type _ c) (range_trans wf\') hT hj cof H','image_normal hE hj (typein_lt_type _ c) (range_trans wf\') hT cof H')
b=b.replace('δ is a closed limit of closed ordinals, V is normal','ω·δ = δ, V is normal').replace('for a closed limit δ\' ≥ δ of closed ordinals and a V\'','for a δ\' ≥ δ with ω·δ\' = δ\' and a V\'')
doc='''import CldImg

/-!
# Well-founded iterates are levels, for ω·δ = δ

`iterate_level`: **if the iterate of (L_δ[V], ∈, V) along I is well-founded, it is isomorphic to (L_δ'[V'], ∈, V')**, δ' ≥ δ, ω·δ' = δ' and V' is normal on some κ' < δ' for the sets and
functions in L_δ'[V']. The proofs are those of `CoitDirIter`, with `los` and `image_normal` for ω·δ = δ.
-/

'''
v='''variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}

'''
open('CldIter.lean','w').write(doc+HEAD+v+fix(b)+TAIL)
s=rd('DirTheta')
i=s.index('variable (hE : LimC')
print(s[:i][-1500:])
print(s[-200:])
s=rd('DirStep')
print([l for l in s.split('\n') if 'LimC' in l or l.startswith(('section','end','theorem','noncomputable','def','variable','namespace','open'))])
s=rd('DirTheta')
b=s[s.index('section Below'):s.index('end Dir\n')]
H2=HEAD.replace('open Rel Cert','open MainCoit (Stage clubs ClubIn)\nopen Rel Str Cert')
doc='''import CldIter
import LogicUnity.CrossRepo.RoadCrossRootMainCoitStageComp

/-!
# Comparison of two structures L_δ[V], for ω·δ = δ

`theta_level`: **θ is regular and uncountable, the structure has fewer than θ functions on κ (for example |δ| < θ), and the iterate along θ is well-founded. Then it is isomorphic to
(L_δ'[C_θ], ∈, C_θ)**, δ' > θ, ω·δ' = δ', where C_θ is the family of the subsets of θ that contain a club. `theta_compare`: so of two such iterates along the same θ one is an initial part of
the other one. The proofs are those of `CoitDirTheta`.
-/

'''
b=b.replace('δ and ε are closed limits of closed ordinals','ω·δ = δ, ω·ε = ε')
open('CldTheta.lean','w').write(doc+H2.replace('Rel Str Cert','Rel Cert')+fix(b)+TAIL)
s=rd('DirStep')
b=s[s.index('section Step'):s.index('end Dir\n')]
k=b.index('def mapU'); k=b.rindex('/--',0,k)
b=b[:k]+'end Theorems\n'
b=b.replace('δ is a closed limit of closed ordinals','ω·δ = δ').replace('is again a closed limit of closed ordinals',"has ω·δ' = δ'")
doc='''import CldTheta

/-!
# The iterates are iterated ultrapowers, for ω·δ = δ

`iter_iterOf`: the iterate along W is the iterated ultrapower of (L_δ[V], ∈, V) along W with functions in L_δ[V], in the sense of `IterOf`. `ultrapower_level`: **a well-founded iterated
ultrapower is a level (L_δ'[V'], ∈, V')** with ω·δ' = δ'. `ultrapower_theta`: along a regular θ > |δ| it is (L_δ'[C_θ], ∈, C_θ). `compare_theta`: **two iterated ultrapowers along the same θ
are comparable.** The proofs are those of `CoitDirStep`.
-/

'''
open('CldStep.lean','w').write(doc+H2+fix(b).replace('Dir.pt','Cld.pt')+TAIL)
