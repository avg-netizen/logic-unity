"""SocKrs.lean: the formulas and proofs of KrsSent for the embedding without the clause on leaves, generated from the existing text"""
import re
s=open('/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadWeakBaseKrsSent.lean').read()
def cut(a,b): 
    i=s.index(a); return s[i:s.index(b,i)]
embs=cut("def embsX","\n\n").replace("(v4 ≐ 0 ⟹ v1 ≐ 0) ⋏ ","")
conc=cut("def concX","\n\n")
ktl=cut("def ktlX","\n")
cl=cut("def EmbsCl","\nvariable {Q : QO").replace("(k = 0 → l = 0) ∧ ","")
fe=cut("variable {Q : QO 𝔐} {L","\nend\n").replace("Fe Q 0","Fe Q 1").replace("rw [fe_cons, kem_cons, hL]; simp","rw [fe_cons, kem_cons, hL]; simp [n1]").rstrip()
assert fe.endswith("simp"); fe=fe[:-4]+"simp [n1]"
fe=fe.replace("include hL\n","include hL\n",1).replace("theorem fe_embs","theorem fe_embs")
con=cut("/-- [s] goes into [t]","theorem sat_allX").replace("Fe Q 0","Fe Q 1").replace("Kem Q 0","Kem Q 1").replace("KTl 𝔐 0 three","KTl 𝔐 1 three")
body="\n\n".join(["""/-- As `embsX`, without the clause "l is empty if k is": a tree without subtrees may go by its root to a tree with subtrees. -/
"""+embs,"/-- As `concX`, with `embsY`. -/\n"+conc,"/-- KT_ℓ(3) for the weaker embedding. -/\n"+ktl])
ren={'embsX':'embsY','concX':'concY','ktlX':'ktlY','EmbsCl':'EmbsClY','sat_embsX':'sat_embsY','sat_concX':'sat_concY','sat_ktlX':'sat_ktlY','fe_embs':'fe_embsY','embs_fe':'embs_feY','fe_single':'fe_singleY'}
def r(t): return re.sub(r'\b('+'|'.join(ren)+r')\b',lambda m:ren[m[1]],t)
out='''import LogicUnity.CrossRepo.RoadWeakBaseKrsSent
import SocKru

/-!
# WEAK BASE: the two forms of KT_ℓ(3) as sentences, and RCA₀ derives that they are equivalent

`ktlSent` (`RoadWeakBaseKrsSent`) is KT_ℓ(3) with the printed embedding: a tree without subtrees goes by its root only to a tree without subtrees. `ktlYSent` is the same sentence without this clause.
* `tru_ktlYSent`: it says `KTl 𝔐 1 three`. **`ktl_remark_prv : Prv RCA (ktlYSent ⟺ ktlSent)`** (`ktl_iff`).
The formulas and the proofs of what they say are those of `RoadWeakBaseKrsSent` with this one clause left out.
-/

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn LogicUnity.CrossRepo.WeakBase.Kru

set_option autoImplicit false
set_option linter.unusedVariables false

section
variable {n k : ℕ}

'''+r(body)+'''
end

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

theorem n1 : (1 : 𝔐.N) ≠ 0 := by simpa using RCA0.succ_ne_zero (0 : 𝔐.N)

/-- The clauses of `embsY`. -/
'''+r(cl)+"\n"+r(fe)+'''
end

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ} {v : Fin n → 𝔐.N} {V : Fin k → 𝔐.sets}

'''+r(con).rstrip()+'''
end

/-- **KT_ℓ(3) for the embedding without the clause on trees without subtrees**, as a sentence. -/
def ktlYSent : Sentence := tr ktlY
def dKtlY : Df (n := 0) (k := 0) fun 𝔐 _ _ _ => KTl 𝔐 1 three := .ofX ktlY fun 𝔐 _ v V => by rw [nil_eq v, nil_eq V]; exact sat_ktlY
/-- **What `ktlYSent` says in a model of RCA₀.** -/
theorem tru_ktlYSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ktlYSent ↔ KTl 𝔐 1 three := dKtlY.tru_iff 𝔐
/-- **RCA₀ derives: KT_ℓ(3) with the printed embedding and KT_ℓ(3) with the weaker one are equivalent.** -/
theorem ktl_remark_prv : Prv RCA (ktlYSent ⟺ ktlSent) := (dKtlY.iff dKtl).prv fun _ _ => ktl_iff 1 three

end LogicUnity.CrossRepo.WeakBase.Uni
'''
open('SocKrs.lean','w').write(out)
