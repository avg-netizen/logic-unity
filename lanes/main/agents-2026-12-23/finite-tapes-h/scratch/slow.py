# RoadWeakBaseFinTapPad.lean: the slowing down of RoadWeakBaseFinTapMap for any function with values in Nt
R='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/RoadWeakBase'
s=open(R+'FinTapMap.lean').read()
i=s.index('  obtain ⟨K1, I, P, Q, hI'); j=s.index('end\n\nopen LogicUnity.CrossRepo.WeakBase.Syn in')
p=s[i:j]
def r(a,b,n=1):
    global p
    assert p.count(a)==n,(a,p.count(a)); p=p.replace(a,b)
r('  obtain ⟨s, hs, b⟩ := bad (12 * K1 + 368 + n)\n','  refine ⟨12 * K1 + 368 + n, fun T hT0 hs => ?_⟩\n  by_contra bad\n  push Not at bad\n')
r('(le_add_self.trans ((le_self_add.trans (Fnf.lt_pw le_rfl _)).trans (Feq.pw_two_G (k + 1 + I i)))).trans ((h1 (I i)).trans ((le_self_add.trans le_self_add).trans (cl i).1))',
  '(le_add_self.trans (Fnl.lin_le k (I i))).trans ((Fnl.hh_mono le_rfl _).trans ((le_self_add.trans le_self_add).trans (cl i).1))')
p=p.replace('ent s (I (S t))','T (I (S t))')
r('[fn_pad.app4,','[fn_pad.app4, hT0.app1,')
r('have fo {t : 𝔐.N} (l : t < n) : Fou (u t) := pad_fo (hs _ (lt l)).1 _ _ _','have fo {t : 𝔐.N} (l : t < n) : Nt (u t) := pad_nt (hs _ (lt l)).1 _ _ _')
p=p.replace('(k : Fou t)','(k : Nt t)').replace('(fo_nt k)','k').replace('(fo_nt hi)','hi').replace('(fo_nt hj)','hj')
a=p.index('    have r1 :'); b=p.index('    have c1 := (cl (S t)).1')
p=p[:a]+'    have r1 : leng (RR 0 (Ktc.G (T (I (S t))))) ≤ Fnl.hh (k + (1 + 1)) (I (S t)) := f2.trans (Fnl.hh_mono le_self_add _)\n'+p[b:]
p=p.replace('Fnl.hh k1 (I (S t))','Fnl.hh (k + (1 + 1)) (I (S t))').replace('Gts.Fns.clock k1','Gts.Fns.clock (k + (1 + 1))')
r('exact b _ _ h (lt l\') e1','exact bad _ _ h (lt l\') e1')
top='''import LogicUnity.CrossRepo.RoadWeakBaseFinTapMap

/-!
# WEAK BASE, the finite form of covering for recognized tapes: any terms in `Nt` with at most 2^(k^(i+1)) rows

* **`pad_slow`**: `Fnl.Flm` gives for each k a number n such that each function of the model with n values in `Nt`, the tape of the value number i with at most 2^(k^(i+1)) rows, has a value that is embedded in a later one. The proof is that of `fou_of_flm`; made from it by a script (`finite-tapes-h/scratch/slow.py`).
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh ff Nt nt_ff nt_hh G_leg Y_refl)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.WoK (gi)

set_option autoImplicit false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {t : 𝔐.N}
theorem pad_nt (h : Nt t) (P Q R : 𝔐.N) : Nt (pad t P Q R) := nt_ff.mpr ⟨h, Ktc.fo_nt' (gi_fo _), nt_hh.mpr ⟨Ktc.fo_nt' (gi_fo _), Ktc.fo_nt' (gi_fo _)⟩⟩
/-- **Slowing down, for tapes.** -/
theorem pad_slow (w : Fnl.Flm 𝔐) (k : 𝔐.N) : ∃ n0 : 𝔐.N, ∀ T : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => T (v 0)) → (∀ i, i < n0 → Nt (T i) ∧ leng (RR 0 (Ktc.G (T i))) ≤ Fnl.hh k i) →
    ∃ i j, i < j ∧ j < n0 ∧ Emb (T i) (T j) := by
'''.replace("Ktc.fo_nt'","Uni.fo_nt")
open(R+'FinTapPad.lean','w').write(top+p+'end\n\n#print axioms pad_slow\nend LogicUnity.CrossRepo.WeakBase.FinTap\n')
