import re
D='../../../../../lean/LogicUnity/CrossRepo/'
c=open(D+'RoadWeakBaseUnpSetCode.lean').read(); d=open(D+'RoadWeakBaseUnpSetDrv.lean').read()
def conv(t):
    t=t.replace('WeakBase.Gts.Dv.','WeakBase.Ram.DV.').replace('WeakBase.Gts','WeakBase.Ram').replace('Gts.ins','Ram.ins')
    t=re.sub(r'\bDv\.','DV.',t); t=re.sub(r'\bDv ','DV V ',t)
    return t.replace('Gtz.Tm','Tm')
i=c.index('/-- The set variable bound by the quantifier number l'); j=c.index('/-- **Without set variables: the code in PAT.** -/'); k=c.index('/-! ### Closed codes for the variables -/'); l=c.index('theorem insb_cd'); m=c.index('/-- **φ with the codes c for its'); e=c.index('theorem gC_ar')
code=conv(c[i:j]+c[k:l]+c[m:e])+'end\n'
a=d.index('/-- Inclusions between sets'); b=d.index('/-- **Each rule of the calculus, on codes.** -/'); b2=d.index('theorem gC_imp'); b3=d.index('/-- One as in the codes. -/')
s1=d.index('/-- The closure of a formula. -/'); s2=d.index('/-- The axiom of induction, on codes. -/'); w1=d.index('theorem tm_weak'); w2=d.index('section\nvariable {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}\n/-- **Comprehension'); u1=d.index('/-- The closure of a formula, for both'); u2=d.index('theorem basic_ar'); m1=d.index('/-- **D2 on codes.** -/')
drv=conv(d[a:b]+'end\n\n'+d[b2:b3]+'section\nvariable {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}\n'+d[s1:s2]+'end\n'+d[w1:w2]+d[u1:u2]+d[m1:])
drv=drv[:drv.index('end LogicUnity')]
ng=drv.index('/-! ### The rules -/'); ng2=drv.index('theorem _root_.LogicUnity.CrossRepo.WeakBase.Ram.DV.andl')
drv=drv[:ng]+'/-! ### The rules -/\n\n'+drv[ng2:]
head='''import LogicUnity.CrossRepo.RoadWeakBaseRamEmb
import LogicUnity.CrossRepo.RoadWeakBaseRamHilDrv
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetDrv

/-!
# WEAK BASE: codes of formulas with set variables in the system S + TI, and what SOx derives

* `cG`, `gC C c φ`, `gn`, `gO`, `CdX` and their laws as in `RoadWeakBaseUnpSetCode`, now with terms and set terms of S + TI for the variables of φ, so that the order ≺ may occur in them. `Cd c`: c is a term without bound variables (`cd_tm`).
* `leib`, `DV.alln`, `DV.inst`, `DV.gen`, `DV.instS`, `DV.genS`, `dv_cl`, `dv_mp`: the rules on codes as in `RoadWeakBaseUnpSetDrv`, for each list V of axioms.
* **`cG_emb`**, `sC_emb`: for a sentence the code is that of `RoadWeakBaseUnpSetCode`. **`dv_of_sox`**: so what ACA₀ with induction for all formulas derives, S + TI derives on codes, by `dv_emb`.

Made from these two files by a script. In every model of RCA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ram.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Unprov (cT cT_sub bnd SOx)
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Terms -/

theorem tm_cT {n : ℕ} {k : 𝔐.N} {e : Fin n → 𝔐.N} (h : ∀ i, Tm k (e i)) (t : Syn.Tm n) : Tm k (cT e t) := by
  induction t with
  | var i => exact h i
  | zero | one => simp [cT]
  | add _ _ a b => simp [cT, a, b]
  | mul _ _ a b => simp [cT, a, b]
theorem tm_bnd {d j : ℕ} (l : d + 1 ≤ j) : Tm (L j) (bnd d j : 𝔐.N) := by rw [bnd, tm_bv, L_lt']; omega
/-- **A term without bound variables**: substitution does not change it. -/
structure Cd (c : 𝔐.N) : Prop where
  tm : ∀ j : ℕ, Tm (L j) c
  ins : ∀ b s k, Ram.ins b s k c = c
theorem Cd.tm0 {c : 𝔐.N} (h : Cd c) : Tm 0 c := by have := h.tm 0; rwa [L_zero] at this
theorem insb_cd {c : 𝔐.N} (h : Cd c) (b : Bool) (s k : 𝔐.N) : ins b s k c = c := h.ins b s k
theorem cd_tm {c : 𝔐.N} (h : Tm 0 c) : Cd c := by
  refine ⟨fun j => tm_mono h zero_le, fun b s k => ?_⟩
  refine tm_ind (R := fun t K => K = 0 → Ram.ins b s k t = t) (by gdd [(fn_ins _).app3]) ?_ ?_ ?_ ?_ ?_ c 0 h rfl
  · intro n _ _; rw [ins_cst]
  · intro _ _ _; rw [ins_fv]
  · rintro a K l rfl; exact absurd l not_lt_zero
  · intro t _ _ a e; rw [ins_Sc, a e]
  · intro s t _ _ _ a b; rw [← forall_and, ← forall_and]; intro e; rw [ins_Ad, ins_Mu, ins_Ch, a e, b e]; exact ⟨rfl, rfl, rfl⟩
theorem cd_fv (a : 𝔐.N) : Cd (fv a) := cd_tm tm_fv
theorem cd_zero : Cd (cst 0 : 𝔐.N) := cd_tm tm_cst
section
variable {n : ℕ} {c : Fin n → 𝔐.N} {x : 𝔐.N}
theorem cd_cons (h : ∀ i, Cd (c i)) (hx : Cd x) : ∀ i, Cd ((Fin.cons x c : Fin (n+1) → 𝔐.N) i) := fun i => Fin.cases hx h i
theorem cd_cT (h : ∀ i, Cd (c i)) (t : Syn.Tm n) : Cd (cT c t) := cd_tm (tm_cT (fun i => (h i).tm0) t)
end

/-! ### Codes -/

'''
mid='''
/-! ### Rules on codes -/

section
variable {V : 𝔐.N} {Γ Δ : Set 𝔐.N} {A B s t u s' t' a x y : 𝔐.N}
attribute [local simp] tt_tm

'''
tail='''end

/-! ### What SOx derives -/

/-- **For formulas with codes in S the code is the same.** -/
theorem cG_emb {n k : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : Fin n → ℕ → 𝔐.N} {E : Fin k → ℕ → 𝔐.N} {d D : ℕ}, (∀ i j, d ≤ j → Gtz.Tm (L j) (e i j)) → (∀ i j J, d ≤ j → D ≤ J → Gts.St (L j) (L J) (E i J)) →
    cG e E d D φ = Gts.Unp.cG e E d D φ := by
  induction φ with
  | eq | lt | mem => intro e E d D _ _; rfl
  | not φ h => intro e E d D q Q; simp only [cG, Gts.Unp.cG, h q Q]; exact ng_emb (Gts.Unp.fm_cG φ q Q)
  | and φ ψ h k => intro e E d D q Q; simp only [cG, Gts.Unp.cG, h q Q, k q Q]
  | all φ h =>
    intro e E d D q Q
    simp only [cG, Gts.Unp.cG]; rw [h (fun i j l => ?_) fun i j J l l' => Q i j J (by omega) l']
    induction i using Fin.cases with
    | zero => exact Unprov.tm_bnd l
    | succ i => exact q i j (by omega)
  | allS φ h =>
    intro e E d D q Q
    simp only [cG, Gts.Unp.cG]; rw [h q fun i j J l l' => ?_]; rfl
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, bnX]; exact Gts.sw_bX.mpr (by rw [L_lt']; omega)
    | succ i => exact Q i j J l (by omega)
/-- **The code of a sentence.** -/
noncomputable def sC (φ : Sentence) : 𝔐.N := gC nil nil φ
theorem sC_emb (φ : Sentence) : (sC φ : 𝔐.N) = Gts.Unp.sC φ := cG_emb φ (fun i => i.elim0) fun i => i.elim0
/-- **What ACA₀ with induction for all formulas derives, S + TI derives on codes.** -/
theorem dv_of_sox {V : 𝔐.N} {φ : Sentence} (p : Prv SOx φ) : DV V {(sC φ : 𝔐.N)} := by rw [sC_emb]; exact dv_emb (Gts.Unp.dv_of_prv p)
end LogicUnity.CrossRepo.WeakBase.Ram.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.dv_of_sox
#print axioms LogicUnity.CrossRepo.WeakBase.Ram.Unp.dv_mp
'''
open('RoadWeakBaseUnpTiCode.lean','w').write(head+code+mid+drv+tail)
