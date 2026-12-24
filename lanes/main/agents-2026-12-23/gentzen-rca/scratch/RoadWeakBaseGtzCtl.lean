import RoadWeakBaseGtzDrv

/-!
# WEAK BASE, the system PAT: controls for the definition of a derivation, in every model of RCA₀

* `ind_refl`: a derivation of ∀x (x = x) with an induction, and its end sequent.
* `RulesFree D`: D is closed under the axioms and the rules of PAT **without the conditions on the variable a** in the rule for ∀ and in the induction.
* **`free_empty`**: then there is a d with `D d` and the empty end sequent. So the condition on a cannot be left out in `Der`. The proof uses only the rule for ∀ without its condition.
* `der_not_free`: `Der` is not closed under the rules without the conditions.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Ctl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false

section
variable (t k x y a b : 𝔐.N)
theorem ins_Eq : Gtz.ins t k (Eq' x y) = Eq' (Gtz.ins t k x) (Gtz.ins t k y) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
theorem ins_Ne : Gtz.ins t k (Ne' x y) = Ne' (Gtz.ins t k x) (Gtz.ins t k y) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
theorem ins_bv : Gtz.ins t k (bv k) = t := by rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp
theorem ins_z : Gtz.ins t k (cst 0) = cst 0 := by rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp
theorem oc_Eq : Oc a (Eq' x y) ↔ Oc a x ∨ Oc a y := by rw [oc_iff]; simp
theorem oc_Ne : Oc a (Ne' x y) ↔ Oc a x ∨ Oc a y := by rw [oc_iff]; simp
theorem oc_fv : Oc a (fv b) ↔ b = a := by rw [oc_iff]; simp
theorem oc_bv : ¬ Oc a (bv b) := by rw [oc_iff]; simp
theorem need_0 (X s t u v : 𝔐.N) : Mem X (need (dAx (L 0) s t u v)) ↔ X = Eq' s t ∨ X = Ne' s t := by rw [need_ax, axl]; simp
theorem need_1 (X s t u v : 𝔐.N) : Mem X (need (dAx (L 1) s t u v)) ↔ X = Eq' s s := by rw [need_ax, axl]; simp
theorem need_6 (X s t u v : 𝔐.N) : Mem X (need (dAx (L 6) s t u v)) ↔ X = Ne' (Sc s) (cst 0) := by rw [need_ax, axl]; simp
end
theorem lt01 : (0 : 𝔐.N) < 0 + 1 := lt_succ_self 0

/-- **∀x (x = x), from an induction**: a derivation, with exactly this end sequent. -/
theorem ind_refl (a : 𝔐.N) : let F := Eq' (bv 0) (bv 0); let d := dAl F a (dInd F a (fv a) (dAx (L 1) (cst 0) (cst 0) (cst 0) (cst 0)) (dAx (L 1) (Sc (fv a)) (cst 0) (cst 0) (cst 0)));
    Der d ∧ ∀ X, Mem X (need d) ↔ X = Al F := by
  intro F d
  have i (t : 𝔐.N) : Gtz.ins t 0 F = Eq' t t := by rw [ins_Eq, ins_bv]
  have n (X : 𝔐.N) : Mem X (need (dInd F a (fv a) (dAx (L 1) (cst 0) (cst 0) (cst 0) (cst 0)) (dAx (L 1) (Sc (fv a)) (cst 0) (cst 0) (cst 0)))) ↔ X = Eq' (fv a) (fv a) := by
    rw [need_ind, need_1, need_1, i, i, i]; tauto
  have o : ¬ Oc a F := by rw [oc_Eq]; simp [oc_bv]
  have f : Fm (0 + 1) F := by rw [fm_Eq, tm_bv]; exact ⟨lt01, lt01⟩
  refine ⟨der_all.mpr ⟨fm_Al.mpr f, der_ind.mpr ⟨by rwa [_root_.zero_add] at f, tm_fv, der_ax.mpr ⟨by simp [Ix], by simp⟩, der_ax.mpr ⟨by simp [Ix], by simp⟩, o, fun X m _ c => ?_⟩, o, fun X m c => ?_⟩, fun X => ?_⟩
  · rw [need_1] at m; rw [i] at c; exact absurd m c
  · rw [n] at m; rw [i] at c; exact absurd m c
  · rw [need_all, n, i]; tauto

/-- **The rules of PAT without the conditions on the variable a**: D is closed under them. The clauses are those of `der_ax` to `der_cut`. -/
structure RulesFree (D : 𝔐.N → Prop) : Prop where
  ax : ∀ j s t u v, Ix j → Tm 0 s → Tm 0 t → Tm 0 u → Tm 0 v → D (dAx j s t u v)
  or : ∀ i A B d, i = 0 ∨ i = 1 → Fm 0 (Or' A B) → D d → D (dOr i A B d)
  and : ∀ A B d e, Fm 0 (An A B) → D d → D e → D (dAnd A B d e)
  ex : ∀ A t d, Fm 0 (Ex' A) → Tm 0 t → D d → D (dEx A t d)
  all : ∀ A a d, Fm 0 (Al A) → D d → D (dAl A a d)
  ind : ∀ A a t d e, Fm 1 A → Tm 0 t → D d → D e → D (dInd A a t d e)
  cut : ∀ C d e, Fm 0 C → D d → D e → D (dCut C d e)

/-- **Without the condition on a the empty sequent is derivable**: from a = 0, a ≠ 0 the rule for ∀ gives ∀x (x = 0), ∀x (x ≠ 0), and two cuts with S0 ≠ 0 and 0 = 0 remove both. -/
theorem free_empty {D : 𝔐.N → Prop} (h : RulesFree D) : ∃ d, D d ∧ need d = 0 := by
  let A : 𝔐.N := Eq' (bv 0) (cst 0)
  let B : 𝔐.N := Ne' (bv 0) (cst 0)
  have iA (t : 𝔐.N) : Gtz.ins t 0 A = Eq' t (cst 0) := by rw [ins_Eq, ins_bv, ins_z]
  have iB (t : 𝔐.N) : Gtz.ins t 0 B = Ne' t (cst 0) := by rw [ins_Ne, ins_bv, ins_z]
  have nA : ng (Al A) = Ex' B := by rw [ng_Al, ng_Eq]
  have nB : ng (Al B) = Ex' A := by rw [ng_Al, ng_Ne]
  have fA : Fm 0 (Al A) := by rw [fm_Al, fm_Eq, tm_bv]; exact ⟨lt01, tm_zero⟩
  have fB : Fm 0 (Al B) := by rw [fm_Al, fm_Ne, tm_bv]; exact ⟨lt01, tm_zero⟩
  have fA' : Fm 0 (Ex' A) := by rw [fm_Ex, fm_Eq, tm_bv]; exact ⟨lt01, tm_zero⟩
  have fB' : Fm 0 (Ex' B) := by rw [fm_Ex, fm_Ne, tm_bv]; exact ⟨lt01, tm_zero⟩
  have ax (j : 𝔐.N) (hj : Ix j) (s : 𝔐.N) (hs : Tm 0 s) := h.ax j s (cst 0) (cst 0) (cst 0) hj hs tm_zero tm_zero tm_zero
  refine ⟨dCut (Al B) (dCut (Al A) (dAl B 0 (dAl A 0 (dAx (L 0) (fv 0) (cst 0) (cst 0) (cst 0)))) (dEx B (Sc (cst 0)) (dAx (L 6) (cst 0) (cst 0) (cst 0) (cst 0)))) (dEx A (cst 0) (dAx (L 1) (cst 0) (cst 0) (cst 0) (cst 0))),
    h.cut _ _ _ fB (h.cut _ _ _ fA (h.all _ _ _ fB (h.all _ _ _ fA (ax _ (by simp [Ix]) _ tm_fv))) (h.ex _ _ _ fB' (tm_Sc.mpr tm_zero) (ax _ (by simp [Ix]) _ tm_zero))) (h.ex _ _ _ fA' tm_zero (ax _ (by simp [Ix]) _ tm_zero)), ?_⟩
  refine nil_iff.mpr fun X => ?_
  rw [need_cut, need_cut, need_all, need_all, need_exi, need_exi, need_0, need_1, need_6, iA, iB, iA, iB, nA, nB]
  tauto
/-- **`Der` is not closed under the rules without the conditions.** -/
theorem der_not_free : ¬ RulesFree (𝔐 := 𝔐) Der := fun h => by
  have k := h.all (Eq' (bv 0) (cst 0)) 0 (dAx (L 0) (fv 0) (cst 0) (cst 0) (cst 0)) (by rw [fm_Al, fm_Eq, tm_bv]; exact ⟨lt01, tm_zero⟩) (der_ax.mpr ⟨by simp [Ix], by simp⟩)
  refine (der_all.mp k).2.2.2 (Ne' (fv 0) (cst 0)) (by rw [need_0]; exact .inr rfl) (by rw [ins_Eq]; simp) ?_
  rw [oc_Ne, oc_fv]; exact .inl rfl
end LogicUnity.CrossRepo.WeakBase.Gtz.Ctl
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Ctl.ind_refl
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Ctl.free_empty
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.Ctl.der_not_free
