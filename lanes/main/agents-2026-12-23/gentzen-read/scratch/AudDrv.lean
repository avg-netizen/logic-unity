import LogicUnity.CrossRepo.RoadWeakBaseGtzDrv
/-! Second reader's controls for `GtzDrv`. -/
namespace AudDrv
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem ins_Eq (t k x y : 𝔐.N) : Gtz.ins t k (Eq' x y) = Eq' (Gtz.ins t k x) (Gtz.ins t k y) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
theorem ins_bv (t k i : 𝔐.N) : Gtz.ins t k (bv i) = if i = k then t else bv i := by
  classical
  rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp
theorem ins_z (t k : 𝔐.N) : Gtz.ins t k (cst 0) = cst 0 := by rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp
theorem oc_Eq (a x y : 𝔐.N) : Oc a (Eq' x y) ↔ Oc a x ∨ Oc a y := by rw [oc_iff]; simp
theorem oc_Ne (a x y : 𝔐.N) : Oc a (Ne' x y) ↔ Oc a x ∨ Oc a y := by rw [oc_iff]; simp
theorem oc_fv (a b : 𝔐.N) : Oc a (fv b) ↔ b = a := by rw [oc_iff]; simp
theorem oc_bv (a b : 𝔐.N) : ¬ Oc a (bv b) := by rw [oc_iff]; simp
theorem oc_z (a : 𝔐.N) : ¬ Oc a (cst 0 : 𝔐.N) := by rw [oc_iff]; simp

/-- **∀x (x = x) has a derivation**, with exactly this end sequent. -/
theorem all_refl (a : 𝔐.N) : let d := dAl (Eq' (bv 0) (bv 0)) a (dAx (L 1) (fv a) (cst 0) (cst 0) (cst 0)); Der d ∧ ∀ X, Mem X (need d) ↔ X = Al (Eq' (bv 0) (bv 0)) := by
  have n (X : 𝔐.N) : Mem X (need (dAx (L 1) (fv a) (cst 0) (cst 0) (cst 0))) ↔ X = Eq' (fv a) (fv a) := by rw [need_ax, axl]; simp
  have i : Gtz.ins (fv a) 0 (Eq' (bv 0) (bv 0)) = Eq' (fv a) (fv a) := by rw [ins_Eq, ins_bv, if_pos rfl]
  refine ⟨der_all.mpr ⟨by simpa using (zero_add (1 : 𝔐.N) ▸ lt_succ_self (0 : 𝔐.N) : (0 : 𝔐.N) < 1), der_ax.mpr ⟨by simp [Ix], by simp⟩, ?_, ?_⟩, fun X => ?_⟩
  · rw [oc_Eq]; simp [oc_bv]
  · intro X m e; rw [n] at m; rw [i] at e; exact absurd m e
  · rw [need_all, n, i]; simp
/-- **The condition on a is not empty**: from a = 0, a ≠ 0 one cannot pass to ∀x (x = 0), a ≠ 0. -/
theorem bad_all (a : 𝔐.N) : ¬ Der (dAl (Eq' (bv 0) (cst 0)) a (dAx (L 0) (fv a) (cst 0) (cst 0) (cst 0))) := by
  intro h
  refine (der_all.mp h).2.2.2 (Ne' (fv a) (cst 0)) (by rw [need_ax, axl]; simp) (by rw [ins_Eq]; simp) ?_
  rw [oc_Ne, oc_fv]; exact .inl rfl
/-- **Nor for induction**: with the side formula a ≠ 0 the step is refused. Here A(x) is x = 0. -/
theorem bad_ind (a t d : 𝔐.N) : ¬ Der (dInd (Eq' (bv 0) (cst 0)) a t d (dAx (L 2) (fv a) (Sc (cst 0)) (Sc (fv a)) (cst 0))) := by
  intro h
  refine (der_ind.mp h).2.2.2.2.2 (Ne' (fv a) (Sc (cst 0))) (by rw [need_ax, axl]; simp) (by rw [ins_Eq, ins_bv, if_pos rfl, ins_z, ng_Eq]; simp) (by rw [ins_Eq]; simp) ?_
  rw [oc_Ne, oc_fv]; exact .inl rfl
/-- The code 0 is no derivation, and an axiom with a loose variable or with the constant 1 is none. -/
theorem refused : ¬ Der (0 : 𝔐.N) ∧ (∀ i s t u : 𝔐.N, ¬ Der (dAx (L 1) (bv i) s t u)) ∧ ∀ s t u : 𝔐.N, ¬ Der (dAx (L 1) (cst 1) s t u) := by
  refine ⟨fun h => derT_zero (der_iff.mp h), fun i s t u h => ?_, fun s t u h => ?_⟩
  · exact not_lt_zero _ (tm_bv.mp (der_ax.mp h).2.1)
  · have := (der_ax.mp h).2.1; rw [tm_iff] at this; simp [show (1 : 𝔐.N) ≠ 0 from one_ne] at this
end AudDrv
#print axioms AudDrv.all_refl
#print axioms AudDrv.bad_all
#print axioms AudDrv.bad_ind
#print axioms AudDrv.refused
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.der_iff
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.need_ind
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.der_ind
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.der_cases
