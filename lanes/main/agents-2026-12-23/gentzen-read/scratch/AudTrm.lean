import LogicUnity.CrossRepo.RoadWeakBaseGtzTrm
import LogicUnity.CrossRepo.RoadWeakBaseGtzSum
/-! Second reader's controls for `GtzTrm` and `GtzSum`. -/
namespace AudTrm
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem ins_Eq (t k x y : 𝔐.N) : Gtz.ins t k (Eq' x y) = Eq' (Gtz.ins t k x) (Gtz.ins t k y) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
theorem ins_Al (t k F : 𝔐.N) : Gtz.ins t k (Al F) = Al (Gtz.ins t (k + 1) F) := by rw [ins_qu (nd_ne _ _ _) (by simp)]; simp
theorem ins_bv (t k i : 𝔐.N) : Gtz.ins t k (bv i) = if i = k then t else bv i := by
  classical
  rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp
/-- A term in place of x in ∀y (x = y): the quantifier is respected, and the bound y stays. -/
theorem shift_ok (t : 𝔐.N) : Gtz.ins t 0 (Al (Eq' (bv 1) (bv 0))) = Al (Eq' t (bv 0)) := by
  rw [ins_Al, ins_Eq, ins_bv, ins_bv, zero_add, if_pos rfl, if_neg one_ne.symm]
/-- 0 is the only constant; other codes and loose variables are refused. -/
theorem const_only {n : 𝔐.N} (k : 𝔐.N) : Tm k (cst n) ↔ n = 0 := by rw [tm_iff]; simp
theorem loose (s : 𝔐.N) : ¬ Fm 0 (Eq' (bv 0) s) := by simp
theorem no_zero (k : 𝔐.N) : ¬ Tm k (0 : 𝔐.N) ∧ ¬ Fm k (0 : 𝔐.N) := by
  constructor
  · rw [tm_iff]; simp [eq_comm (a := (0 : 𝔐.N))]
  · rw [fm_iff]; simp [eq_comm (a := (0 : 𝔐.N))]
theorem dirty (t : 𝔐.N) : ¬ Tm 0 (nd 3 t 1) := by rw [tm_iff]; simp [show (1 : 𝔐.N) ≠ 0 from one_ne]
/-- The double negation of a formula is the formula: needed when the ∀ stands on the right of a cut; not in the module. -/
theorem ng_ng {k A : 𝔐.N} : Fm k A → ng (ng A) = A := by
  revert k
  refine fun {k} => strong2 (R := fun A k => Fm k A → ng (ng A) = A) (by gdd [sig_fm.ap2, fn_ng.app1]) (fun A ih k h => ?_) A k
  by_cases A0 : A = 0
  · subst A0; simp
  rcases fm_iff.mp h with ⟨e | e, -, -⟩ | ⟨e | e, a, b⟩ | ⟨e | e, a⟩
  · rw [e]; simp
  · rw [e]; simp
  · rw [e]; simp [ih _ (p1_lt A0) k a, ih _ (p2_lt A0) k b]
  · rw [e]; simp [ih _ (p1_lt A0) k a, ih _ (p2_lt A0) k b]
  · rw [e]; simp [ih _ (p1_lt A0) (k + 1) a]
  · rw [e]; simp [ih _ (p1_lt A0) (k + 1) a]
end AudTrm
#print axioms AudTrm.shift_ok
#print axioms AudTrm.const_only
#print axioms AudTrm.no_zero
#print axioms AudTrm.dirty
#print axioms AudTrm.ng_ng
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.ev_ins
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.ev_tm
#print axioms LogicUnity.CrossRepo.WeakBase.NT.nadd_lt_left
#print axioms LogicUnity.CrossRepo.WeakBase.NT.nadd_lt_pw
