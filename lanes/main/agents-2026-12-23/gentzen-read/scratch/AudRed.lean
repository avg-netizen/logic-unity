import LogicUnity.CrossRepo.RoadWeakBaseGtzRed
/-! Second reader's controls for `GtzTre`, `GtzRed`. -/
namespace AudRed
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]

theorem ins_Eq (t k x y : 𝔐.N) : Gtz.ins t k (Eq' x y) = Eq' (Gtz.ins t k x) (Gtz.ins t k y) := by rw [ins_bin (nd_ne _ _ _) (by simp)]; simp
theorem ins_b (t : 𝔐.N) : Gtz.ins t 0 (bv 0) = t := by classical rw [ins_lf (nd_ne _ _ _) (by simp), insG]; simp
theorem ev_E (ρ x y : 𝔐.N) : ev ρ (Eq' x y) = Eq' (ev ρ x) (ev ρ y) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]

/-- The derivation of ∀x (x = x). -/
def dr (a : 𝔐.N) : 𝔐.N := dAl (Eq' (bv 0) (bv 0)) a (dAx (L 1) (fv a) (cst 0) (cst 0) (cst 0))
/-- **Its last rule is ∀, and the premise number m, for every m of the model, has exactly the end sequent m = m**; the assignment of the tree itself stays ρ. -/
theorem all_refl (a ρ m X : 𝔐.N) : kd (sL (dr a) ρ) = L 1 ∧ ch m (sL (dr a) ρ) = sL (dAx (L 1) (fv a) (cst 0) (cst 0) (cst 0)) (upd ρ a m) ∧
    (In (ch m (sL (dr a) ρ)) X ↔ X = Eq' (cst m) (cst m)) := by
  have c : ch m (sL (dr a) ρ) = sL (dAx (L 1) (fv a) (cst 0) (cst 0) (cst 0)) (upd ρ a m) := by rw [ch_L, dr, chL]; simp
  refine ⟨by rw [kd, hdr_L, dr, hdL]; simp [Gtz.tri], c, ?_⟩
  rw [c, in_L, need_ax, axl]
  have e : ev (upd ρ a m) (fv a) = cst m := by rw [ev_fv, get_same]
  simp only [L_inj]; norm_num [ev_E, e]
  rintro rfl; simp [Fls]
/-- **A false closed literal is left out**: s ≠ s from the first axiom does not appear, s = s does. -/
theorem first_ax (ρ X : 𝔐.N) : In (sL (dAx (L 0) (cst 0) (cst 0) (cst 0) (cst 0)) ρ) X ↔ X = Eq' (cst 0) (cst 0) := by
  have e : ev ρ (Ne' (cst 0) (cst 0)) = Ne' (cst 0) (cst 0) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp [mk_ndN]
  have e' : ev ρ (Eq' (cst 0) (cst 0)) = Eq' (cst 0) (cst 0) := by rw [ev_E]; simp
  rw [in_L, need_ax, axl]; simp only [L_inj]; norm_num
  constructor
  · rintro ⟨f, h | h⟩; exacts [h, absurd (by rw [h]; simp [Fls]) f]
  · rintro rfl; exact ⟨by simp [Fls], .inl rfl⟩
end AudRed
#print axioms AudRed.all_refl
#print axioms AudRed.first_ax
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.step
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.step_empty
#print axioms LogicUnity.CrossRepo.WeakBase.Gtz.pat_of_eps
