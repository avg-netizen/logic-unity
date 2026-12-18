import LogicUnity.CrossRepo.JointPinsOpusRestart
import LogicUnity.CrossRepo.JointPinsOpusLowerCut
import LogicUnity.CrossRepo.JointPinsCutClosureAlgebra

/-!
# The restart law covers the `< ε₀` threshold

`ε₀` is a restart point: `RelCut ε₀`, `NoCross ε₀`, `LimitOfTops ε₀` (ZFC, `Ordinal.{0}`), so
`JointPinsOpusRestart.leastTopParam_lt_stageOne_of_relCut` gives parameter closure below `ε₀`
without the pinning field.  The relativized rows come from the lane's cut raising
(`JointPinsCutClosureAlgebra.E_raise_prefix_lt_of_cutSucc`) at a cut `H + 1` above the stand-in,
followed by lowering the head from `H + 1` to the stand-in (`lower_of_lt_head`).
-/

namespace LogicUnity.CrossRepo.JointPinsOpusRestartEps0

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0 omega_opow_eps0 eps0_pos)
open Ordinal

set_option linter.unusedSectionVars false

theorem add_one_lt_eps0 {t : Ordinal.{0}} (ht : t < eps0) : t + 1 < eps0 := by
  have h1 : (1 : Ordinal.{0}) < eps0 := by
    rw [← omega_opow_eps0]
    exact Ordinal.one_lt_omega0.trans_le (Ordinal.left_le_opow ω eps0_pos)
  rw [← omega_opow_eps0] at ht h1 ⊢
  exact Ordinal.isPrincipal_add_omega0_opow eps0 ht h1

theorem fix_below_eps0 {n : ℕ} {x y : ℕ → Ordinal.{0}} (hE : E n x y) {i : ℕ} (hi : i < n)
    (hy : y i < eps0) : x i = y i :=
  JointPinsEps0StageOneClosure.ordinal_eq_of_x_lt_eps0 hE hi
    ((hE.shape.le i hi.le).trans_lt hy)

theorem noCross_eps0 : NoCross eps0 := by
  intro n x y hE i hi hx
  rcases hi.lt_or_eq with h | rfl
  · rw [← JointPinsEps0StageOneClosure.ordinal_eq_of_x_lt_eps0 hE h hx]; exact hx
  · by_contra hy
    exact (not_le.mpr hx) (JointPinsEps0StageOneClosure.cut_le_left_top_of_pinnedDownIn
      JointPinsEps0StageOneClosure.pinnedDownIn_eps0 hE (not_lt.mp hy))

theorem relCut_eps0 : RelCut eps0 := by
  intro n x y hE s hsn hlow hys
  have hfix : ∀ i < s, x i = y i := fun i hi => fix_below_eps0 hE (by omega) (hlow i hi)
  refine ⟨hfix, fun w hw hwD => ?_⟩
  obtain ⟨H, hwH, hHe, hcut, -⟩ :=
    JointPinsCutClosureAlgebra.exists_cutLowerData_succ_between_lt_eps0 hwD
  have hxs : eps0 ≤ x s := by
    by_contra hlt
    exact (not_le.mpr (noCross_eps0 n x y hE s hsn (not_le.mp hlt))) hys
  have hH1 : H + 1 < x s := (add_one_lt_eps0 hHe).trans_le hxs
  have hraise := JointPinsCutClosureAlgebra.E_raise_prefix_lt_of_cutSucc hcut n x y hE s hsn
    (fun i hi => ⟨hfix i hi, by
      rw [hfix i hi]; exact ((hw i hi).trans_le hwH).trans (lt_add_one H)⟩) hH1
  have hlow' := JointPinsOpusLowerCut.lower_of_lt_head hraise (r := 1) (by omega)
    (fun i hi => by have h0 : i = 0 := by omega
                    subst h0; rfl)
    (fun _ => w) (fun i j hij hj => by omega)
    (fun i hi => by have h0 : i = 0 := by omega
                    subst h0; exact hwH.trans (lt_add_one H).le)
    (fun i hi => by have h0 : i = 0 := by omega
                    subst h0; exact Or.inl (hwH.trans_lt (lt_add_one H)))
  refine hlow'.congr (fun i _ => ?_) (fun i _ => ?_)
  · rcases i with _ | i
    · rfl
    · simp [JointPinsCutPrefixLowering.replacePrefix, cons, Nat.add_comm]
  · rcases i with _ | i
    · rfl
    · simp [JointPinsCutPrefixLowering.replacePrefix, cons, Nat.add_comm]

theorem limitOfTops_eps0 : LimitOfTops eps0 := by
  intro a ha
  obtain ⟨k, D, v, i, _, hv, hvi, htop⟩ :=
    JointPinsEps0StageOneClosure.exists_pointwiseLeast_coord_of_lt_eps0 ha
  refine ⟨v (Fin.last k), v (Fin.last k) + 1, ⟨k, D, ⟨⟨v, hv.1, rfl⟩, fun w hw => hv.2 w hw _⟩⟩,
    hvi ▸ hv.1.1.monotone (Fin.le_last i), lt_add_one _, add_one_lt_eps0 htop⟩

/-- **The `< ε₀` threshold from the restart law** (ZFC): every demand with parameters below `ε₀`
has its least top below `S_E`. -/
theorem leastTopParam_lt_stageOne_of_lt_eps0 {k : ℕ} (q : ParamDemand eps0 (k + 1))
    {T : Ordinal.{0}} (hT : LeastTopParam q T) : T < (iterCore ordinal_omegaRegular 1).1 :=
  leastTopParam_lt_stageOne_of_relCut ordinal_omegaRegular relCut_eps0 noCross_eps0
    limitOfTops_eps0 ⟨0, eps0_pos⟩ q hT

end LogicUnity.CrossRepo.JointPinsOpusRestartEps0

open LogicUnity.CrossRepo.JointPinsOpusRestartEps0 in
#print axioms relCut_eps0
open LogicUnity.CrossRepo.JointPinsOpusRestartEps0 in
#print axioms leastTopParam_lt_stageOne_of_lt_eps0
