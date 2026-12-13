import LogicUnity.CrossRepo.FiniteVeblenReflection

namespace LogicUnity.CrossRepo.FiniteVeblenReflection
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev O := Ordinal.{0}

private theorem smallLevel (n : ℕ) : (n:O)+1<PureCut := by
  rw [←Nat.cast_succ]
  exact (natCast_lt_omega0 (n+1)).trans_le (right_le_opow _ one_lt_omega0)

private theorem epsAboveIndex : PureCut < ε_ (0:O) := by
  have e := (isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon (0:O))
  rwa [omega0_opow_epsilon] at e

private theorem underBand (n : ℕ) {i : O} (small : i≤veblen PureCut 0) :
    family n i≤veblen PureCut 0 := by
  have f := veblen_veblen_of_lt (smallLevel n) (0:O)
  exact f ▸ (family_normal n).monotone small

theorem levelThree_first_root_exact {R : Rows} (hR : presents (·≤1) true R) (y : O) :
    let a := family 2 0
    R 1 a y ↔ a≤y ∧ y≤a*4 := by
  intro a
  have b : family 2 (0:O)≤veblen PureCut 0 := underBand 2 zero_le
  simpa only [finiteCap,if_true,if_pos rfl,add_zero,Nat.reduceAdd,Nat.cast_ofNat] using
    finite_exact_cap hR 2 (0:O) y veblen_pos b

theorem levelFour_omega_power_index_exact {R : Rows} (hR : presents (·≤1) true R) (y : O) :
    let a := family 3 ((ω:O)^ω)
    R 1 a y ↔ a≤y ∧ y≤a*5+ω := by
  intro a
  let i : O := (ω:O)^ω
  have p : 0 < i := opow_pos _ omega0_pos
  have iBand : i≤veblen PureCut 0 := epsAboveIndex.le.trans
    (veblen_left_monotone _ (one_lt_omega0.le.trans (right_le_opow _ one_lt_omega0)))
  have below : i<family 3 i := epsAboveIndex.trans_le
    ((veblen_left_monotone (0:O) (show (1:O)≤(3:O)+1 by exact le_add_self)).trans
      ((family_normal 3).monotone (show (0:O) ≤ i from zero_le)))
  have trail : trailingPower i=(ω:O) := by
    refine le_antisymm ?_ ((powOmega_dvd_trailingPower_iff p _).mp (dvd_refl i))
    have d := (powOmega_dvd_trailingPower_iff p _).mpr (le_rfl (a:=trailingPower i))
    exact (isNormal_opow one_lt_omega0).strictMono.le_iff_le.mp
      (Ordinal.le_of_dvd p.ne' d)
  simpa only [finiteCap,if_neg p.ne',trail,Nat.reduceAdd,Nat.cast_ofNat] using
    finite_exact_cap hR 3 i y below (underBand 3 iBand)

theorem first_omega_root_reaches_omega_multiple {R : Rows} (hR : presents (·≤1) true R) :
    R 1 (veblen ω (0:O)) (veblen ω (0:O)*ω) := by
  have b : (ω:O)≤PureCut := right_le_opow _ one_lt_omega0
  exact (omega_level_coefficient_iff hR _ veblen_pos (veblen_left_monotone _ b)).mpr ⟨0,rfl⟩

#print axioms levelThree_first_root_exact
#print axioms levelFour_omega_power_index_exact
#print axioms first_omega_root_reaches_omega_multiple
end LogicUnity.CrossRepo.FiniteVeblenReflection
