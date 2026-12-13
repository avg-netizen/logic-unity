import LogicUnity.CrossRepo.OmegaMultipleReflection

namespace LogicUnity.CrossRepo.OmegaMultipleReflection

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open LogicUnity.CrossRepo.FiniteVeblenReflection
open scoped Ordinal
private abbrev O := Ordinal.{0}

private theorem omega_lt_pure : (ω:O)<PureCut := by
  change (ω:O)<(ω:O)^ω
  calc
    (ω:O) = (ω:O) ^ (1:O) := (opow_one _).symm
    _ < (ω:O)^ω := (isNormal_opow one_lt_omega0).strictMono one_lt_omega0

theorem cap_first_omega_carrier_in_original_band {R : Rows}
    (hR : presents (·≤1) true R) (y : O) :
    R 1 (veblen (ω:O) 0) y ↔
      veblen (ω:O) 0≤y ∧ y≤veblen (ω:O) 0*ω := by
  have fixed : veblen (ω:O) (veblen PureCut 0)=veblen PureCut 0 :=
    veblen_veblen_of_lt omega_lt_pure 0
  have le : veblen (ω:O) 0≤veblen PureCut 0 :=
    ((isNormal_veblen (ω:O)).monotone (zero_le : (0:O)≤veblen PureCut 0)).trans_eq fixed
  exact first_omega_level_exact_cap hR le y

/-- The result holds well beyond finite index
calibrations, for the successor of omega squared. -/
theorem cap_omega_carrier_at_square_successor {R : Rows}
    (hR : presents (·≤1) true R) (y : O) :
    let a : O := veblen ω (Order.succ ((ω:O)^(2:O)))
    R 1 a y ↔ a≤y ∧ y≤a*ω := by
  intro a
  have ne : (2:O)<ω := by simpa using natCast_lt_omega0 2
  have sm : (ω:O)^(2:O)<PureCut := (isNormal_opow one_lt_omega0).strictMono ne
  have lim : Order.IsSuccLimit (PureCut:O) := isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0
  have index := lim.isSuccPrelimit.succ_lt sm
  have top : PureCut≤veblen PureCut 0 := left_le_veblen _ _
  have fixed : veblen (ω:O) (veblen PureCut 0)=veblen PureCut 0 :=
    veblen_veblen_of_lt omega_lt_pure 0
  have bound := ((isNormal_veblen (ω:O)).monotone (index.le.trans top)).trans_eq fixed
  exact successor_omega_level_exact_cap hR ((ω:O)^(2:O)) bound y

#print axioms cap_first_omega_carrier_in_original_band
#print axioms cap_omega_carrier_at_square_successor
end LogicUnity.CrossRepo.OmegaMultipleReflection
