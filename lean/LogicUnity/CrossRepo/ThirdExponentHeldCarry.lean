import LogicUnity.CrossRepo.NextExponentScalarDiagonal

/-! Restart the already verified whole lower carries from the
third exponent, without assuming that it is the final cutoff. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def thirdExponentAnchorRange : O→O := anchorCountCarry thirdExponentRange

theorem third_exponent_plus_anchor_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 3+doubleOmegaAnchor a) ↔
      a∈Set.range thirdExponentAnchorRange :=
  multiple_successor_held_anchor hR (by decide) (thirdExponentRange_base hR)
    (thirdExponentRange_eps hR) (third_exponent_iff hR) ea

theorem thirdExponentAnchorRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(thirdExponentAnchorRange i)=thirdExponentAnchorRange i := by
  have F := anchorCountCarry_diagonal.2 (thirdExponentRange_base hR).normal
    (thirdExponentRange_base hR).positive i
  simpa only [thirdExponentAnchorRange,F] using thirdExponentRange_eps hR (thirdExponentAnchorRange i)

theorem thirdExponentAnchorRange_base (hR : presents (·≤1) true R) : EpsilonBase thirdExponentAnchorRange :=
  ⟨isNormal_deriv _,epsilon_pos (thirdExponentAnchorRange_eps hR 0),
    fun a e=>e ▸ thirdExponentAnchorRange_eps hR a⟩

noncomputable def thirdExponentSecondTailRange : O→O := heldScalarDiagonal thirdExponentAnchorRange

theorem third_exponent_plus_second_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 3+multipleSuccessorPower a 2 2) ↔
      a∈Set.range thirdExponentSecondTailRange :=
  held_scalar_diagonal_iff hR (by decide) (thirdExponentAnchorRange_base hR)
    (thirdExponentAnchorRange_eps hR) (third_exponent_plus_anchor_iff hR) ea

theorem thirdExponentSecondTailRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(thirdExponentSecondTailRange i)=thirdExponentSecondTailRange i :=
  heldScalarDiagonal_eps (thirdExponentAnchorRange_base hR) (thirdExponentAnchorRange_eps hR) i

theorem thirdExponentSecondTailRange_base (hR : presents (·≤1) true R) :
    EpsilonBase thirdExponentSecondTailRange :=
  heldScalarDiagonal_base (thirdExponentAnchorRange_base hR) (thirdExponentAnchorRange_eps hR)

noncomputable def thirdExponentSecondTailMinimum : O := thirdExponentSecondTailRange 0

theorem thirdExponentSecondTailMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (multipleSuccessorPower a 2 3+multipleSuccessorPower a 2 2)}
      thirdExponentSecondTailMinimum := by
  have ep := thirdExponentSecondTailRange_eps hR 0
  refine ⟨⟨ep,(third_exponent_plus_second_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,r⟩
  obtain ⟨i,rfl⟩ := (third_exponent_plus_second_iff hR ea).mp r
  exact (thirdExponentSecondTailRange_base hR).normal.monotone zero_le

theorem thirdExponentMinimum_lt_first_anchor (hR : presents (·≤1) true R) :
    thirdExponentMinimum<thirdExponentAnchorRange 0 := by
  have ep := thirdExponentAnchorRange_eps hR 0
  have F := anchorCountCarry_diagonal.2 (thirdExponentRange_base hR).normal
    (thirdExponentRange_base hR).positive 0
  exact ((thirdExponentRange_base hR).normal.strictMono (epsilon_pos ep)).trans_eq F

theorem thirdExponentFirstAnchor_lt_second_tail (hR : presents (·≤1) true R) :
    thirdExponentAnchorRange 0<thirdExponentSecondTailMinimum := by
  have ep := thirdExponentSecondTailRange_eps hR 0
  have F := heldScalarDiagonal_diagonal.2 (thirdExponentAnchorRange_base hR).normal
    (thirdExponentAnchorRange_base hR).positive 0
  exact ((thirdExponentAnchorRange_base hR).normal.strictMono (epsilon_pos ep)).trans_eq F

theorem thirdExponentSecondTailMinimum_le_of_iv6 {a : O} (ha : iv6 a) : thirdExponentSecondTailMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have H (j : ℕ) : multipleSuccessorPower a 2 j<b :=
    (multipleSuccessorPower_lt_next ep 2 j).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have P : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  exact (thirdExponentSecondTailMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl
    ((epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 3).le.trans le_self_add)
    (P (H 3) (H 2)).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.third_exponent_plus_second_iff
#print axioms LogicUnity.CrossRepo.thirdExponentFirstAnchor_lt_second_tail
#print axioms LogicUnity.CrossRepo.thirdExponentSecondTailMinimum_le_of_iv6
