import LogicUnity.CrossRepo.ThirdExponentHeldScalarCarry
import LogicUnity.CrossRepo.ThirdExponentHeldCarry

/-! Complete the moving lower K_2 coefficient under K_3. Its
diagonal yields a second whole K_3, not just a fixed K_2 prefix. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def thirdExponentDoubleRange : O→O := nextHeldScalarDiagonal thirdExponentSecondTailRange

theorem third_exponent_double_copies_iff (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 2 3+multipleSuccessorPower a 2 3) ↔
      a∈Set.range thirdExponentDoubleRange :=
  third_held_scalar_diagonal_iff hR (by decide : 3≤(3:ℕ)) (thirdExponentSecondTailRange_base hR)
    (thirdExponentSecondTailRange_eps hR) (third_exponent_plus_second_iff hR) ea

theorem thirdExponentDoubleRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(thirdExponentDoubleRange i)=thirdExponentDoubleRange i :=
  nextHeldScalarDiagonal_eps (thirdExponentSecondTailRange_base hR) (thirdExponentSecondTailRange_eps hR) i

theorem thirdExponentDoubleRange_base (hR : presents (·≤1) true R) : EpsilonBase thirdExponentDoubleRange :=
  nextHeldScalarDiagonal_base (thirdExponentSecondTailRange_base hR) (thirdExponentSecondTailRange_eps hR)

noncomputable def thirdExponentDoubleMinimum : O := thirdExponentDoubleRange 0

theorem thirdExponentDoubleMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (multipleSuccessorPower a 2 3+multipleSuccessorPower a 2 3)}
      thirdExponentDoubleMinimum := by
  have ep := thirdExponentDoubleRange_eps hR 0
  refine ⟨⟨ep,(third_exponent_double_copies_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,h⟩
  obtain ⟨i,rfl⟩ := (third_exponent_double_copies_iff hR ea).mp h
  exact (thirdExponentDoubleRange_base hR).normal.monotone zero_le

theorem thirdExponentSecondTail_lt_double (hR : presents (·≤1) true R) :
    thirdExponentSecondTailMinimum<thirdExponentDoubleMinimum := by
  have F := nextHeldScalarDiagonal_diagonal.2 (thirdExponentSecondTailRange_base hR).normal
    (thirdExponentSecondTailRange_base hR).positive 0
  exact ((thirdExponentSecondTailRange_base hR).normal.strictMono
    (epsilon_pos (thirdExponentDoubleRange_eps hR 0))).trans_eq F

theorem thirdExponentDoubleMinimum_le_of_iv6 {a : O} (ha : iv6 a) : thirdExponentDoubleMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have H : multipleSuccessorPower a 2 3<b :=
    (multipleSuccessorPower_lt_next ep 2 3).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have P : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  exact (thirdExponentDoubleMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl
    ((epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 3).le.trans le_self_add)
    (P H H).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.third_exponent_double_copies_iff
#print axioms LogicUnity.CrossRepo.thirdExponentSecondTail_lt_double
#print axioms LogicUnity.CrossRepo.thirdExponentDoubleMinimum_le_of_iv6
