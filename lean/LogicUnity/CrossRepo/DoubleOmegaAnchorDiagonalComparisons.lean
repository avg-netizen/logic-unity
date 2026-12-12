import LogicUnity.CrossRepo.DoubleOmegaAnchorDiagonalTail

/-! The diagonal result is strictly stronger than the omega-square
calibration, and the next whole source is strictly stronger again. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem omega_square_lt_epsilon {a : O} (ep : (ω:O)^a=a) :
    (ω:O)*ω<a := by
  have E : (ω:O)*ω=(ω:O)^((2:ℕ):O) := by
    rw [opow_natCast,pow_two]
  rw [E]
  exact ((isNormal_opow one_lt_omega0).strictMono
    ((natCast_lt_omega0 2).trans (omega_lt_of_epsilon ep))).trans_eq ep

theorem twoAnchorStageMinimum_omega_squared (hR : presents (·≤1) true R) :
    twoAnchorStageMinimum ((ω:O)*ω)=twoAnchorOmegaSquaredMinimum := by
  let j := (ω:O)*ω
  have H := two_anchor_transfinite_source_endpoint hR j
  let a := twoAnchorStageMinimum j
  let b := twoAnchorOmegaSquaredMinimum
  have ea : (ω:O)^a=a := H.eps 0
  have eb : (ω:O)^b=b := (twoAnchorOmegaSquaredMinimum_least hR).1.1
  have eh (x : O) : doubleOmegaCopiesOrdinalSource 2 j x=doubleOmegaCopies 2 x+(x*ω)*ω := by
    simp only [doubleOmegaCopiesOrdinalSource,j,mul_assoc]
  have am := (H.base ea (omega_square_lt_epsilon ea)).mpr (show a∈Set.range (twoAnchorOrdinalRange j) from ⟨0,rfl⟩)
  rw [eh] at am
  have bm := (twoAnchorOmegaSquaredMinimum_least hR).1.2
  change R 1 b (doubleOmegaCopies 2 b+(b*ω)*ω) at bm
  rw [←eh] at bm
  obtain ⟨i,hi⟩ := (H.base eb (omega_square_lt_epsilon eb)).mp bm
  exact le_antisymm ((H.normal.monotone (zero_le : (0:O) ≤ i)).trans_eq hi)
    ((twoAnchorOmegaSquaredMinimum_least hR).2 ⟨ea,am⟩)

theorem twoAnchorOmegaSquaredMinimum_lt_diagonal (hR : presents (·≤1) true R) :
    twoAnchorOmegaSquaredMinimum<twoAnchorDiagonalMinimum := by
  rw [←twoAnchorStageMinimum_omega_squared hR]
  exact stage_min_lt_diagonal hR (omega_square_lt_epsilon (twoAnchorDiagonalMinimum_least hR).1.1)

noncomputable def twoAnchorSquarePlusSourceMinimum : O := deriv twoAnchorDiagonalRange 0

theorem twoAnchorSquarePlusSourceMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (twoAnchorSquareSource a+a)}
      twoAnchorSquarePlusSourceMinimum := by
  let a := twoAnchorSquarePlusSourceMinimum
  have F : twoAnchorDiagonalRange a=a := deriv_fp (isNormal_deriv _) 0
  have E := two_anchor_diagonal_range_epsilon hR a
  rw [F] at E
  refine ⟨⟨E,(two_anchor_square_plus_source_iff hR E).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,rb⟩
  obtain ⟨j,rfl⟩ := (two_anchor_square_plus_source_iff hR eb).mp rb
  exact (isNormal_deriv _).monotone zero_le

theorem twoAnchorDiagonalMinimum_lt_squarePlusSource (hR : presents (·≤1) true R) :
    twoAnchorDiagonalMinimum<twoAnchorSquarePlusSourceMinimum := by
  let a := twoAnchorSquarePlusSourceMinimum
  have F : twoAnchorDiagonalRange a=a := deriv_fp (isNormal_deriv _) 0
  have ap := epsilon_pos (twoAnchorSquarePlusSourceMinimum_least hR).1.1
  rw [twoAnchorDiagonalMinimum,←deriv_zero_right]
  change twoAnchorDiagonalRange 0<a
  exact ((isNormal_deriv _).strictMono ap).trans_eq F

theorem twoAnchorSquarePlusSourceMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    twoAnchorSquarePlusSourceMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have A : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have s : a+a<b := principal ab ab
  have M : nestedPower a 0<b := by
    change a^((2:ℕ):O)<b
    rw [opow_natCast,pow_two,←show (ω:O)^(a+a)=a*a by rw [opow_add,ep]]
    exact ((isNormal_opow one_lt_omega0).strictMono s).trans_eq eb
  have A2 : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have high : twoAnchorSquareSource a+a<b := by
    rw [twoAnchorSquareSource,A2]
    exact principal (principal (principal A A) M) ab
  have lo := (two_anchor_square_source_endpoint hR).lower ep (epsilon_pos ep)
  exact (twoAnchorSquarePlusSourceMinimum_least hR).2
    ⟨ep,rowOne_between hR le_rfl (lo.trans le_self_add) high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.twoAnchorOmegaSquaredMinimum_lt_diagonal
#print axioms LogicUnity.CrossRepo.twoAnchorSquarePlusSourceMinimum_le_of_iv6
