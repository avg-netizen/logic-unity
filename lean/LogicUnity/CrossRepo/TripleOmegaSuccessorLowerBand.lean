import LogicUnity.CrossRepo.TripleOmegaSuccessorBoundary
import LogicUnity.CrossRepo.AnchoredLowerBandLimit
import LogicUnity.CrossRepo.IV6CalibratedCapIntervals

/-! After the first successor of the third omega band, a full
lower-band limit still fits behind the calibrated leading power. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def tripleOmegaSuccessorLowerRange : O→O := lowerOmegaLimitRange tripleOmegaSuccessorRange

theorem triple_omega_successor_plus_lower_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (multipleSuccessorPower a 3 1+omegaMultiplePower a 2) ↔ a∈Set.range tripleOmegaSuccessorLowerRange :=
  multiple_successor_plus_lower_limit hR (k:=3) (j:=1) (by decide) (by decide)
    (tripleOmegaSuccessorRange_base hR).1 (tripleOmegaSuccessorRange_base hR).2
    (triple_omega_successor_iff hR) ea

noncomputable def tripleOmegaSuccessorLowerMinimum : O := tripleOmegaSuccessorLowerRange 0

theorem tripleOmegaSuccessorLowerMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (multipleSuccessorPower a 3 1+omegaMultiplePower a 2)}
      tripleOmegaSuccessorLowerMinimum := by
  have H := lowerOmegaLimitRange_base (tripleOmegaSuccessorRange_base hR).1
  have E := H.2 0
  refine ⟨⟨E,(triple_omega_successor_plus_lower_iff hR E).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,r⟩
  obtain ⟨i,rfl⟩ := (triple_omega_successor_plus_lower_iff hR ea).mp r
  exact H.1.normal.monotone zero_le

theorem tripleOmegaSuccessorMinimum_lt_lower (hR : presents (·≤1) true R) :
    tripleOmegaSuccessorMinimum<tripleOmegaSuccessorLowerMinimum := by
  have B := (tripleOmegaSuccessorRange_base hR).1
  exact (B.normal.strictMono (epsilon_pos ((lowerOmegaLimitRange_base B).2 0))).trans_eq
    (lowerOmegaLimitRange_fixes B 0)

theorem tripleOmegaSuccessorLowerMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    tripleOmegaSuccessorLowerMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ea,b,nb,reach⟩ := h.1 1
  have P : IsPrincipal (·+·) b := nb.1.1 ▸ isPrincipal_add_omega0_opow _
  exact (tripleOmegaSuccessorLowerMinimum_least hR).2 ⟨ea,
    rowOne_between hR le_rfl ((epsilon_lt_multipleSuccessorPower ea (by decide : 0<(3:ℕ)) 1).le.trans le_self_add)
      (P ((multipleSuccessorPower_lt_next ea 3 1).trans
        (omegaMultiplePower_lt_epsilon ea nb.1.1 nb.1.2 4))
        (omegaMultiplePower_lt_epsilon ea nb.1.1 nb.1.2 2)).le reach⟩

theorem cofinal_triple_successor_to_lower_brackets (hR : presents (·≤1) true R) (a : O) :
    let b := nextEpsLevel hR a 1
    ∀ p<b,∃ d,p<d ∧ a<d ∧ d<b ∧ (ω:O)^d=d ∧
      multipleSuccessorPower d 3 1 ≤ insideCap hR a 1 d ∧
      insideCap hR a 1 d<multipleSuccessorPower d 3 1+omegaMultiplePower d 2 := by
  have B := tripleOmegaSuccessorRange_base hR
  apply cofinal_calibrated_cap_brackets hR a B.1.normal B.2 (lowerOmegaLimitRange_fixes B.1)
  · exact fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(3:ℕ)) 1).le
  · exact fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(3:ℕ)) 1).le.trans le_self_add
  · intro x e
    have N := nextEpsLevel_isLeast hR x 0
    have P : IsPrincipal (·+·) (nextEpsLevel hR x 0) := N.1.1 ▸ isPrincipal_add_omega0_opow _
    exact (P (multipleSuccessorPower_inside hR e 3 1)
      (omegaMultiplePower_lt_epsilon e N.1.1 N.1.2 2)).le
  · exact triple_omega_successor_iff hR
  · exact triple_omega_successor_plus_lower_iff hR

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.triple_omega_successor_plus_lower_iff
#print axioms LogicUnity.CrossRepo.tripleOmegaSuccessorLowerMinimum_le_of_iv6
#print axioms LogicUnity.CrossRepo.cofinal_triple_successor_to_lower_brackets
