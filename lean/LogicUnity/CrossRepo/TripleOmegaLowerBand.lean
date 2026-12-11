import LogicUnity.CrossRepo.TripleOmegaPowerBoundary
import LogicUnity.CrossRepo.OriginalMultipleLowerLimit
import LogicUnity.CrossRepo.IV6CalibratedCapIntervals

/-! With the whole third omega band held fixed, the original lower
coefficient carry can restart and run through the first lower-band
limit. The held leading marker is not folded into the new exponent. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem tripleOmegaRange_base (hR : presents (· ≤ 1) true R) : EpsilonBase tripleOmegaRange :=
  ⟨isNormal_derivFamily _,epsilon_pos (tripleOmegaRange_eps hR 0),
    fun i h=>h ▸ tripleOmegaRange_eps hR i⟩

noncomputable def tripleOmegaLowerRange : O→O := lowerOmegaLimitRange tripleOmegaRange

theorem triple_omega_plus_lower_iff (hR : presents (· ≤ 1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (omegaMultiplePower a 3+omegaMultiplePower a 2) ↔ a∈Set.range tripleOmegaLowerRange := by
  have h := original_multiple_plus_lower_limit hR (k:=3) (by decide)
    (tripleOmegaRange_base hR) (tripleOmegaRange_eps hR)
    (fun {_} e=>by
      simpa only [omegaMultiplePower, Nat.cast_ofNat] using triple_omega_power_iff hR e) ea
  simpa only [tripleOmegaLowerRange,omegaMultiplePower,Nat.cast_two] using h

theorem tripleOmegaLowerRange_eps (hR : presents (· ≤ 1) true R) (i : O) :
    (ω:O)^(tripleOmegaLowerRange i)=tripleOmegaLowerRange i := by
  obtain ⟨j,e⟩ := (lowerOmegaLimit_range (tripleOmegaRange_base hR) _).mp
    (show tripleOmegaLowerRange i∈Set.range (lowerOmegaLimitRange tripleOmegaRange) from ⟨i,rfl⟩) 0
  exact e ▸ lowerOmegaPowerRange_eps (tripleOmegaRange_base hR) 0 j

theorem tripleOmegaLowerRange_fixes (hR : presents (· ≤ 1) true R) (i : O) :
    tripleOmegaRange (tripleOmegaLowerRange i)=tripleOmegaLowerRange i := by
  obtain ⟨j,e⟩ := (lowerOmegaLimit_range (tripleOmegaRange_base hR) _).mp
    (show tripleOmegaLowerRange i∈Set.range (lowerOmegaLimitRange tripleOmegaRange) from ⟨i,rfl⟩) 0
  have h := (finiteOmegaCarry_diagonal 0).2 (tripleOmegaRange_base hR).normal
    (tripleOmegaRange_base hR).positive j
  change tripleOmegaRange (lowerOmegaPowerRange tripleOmegaRange 0 j)=lowerOmegaPowerRange tripleOmegaRange 0 j at h
  rwa [e] at h

noncomputable def tripleOmegaLowerMinimum : O := tripleOmegaLowerRange 0

theorem tripleOmegaLowerMinimum_least (hR : presents (· ≤ 1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (omegaMultiplePower a 3+omegaMultiplePower a 2)}
      tripleOmegaLowerMinimum := by
  have ea := tripleOmegaLowerRange_eps hR 0
  refine ⟨⟨ea,(triple_omega_plus_lower_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,r⟩
  obtain ⟨i,rfl⟩ := (triple_omega_plus_lower_iff hR ea).mp r
  exact (isNormal_derivFamily _).monotone zero_le

theorem tripleOmegaMinimum_lt_lower (hR : presents (· ≤ 1) true R) :
    tripleOmegaMinimum<tripleOmegaLowerMinimum :=
  ((tripleOmegaRange_base hR).normal.strictMono
    (epsilon_pos (tripleOmegaLowerRange_eps hR 0))).trans_eq (tripleOmegaLowerRange_fixes hR 0)

theorem tripleOmegaLowerMinimum_le_of_iv6 {a : O} (ha : iv6 a) : tripleOmegaLowerMinimum ≤ a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ea,b,nb,reach⟩ := h.1 1
  have P : IsPrincipal (·+·) b := nb.1.1 ▸ isPrincipal_add_omega0_opow _
  exact (tripleOmegaLowerMinimum_least hR).2 ⟨ea,
    rowOne_between hR le_rfl ((omegaMultiplePower_gt_source ea (by decide : 0<(3:ℕ))).le.trans le_self_add)
      (P (omegaMultiplePower_lt_epsilon ea nb.1.1 nb.1.2 3)
        (omegaMultiplePower_lt_epsilon ea nb.1.1 nb.1.2 2)).le reach⟩

theorem cofinal_triple_omega_to_lower_brackets (hR : presents (· ≤ 1) true R) (a : O) :
    let b := nextEpsLevel hR a 1
    ∀ p<b,∃ d,p<d ∧ a<d ∧ d<b ∧ (ω:O)^d=d ∧
      omegaMultiplePower d 3 ≤ insideCap hR a 1 d ∧
      insideCap hR a 1 d<omegaMultiplePower d 3+omegaMultiplePower d 2 := by
  apply cofinal_calibrated_cap_brackets hR a (tripleOmegaRange_base hR).normal
    (tripleOmegaRange_eps hR) (tripleOmegaLowerRange_fixes hR)
  · exact fun ea=>(omegaMultiplePower_gt_source ea (by decide : 0<(3:ℕ))).le
  · exact fun ea=>(omegaMultiplePower_gt_source ea (by decide : 0<(3:ℕ))).le.trans le_self_add
  · intro x ea
    have N := nextEpsLevel_isLeast hR x 0
    have P : IsPrincipal (·+·) (nextEpsLevel hR x 0) := N.1.1 ▸ isPrincipal_add_omega0_opow _
    exact (P (omegaMultiplePower_lt_epsilon ea N.1.1 N.1.2 3)
      (omegaMultiplePower_lt_epsilon ea N.1.1 N.1.2 2)).le
  · exact fun ea=>by simpa only [omegaMultiplePower, Nat.cast_ofNat] using triple_omega_power_iff hR ea
  · exact triple_omega_plus_lower_iff hR

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.triple_omega_plus_lower_iff
#print axioms LogicUnity.CrossRepo.tripleOmegaLowerMinimum_le_of_iv6
#print axioms LogicUnity.CrossRepo.cofinal_triple_omega_to_lower_brackets
