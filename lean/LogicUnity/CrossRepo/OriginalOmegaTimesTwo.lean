import LogicUnity.CrossRepo.OriginalOmegaSuccessorSequence

/-! The first limit of successor omega exponents in the original
rows. This is the exponent omega*2, not a sum of two omega powers. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaTimesTwoRange : O→O := derivFamily finiteOmegaPowerRange

private theorem omegaTimesTwo_range (hR : presents (·≤1) true R) (a : O) :
    a∈Set.range omegaTimesTwoRange ↔ ∀ n, a∈Set.range (finiteOmegaPowerRange n) := by
  rw [omegaTimesTwoRange,mem_range_derivFamily
    (fun n=>(finiteOmegaPowerRange_base hR n).normal)]
  constructor
  · intro fixed n
    exact ⟨a,fixed n⟩
  · intro ranges n
    obtain ⟨i,eq⟩ := ranges (n+1)
    exact eq ▸ finiteOmegaPowerRange_next_fixes hR n i

theorem original_omega_times_two_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω : O)^a=a) :
    R 1 a (a^(ω*2)) ↔ a∈Set.range omegaTimesTwoRange := by
  let M := (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).comp
    (isNormal_add_right (ω:O))
  have eq : (ω:O)*2=ω+ω := by
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq,omegaTimesTwo_range hR]
  have mon (n : ℕ) : higherOmegaPower a (n+1)<a^(ω+ω) := by
    have k := M.strictMono (natCast_lt_omega0 (n+1))
    simpa only [higherOmegaPower,Function.comp_apply] using k
  constructor
  · intro reach n
    exact (original_finite_omega_power_range hR n ea).mp
      (rowOne_between hR le_rfl (epsilon_lt_higherOmegaPower ea _).le (mon n).le reach)
  · intro all
    have ltA : a<a^(ω+ω) := (epsilon_lt_higherOmegaPower ea 1).trans (mon 0)
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl ltA (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xa
    obtain ⟨j,jw,xj⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xa
    obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.mp jw
    have cap : a^(ω+(k:O))≤higherOmegaPower a (k+1) := by
      have L : (k:O)≤((k+1:ℕ):O) := by exact_mod_cast Nat.le_succ k
      exact M.monotone L
    exact rowOne_between hR le_rfl ax (xj.le.trans cap)
      ((original_finite_omega_power_range hR k ea).mpr (all k))

theorem omegaTimesTwo_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω : O)^a=a ∧ R 1 a (a^(ω*2))} (omegaTimesTwoRange 0) := by
  have C := (omegaTimesTwo_range hR _).mp ⟨0,rfl⟩
  obtain ⟨i,eq⟩ := C 0
  have ep : (ω : O)^(omegaTimesTwoRange 0)=omegaTimesTwoRange 0 :=
    eq ▸ finiteOmegaPowerRange_eps hR 0 i
  refine ⟨⟨ep,(original_omega_times_two_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨eps,reach⟩
  obtain ⟨i,rfl⟩ := (original_omega_times_two_iff hR eps).mp reach
  exact (isNormal_derivFamily _).monotone zero_le

theorem finiteOmegaPowerMinimum_lt_omegaTimesTwo (hR : presents (·≤1) true R) (n : ℕ) :
    finiteOmegaPowerRange n 0<omegaTimesTwoRange 0 := by
  have all := (omegaTimesTwo_range hR _).mp ⟨0,rfl⟩
  obtain ⟨i,eq⟩ := all (n+1)
  have fix : finiteOmegaPowerRange n (omegaTimesTwoRange 0)=omegaTimesTwoRange 0 :=
    eq ▸ finiteOmegaPowerRange_next_fixes hR n i
  have pos := epsilon_pos (omegaTimesTwo_least hR).1.1
  exact ((finiteOmegaPowerRange_base hR n).normal.strictMono pos).trans_eq fix

theorem omegaSecondSuccessorMinimum_lt_omegaTimesTwo (hR : presents (·≤1) true R) :
    omegaSecondSuccessorMinimum<omegaTimesTwoRange 0 := by
  have H := finiteOmegaPowerMinimum_lt_omegaTimesTwo hR 1
  simpa only [finiteOmegaPowerRange_one_eq,deriv_zero_right,omegaSecondSuccessorMinimum] using H

theorem omegaTimesTwoMinimum_le_of_iv6 {a : O} (ha : iv6 a) : omegaTimesTwoRange 0≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω : O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have all (n : ℕ) : a∈Set.range (finiteOmegaPowerRange n) := by
    have hi := (higherOmegaPower_inside hR ep (n+1)).trans_le ((nextEpsLevel_isLeast hR a 0).2 ⟨eb,ab⟩)
    exact (original_finite_omega_power_range hR n ep).mp
      (rowOne_between hR le_rfl (epsilon_lt_higherOmegaPower ep _).le hi.le reach)
  exact (omegaTimesTwo_least hR).2 ⟨ep,(original_omega_times_two_iff hR ep).mpr
    ((omegaTimesTwo_range hR a).mpr all)⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_times_two_iff
#print axioms LogicUnity.CrossRepo.omegaTimesTwoMinimum_le_of_iv6
