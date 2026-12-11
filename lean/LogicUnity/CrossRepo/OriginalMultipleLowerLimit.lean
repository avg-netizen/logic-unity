import LogicUnity.CrossRepo.OriginalMultipleLowerSequence

/-! The first limit of the lower omega bands behind a protected
outer multiple. For omega*2 this doubles the value a^(omega*2),
not the exponent. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def lowerOmegaLimitRange (f : O→O) : O→O := derivFamily (lowerOmegaPowerRange f)

private theorem lowerOmegaLimit_range {f : O→O} (hf : EpsilonBase f) (a : O) :
    a∈Set.range (lowerOmegaLimitRange f) ↔ ∀ n,a∈Set.range (lowerOmegaPowerRange f n) := by
  rw [lowerOmegaLimitRange,mem_range_derivFamily (fun n=>(lowerOmegaPowerRange_base hf n).normal)]
  constructor
  · intro h n; exact ⟨a,h n⟩
  · intro h n
    obtain ⟨i,e⟩ := h (n+1)
    exact e ▸ lowerOmegaPowerRange_next_fixes hf n i

theorem original_multiple_plus_lower_limit (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 2≤k) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (omegaMultiplePower a k) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (omegaMultiplePower a k+a^(ω*2)) ↔ a∈Set.range (lowerOmegaLimitRange f) := by
  let B := omegaMultiplePower a k
  let M := (isNormal_add_right B).comp
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).comp (isNormal_add_right (ω:O)))
  have eq : (ω:O)*2=ω+ω := by
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq,lowerOmegaLimit_range hf]
  have mon (n : ℕ) : B+higherOmegaPower a n<B+a^(ω+ω) := by
    have K := M.strictMono (natCast_lt_omega0 n)
    simpa only [higherOmegaPower,Function.comp_apply] using K
  have low : a<B := omegaMultiplePower_gt_source ea (by omega : 0<k)
  constructor
  · intro reach n
    exact (original_multiple_plus_lower_omega_range hR kp hf fe base n ea).mp
      (rowOne_between hR le_rfl (low.le.trans le_self_add) (mon n).le reach)
  · intro all
    have ltA : a<B+a^(ω+ω) := low.trans_le le_self_add
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl ltA (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xa
    obtain ⟨j,jw,xj⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xa
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jw
    exact rowOne_between hR le_rfl ax xj.le
      ((original_multiple_plus_lower_omega_range hR kp hf fe base n ea).mpr (all n))

noncomputable def doubledOmegaTimesTwoRange : O→O := lowerOmegaLimitRange omegaTimesTwoRange

theorem original_doubled_omega_times_two_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*2)+a^(ω*2)) ↔ a∈Set.range doubledOmegaTimesTwoRange := by
  apply original_multiple_plus_lower_limit hR (k:=2) (by decide)
    (omegaTimesTwoRange_base hR) (omegaTimesTwoRange_epsilon hR)
    (fun {_} ep=>original_omega_times_two_iff hR ep) ea

theorem doubledOmegaTimesTwo_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (a^(ω*2)+a^(ω*2))} (doubledOmegaTimesTwoRange 0) := by
  have hf := omegaTimesTwoRange_base hR
  have H := (lowerOmegaLimit_range hf _).mp ⟨0,rfl⟩
  obtain ⟨i,e⟩ := H 0
  have ep : (ω:O)^(doubledOmegaTimesTwoRange 0)=doubledOmegaTimesTwoRange 0 := by
    rw [doubledOmegaTimesTwoRange,←e]
    exact lowerOmegaPowerRange_eps hf 0 i
  refine ⟨⟨ep,(original_doubled_omega_times_two_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,r⟩
  obtain ⟨i,rfl⟩ := (original_doubled_omega_times_two_iff hR ea).mp r
  exact (isNormal_derivFamily _).monotone zero_le

theorem omegaTimesTwoOmegaTailMinimum_lt_doubled (hR : presents (·≤1) true R) :
    omegaTimesTwoOmegaTailMinimum<doubledOmegaTimesTwoRange 0 := by
  let f := omegaTimesTwoRange
  let a := doubledOmegaTimesTwoRange 0
  have hf : EpsilonBase f := omegaTimesTwoRange_base hR
  have H := (lowerOmegaLimit_range hf a).mp ⟨0,rfl⟩
  obtain ⟨i,e⟩ := H 1
  have fix : lowerOmegaPowerRange f 0 a=a := e ▸ lowerOmegaPowerRange_next_fixes hf 0 i
  have ep := (doubledOmegaTimesTwo_least hR).1.1
  have lt := ((lowerOmegaPowerRange_base hf 0).normal.strictMono (epsilon_pos ep)).trans_eq fix
  simpa only [lowerOmegaPowerRange,finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf,
    omegaTimesTwoOmegaTailMinimum] using lt

theorem doubledOmegaTimesTwoMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    doubledOmegaTimesTwoRange 0≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have low : a<a^(ω*2) := omegaMultiplePower_gt_source ep (k:=2) (by decide)
  have hi : a^(ω*2)<b := omegaMultiplePower_lt_epsilon ep eb ab 2
  exact (doubledOmegaTimesTwo_least hR).2
    ⟨ep,rowOne_between hR le_rfl (low.le.trans le_self_add) (principal hi hi).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_doubled_omega_times_two_iff
#print axioms LogicUnity.CrossRepo.doubledOmegaTimesTwoMinimum_le_of_iv6
