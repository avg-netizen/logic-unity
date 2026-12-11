import LogicUnity.CrossRepo.OriginalScaledMultipleBands
import LogicUnity.CrossRepo.OriginalMultipleLowerLimit

/-! Exact lower-power sequence and its limit after an arbitrary
proper coefficient at a calibrated finite omega multiple. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem one_add_le_next (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem scaled_multiple_lower_coefficient_phase (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 2≤k) {c₀ : O} (cp : 0<c₀) (d : ℕ) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → c₀<a → (R 1 a (omegaMultiplePower a k*c₀+higherOmegaPower a d) ↔ a∈Set.range f)) :
    ∀ u a : O, (ω : O)^a=a → c₀<a → u≤a →
      (R 1 a (omegaMultiplePower a k*c₀+higherOmegaPower a d*(1+u)) ↔ a∈Set.range (pureStages d f u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ha ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,pureStages,rangeHierarchy_zero]
      exact base ea ha
    · have qa : q<a := (Order.lt_succ q).trans_le ua
      have ca : 1+q<a := (one_add_le_next q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qa)
      have H := original_scaled_multiple_band_carry hR kp cp d [1+q]
        (pureStage_base d hf fe q) (pureStage_eps d hf fe q)
        (fun {x} ex cx=>by
          simp only [scaledMultipleBandTop,UpperBand.eval_cons,UpperBand.eval_nil,List.length_nil,Nat.add_zero,add_zero]
          change max c₀ (max (1+q) 0)<x at cx
          rw [max_eq_left zero_le,max_lt_iff] at cx
          exact ih q (Order.lt_succ _) x ex cx.1 ((le_add_self : q≤1+q).trans cx.2.le))
        ea (by simpa only [UpperBand.floor,max_eq_left zero_le] using max_lt ha ca)
      rw [Order.succ_eq_add_one,←add_assoc,mul_add,mul_one,←add_assoc,pureStages,rangeHierarchy_succ]
      simpa only [scaledMultipleBandTop,UpperBand.eval_cons,UpperBand.eval_nil,List.length_nil,Nat.add_zero,
        add_zero,pureStages,add_assoc] using H
    · rw [pureStage_limit d hf lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let M := (isNormal_add_right (omegaMultiplePower a k*c₀)).comp
        (isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea d)))
      have lb := (omegaMultiplePower_gt_source ea (by omega : 0<k)).le.trans (scale_multiple_base_le k cp)
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        have lo : a≤omegaMultiplePower a k*c₀+higherOmegaPower a d*(1+j) := lb.trans le_self_add
        exact (ih j ju a ea ha (ju.le.trans ua)).mp (rowOne_between hR le_rfl lo (M.monotone J.le) reach)
      · intro stages
        have above : a<omegaMultiplePower a k*c₀+higherOmegaPower a d*u := by
          have K := M.strictMono (lim.bot_lt : (0:O)<u)
          change omegaMultiplePower a k*c₀+higherOmegaPower a d*0<
            omegaMultiplePower a k*c₀+higherOmegaPower a d*u at K
          rw [mul_zero,add_zero] at K
          exact lb.trans_lt K
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea ha (ju.le.trans ua)).mpr (stages j ju))

theorem original_scaled_multiple_plus_lower_omega_range (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 2≤k) {c₀ : O} (cp : 0<c₀) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → c₀<a → (R 1 a (omegaMultiplePower a k*c₀) ↔ a∈Set.range f))
    (n : ℕ) : ∀ {a : O}, (ω:O)^a=a → c₀<a →
    (R 1 a (omegaMultiplePower a k*c₀+higherOmegaPower a n) ↔ a∈Set.range (lowerOmegaPowerRange f n)) := by
  induction n with
  | zero =>
    intro a ea ha
    have H := original_scaled_multiple_band_carry hR kp cp 0 [] hf fe
      (fun {x} ex hx=>by
        simp only [scaledMultipleBandTop,UpperBand.eval_nil,add_zero]
        exact base ex ((le_max_left _ _).trans_lt hx)) ea
      (by simpa only [UpperBand.floor,max_eq_left zero_le] using ha)
    simpa only [scaledMultipleBandTop,UpperBand.eval_nil,add_zero,lowerOmegaPowerRange] using H
  | succ n ih =>
    intro a ea ha
    let g := lowerOmegaPowerRange f n
    have hg := lowerOmegaPowerRange_base hf n
    have N := pureDiag_normal n hg
    have H := scaled_multiple_lower_coefficient_phase hR kp cp n hg
      (lowerOmegaPowerRange_eps hf n) ih a a ea ha le_rfl
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step n] at H
    change R 1 a (omegaMultiplePower a k*c₀+higherOmegaPower a (n+1)) ↔ a∈Set.range (deriv (pureDiag n g))
    rw [mem_range_deriv N]
    refine H.trans ⟨?_,fun fx=>⟨0,fx⟩⟩
    rintro ⟨i,hi⟩
    have lo : a≤pureDiag n g a := N.strictMono.le_apply
    exact le_antisymm (((pureStage_normal n hg a).monotone zero_le).trans_eq hi) lo

theorem original_scaled_multiple_plus_lower_limit (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 2≤k) {c₀ : O} (cp : 0<c₀) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → c₀<a → (R 1 a (omegaMultiplePower a k*c₀) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ha : c₀<a) :
    R 1 a (omegaMultiplePower a k*c₀+a^(ω*2)) ↔ a∈Set.range (lowerOmegaLimitRange f) := by
  let B := omegaMultiplePower a k*c₀
  let M := (isNormal_add_right B).comp
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).comp (isNormal_add_right (ω:O)))
  have eq : (ω:O)*2=ω+ω := by
    rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq,lowerOmegaLimit_range hf]
  have mon (n : ℕ) : B+higherOmegaPower a n<B+a^(ω+ω) := by
    have K := M.strictMono (natCast_lt_omega0 n)
    simpa only [higherOmegaPower,Function.comp_apply] using K
  have low : a<B := (omegaMultiplePower_gt_source ea (by omega : 0<k)).trans_le (scale_multiple_base_le k cp)
  constructor
  · intro reach n
    exact (original_scaled_multiple_plus_lower_omega_range hR kp cp hf fe base n ea ha).mp
      (rowOne_between hR le_rfl (low.le.trans le_self_add) (mon n).le reach)
  · intro all
    have ltA : a<B+a^(ω+ω) := low.trans_le le_self_add
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl ltA (fun _ h=>lim.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xa
    obtain ⟨j,jw,xj⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xa
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jw
    exact rowOne_between hR le_rfl ax xj.le
      ((original_scaled_multiple_plus_lower_omega_range hR kp cp hf fe base n ea ha).mpr (all n))

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_scaled_multiple_plus_lower_limit
