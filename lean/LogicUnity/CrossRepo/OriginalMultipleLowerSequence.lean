import LogicUnity.CrossRepo.OriginalMultipleRelativeCarries
import LogicUnity.CrossRepo.OriginalOmegaSuccessorSequence

/-! Exact lower-power sequence after any calibrated finite omega
multiple. The original outer prefix stays visible at every cut. -/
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

private theorem multiple_lower_coefficient_phase (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 2≤k) (d : ℕ) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → (R 1 a (omegaMultiplePower a k+higherOmegaPower a d) ↔ a∈Set.range f)) :
    ∀ u a : O, (ω : O)^a=a → u≤a →
      (R 1 a (omegaMultiplePower a k+higherOmegaPower a d*(1+u)) ↔ a∈Set.range (pureStages d f u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,pureStages,rangeHierarchy_zero]
      exact base ea
    · have qa : q<a := (Order.lt_succ q).trans_le ua
      have ca : 1+q<a := (one_add_le_next q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qa)
      have H := original_multiple_band_carry hR kp d [1+q]
        (pureStage_base d hf fe q) (pureStage_eps d hf fe q)
        (fun {x} ex cx=>by
          simp only [multipleBandTop,UpperBand.eval_cons,UpperBand.eval_nil,List.length_nil,Nat.add_zero,add_zero]
          exact ih q (Order.lt_succ _) x ex ((le_add_self : q≤1+q).trans
            ((show (1+q:O)≤UpperBand.floor [1+q] from le_max_left _ _).trans cx.le)))
        ea (by simpa only [UpperBand.floor,max_eq_left zero_le] using ca)
      rw [Order.succ_eq_add_one,←add_assoc,mul_add,mul_one,←add_assoc,pureStages,rangeHierarchy_succ]
      simpa only [multipleBandTop,UpperBand.eval_cons,UpperBand.eval_nil,List.length_nil,Nat.add_zero,
        add_zero,pureStages,add_assoc] using H
    · rw [pureStage_limit d hf lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let M := (isNormal_add_right (omegaMultiplePower a k)).comp
        (isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea d)))
      have lb := (omegaMultiplePower_gt_source ea (by omega : 0<k)).le
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        have lo : a≤omegaMultiplePower a k+higherOmegaPower a d*(1+j) := lb.trans le_self_add
        exact (ih j ju a ea (ju.le.trans ua)).mp (rowOne_between hR le_rfl lo (M.monotone J.le) reach)
      · intro stages
        have above : a<omegaMultiplePower a k+higherOmegaPower a d*u := by
          have K := M.strictMono (lim.bot_lt : (0:O)<u)
          change omegaMultiplePower a k+higherOmegaPower a d*0<
            omegaMultiplePower a k+higherOmegaPower a d*u at K
          rw [mul_zero,add_zero] at K
          exact lb.trans_lt K
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea (ju.le.trans ua)).mpr (stages j ju))

noncomputable def lowerOmegaPowerRange (f : O→O) : ℕ→O→O
  | 0=>finiteOmegaCarry 0 f
  | n+1=>deriv (pureDiag n (lowerOmegaPowerRange f n))

theorem lowerOmegaPowerRange_eps {f : O→O} (hf : EpsilonBase f) (n : ℕ) :
    ∀ i, (ω:O)^(lowerOmegaPowerRange f n i)=lowerOmegaPowerRange f n i := by
  induction n with
  | zero =>
    intro i
    change (ω:O)^(finiteOmegaCarry 0 f i)=finiteOmegaCarry 0 f i
    exact hf.epsilon _ ((finiteOmegaCarry_diagonal 0).2 hf.normal hf.positive i)
  | succ n ih =>
    let g := lowerOmegaPowerRange f n
    have hg : EpsilonBase g := by
      refine ⟨?_,epsilon_pos (ih 0),fun a e=>e ▸ ih a⟩
      cases n with
      | zero => exact (finiteOmegaCarry_diagonal 0).1 hf.normal hf.positive
      | succ n => exact isNormal_deriv _
    intro i
    let a := deriv (pureDiag n g) i
    have e : pureDiag n g a=a := deriv_fp (pureDiag_normal n hg) i
    have W := pureStage_eps n hg ih a 0
    change (ω:O)^(pureDiag n g a)=pureDiag n g a at W
    rwa [e] at W

theorem lowerOmegaPowerRange_base {f : O→O} (hf : EpsilonBase f) (n : ℕ) :
    EpsilonBase (lowerOmegaPowerRange f n) := by
  have ep := lowerOmegaPowerRange_eps hf n
  refine ⟨?_,epsilon_pos (ep 0),fun a e=>e ▸ ep a⟩
  cases n with
  | zero => exact (finiteOmegaCarry_diagonal 0).1 hf.normal hf.positive
  | succ n => exact isNormal_deriv _

theorem original_multiple_plus_lower_omega_range (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 2≤k) {f : O→O} (hf : EpsilonBase f) (fe : ∀ i,(ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → (R 1 a (omegaMultiplePower a k) ↔ a∈Set.range f))
    (n : ℕ) : ∀ {a : O}, (ω:O)^a=a →
    (R 1 a (omegaMultiplePower a k+higherOmegaPower a n) ↔ a∈Set.range (lowerOmegaPowerRange f n)) := by
  induction n with
  | zero =>
    intro a ea
    have H := original_multiple_plus_omega_tail hR (k:=k) (by omega) hf fe base ea
    simpa only [lowerOmegaPowerRange,finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf,
      higherOmegaPower,Nat.cast_zero,add_zero] using H
  | succ n ih =>
    intro a ea
    let g := lowerOmegaPowerRange f n
    have hg := lowerOmegaPowerRange_base hf n
    have N := pureDiag_normal n hg
    have H := multiple_lower_coefficient_phase hR kp n hg
      (lowerOmegaPowerRange_eps hf n) ih a a ea le_rfl
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step n] at H
    change R 1 a (omegaMultiplePower a k+higherOmegaPower a (n+1)) ↔ a∈Set.range (deriv (pureDiag n g))
    rw [mem_range_deriv N]
    refine H.trans ⟨?_,fun fx=>⟨0,fx⟩⟩
    rintro ⟨i,hi⟩
    have lo : a≤pureDiag n g a := N.strictMono.le_apply
    exact le_antisymm (((pureStage_normal n hg a).monotone zero_le).trans_eq hi) lo

theorem lowerOmegaPowerRange_next_fixes {f : O→O} (hf : EpsilonBase f) (n : ℕ) (i : O) :
    lowerOmegaPowerRange f n (lowerOmegaPowerRange f (n+1) i)=lowerOmegaPowerRange f (n+1) i := by
  let g := lowerOmegaPowerRange f n
  let a := lowerOmegaPowerRange f (n+1) i
  have hg := lowerOmegaPowerRange_base hf n
  have fp : pureDiag n g a=a := deriv_fp (pureDiag_normal n hg) i
  have ap := epsilon_pos (lowerOmegaPowerRange_eps hf (n+1) i)
  have H := (rangeHierarchy_stages (finiteOmegaCarry_diagonal n) hg.normal hg.positive a).2.2 0 ap 0
  rw [rangeHierarchy_zero] at H
  change g (pureDiag n g a)=pureDiag n g a at H
  rw [fp] at H
  exact H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_multiple_plus_lower_omega_range
