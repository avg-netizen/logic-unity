import LogicUnity.CrossRepo.RelativeHigherCoefficient
import LogicUnity.CrossRepo.OmegaMultiplePolynomialTail

/-! Carrying every finite lower omega band behind a fixed
outer multiple. The outer marker is not absorbed or reidentified. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def multipleBandTop (k d : ℕ) (cs : List O) (a : O) : O :=
  omegaMultiplePower a k+UpperBand.eval d cs a

theorem multipleBandTop_snoc (k d : ℕ) (cs : List O) (c a : O) :
    multipleBandTop k d (cs++[c]) a=multipleBandTop k (d+1) cs a+higherOmegaPower a d*c := by
  rw [multipleBandTop,UpperBand.eval_snoc,←add_assoc,multipleBandTop]

def HasMultipleBandCarry (R : Rows) (k d : ℕ) : Prop :=
  ∀ (cs : List O) {f : O→O}, EpsilonBase f → (∀ i,(ω:O)^f i=f i) →
    (∀ {a : O}, (ω:O)^a=a → UpperBand.floor cs<a →
      (R 1 a (multipleBandTop k d cs a) ↔ a∈Set.range f)) →
    ∀ {a : O}, (ω:O)^a=a → UpperBand.floor cs<a →
      (R 1 a (multipleBandTop k d cs a+higherOmegaPower a d) ↔
        a∈Set.range (finiteOmegaCarry d f))

theorem original_multiple_band_carry (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 2≤k) (d : ℕ) : HasMultipleBandCarry R k d := by
  induction d with
  | zero =>
    intro cs f hf fep base a ea ca
    have H := original_omegaMultiple_poly_tail hR kp (UpperBand.polynomial 0 cs)
      hf fep (fun {x} ex fx=>by
        rw [UpperBand.polynomial_floor] at fx
        exact base ex fx) ea (by simpa only [UpperBand.polynomial_floor] using ca)
    simpa only [multipleBandTop,UpperBand.eval,higherOmegaPower,Nat.cast_zero,add_zero,
      finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf] using H
  | succ d prev =>
    intro cs f hf fep base a ea ca
    let X := multipleBandTop k (d+1) cs
    let S := finiteOmegaCarry d
    have hS : DiagonalStep S := finiteOmegaCarry_diagonal d
    have seed : ∀ {x : O}, (ω:O)^x=x → UpperBand.floor cs<x →
        (R 1 x (X x+higherOmegaPower x d) ↔ x∈Set.range (S f)) := by
      intro x ex fx
      have H := prev (cs++[0]) hf fep (fun {y} ey fy=>by
        rw [multipleBandTop_snoc,mul_zero,add_zero]
        rw [UpperBand.floor_snoc,max_eq_left zero_le] at fy
        exact base ey fy) ex (by rwa [UpperBand.floor_snoc,max_eq_left zero_le])
      simpa only [multipleBandTop_snoc,mul_zero,add_zero] using H
    have step : ∀ {c : O}, 0<c → ∀ {g : O→O}, EpsilonBase g → (∀ i,(ω:O)^g i=g i) →
        (∀ {x : O}, (ω:O)^x=x → max (UpperBand.floor cs) c<x →
          (R 1 x (X x+higherOmegaPower x d*c) ↔ x∈Set.range g)) →
        ∀ {x : O}, (ω:O)^x=x → max (UpperBand.floor cs) c<x →
          (R 1 x (X x+higherOmegaPower x d*(c+1)) ↔ x∈Set.range (S g)) := by
      intro c _ g hg gep B x ex fx
      have H := prev (cs++[c]) hg gep (fun {y} ey fy=>by
        rw [multipleBandTop_snoc]
        rw [UpperBand.floor_snoc] at fy
        exact B ey fy) ex (by rwa [UpperBand.floor_snoc])
      simpa only [X,multipleBandTop_snoc,mul_add,mul_one,add_assoc] using H
    have lo {x : O} (ex : (ω:O)^x=x) (_ : UpperBand.floor cs<x) : x≤X x :=
      (omegaMultiplePower_gt_source ex (by omega : 0<k)).le.trans le_self_add
    have H := relative_higher_coefficient_phase hR d hS hf lo seed step a a ea ca le_rfl
    have N := higherCarryDiag_normal hS hf
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step d] at H
    rw [finiteOmegaCarry,liftOmegaCarry,if_pos hf,mem_range_deriv N]
    refine H.trans ⟨?_,fun fix=>⟨0,fix⟩⟩
    rintro ⟨i,hi⟩
    have le : a≤higherCarryDiag S f a := N.strictMono.le_apply
    exact le_antisymm (((upperStage_normal hS hf a).monotone zero_le).trans_eq hi) le

theorem original_omega_times_two_plus_first_successor (hR : presents (·≤1) true R)
    {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*2)+a^(ω+1)) ↔ a∈Set.range (finiteOmegaCarry 1 omegaTimesTwoRange) := by
  have H := original_multiple_band_carry hR (k:=2) (by decide) 1 []
    (omegaTimesTwoRange_base hR) (omegaTimesTwoRange_epsilon hR)
    (fun {x} ex _=>by simpa only [multipleBandTop,UpperBand.eval_nil,add_zero,omegaMultiplePower,Nat.cast_two] using
      original_omega_times_two_iff hR ex)
    ea (epsilon_pos ea)
  simpa only [multipleBandTop,UpperBand.eval_nil,add_zero,higherOmegaPower,Nat.cast_one,omegaMultiplePower,Nat.cast_two] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_multiple_band_carry
#print axioms LogicUnity.CrossRepo.original_omega_times_two_plus_first_successor
