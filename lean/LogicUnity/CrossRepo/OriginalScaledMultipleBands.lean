import LogicUnity.CrossRepo.RelativeHigherCoefficient
import LogicUnity.CrossRepo.OmegaMultipleScaledFinite

/-! Carrying every finite lower omega band behind a fixed
outer multiple. The outer marker is not absorbed or reidentified. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem scale_multiple_base_le {a c : O} (k : ℕ) (cp : 0<c) :
    omegaMultiplePower a k≤omegaMultiplePower a k*c := by
  simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (omegaMultiplePower a k)

theorem scaled_multiple_poly_finite_tail (hR : presents (·≤1) true R)
    {k N : ℕ} {c₀ : O} (kp : 2≤k) (p : OmegaPolynomial N) (cp : 0<c₀) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max c₀ p.floor<a →
      (R 1 a (omegaMultiplePower a k*c₀+p.eval a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : max c₀ p.floor<a) (d : ℕ) :
    R 1 a (omegaMultiplePower a k*c₀+p.eval a+nestedPower a d) ↔ Sd d f a=a := by
  let C := PowerContext.hole d
  have E (x : O) : C.omegaScaledTop (k:=k) p c₀ x=omegaMultiplePower x k*c₀+p.eval x := by
    simp [C,PowerContext.omegaScaledTop,PowerContext.prefix]
  have eps (v i : O) : (ω : O)^(veblenWith f (0+v) i)=veblenWith f (0+v) i := by
    rw [zero_add]
    obtain rfl|vp := eq_zero_or_pos v
    · rw [veblenWith_zero]; exact feps i
    · have H := veblenWith_veblenWith_of_lt hf.normal vp i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := C.omegaMultipleScaledCarry hR p kp cp d hf
    (Or.inl (show (0:O)=0 from rfl)) (fun _ _ _=>rfl) eps
    (fun {x} ex cx=>by
      rw [E,veblenWith_zero]
      exact base ex ((le_max_left _ _).trans_lt cx))
    ea (by simpa [C,PowerContext.floor] using ca)
  simpa only [E] using H

theorem original_scaled_multiple_poly_tail (hR : presents (·≤1) true R)
    {k N : ℕ} {c₀ : O} (kp : 2≤k) (p : OmegaPolynomial N) (cp : 0<c₀) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max c₀ p.floor<a →
      (R 1 a (omegaMultiplePower a k*c₀+p.eval a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : max c₀ p.floor<a) :
    R 1 a (omegaMultiplePower a k*c₀+p.eval a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  have lo : a≤omegaMultiplePower a k*c₀+p.eval a :=
    ((omegaMultiplePower_gt_source ea (by omega : 0<k)).le.trans
      (scale_multiple_base_le k cp)).trans le_self_add
  exact (higher_omega_tail_boundary_from_finite hR ea lo
    (scaled_multiple_poly_finite_tail hR kp p cp hf feps base ea ca)).trans (omegaCarryRange_iff hf a).symm

noncomputable def scaledMultipleBandTop (k d : ℕ) (c₀ : O) (cs : List O) (a : O) : O :=
  omegaMultiplePower a k*c₀+UpperBand.eval d cs a

theorem scaledMultipleBandTop_snoc (k d : ℕ) (c₀ : O) (cs : List O) (c a : O) :
    scaledMultipleBandTop k d c₀ (cs++[c]) a=scaledMultipleBandTop k (d+1) c₀ cs a+higherOmegaPower a d*c := by
  rw [scaledMultipleBandTop,UpperBand.eval_snoc,←add_assoc,scaledMultipleBandTop]

def HasScaledMultipleBandCarry (R : Rows) (k d : ℕ) (c₀ : O) : Prop :=
  ∀ (cs : List O) {f : O→O}, EpsilonBase f → (∀ i,(ω:O)^f i=f i) →
    (∀ {a : O}, (ω:O)^a=a → max c₀ (UpperBand.floor cs)<a →
      (R 1 a (scaledMultipleBandTop k d c₀ cs a) ↔ a∈Set.range f)) →
    ∀ {a : O}, (ω:O)^a=a → max c₀ (UpperBand.floor cs)<a →
      (R 1 a (scaledMultipleBandTop k d c₀ cs a+higherOmegaPower a d) ↔
        a∈Set.range (finiteOmegaCarry d f))

theorem original_scaled_multiple_band_carry (hR : presents (·≤1) true R)
    {k : ℕ} (kp : 2≤k) {c₀ : O} (cp : 0<c₀) (d : ℕ) : HasScaledMultipleBandCarry R k d c₀ := by
  induction d with
  | zero =>
    intro cs f hf fep base a ea ca
    have H := original_scaled_multiple_poly_tail hR kp (UpperBand.polynomial 0 cs) cp
      hf fep (fun {x} ex fx=>by
        rw [UpperBand.polynomial_floor] at fx
        exact base ex fx) ea (by simpa only [UpperBand.polynomial_floor] using ca)
    simpa only [scaledMultipleBandTop,UpperBand.eval,higherOmegaPower,Nat.cast_zero,add_zero,
      finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf] using H
  | succ d prev =>
    intro cs f hf fep base a ea ca
    let X := scaledMultipleBandTop k (d+1) c₀ cs
    let S := finiteOmegaCarry d
    have hS : DiagonalStep S := finiteOmegaCarry_diagonal d
    have seed : ∀ {x : O}, (ω:O)^x=x → max c₀ (UpperBand.floor cs)<x →
        (R 1 x (X x+higherOmegaPower x d) ↔ x∈Set.range (S f)) := by
      intro x ex fx
      have H := prev (cs++[0]) hf fep (fun {y} ey fy=>by
        rw [scaledMultipleBandTop_snoc,mul_zero,add_zero]
        rw [UpperBand.floor_snoc,max_eq_left zero_le] at fy
        exact base ey fy) ex (by rwa [UpperBand.floor_snoc,max_eq_left zero_le])
      simpa only [scaledMultipleBandTop_snoc,mul_zero,add_zero] using H
    have step : ∀ {c : O}, 0<c → ∀ {g : O→O}, EpsilonBase g → (∀ i,(ω:O)^g i=g i) →
        (∀ {x : O}, (ω:O)^x=x → max (max c₀ (UpperBand.floor cs)) c<x →
          (R 1 x (X x+higherOmegaPower x d*c) ↔ x∈Set.range g)) →
        ∀ {x : O}, (ω:O)^x=x → max (max c₀ (UpperBand.floor cs)) c<x →
          (R 1 x (X x+higherOmegaPower x d*(c+1)) ↔ x∈Set.range (S g)) := by
      intro c _ g hg gep B x ex fx
      have H := prev (cs++[c]) hg gep (fun {y} ey fy=>by
        rw [scaledMultipleBandTop_snoc]
        rw [UpperBand.floor_snoc,←max_assoc] at fy
        exact B ey fy) ex (by rwa [UpperBand.floor_snoc,←max_assoc])
      simpa only [X,scaledMultipleBandTop_snoc,mul_add,mul_one,add_assoc] using H
    have lo {x : O} (ex : (ω:O)^x=x) (_ : max c₀ (UpperBand.floor cs)<x) : x≤X x :=
      ((omegaMultiplePower_gt_source ex (by omega : 0<k)).le.trans
        (scale_multiple_base_le k cp)).trans le_self_add
    have H := relative_higher_coefficient_phase hR d hS hf lo seed step a a ea ca le_rfl
    have N := higherCarryDiag_normal hS hf
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step d] at H
    rw [finiteOmegaCarry,liftOmegaCarry,if_pos hf,mem_range_deriv N]
    refine H.trans ⟨?_,fun fix=>⟨0,fix⟩⟩
    rintro ⟨i,hi⟩
    have le : a≤higherCarryDiag S f a := N.strictMono.le_apply
    exact le_antisymm (((upperStage_normal hS hf a).monotone zero_le).trans_eq hi) le

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_scaled_multiple_band_carry
