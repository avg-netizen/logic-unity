import LogicUnity.CrossRepo.AnchoredDoubleOmegaBoundary
import LogicUnity.CrossRepo.OmegaSuccessorOwnPolynomialTail

/-! The full hierarchy of finite omega-exponent tails above an
untouched outer anchor. Its only seed requirement is the carry
at the first lower omega-power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

def HasAnchoredUpperCarryAbove (R : Rows) (A : O→O) (p : O) (d : ℕ) : Prop :=
  ∀ (cs : List O), ∀ {f : O→O}, EpsilonBase f → (∀ i, (ω : O)^f i=f i) →
    (∀ {a : O}, (ω : O)^a=a → max (UpperBand.floor cs) p<a →
      (R 1 a (A a+UpperBand.eval d cs a) ↔ a∈Set.range f)) →
    ∀ {a : O}, (ω : O)^a=a → max (UpperBand.floor cs) p<a →
      (R 1 a (A a+UpperBand.eval d cs a+higherOmegaPower a d) ↔
        a∈Set.range (finiteOmegaCarry d f))

private theorem one_add_le_next (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem anchored_upper_above_preceding_phase (hR : presents (·≤1) true R)
    {A : O→O} {p : O} (lo : ∀ {a : O}, (ω:O)^a=a → a≤A a)
    {d : ℕ} (prev : HasAnchoredUpperCarryAbove R A p d) (cs : List O)
    {f : O→O} (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max (UpperBand.floor cs) p<a →
      (R 1 a ((A a+UpperBand.eval (d+1) cs a)) ↔ a∈Set.range f)) :
    ∀ u a : O, (ω : O)^a=a → max (UpperBand.floor cs) p<a → u≤a →
      (R 1 a ((A a+UpperBand.eval (d+1) cs a)+higherOmegaPower a d*(1+u)) ↔
        a∈Set.range (upperStages (finiteOmegaCarry d) f u)) := by
  let S := finiteOmegaCarry d
  have hS : DiagonalStep S := finiteOmegaCarry_diagonal d
  have sw (c a : O) : A a+UpperBand.eval d (cs++[c]) a=
      (A a+UpperBand.eval (d+1) cs a)+higherOmegaPower a d*c := by
    rw [UpperBand.eval_snoc,add_assoc]
  have cut (c : O) : max (UpperBand.floor (cs++[c])) p=max (max (UpperBand.floor cs) p) c := by
    simp only [UpperBand.floor_snoc,max_assoc,max_left_comm,max_comm]
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ca ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,upperStages,rangeHierarchy_zero]
      have B := prev (cs++[0]) hf feps
        (fun {x} ex fx=>by
          rw [sw,mul_zero,add_zero]
          rw [cut,max_eq_left zero_le] at fx
          exact base ex fx)
        ea (by rwa [cut,max_eq_left zero_le])
      simpa only [sw,mul_zero,add_zero] using B
    · have qa : q<a := (Order.lt_succ q).trans_le ua
      have cpa : 1+q<a :=
        (one_add_le_next q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qa)
      rw [Order.succ_eq_add_one,←add_assoc,mul_add,mul_one,←add_assoc,upperStages,rangeHierarchy_succ]
      have B := prev (cs++[1+q]) (upperStage_base hS hf q)
        (upperStage_eps hS hf q) (fun {x} ex fx=>by
          rw [cut,max_lt_iff] at fx
          rw [sw]
          exact ih q (Order.lt_succ _) x ex fx.1 ((le_add_self : q≤1+q).trans fx.2.le))
        ea (by rw [cut]; exact max_lt ca cpa)
      simpa only [sw,upperStages] using B
    · rw [upperStage_limit hS hf lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let M := (isNormal_add_right ((A a+UpperBand.eval (d+1) cs a))).comp
        (isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea d)))
      have lb := (lo ea).trans (le_self_add : A a≤A a+UpperBand.eval (d+1) cs a)
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        exact (ih j ju a ea ca (ju.le.trans ua)).mp
          (rowOne_between hR le_rfl (lb.trans le_self_add) (M.monotone J.le) reach)
      · intro stages
        have above : a<(A a+UpperBand.eval (d+1) cs a)+higherOmegaPower a d*u := by
          have := M.strictMono (lim.bot_lt : (0:O)<u)
          change (A a+UpperBand.eval (d+1) cs a)+higherOmegaPower a d*0 <
            (A a+UpperBand.eval (d+1) cs a)+higherOmegaPower a d*u at this
          rw [mul_zero,add_zero] at this
          exact lb.trans_lt this
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea ca (ju.le.trans ua)).mpr (stages j ju))

theorem anchored_upper_band_carry_above (hR : presents (·≤1) true R)
    {A : O→O} {p : O} (lo : ∀ {a : O}, (ω:O)^a=a → a≤A a)
    (seed : HasAnchoredUpperCarryAbove R A p 0) (d : ℕ) : HasAnchoredUpperCarryAbove R A p d := by
  induction d with
  | zero => exact seed
  | succ d prev =>
    intro cs f hf fep base a ea ca
    let S := finiteOmegaCarry d
    have hS : DiagonalStep S := finiteOmegaCarry_diagonal d
    have N := higherCarryDiag_normal hS hf
    have H := anchored_upper_above_preceding_phase hR lo prev cs hf fep base a a ea ca le_rfl
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step d] at H
    rw [finiteOmegaCarry,liftOmegaCarry,if_pos hf,mem_range_deriv N]
    refine H.trans ⟨?_,fun fix=>⟨0,fix⟩⟩
    rintro ⟨i,hi⟩
    have lo : a≤higherCarryDiag S f a := N.strictMono.le_apply
    exact le_antisymm (((upperStage_normal hS hf a).monotone zero_le).trans_eq hi) lo

theorem own_multiple_successor_upper_band_carry (hR : presents (·≤1) true R)
    {k j : ℕ} (kp : 2≤k) (jp : 0<j) {c : O} (cp : 0<c) (d : ℕ) :
    HasAnchoredUpperCarryAbove R (fun a=>multipleSuccessorPower a k j+omegaMultiplePower a k*c) c d := by
  apply anchored_upper_band_carry_above hR
    (fun ea=>(epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans le_self_add) _ d
  intro cs f hf fe base a ea ca
  let p := UpperBand.polynomial 0 cs
  have F : p.floor=UpperBand.floor cs := UpperBand.polynomial_floor _ _
  have H := original_ownMultipleSuccessor_poly_tail hR kp jp p cp hf fe
    (fun {b} eb cb=>base eb (by rwa [←F])) ea (by rwa [F])
  simpa only [p,UpperBand.eval,higherOmegaPower,Nat.cast_zero,add_zero,finiteOmegaCarry,
    omegaCarryStep_of_epsilonBase hf] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.own_multiple_successor_upper_band_carry
