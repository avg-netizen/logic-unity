import LogicUnity.CrossRepo.UpperBandPolynomial
import LogicUnity.CrossRepo.HigherOmegaCarryHierarchy

/-! The arbitrary finite-level geometric carry under a calibrated
higher-band polynomial. The top band has positive exponent offset;
the bare omega-power seed is handled separately. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

def HasUpperCarry (R : Rows) (d : ℕ) : Prop :=
  ∀ {b : O} (cs : List O), 0<b → d+cs.length≠0 →
    ∀ {f : O→O}, EpsilonBase f → (∀ i, (ω : O)^f i=f i) →
    (∀ {a : O}, (ω : O)^a=a → UpperBand.floor (b::cs)<a →
      (R 1 a (UpperBand.eval d (b::cs) a) ↔ a∈Set.range f)) →
    ∀ {a : O}, (ω : O)^a=a → UpperBand.floor (b::cs)<a →
      (R 1 a (UpperBand.eval d (b::cs) a+higherOmegaPower a d) ↔ a∈Set.range (finiteOmegaCarry d f))

private theorem upperCarry_zero (hR : presents (·≤1) true R) : HasUpperCarry R 0 := by
  intro b cs bp top f hf fep base a ea ca
  have H := original_polynomial_omega_tail hR top (UpperBand.polynomial 0 cs) bp hf fep
    (fun {x} ex xb=>by
      rw [UpperBand.polynomial_floor] at xb
      exact (UpperBand.eval_cons 0 b cs x ▸ base ex xb))
    ea (by simpa only [UpperBand.floor,UpperBand.polynomial_floor] using ca)
  rw [UpperBand.eval_cons,show higherOmegaPower a 0=a^ω by simp [higherOmegaPower]]
  simpa only [UpperBand.eval,finiteOmegaCarry,omegaCarryStep_of_epsilonBase hf] using H

private noncomputable def upperStages (S : (O→O)→O→O) (f : O→O) (u : O) : O→O :=
  rangeHierarchy S (S f) u

private theorem upperStage_normal {S : (O→O)→O→O} (hS : DiagonalStep S)
    {f : O→O} (hf : EpsilonBase f) (u : O) : IsNormal (upperStages S f u) :=
  (rangeHierarchy_stages hS (epsilonBase_step hS hf).normal (epsilonBase_step hS hf).positive u).1

private theorem upperStage_eps {S : (O→O)→O→O} (hS : DiagonalStep S)
    {f : O→O} (hf : EpsilonBase f) (u i : O) : (ω : O)^(upperStages S f u i)=upperStages S f u i := by
  obtain rfl|up := eq_zero_or_pos u
  · rw [upperStages,rangeHierarchy_zero]
    exact hf.epsilon _ (hS.2 hf.normal hf.positive i)
  · have HB := epsilonBase_step hS hf
    have E := (rangeHierarchy_stages hS HB.normal HB.positive u).2.2 0 up i
    rw [rangeHierarchy_zero] at E
    exact HB.epsilon _ E

private theorem upperStage_base {S : (O→O)→O→O} (hS : DiagonalStep S)
    {f : O→O} (hf : EpsilonBase f) (u : O) : EpsilonBase (upperStages S f u) :=
  ⟨upperStage_normal hS hf u,epsilon_pos (upperStage_eps hS hf u 0),
    fun a e=>e ▸ upperStage_eps hS hf u a⟩

private theorem upperStage_limit {S : (O→O)→O→O} (hS : DiagonalStep S)
    {f : O→O} (hf : EpsilonBase f) {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (upperStages S f u) ↔ ∀ j<u, a∈Set.range (upperStages S f j) := by
  have NB := epsilonBase_step hS hf
  have unbd : ¬BddAbove {z | ∀ j<u,z∈Set.range (upperStages S f j)} := by
    rintro ⟨b,hb⟩
    let y := upperStages S f u (Order.succ b)
    have lo : Order.succ b≤y := (upperStage_normal hS hf u).strictMono.le_apply
    have mem : y∈{z | ∀ j<u,z∈Set.range (upperStages S f j)} := fun j hj=>
      ⟨y,(rangeHierarchy_stages hS NB.normal NB.positive u).2.2 j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (lo.trans (hb mem))
  rw [upperStages,rangeHierarchy_limit _ _ lim]
  change a∈Set.range (enumOrd {z | ∀ j<u,z∈Set.range (upperStages S f j)}) ↔ _
  rw [range_enumOrd unbd]
  rfl

private theorem one_add_le_next (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem upper_preceding_phase (hR : presents (·≤1) true R)
    {d : ℕ} (prev : HasUpperCarry R d) {b : O} (cs : List O) (bp : 0<b)
    {f : O→O} (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → UpperBand.floor (b::cs)<a →
      (R 1 a (UpperBand.eval (d+1) (b::cs) a) ↔ a∈Set.range f)) :
    ∀ u a : O, (ω : O)^a=a → UpperBand.floor (b::cs)<a → u≤a →
      (R 1 a (UpperBand.eval (d+1) (b::cs) a+higherOmegaPower a d*(1+u)) ↔
        a∈Set.range (upperStages (finiteOmegaCarry d) f u)) := by
  let S := finiteOmegaCarry d
  have hS : DiagonalStep S := finiteOmegaCarry_diagonal d
  have high (c : O) : d+(cs++[c]).length≠0 := by simp
  have sw (c a : O) : UpperBand.eval d (b::(cs++[c])) a=
      UpperBand.eval (d+1) (b::cs) a+higherOmegaPower a d*c := by
    rw [←List.cons_append,UpperBand.eval_snoc]
  have cut (c : O) : UpperBand.floor (b::(cs++[c]))=max (UpperBand.floor (b::cs)) c := by
    rw [←List.cons_append,UpperBand.floor_snoc]
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ca ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,upperStages,rangeHierarchy_zero]
      have B := prev (cs++[0]) bp (high 0) hf feps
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
      have B := prev (cs++[1+q]) bp (high _) (upperStage_base hS hf q)
        (upperStage_eps hS hf q) (fun {x} ex fx=>by
          rw [cut,max_lt_iff] at fx
          rw [sw]
          exact ih q (Order.lt_succ _) x ex fx.1 ((le_add_self : q≤1+q).trans fx.2.le))
        ea (by rw [cut]; exact max_lt ca cpa)
      simpa only [sw,upperStages] using B
    · rw [upperStage_limit hS hf lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let M := (isNormal_add_right (UpperBand.eval (d+1) (b::cs) a)).comp
        (isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea d)))
      have lb := UpperBand.source_le_eval (j:=d+1) ea bp cs
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        exact (ih j ju a ea ca (ju.le.trans ua)).mp
          (rowOne_between hR le_rfl (lb.trans le_self_add) (M.monotone J.le) reach)
      · intro stages
        have above : a<UpperBand.eval (d+1) (b::cs) a+higherOmegaPower a d*u := by
          have := M.strictMono (lim.bot_lt : (0:O)<u)
          change UpperBand.eval (d+1) (b::cs) a+higherOmegaPower a d*0 <
            UpperBand.eval (d+1) (b::cs) a+higherOmegaPower a d*u at this
          rw [mul_zero,add_zero] at this
          exact lb.trans_lt this
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea ca (ju.le.trans ua)).mpr (stages j ju))

theorem original_upper_band_carry (hR : presents (·≤1) true R) (d : ℕ) : HasUpperCarry R d := by
  induction d with
  | zero => exact upperCarry_zero hR
  | succ d prev =>
    intro b cs bp _ f hf fep base a ea ca
    let S := finiteOmegaCarry d
    have hS : DiagonalStep S := finiteOmegaCarry_diagonal d
    have N := higherCarryDiag_normal hS hf
    have H := upper_preceding_phase hR prev cs bp hf fep base a a ea ca le_rfl
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step d] at H
    rw [finiteOmegaCarry,liftOmegaCarry,if_pos hf,mem_range_deriv N]
    refine H.trans ⟨?_,fun fix=>⟨0,fix⟩⟩
    rintro ⟨i,hi⟩
    have lo : a≤higherCarryDiag S f a := N.strictMono.le_apply
    exact le_antisymm (((upperStage_normal hS hf a).monotone zero_le).trans_eq hi) lo

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_upper_band_carry
