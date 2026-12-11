import LogicUnity.CrossRepo.OriginalFiniteOmegaCarries

/-! Exact normalized ranges for each finite successor of the original
omega exponent, with the common range at their first limit. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

private noncomputable def pureStages (d : ℕ) (f : O→O) (u : O) : O→O :=
  rangeHierarchy (finiteOmegaCarry d) f u

private noncomputable def pureDiag (d : ℕ) (f : O→O) (u : O) : O := pureStages d f u 0

private theorem pureStage_normal (d : ℕ) {f : O→O} (hf : EpsilonBase f) (u : O) :
    IsNormal (pureStages d f u) :=
  (rangeHierarchy_stages (finiteOmegaCarry_diagonal d) hf.normal hf.positive u).1

private theorem pureStage_eps (d : ℕ) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω : O)^f i=f i) (u i : O) :
    (ω : O)^(pureStages d f u i)=pureStages d f u i := by
  rcases eq_zero_or_pos u with rfl|up
  · rw [pureStages,rangeHierarchy_zero]; exact fe i
  · have A := (rangeHierarchy_stages (finiteOmegaCarry_diagonal d) hf.normal hf.positive u).2.2 0 up i
    rw [rangeHierarchy_zero] at A
    exact hf.epsilon _ A

private theorem pureStage_base (d : ℕ) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω : O)^f i=f i) (u : O) : EpsilonBase (pureStages d f u) :=
  ⟨pureStage_normal d hf u,epsilon_pos (pureStage_eps d hf fe u 0),
    fun a e=>e ▸ pureStage_eps d hf fe u a⟩

private theorem pureDiag_normal (d : ℕ) {f : O→O} (hf : EpsilonBase f) : IsNormal (pureDiag d f) :=
  rangeHierarchy_diag_normal (finiteOmegaCarry_diagonal d) hf.normal hf.positive

private theorem pureStage_limit (d : ℕ) {f : O→O} (hf : EpsilonBase f) {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (pureStages d f u) ↔ ∀ j<u,a∈Set.range (pureStages d f j) := by
  have unbd : ¬BddAbove {z | ∀ j<u,z∈Set.range (pureStages d f j)} := by
    rintro ⟨b,hb⟩
    let y := pureStages d f u (Order.succ b)
    have lo : Order.succ b≤y := (pureStage_normal d hf u).strictMono.le_apply
    have mem : y∈{z | ∀ j<u,z∈Set.range (pureStages d f j)} := fun j hj=>
      ⟨y,(rangeHierarchy_stages (finiteOmegaCarry_diagonal d) hf.normal hf.positive u).2.2
        j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (lo.trans (hb mem))
  rw [pureStages,rangeHierarchy_limit _ _ lim]
  change a∈Set.range (enumOrd {z | ∀ j<u,z∈Set.range (pureStages d f j)}) ↔ _
  rw [range_enumOrd unbd]
  rfl

private theorem one_add_le_next (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

private theorem pure_coefficient_phase (hR : presents (·≤1) true R)
    {d : ℕ} (dp : d≠0) {f : O→O} (hf : EpsilonBase f)
    (fe : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → (R 1 a (higherOmegaPower a d) ↔ a∈Set.range f)) :
    ∀ u a : O, (ω : O)^a=a → u≤a →
      (R 1 a (higherOmegaPower a d*(1+u)) ↔ a∈Set.range (pureStages d f u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,pureStages,rangeHierarchy_zero]
      exact base ea
    · have qa : q<a := (Order.lt_succ q).trans_le ua
      have ca : 1+q<a := (one_add_le_next q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qa)
      have b : 0<1+q := zero_lt_one.trans_le le_self_add
      have H := original_upper_band_carry hR d (b:=1+q) [] b
        (by simpa only [List.length_nil,Nat.add_zero] using dp)
        (pureStage_base d hf fe q) (pureStage_eps d hf fe q)
        (fun {x} ex cx=>by
          simp only [UpperBand.eval_cons,UpperBand.eval_nil,List.length_nil,Nat.add_zero,add_zero]
          exact ih q (Order.lt_succ _) x ex ((le_add_self : q≤1+q).trans
            ((show (1+q:O)≤UpperBand.floor [1+q] from le_max_left _ _).trans cx.le)))
        ea (by simpa only [UpperBand.floor,max_eq_left zero_le] using ca)
      rw [Order.succ_eq_add_one,←add_assoc,mul_add,mul_one,pureStages,rangeHierarchy_succ]
      simpa only [UpperBand.eval_cons,UpperBand.eval_nil,List.length_nil,Nat.add_zero,add_zero,pureStages] using H
    · rw [pureStage_limit d hf lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let M := isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea d))
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        have lo : a≤higherOmegaPower a d*(1+j) := (epsilon_lt_higherOmegaPower ea d).le.trans
          (by simpa only [mul_one] using M.monotone (show (1:O)≤1+j from le_self_add))
        exact (ih j ju a ea (ju.le.trans ua)).mp (rowOne_between hR le_rfl lo (M.monotone J.le) reach)
      · intro stages
        have above : a<higherOmegaPower a d*u := (epsilon_lt_higherOmegaPower ea d).trans_le
          (by simpa only [mul_one] using M.monotone (Ordinal.one_lt_of_isSuccLimit lim).le)
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea (ju.le.trans ua)).mpr (stages j ju))

/-- At index n this enumerates the sources reflecting at a^(ω+n+1). -/
noncomputable def finiteOmegaPowerRange : ℕ→O→O
  | 0=>omegaSuccessorPowerRange
  | n+1=>deriv (pureDiag (n+1) (finiteOmegaPowerRange n))

theorem finiteOmegaPowerRange_one_eq :
    finiteOmegaPowerRange 1=deriv omegaSecondSuccessorDiagonal := by
  change deriv (pureDiag 1 omegaSuccessorPowerRange)=deriv omegaSecondSuccessorDiagonal
  congr 1
  funext u
  simp only [pureDiag,pureStages,omegaSecondSuccessorDiagonal,omegaSuccessorCoefficientRange,finiteOmegaCarry_one]

theorem finiteOmegaPowerRange_eps (hR : presents (·≤1) true R) (n : ℕ) :
    ∀ i, (ω : O)^(finiteOmegaPowerRange n i)=finiteOmegaPowerRange n i := by
  induction n with
  | zero => exact omegaSuccessorPowerRange_epsilon hR
  | succ n ih =>
    let f := finiteOmegaPowerRange n
    have hf : EpsilonBase f := by
      refine ⟨?_,epsilon_pos (ih 0),fun a e=>e ▸ ih a⟩
      cases n <;> exact isNormal_deriv _
    intro i
    let a := deriv (pureDiag (n+1) f) i
    have E : pureDiag (n+1) f a=a := deriv_fp (pureDiag_normal (n+1) hf) i
    have W := pureStage_eps (n+1) hf ih a 0
    change (ω:O)^(pureDiag (n+1) f a)=pureDiag (n+1) f a at W
    rwa [E] at W

theorem finiteOmegaPowerRange_base (hR : presents (·≤1) true R) (n : ℕ) :
    EpsilonBase (finiteOmegaPowerRange n) := by
  have ep := finiteOmegaPowerRange_eps hR n
  refine ⟨?_,epsilon_pos (ep 0),fun a e=>e ▸ ep a⟩
  cases n <;> exact isNormal_deriv _

theorem original_finite_omega_power_range (hR : presents (·≤1) true R) (n : ℕ) :
    ∀ {a : O}, (ω : O)^a=a →
      (R 1 a (higherOmegaPower a (n+1)) ↔ a∈Set.range (finiteOmegaPowerRange n)) := by
  induction n with
  | zero =>
    intro a ea
    change R 1 a (higherOmegaPower a 1) ↔ a∈Set.range omegaSuccessorPowerRange
    rw [higherOmegaPower,Nat.cast_one,omegaSuccessorPowerRange,mem_range_deriv (omegaCoefficientDiagonal_normal hR)]
    exact original_omega_successor_power_iff hR ea
  | succ n ih =>
    intro a ea
    let f := finiteOmegaPowerRange n
    have hf := finiteOmegaPowerRange_base hR n
    have N := pureDiag_normal (n+1) hf
    have H := pure_coefficient_phase hR (by omega : n+1≠0) hf
      (finiteOmegaPowerRange_eps hR n) ih a a ea le_rfl
    rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←higherOmegaPower_step (n+1)] at H
    change R 1 a (higherOmegaPower a (n+1+1)) ↔ a∈Set.range (deriv (pureDiag (n+1) f))
    rw [mem_range_deriv N]
    refine H.trans ⟨?_,fun fix=>⟨0,fix⟩⟩
    rintro ⟨i,hi⟩
    have lo : a≤pureDiag (n+1) f a := N.strictMono.le_apply
    exact le_antisymm (((pureStage_normal (n+1) hf a).monotone zero_le).trans_eq hi) lo

theorem finiteOmegaPowerRange_next_fixes (hR : presents (·≤1) true R) (n : ℕ) (i : O) :
    finiteOmegaPowerRange n (finiteOmegaPowerRange (n+1) i)=finiteOmegaPowerRange (n+1) i := by
  let f := finiteOmegaPowerRange n
  let a := finiteOmegaPowerRange (n+1) i
  have hf := finiteOmegaPowerRange_base hR n
  have fp : pureDiag (n+1) f a=a := deriv_fp (pureDiag_normal (n+1) hf) i
  have ap := epsilon_pos (finiteOmegaPowerRange_eps hR (n+1) i)
  have H := (rangeHierarchy_stages (finiteOmegaCarry_diagonal (n+1)) hf.normal hf.positive a).2.2 0 ap 0
  rw [rangeHierarchy_zero] at H
  change f (pureDiag (n+1) f a)=pureDiag (n+1) f a at H
  rw [fp] at H
  exact H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_finite_omega_power_range
