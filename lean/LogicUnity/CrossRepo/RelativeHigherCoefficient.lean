import LogicUnity.CrossRepo.OriginalFiniteOmegaCarries

/-! A reusable coefficient-interval theorem: once a protected
prefix has exact successor carries in a band, no further
copy argument is needed for the ordinal limit clauses. -/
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

theorem relative_higher_coefficient_phase (hR : presents (·≤1) true R)
    (d : ℕ) {S : (O→O)→O→O} (hS : DiagonalStep S)
    {X : O→O} {floor : O} {f : O→O} (hf : EpsilonBase f)
    (lb : ∀ {a : O}, (ω:O)^a=a → floor<a → a≤X a)
    (seed : ∀ {a : O}, (ω:O)^a=a → floor<a →
      (R 1 a (X a+higherOmegaPower a d) ↔ a∈Set.range (S f)))
    (step : ∀ {c : O}, 0<c → ∀ {g : O→O}, EpsilonBase g → (∀ i,(ω:O)^g i=g i) →
      (∀ {a : O}, (ω:O)^a=a → max floor c<a →
        (R 1 a (X a+higherOmegaPower a d*c) ↔ a∈Set.range g)) →
      ∀ {a : O}, (ω:O)^a=a → max floor c<a →
        (R 1 a (X a+higherOmegaPower a d*(c+1)) ↔ a∈Set.range (S g))) :
    ∀ u a : O, (ω:O)^a=a → floor<a → u≤a →
      (R 1 a (X a+higherOmegaPower a d*(1+u)) ↔ a∈Set.range (upperStages S f u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea fa ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,upperStages,rangeHierarchy_zero]
      exact seed ea fa
    · have qa : q<a := (Order.lt_succ q).trans_le ua
      have cp : (0:O)<1+q := zero_lt_one.trans_le le_self_add
      have ca : 1+q<a := (one_add_le_next q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qa)
      rw [Order.succ_eq_add_one,←add_assoc,upperStages,rangeHierarchy_succ]
      exact step cp (upperStage_base hS hf q) (upperStage_eps hS hf q)
        (fun {x} ex fx=>by
          rw [max_lt_iff] at fx
          exact ih q (Order.lt_succ _) x ex fx.1 ((le_add_self : q≤1+q).trans fx.2.le))
        ea (max_lt fa ca)
    · rw [upperStage_limit hS hf lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let M := (isNormal_add_right (X a)).comp
        (isNormal_mul_right ((epsilon_pos ea).trans (epsilon_lt_higherOmegaPower ea d)))
      have low := lb ea fa
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        exact (ih j ju a ea fa (ju.le.trans ua)).mp
          (rowOne_between hR le_rfl (low.trans le_self_add) (M.monotone J.le) reach)
      · intro stages
        have above : a<X a+higherOmegaPower a d*u := by
          have K := M.strictMono (lim.bot_lt : (0:O)<u)
          change X a+higherOmegaPower a d*0<X a+higherOmegaPower a d*u at K
          rw [mul_zero,add_zero] at K
          exact low.trans_lt K
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea fa (ju.le.trans ua)).mpr (stages j ju))

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.relative_higher_coefficient_phase
