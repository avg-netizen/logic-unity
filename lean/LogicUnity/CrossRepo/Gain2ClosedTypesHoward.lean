import LogicUnity.CrossRepo.Gain2ClosedTypes
import LogicUnity.CrossRepo.HowardThreshold
import LogicUnity.CrossRepo.TransfiniteContexts

/-! The closed types against `howardThreshold` (BHO by Wilken, cited in A-R239)
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CLOSED-TYPES-draft.md`).

The rows side describes reaches only up to `a^a` (`TransfiniteContexts.self_power_iff`:
an epsilon number `a` reaches `a^a` in the first row iff every depth over the scale
below `a` fixes it, i.e. iff `a` is of type `F₀`). That settles the type-0 instance:

* `reach_mem_range_F0`: every epsilon `x` with `Q 1 x (ε_(x+1))` is a point of type `F₀`;
* `howard_mem_range_F0`: `howardThreshold` is a point of type `F₀`.

For the higher types the missing ingredient is exactly the analogue of `self_power_iff`
for `ClosedOver (Fk k)`; `sup_F_le_howard_of` states the reduction. -/
namespace LogicUnity.CrossRepo.Gain2ClosedTypesHoward

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.CrossRepo Gain2ClosedTypes
open scoped Ordinal

private abbrev O := Ordinal.{0}
private theorem hQ : presents (· ≤ 1) true (canon (· ≤ 1) true) := presents_canon _ _

theorem self_power_lt_eps {x : O} (ex : (ω:O)^x = x) : x^x < ε_ (x+1) := by
  have ee : (ω:O)^(ε_ (x+1)) = ε_ (x+1) := omega0_opow_epsilon _
  have xe : x < ε_ (x+1) := (lt_add_one x).trans_le (right_le_veblen _ _)
  have p : IsPrincipal (·*·) (ε_ (x+1)) := by
    have := isPrincipal_mul_omega0_opow_opow (ε_ (x+1))
    rwa [ee,ee] at this
  have e : x^x = (ω:O)^(x*x) := by
    calc x^x = ((ω:O)^x)^x := by rw [ex]
      _ = (ω:O)^(x*x) := (opow_mul _ _ _).symm
  rw [e]
  exact ((isNormal_opow one_lt_omega0).strictMono (p xe xe)).trans_eq ee

/-- **Type 0.** An epsilon number reaching the next epsilon in the first row is of
type `F₀`. -/
theorem reach_mem_range_F0 {x : O} (ex : (ω:O)^x = x)
    (hit : canon (· ≤ 1) true 1 x (ε_ (x+1))) : x ∈ Set.range (Fk 0) := by
  have r : canon (· ≤ 1) true 1 x (x^x) :=
    rowOne_between hQ le_rfl (left_le_opow _ (epsilon_pos ex)) (self_power_lt_eps ex).le hit
  exact (Gain2Calibration.mem_range_F0 x).2
    ⟨ex,(TransfiniteContexts.self_power_iff hQ ex).1 r⟩

theorem howard_mem : howardThreshold ∈ level (canon (· ≤ 1) true) 1 :=
  towerMinimum_sup_least.1

theorem howard_eps : (ω:O)^howardThreshold = howardThreshold := level_epsilon _ howard_mem

/-- **`howardThreshold` is a point of type `F₀`.** -/
theorem howard_mem_range_F0 : howardThreshold ∈ Set.range (Fk 0) :=
  reach_mem_range_F0 howard_eps ((howard_iff_level_one hQ _).2 howard_mem)

/-- **The reduction.** If, for every `k`, reaching the next epsilon in the first row
forces type `F_k`, then all closed types lie below `howardThreshold`. The hypothesis is
proved here for `k = 0` (`reach_mem_range_F0`). -/
theorem sup_F_le_howard_of
    (H : ∀ (k : ℕ) (x : O), (ω:O)^x = x → canon (· ≤ 1) true 1 x (ε_ (x+1)) →
      x ∈ Set.range (Fk k)) :
    (⨆ k : ℕ, Fk k 0) ≤ howardThreshold := by
  apply Ordinal.iSup_le
  intro k
  obtain ⟨b,hb⟩ := H k _ howard_eps ((howard_iff_level_one hQ _).2 howard_mem)
  rw [← hb]
  exact (Fk_normal k).monotone zero_le

end LogicUnity.CrossRepo.Gain2ClosedTypesHoward

#print axioms LogicUnity.CrossRepo.Gain2ClosedTypesHoward.reach_mem_range_F0
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypesHoward.howard_mem_range_F0
#print axioms LogicUnity.CrossRepo.Gain2ClosedTypesHoward.sup_F_le_howard_of
