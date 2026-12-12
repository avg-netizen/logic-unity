import LogicUnity.CrossRepo.WideNativeHeadReduction
import LogicUnity.CrossRepo.RawCallOrder

/-! The uniform raw head condition is too strong. Stability
only checks completion of suitable rows. An unordered even
row can survive it and produce an unpaid self-loop. This
is NOT an example of a genuine basic Laver pattern. -/
namespace LogicUnity.CrossRepo.WideRawHeadObstruction

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeEmptyDescent
open LogicUnity.CrossRepo.WideNativeHeadReduction WideFirstHistory WideWarmExit
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves RawNumericLeaves

def bad : Row×ℕ := ([3,3,3,4,3,3],2)
def pad : Row×ℕ := ([1,2,3,4],1)
def before : Pat := base++[bad,pad,bad,nodeRow 5 6]

theorem before_stable : Stable before := by
  intro D r hr fit
  simp only [before,base,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with (rfl|rfl)|rfl|rfl|rfl|rfl <;> simp [suitable,bad,pad,nodeRow] at fit

def fake (n : ℕ) : Carrier n where
  before := before
  s := 0
  t := 1
  p := 3
  u := 5
  v := 6
  port := 7
  word := []
  s_t := by decide
  t_p := by decide
  p_u := by decide
  u_v := by decide
  v_port := by decide
  addr := rfl
  stable := before_stable
  base_in := List.prefix_append ..
  depth := 0
  history := .native (by decide) (by decide) ⟨base++[bad,pad,bad],[],rfl,rfl⟩

def P₀ : Pat := before++[nodeRow 6 7]
def P₁ : Pat := before++[nodeRow 5 7]
def P₂ : Pat := before++[bad,nodeRow 7 8]
def P₃ : Pat := before++[bad,bad]

theorem call01 : StepR rawStep P₁ P₀ := ⟨0,by decide⟩
theorem call12 : StepR rawStep P₂ P₁ := ⟨0,by decide⟩
theorem call23 : StepR rawStep P₃ P₂ := ⟨0,by decide⟩
theorem call33 : StepR rawStep P₃ P₃ := ⟨0,by decide⟩

private theorem no_loop {α : Type*} {R : α→α→Prop} {p : α} (h : Acc R p) : ¬R p p := by
  intro self
  induction h with
  | intro t e ih => exact ih t self self

theorem head_not_ranked (n : ℕ) : ¬Ranked (headLimit (fake n)) := by
  rintro ⟨α,rank⟩
  have a : Acc (StepR rawStep) P₀ := raw_calls_accessible rank
  exact no_loop (((a.inv call01).inv call12).inv call23) call33

theorem not_uniform_heads (r : ℕ) : ¬Heads r 0 := by
  intro H
  exact head_not_ranked (2*r+1) (H (fake (2*r+1)) rfl rfl .native)

def leastSteps : ℕ→Pat→Option Pat
  | 0,p => some p
  | k+1,p => (rawStep p 0).bind (leastSteps k)

theorem reachable_acc {p q : Pat} (n : ℕ) (h : leastSteps n p=some q) (a : Acc (StepR rawStep) p) :
    Acc (StepR rawStep) q := by
  induction n generalizing p with
  | zero => cases (Option.some.inj h); exact a
  | succ k ih =>
    obtain ⟨s,e,rest⟩ := Option.bind_eq_some_iff.mp h
    exact ih rest (a.inv ⟨0,e⟩)

def emptyStart : Pat := (fake 0).pattern
def emptyLoop : Pat := (leastSteps 29 emptyStart).getD []

theorem empty_path : leastSteps 29 emptyStart=some emptyLoop := by decide

theorem empty_cycle : StepR rawStep emptyLoop emptyLoop := ⟨0,by decide⟩

theorem empty_not_ranked (n : ℕ) : ¬Ranked (fake n).pattern := by
  rintro ⟨α,rank⟩
  have a : Acc (StepR rawStep) emptyStart := raw_calls_accessible rank
  exact no_loop (reachable_acc 29 empty_path a) empty_cycle

end LogicUnity.CrossRepo.WideRawHeadObstruction

#print axioms LogicUnity.CrossRepo.WideRawHeadObstruction.not_uniform_heads

#print axioms LogicUnity.CrossRepo.WideRawHeadObstruction.empty_not_ranked
