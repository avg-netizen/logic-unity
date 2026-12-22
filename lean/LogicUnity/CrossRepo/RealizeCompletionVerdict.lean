import LogicUnity.CrossRepo.RealizeCompletionFailure

/-!
# A finite list of counterexamples for each input tape

The output lists are empty exactly when the two tests pass.
Across all valid tapes this characterizes both one-step assertions.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)


open JointPinsRoom.Full.Critical (load)
variable {D F : Deck} {i : ℕ} {ks : List ℕ}

def forwardFailures (H : Leveled) (P : Pat) :=
  (front H P).filter fun xs => decide (failedRows P xs ≠ [])

def reverseFailures (H : Leveled) (P : Pat) :=
  (front H (endTape P (schedule P))).filter fun ys =>
    decide (projectAll P (schedule P) ys ∉ front H P)

theorem forwardFailures_spec (h : xs ∈ forwardFailures H P) :
    xs ∈ front H P ∧ ∃ k ∈ failedRows P xs, Step P k ∧
      corrected H P k xs ∈ front H (target P k) ∧ project P k (corrected H P k xs) = xs ∧
      corrected H P k xs ⊑ forward H P k xs ∧ corrected H P k xs ≠ forward H P k xs := by
  obtain ⟨m,d⟩ := List.mem_filter.mp h
  obtain ⟨i,b⟩ := List.exists_mem_of_ne_nil _ (of_decide_eq_true d)
  exact ⟨m,i,b,((failedRows_iff m).mp b).1,failedRows_witness m b⟩

theorem reverseFailures_spec (v : Valid P) (h : ys ∈ reverseFailures H P) :
    let (Q,i,zs) := locate H P (schedule P) ys
    Step Q i ∧ zs ∈ front H (target Q i) ∧ project Q i zs ∉ front H Q ∧
      ∃ as bs, schedule P = as ++ i::bs ∧ Q = endTape P as ∧
        zs = projectAll (target Q i) bs ys := by
  obtain ⟨m,d⟩ := List.mem_filter.mp h
  exact locate_spec v (schedule_allowed v) m (of_decide_eq_true d)

theorem no_failures (H : Leveled) (P : Pat) :
    forwardFailures H P = [] ∧ reverseFailures H P = [] ↔ bothChecks H P = true := by
  simp only [forwardFailures,reverseFailures,List.eq_nil_iff_forall_not_mem,List.mem_filter,
    decide_eq_true_eq,bothChecks,Bool.and_eq_true,List.all_eq_true,sweepReverse,
    not_and,not_not]
  exact and_congr_left' (forall_congr' fun _ => forall_congr' fun m =>
    List.eq_nil_iff_forall_not_mem.symm.trans (failedRows_empty m))

theorem verdict_global (H : Leveled) :
    (∀ P, Valid P → forwardFailures H P = [] ∧ reverseFailures H P = []) ↔
    (∀ P k, Step P k → ∀ xs ∈ front H P, forward H P k xs ∈ front H (target P k)) ∧
    (∀ P k, Step P k → Descends H P k) := by
  simp only [no_failures,bothChecks,Bool.and_eq_true,List.all_eq_true]
  rw [descent_global H]
  constructor
  · intro h
    refine ⟨?_,fun P v => (common_iff H v).mpr (h _ v).2⟩
    intro P k s xs m
    have r := (h _ s.valid).1 xs m
    rw [universalCheck,decide_eq_true_eq,bounded_eq H ((exact_front H).mp m).1,
      unchanged_iff m] at r
    exact r _ s
  · rintro ⟨f,g⟩ P v
    refine ⟨?_,(common_iff H v).mp (g _ v)⟩
    intro xs m
    rw [universalCheck,decide_eq_true_eq,bounded_eq H ((exact_front H).mp m).1,
      unchanged_iff m]
    exact fun i s => f _ i s _ m

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.forwardFailures_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.reverseFailures_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.no_failures
#print axioms LogicUnity.CrossRepo.RealizeCompletion.verdict_global
