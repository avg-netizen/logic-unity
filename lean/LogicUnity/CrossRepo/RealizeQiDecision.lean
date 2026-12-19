import LogicUnity.CrossRepo.RealizeQiUniversality

/-!
# Deciding equations of compiler words

An equality certificate is a common LD expansion of the two pure
tests. A disequality certificate is a level separating the original
codes. Both checks are finite, and under F-total one must succeed.
-/

namespace LogicUnity.CrossRepo.RealizeQiDecision
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppRibbonCopy
open RealizeQiSource RealizeLaverLists RealizeQiFactors LaverDoughertyJech
open RealizeQiUniversality RealizeQiComparison

deriving instance DecidableEq for LTerm

def rootStep (a : LTerm) : LTerm → List LTerm
  | .gen => []
  | .dot b c => [.dot (.dot a b) (.dot a c)]

def steps : LTerm → List LTerm
  | .gen => []
  | .dot a b => rootStep a b ++ (steps a).map (fun t => .dot t b) ++ (steps b).map (.dot a)

theorem step_mem {a b : LTerm} (e : LDStep a b) : b ∈ steps a := by
  induction e with
  | dist => simp [steps,rootStep]
  | left _ _ ih =>
    rw [steps]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih))
  | right _ _ ih =>
    rw [steps]
    exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem mem_step {a b : LTerm} (e : b ∈ steps a) : LDStep a b := by
  induction a generalizing b with
  | gen => simp [steps] at e
  | dot x y ix iy =>
    simp only [steps,List.mem_append,List.mem_map] at e
    rcases e with ((r|⟨t,k,rfl⟩)|⟨t,k,rfl⟩)
    · cases y with
      | gen => simp [rootStep] at r
      | dot y z =>
        simp only [rootStep,List.mem_singleton] at r
        rw [r]
        exact .dist _ _ _
    · exact .left _ (ix k)
    · exact .right _ (iy k)

def within (a : LTerm) : ℕ → List LTerm
  | 0 => [a]
  | n+1 =>
    let l := within a n
    l ++ l.flatMap steps

theorem within_mono {a b : LTerm} {n m : ℕ} (h : b ∈ within a n) (l : n ≤ m) :
    b ∈ within a m := by
  induction l with
  | refl => exact h
  | step _ ih => rw [within]; exact List.mem_append_left _ ih

theorem reaches {a b : LTerm} {n : ℕ} (e : b ∈ within a n) : LDReach a b := by
  induction n generalizing b with
  | zero =>
    simp only [within,List.mem_singleton] at e
    exact e ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    rw [within] at e
    rcases List.mem_append.mp e with h|h
    · exact ih h
    obtain ⟨t,m,s⟩ := List.mem_flatMap.mp h
    exact (ih m).tail (mem_step s)

theorem finite_witness {a b : LTerm} (e : LDReach a b) : ∃ n, b ∈ within a n := by
  induction e with
  | refl => exact ⟨0,by simp [within]⟩
  | tail _ s ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h,step_mem s⟩)⟩

def join (a b : Code) (n : ℕ) : Bool :=
  (within (probe a) n).any (fun t => decide (t ∈ within (probe b) n))

theorem joined {a b : Code} {n : ℕ} (h : join a b n = true) :
    LDEq (probe a) (probe b) := by
  simp only [join,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨t,p,q⟩ := h
  exact .trans _ _ _ (ldEq_of_reach (reaches p)) (.symm _ _ (ldEq_of_reach (reaches q)))

theorem joins {a b : Code} (h : LDEq (probe a) (probe b)) : ∃ n, join a b n = true := by
  obtain ⟨m,r⟩ := ldEq_reach_iter_partialD h
  obtain ⟨i,p⟩ := finite_witness r
  obtain ⟨k,q⟩ := finite_witness (reach_partialD_iter (probe b) m)
  refine ⟨max i k,?_⟩
  simp only [join,List.any_eq_true,decide_eq_true_eq]
  exact ⟨_,within_mono p (le_max_left _ _),within_mono q (le_max_right _ _)⟩

def separates (a b : Code) (n : ℕ) : Bool := decide (residue n a ≠ residue n b)

variable (H : Leveled)

include H in
theorem stops (a b : Code) :
    ∃ n, join a b n = true ∨ separates a b n = true := by
  by_cases e : ∀ n, residue n a = residue n b
  · have x := (equality H (RealizeClosedShifts.gen H) (laws H) a b).mpr e
    obtain ⟨n,h⟩ := joins ((RealizeQiFactors.complete _ (laws H) H a b).mp x)
    exact ⟨n,.inl h⟩
  · push Not at e
    obtain ⟨n,h⟩ := e
    exact ⟨n,.inr (decide_eq_true h)⟩

def stage (a b : Code) := Nat.find (stops H a b)
def same (a b : Code) := join a b (stage H a b)

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
  {C : ComposeLaws E} (j : E.A) (L : Laver E C)

include L in
theorem correct (a b : Code) : same H a b = true ↔ eval C j a = eval C j b := by
  refine ⟨fun h => sound j L (joined h),fun e => ?_⟩
  have r := (equality H j L a b).mp e
  rcases Nat.find_spec (stops H a b) with h|h
  · exact h
  · exact ((of_decide_eq_true h) (r _)).elim

theorem counterexample (a b : Code) (h : same H a b = false) :
    residue (stage H a b) a ≠ residue (stage H a b) b := by
  rcases Nat.find_spec (stops H a b) with e|e
  · exact (Bool.false_ne_true (h.symm.trans e)).elim
  · exact of_decide_eq_true e

end LogicUnity.CrossRepo.RealizeQiDecision

#print axioms LogicUnity.CrossRepo.RealizeQiDecision.joins
#print axioms LogicUnity.CrossRepo.RealizeQiDecision.stops
#print axioms LogicUnity.CrossRepo.RealizeQiDecision.correct
#print axioms LogicUnity.CrossRepo.RealizeQiDecision.counterexample
