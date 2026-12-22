import LogicUnity.CrossRepo.RealizeCompletionTowerFront
import LogicUnity.CrossRepo.RealizeCompletionTransfer

/-!
# A test for F on a known minimal input using only the original tape

The test involves the actual row choice and all feasible replies on
the old pins, with their last entry replaced by the chosen tower.
The large suffix is absent from the right hand side.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}


variable (s : Step P k) {n : ℕ} {Q : Pat} {us : List ℕ}

theorem Step.prefix_tests (a : Admitted P xs) (l : P <+: Q) (q : xs <+: ys) (w : Step Q k) :
    choice Q k ys = choice P k xs ∧ chosen H Q k ys = chosen H P k xs ∧
    (∀ vs, w.Feasible H ys vs ↔ s.Feasible H xs vs) := by
  have r : Q[k]'w.fit = P[k]'s.fit := (l.getElem s.fit).symm
  have f (i) (h : i ≤ P.length+1) : read ys i = read xs i :=
    (RealizeTapePointwise.read_prefix q (by rw [a.length];omega)).symm
  obtain ⟨g,d⟩ := s.adjust (θ:=read ys) (ψ:=read xs) f
  have c : choice Q k ys = choice P k xs := by
    rw [choice,choice,List.getD_eq_getElem _ _ (by simpa [output] using w.fit),
      List.getD_eq_getElem _ _ (by simpa [output] using s.fit)]
    simp only [output,List.getElem_map,r,test,g]
  refine ⟨c,?_,?_⟩
  · rw [chosen,chosen,c,s.ask_eq l,d]
  intro vs
  simp only [Step.Feasible,r,s.ask_eq l,g,d]

theorem Step.prefix_test (a : Admitted P xs) (l : P <+: Q) (q : xs <+: ys)
    (m : ys ∈ front H Q) :
    forward H Q k ys ∈ front H (target Q k) ↔ s.MinReply H xs (chosen H P k xs) := by
  have w := s.on_extension l ((exact_front H).mp m).1.valid
  obtain ⟨_,e,h⟩ := s.prefix_tests (H:=H) a l q w
  rw [w.preservation_iff m,e,Step.MinReply,and_iff_right (s.chosen_ok H a)]
  simp only [h]

/-- One local failure at the indicated roof gives a genuine failure
on the very same row of the explicit minimal extension. -/
theorem Step.tower_test (H : Leveled)
    (a : Admitted P xs) (z : read xs 0 = 0) (u : Force.Fixed P xs)
    (l : 0 < n) (b : last xs ≤ Force.start n) :
    let vs := Force.input xs n
    let ys := Force.chart vs n
    let Q := Force.suffix P n
    ys ∈ front H Q ∧ Step Q k ∧
    (forward H Q k ys ∈ front H (target Q k) ↔ s.MinReply H vs (chosen H P k vs)) := by
  have m := Force.explicit_front H a z u l b
  exact ⟨m,s.on_extension (Force.original P n) (Force.valid a.valid n),
    s.prefix_test (Force.input_ok a b) (Force.original P n) (Force.chart_prefix _ n) m⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.prefix_tests
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.tower_test
