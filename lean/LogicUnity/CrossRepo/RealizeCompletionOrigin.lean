import LogicUnity.CrossRepo.RealizeTapePointwiseOriginBounds
import LogicUnity.CrossRepo.RealizeCompletionSingle

/-!
# The initial triple condition applies to every reply

This holds at any active row, with no conditions on skipped
addresses, widths, or subsequent references.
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

open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt)

variable {us vs : List ℕ} {p q : ℕ}

open RealizeTapePointwise (Triple origin origin_gap factor)
variable {i n : ℕ} {s : Step P k}

theorem Step.Feasible.positions (f : s.Feasible H xs us) (a : Admitted P xs) :
    let ys := splice P k xs us
    read ys 0 = read xs 0 ∧ read ys (k+1) = read xs (k+1) ∧
    read ys (k+2+us.length) = read xs (k+2) ∧
      ∀ i < us.length, read ys (k+2+i) = read us i := by
  let ys := splice P k xs us
  have b := s.fit
  have h (j) (t : j < P.length+2) : read ys (shift P k j) = read xs j := by
    rw [←read_project t]
    exact congrArg (fun r => read r j) (s.project_splice a.length us)
  refine ⟨?_,?_,?_,fun i u => ?_⟩
  · simpa only [shift,bump,if_neg (by omega : ¬ k+1 < 0)] using h 0 (by omega)
  · simpa only [shift,bump,if_neg (lt_irrefl _)] using h (k+1) (by omega)
  · rw [f.len]
    simpa only [shift,bump,if_pos (by omega : k+1 < k+2)] using h (k+2) (by omega)
  rw [←read_replies (P:=P) (k:=k) (u.trans_eq f.len),s.replies_splice xs f.len]

theorem Step.Feasible.bounds (f : s.Feasible H xs us) (a : Admitted P xs)
    (t : i < us.length) :
    Triple (read xs 0) (read xs (k+1)) (read us i) ∧
    Triple (read xs 0) (read us i) (read xs (k+2)) ∧
    2^(i+1) * (read xs (k+1)-read xs 0) ≤ read us i-read xs 0 ∧
    2^(us.length-i) * (read us i-read xs 0) ≤ read xs (k+2)-read xs 0 := by
  let ys := splice P k xs us
  obtain ⟨z,l,r,c⟩ := f.positions a
  have b := s.lift a f
  have u := f.len
  have g := s.fit
  have h := b.length
  rw [s.size] at h
  have v : k+2+us.length < ys.length := by change _ < (splice P k xs us).length;omega
  have y := origin b (show 0 < k+1 by omega) (show k+1 < k+2+i by omega) (by omega)
  have w := origin b (show 0 < k+2+i by omega) (show k+2+i < k+2+us.length by omega) v
  have d := factor b (n:=i+1) (show 0 < k+1 by omega) (by omega)
  have e := factor b (n:=us.length-i) (show 0 < k+2+i by omega) (by omega)
  rw [show k+1+(i+1) = k+2+i by omega] at d
  rw [show k+2+i+(us.length-i) = k+2+us.length by omega] at e
  rw [z,l,c _ t] at y d
  rw [z,r,c _ t] at w e
  exact ⟨y,w,d,e⟩

theorem Step.Feasible.room (f : s.Feasible H xs us) (a : Admitted P xs) :
    2^(us.length+1) * (read xs (k+1)-read xs 0) ≤ read xs (k+2)-read xs 0 := by
  obtain ⟨z,l,r,_⟩ := f.positions a
  have b := s.lift a f
  have u := f.len
  have g := s.fit
  have h := b.length
  rw [s.size] at h
  have d := factor b (n:=us.length+1) (show 0 < k+1 by omega) (by omega)
  rw [show k+1+(us.length+1) = k+2+us.length by omega,z,l,r] at d
  exact d

theorem Step.room (s : Step P k) (H : Leveled) (a : Admitted P xs) :
    2^((ask P k).length+1) * (read xs (k+1)-read xs 0) ≤ read xs (k+2)-read xs 0 := by
  have u := s.chosen_ok H a
  simpa only [u.len] using u.room a

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Feasible.bounds
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.room
