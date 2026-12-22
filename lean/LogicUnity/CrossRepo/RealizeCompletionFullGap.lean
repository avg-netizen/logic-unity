import LogicUnity.CrossRepo.RealizeCompletionOriginRigid
import LogicUnity.CrossRepo.RealizeTapePointwiseOriginGrowth
import LogicUnity.CrossRepo.RealizeCompletionRaise

/-!
# The whole source interval belongs to the comparison

Count all old addresses between the two indicated pins. Each has
an image between the owner and the roof, whether or not it appears
in the request list. The entire image chart is admitted.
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

namespace Step
variable {j t : ℕ} {f : (initial H).A}


def lo (s : Step P k) := gapLo (P[k]'s.fit)
def hi (s : Step P k) := gapHi (P[k]'s.fit)
def span (s : Step P k) := s.hi-s.lo
def starts (s : Step P k) : Prop := (P[k]'s.fit).1.getD 0 0 = 0
def Matches (s : Step P k) (H : Leveled) (xs : List ℕ) (f : (initial H).A) :=
  RowActs (initial H) f ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2

theorem pins (s : Step P k) : 0 < s.lo ∧ s.lo < s.hi ∧ s.hi < k+1 := by
  have h := s.valid.rows k s.fit
  have d := gap_bounds h s.suit
  obtain ⟨v,g⟩ := suitable_size h s.suit
  refine ⟨?_,d.1,d.2.1⟩
  unfold lo gapLo
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact (Nat.zero_le _).trans_lt
    (List.pairwise_iff_getElem.mp h.increasing 0 _ (by omega) _ (by omega))

theorem request_space (s : Step P k) (l : i < (ask P k).length) :
    s.lo+(i+1) ≤ (ask P k)[i] ∧
      (ask P k)[i]+((ask P k).length-i) ≤ s.hi := by
  have a := s.gap
  have g := List.pairwise_iff_getElem.mp a.1
  constructor
  · induction i with
    | zero => exact (a.2 _ (List.getElem_mem l)).1
    | succ i ih =>
      have b : i < (ask P k).length := by omega
      have t := ih b
      have w := g i (i+1) b l (by omega)
      omega
  have v (d : ℕ) (b : i+d < (ask P k).length) :
      (ask P k)[i]+d ≤ (ask P k)[i+d] := by
    induction d with
    | zero => simp
    | succ d ih =>
      have m : i+d < (ask P k).length := by omega
      have t := ih m
      have w := g (i+d) (i+(d+1)) m b (by omega)
      omega
  have h : i+((ask P k).length-i-1) < (ask P k).length := by omega
  have t := v _ h
  have g' : (ask P k)[i+((ask P k).length-i-1)] < s.hi :=
    (a.2 _ (List.getElem_mem h)).2
  omega

theorem span_ge (s : Step P k) : (ask P k).length+1 ≤ s.span := by
  have h := s.nz
  obtain ⟨v,g⟩ := s.request_space (by omega : 0 < (ask P k).length)
  unfold span;omega

theorem Matches.first (d : s.Matches H xs f) :
    (initial H).act f (read xs ((P[k]'s.fit).1.getD 0 0)) = read xs s.hi := by
  have h := s.valid.rows k s.fit
  have v := h.step_fits
  have e := AppPartialCopy.row_image d 0 (by omega)
  rw [Nat.zero_add] at e
  exact e

theorem Matches.bounds (d : s.Matches H xs f) :
    (initial H).act f (read xs s.lo) = read xs (k+1) ∧
    (initial H).act f (read xs s.hi) = read xs (k+2) := by
  have h := s.valid.rows k s.fit
  obtain ⟨sz,t⟩ := suitable_size h s.suit
  have a := AppPartialCopy.row_image d ((P[k]'s.fit).2-1) (by omega)
  have b := AppPartialCopy.row_image d (P[k]'s.fit).2 (by omega)
  have y := h.own
  have z := h.next
  unfold fromEnd at y z
  rw [show (P[k]'s.fit).2-1+(P[k]'s.fit).2 = (P[k]'s.fit).1.length-2 by omega,y] at a
  rw [show (P[k]'s.fit).2+(P[k]'s.fit).2 = (P[k]'s.fit).1.length-1 by omega,z] at b
  exact ⟨a,b⟩

open scoped Classical in
theorem Matches.origin_image (d : s.Matches H xs f) (a : Admitted P xs) :
    (initial H).act f (read xs 0) = if s.starts then read xs s.hi else read xs 0 := by
  classical
  by_cases u : s.starts
  · rw [if_pos u,←d.first,u]
  rw [if_neg u]
  apply (initial H).crit_fix
  have h := s.valid.rows k s.fit
  have g := h.nontrivial
  have e : (initial H).crit f = read xs ((P[k]'s.fit).1.getD 0 0) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨⟨b,y⟩,_⟩ := d
    rw [List.getElem_map] at y
    exact y
  rw [e]
  have r : 0 < (P[k]'s.fit).1.getD 0 0 := Nat.pos_of_ne_zero u
  apply read_lt a.sorted r
  rw [List.getD_eq_getElem _ _ (by omega)]
  have t := h.entry_le (List.getElem_mem (by omega : 0 < (P[k]'s.fit).1.length))
  have w := a.length
  have l := s.fit
  omega

end Step
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.span_ge
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Matches.origin_image
