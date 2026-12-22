import LogicUnity.CrossRepo.RealizeCompletionGapProfile
import LogicUnity.CrossRepo.RealizeTapePointwiseOriginRatio

/-!
# The binary exponent bound on every missing image

The multiplier from A to B is computed using address differences
in the original interval and the initial log gap of the image
chart. No chosen word occurs in the test for equality.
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

open RealizeTapePointwise (multiplier ratio_from ratio_exact)

def RangeData (s : Step P k) (xs : List ℕ) (b t : ℕ) : Prop :=
  2^b ≤ s.baseImage xs ∧ s.baseImage xs < 2^(b+1) ∧ 2^(b+t) ≤ read xs (k+1)

def logBound (s : Step P k) (xs : List ℕ) (t i : ℕ) :=
  multiplier t 0 (i-s.lo) * read xs (k+1)

def logNear (s : Step P k) (xs : List ℕ) (t : ℕ) :=
  read xs (k+2) < s.logBound xs t s.hi + 2^(t*2^(s.span-1))

variable {b : ℕ}
theorem Matches.log_lower (d : s.Matches H xs f) (a : Admitted P xs)
    (h : s.RangeData xs b t) (l : s.lo ≤ i) (v : i ≤ s.hi) :
    s.logBound xs t i ≤ (initial H).act f (read xs i) := by
  let A := initial H
  have g := s.pins
  have n := a.length
  have j := s.fit
  have q : read (xs.map (A.act f)) 0 = s.baseImage xs := by
    rw [read_map (by omega : 0 < xs.length),d.start_value a]
  have e : read (xs.map (A.act f)) s.lo = read xs (k+1) := by
    rw [read_map (by omega : s.lo < xs.length),d.bounds.1]
  have w := ratio_from (n:=i-s.lo) (map_admitted a f)
    (h.1.trans_eq q.symm) (q.trans_lt h.2.1) g.1 (h.2.2.trans_eq e.symm)
    (by rw [List.length_map];omega)
  rw [Nat.add_sub_of_le l,e,read_map (by omega : i < xs.length)] at w
  exact w

theorem Matches.log_exact (d : s.Matches H xs f) (a : Admitted P xs)
    (h : s.RangeData xs b t) (z : s.logNear xs t) (l : s.lo ≤ i) (v : i < s.hi) :
    (initial H).act f (read xs i) = s.logBound xs t i := by
  let A := initial H
  have g := s.pins
  have n := a.length
  have j := s.fit
  have q : read (xs.map (A.act f)) 0 = s.baseImage xs := by
    rw [read_map (by omega : 0 < xs.length),d.start_value a]
  have e : read (xs.map (A.act f)) s.lo = read xs (k+1) := by
    rw [read_map (by omega : s.lo < xs.length),d.bounds.1]
  have y : s.lo + s.span = s.hi := Nat.add_sub_of_le g.2.1.le
  have u : read (xs.map (A.act f)) (s.lo+s.span) = read xs (k+2) := by
    rw [y,read_map (by omega : s.hi < xs.length),d.bounds.2]
  have w := ratio_exact (n:=s.span) (m:=i-s.lo) (map_admitted a f)
    (h.1.trans_eq q.symm) (q.trans_lt h.2.1) g.1 (h.2.2.trans_eq e.symm)
    (by rw [List.length_map,y];omega) (by rw [u,e];exact z) (by omega)
  rw [Nat.add_sub_of_le l,e,read_map (by omega : i < xs.length)] at w
  exact w

theorem log_amount (s : Step P k) (H : Leveled) (a : Admitted P xs)
    (h : s.RangeData xs b t) : s.logBound xs t s.hi ≤ read xs (k+2) := by
  obtain ⟨f,d⟩ := s.admitted_matches H a
  exact (d.log_lower a h s.pins.2.1.le le_rfl).trans_eq d.bounds.2

end Step
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Matches.log_exact
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.log_amount
