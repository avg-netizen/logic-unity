import LogicUnity.CrossRepo.RealizeCompletionLowerRow
import LogicUnity.CrossRepo.RealizeRowSplitOrder

/-!
# Which side of the split the actual solver can select

Suppose a local lower solution has roof q and reply r at one of the
requests. Write p for the prescribed roof. As soon as a triple from
r through q can end at p, every lift by a word first moving q loses
the numerical comparison. The solver may still choose a different
word with the old reply.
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

open AppFiniteCriticalAction
open RealizeTapePointwise (Triple triple_iff)
variable {q r x p N : ℕ} {s : Step P k} {f w : LTerm}

theorem finite_image (H : Leveled) (a : x ≤ N) (b : r < N) :
    actN N w x = r ↔ (initial H).act (term (initial H) (root H) w) x = r := by
  have e := (RealizeFiniteObservers.atom (initial H) (root H) N w).image x a
  simp only [initial_gamma] at e
  omega

theorem finite_critical (H : Leveled) (b : r < N) :
    sigN N w = r ↔ (initial H).crit (term (initial H) (root H) w) = r := by
  have e := (RealizeFiniteObservers.atom (initial H) (root H) N w).critical
  simp only [initial_gamma] at e
  omega

variable (d : s.LowerRow H xs q (term (initial H) (root H) f))
include d in
theorem Step.LowerRow.early_choice (a : Admitted P xs)
    (m : r ∈ answerAt H P k xs (term (initial H) (root H) f))
    (e : Triple r q (read xs (k+2))) :
    let p := read xs (k+2)
    evalL (p+1) (choice P k xs) + 2^q < 2^p ∧
    ∀ g v, sigN (p+1) g = q → actN (p+1) g q = p →
      evalL (p+1) (choice P k xs) < evalL (p+1) (.dot g v) := by
  let p := read xs (k+2)
  let N := p+1
  have u : p < N := Nat.lt_succ_self _
  have qp : q < p := d.high
  have t := s.fit
  have n := a.length
  have z := (gap_bounds (s.valid.rows k t) s.suit).2.1
  have bt : read xs (gapHi (P[k]'s.fit)) < read xs (k+1) :=
    RealizeTapePointwise.read_lt a.sorted (by omega) (by omega)
  have lo := (in_gap.mp ((s.interval a (d.retain a)).subset m)).1
  obtain ⟨_,l,eq⟩ := List.mem_map.mp m
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp l
  have xb := RealizeTapePointwise.read_lt a.sorted (s.gap.2 _ mi).2 (by omega)
  have rq : r < q := eq.symm.trans_lt
    (((initial H).act_strictMono _ xb).trans_eq d.pin)
  have qn := qp.trans u
  have rn := rq.trans qn
  have bq := bt.trans d.low
  obtain ⟨h,c,j,k'⟩ := (triple_iff rn qn u).mp e
  have b := d.lift a (lo.trans_eq ((finite_critical H rn).mp c).symm)
    ((finite_image H qn.le u).mp k')
  have out : evalL N (choice P k xs) ≤ evalL N (.dot h f) := choice_le H a t b.1
  have rx := (finite_image H (xb.trans (bq.trans qn)).le rn).mpr eq
  have top := (finite_image H (bq.trans qn).le qn).mpr d.pin
  obtain ⟨l,y⟩ := RealizeRowSolver.split_order rx top c j k' (xb.trans (bt.trans lo)) bq rq u
  change evalL N (choice P k xs) + 2^q < 2^p ∧
    ∀ g v, sigN N g = q → actN N g q = p →
      evalL N (choice P k xs) < evalL N (.dot g v)
  have lt : evalL N (choice P k xs) + 2^q < 2^p :=
    (Nat.add_le_add_right out _).trans_lt l
  refine ⟨lt,fun g v a b => ?_⟩
  exact Nat.lt_of_add_lt_add_right (lt.trans (y g v a b))

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.LowerRow.early_choice
