import LogicUnity.CrossRepo.RealizeCompletionLowerRow
import LogicUnity.CrossRepo.RawCompletionPrefix

/-!
# Preserving all feasible replies when the roof goes up on a longer tape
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


variable {Q : Pat} {us : List ℕ}

theorem Step.requests_eq (s : Step P k) (l : P <+: Q) : requests Q k = requests P k := by
  have t := s.fit
  have b := (gap_bounds (s.valid.rows k t) s.suit).2.1
  have r : Q[k]'(t.trans_le l.length_le) = P[k] := (l.getElem t).symm
  rw [requests,requests,List.getD_eq_getElem _ _ (t.trans_le l.length_le),
    List.getD_eq_getElem _ _ t,r]
  exact (RawCompletionPrefix.inserted_prefix s.valid l (by omega)).symm

theorem Step.on_extension (s : Step P k) (l : P <+: Q) (v : Valid Q) : Step Q k := by
  refine ⟨v,s.fit.trans_le l.length_le,?_,?_⟩
  · have r : Q[k]'(s.fit.trans_le l.length_le) = P[k]'s.fit := (l.getElem s.fit).symm
    rw [r];exact s.suit
  · rw [s.requests_eq l];exact s.active

theorem Step.ask_eq (s : Step P k) (l : P <+: Q) : ask Q k = ask P k := by
  rw [ask,s.requests_eq l];rfl

theorem Step.lower_extension (s : Step P k) (w : Step Q k) (l : P <+: Q)
    (a : Admitted P xs) (r : ∀ i ≤ k+1, read ys i = read xs i)
    (d : read xs (k+2) < read ys (k+2)) {f : (initial H).A}
    (h : RowActs (initial H) f ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2) :
    w.LowerRow H ys (read xs (k+2)) f ∧ answerAt H Q k ys f = answerAt H P k xs f := by
  have t := s.fit
  have n := a.length
  constructor
  · refine ⟨?_,d,?_⟩
    · rw [r _ le_rfl]
      exact RealizeTapePointwise.read_lt a.sorted (by omega) (by omega)
    · have eq : Q[k]'w.fit = P[k] := (l.getElem t).symm
      rw [eq]
      have e : P[k].1.map (setRoof ys k (read xs (k+2))) = P[k].1.map (read xs) := by
        apply List.map_congr_left
        intro i m
        have b := (s.valid.rows k t).entry_le m
        rw [setRoof]
        split
        · subst i; rfl
        exact r i (by omega)
      rwa [e]
  · rw [answerAt,answerAt,s.ask_eq l]
    congr 1
    apply List.map_congr_left
    intro i m
    have e := (s.gap.2 _ m).2
    have b := (gap_bounds (s.valid.rows k t) s.suit).2.1
    exact r i (by omega)

theorem Step.retain_extension (s : Step P k) (w : Step Q k) (l : P <+: Q)
    (a : Admitted P xs) (b : Admitted Q ys) (r : ∀ i ≤ k+1, read ys i = read xs i)
    (d : read xs (k+2) < read ys (k+2)) (h : s.Feasible H xs us) :
    w.Feasible H ys us := by
  obtain ⟨f,v,rfl⟩ := h
  obtain ⟨q,e⟩ := s.lower_extension w l a r d v
  have p := q.retain b
  rwa [e] at p

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.on_extension
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.retain_extension
