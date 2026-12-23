import LogicUnity.CrossRepo.RealizeCompletionLabelWords
import LogicUnity.CrossRepo.RealizeCompletionRecoverFront

/-!
# Reading the same label in a new state preserves all suitable words

At any later tape the deck of the same label coarsens literally to
the old deck. Consequently the two forward evaluations agree at every
point, and their codes agree on every suitable row. These are the
observations needed to perform any further full completion.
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


open JointPinsRoom.Full.Critical (load deck extend loaded)
variable {D F : Deck} {i r : ℕ} {ks js : List ℕ}

namespace Labels

open RawCompletionConfluence (canonical)
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

theorem backwards_label (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (canonical P) ys) :
    backwards P ks (realize (endTape P ks) ys) = realize P ys := by
  have b : Admitted (canonical (endTape P ks)) ys := (stable v l) ▸ a
  have m := (realizes H (allowed_valid v l) b).1.chart
  unfold realize
  rw [backwards_load H v l m,restrict_view H v l a,words H v l a]

theorem agrees (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (canonical P) ys) (C : ComposeLaws E) (j : E.A) :
    Agree C j (endTape P ks)
      (RealizeQiTrace.finish ks P (realize P ys)) (realize (endTape P ks) ys) := by
  have b : Admitted (canonical (endTape P ks)) ys := (stable v l) ▸ a
  have d : Realized C j (endTape P ks) (realize (endTape P ks) ys) :=
    (preselect_spec (H:=H) (allowed_valid v l) (schedule_allowed (allowed_valid v l)) b C j).1
  have e := (backwards_spec v l d).2
  rwa [backwards_label H v l a] at e

theorem live (v : Valid P) (m : ys ∈ labels H P) (p : view P ys ∈ front H P)
    (l : allowed P ks) : view (endTape P ks) ys ∈ front H (endTape P ks) := by
  obtain ⟨t,w⟩ := realizes H v (valid_label m)
  rw [←replay H v l (valid_label m)]
  exact (t.complete_all p (schedule_allowed v) (schedule_settled v)).mp
    (w.symm ▸ mem_labels.mp m) _ l

theorem live_later (v : Valid P) (m : ys ∈ labels H P) (l : allowed P ks)
    (p : view (endTape P ks) ys ∈ front H (endTape P ks)) (q : allowed (endTape P ks) js) :
    view (endTape P (ks++js)) ys ∈ front H (endTape P (ks++js)) := by
  rw [end_append]
  rw [invariant H v l] at m
  exact live (allowed_valid v l) m p q

end Labels
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.agrees
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.live_later
