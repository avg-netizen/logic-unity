import LogicUnity.CrossRepo.RealizeCompletionCollected
import LogicUnity.CrossRepo.RawCompletionConfluence

/-!
# A common set of labels along every legal completion history

Use charts of the settled tape as labels. Read a label at the current
tape by deleting the positions that its own descending sweep would add.
Each label is realized by one deck, with the same words on every run.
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

open RawCompletionConfluence (canonical canonical_path canonical_stable unique_complete)

theorem path (l : allowed P ks) : RawNormalizationReduction.Normalizes P (endTape P ks) := by
  induction ks generalizing P with
  | nil => exact .refl
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    exact .head (.atRow k b q) (ih t)

theorem stable (v : Valid P) (l : allowed P ks) :
    canonical P = canonical (endTape P ks) :=
  unique_complete v (canonical_path P) ((path l).trans (canonical_path _))
    (canonical_stable v) (canonical_stable (allowed_valid v l))

def labels (H : Leveled) (P : Pat) : List (List ℕ) := (front H (canonical P)).dedup

theorem invariant (H : Leveled) (v : Valid P) (l : allowed P ks) :
    labels H P = labels H (endTape P ks) := by
  unfold labels
  rw [stable v l]

theorem mem_labels : ys ∈ labels H P ↔ ys ∈ front H (endTape P (schedule P)) :=
  List.mem_dedup

def view (P : Pat) (ys : List ℕ) := projectAll P (schedule P) ys
def realize (P : Pat) (ys : List ℕ) := load (view P ys) (sourceWords P (schedule P) ys)

theorem realizes (H : Leveled) (v : Valid P) (a : Admitted (canonical P) ys) :
    Tracks H P (realize P ys) (view P ys) ∧
    result H P (realize P ys) (schedule P) = ys := by
  have l := schedule_allowed v
  refine ⟨⟨project_admitted H v l a,(preselect_spec (H:=H) v l a (ops H) (root H)).1,
    load_values _ _ _⟩,?_⟩
  unfold result realize view
  rw [terminal H v l a]
  exact extend_sample a

theorem result_append (H : Leveled) (P : Pat) (D : Deck) (ks js : List ℕ) :
    result H P D (ks++js) =
      result H (endTape P ks) (RealizeQiTrace.finish ks P D) js := by
  induction ks generalizing P D with
  | nil => rfl
  | cons k ks ih => exact ih _ _

theorem visible (t : Tracks H P D xs) (l : allowed P ks) :
    view (endTape P ks) (result H P D (schedule P)) = result H P D ks := by
  have v := t.chart.valid
  let Q := endTape P ks
  have q := schedule_allowed (allowed_valid v l)
  have g := (allowed_append P ks (schedule Q)).mpr ⟨l,q⟩
  have d : Settled (endTape P (ks++schedule Q)) := by
    rw [end_append]
    exact schedule_settled (allowed_valid v l)
  rw [unique t (schedule_allowed v) (schedule_settled v) g d,result_append]
  exact ((t.run l).1.run q).2

theorem replay (H : Leveled) (v : Valid P) (l : allowed P ks) (a : Admitted (canonical P) ys) :
    result H P (realize P ys) ks = view (endTape P ks) ys := by
  obtain ⟨t,e⟩ := realizes H v a
  exact ((congrArg (view (endTape P ks)) e.symm).trans (visible t l)).symm

theorem restrict_view (H : Leveled) (v : Valid P) (l : allowed P ks)
    (a : Admitted (canonical P) ys) :
    projectAll P ks (view (endTape P ks) ys) = view P ys := by
  rw [←replay H v l a]
  exact ((realizes H v a).1.run l).2

theorem read_at_settlement (H : Leveled) (v : Valid P) (l : allowed P ks)
    (c : Settled (endTape P ks)) (a : Admitted (canonical P) ys) :
    view (endTape P ks) ys = ys := by
  obtain ⟨t,e⟩ := realizes H v a
  rw [←replay H v l a,unique t l c (schedule_allowed v) (schedule_settled v),e]

end Labels
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.invariant
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.replay
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.restrict_view
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Labels.read_at_settlement
