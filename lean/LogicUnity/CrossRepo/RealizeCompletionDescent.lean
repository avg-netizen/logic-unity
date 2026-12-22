import LogicUnity.CrossRepo.RealizeCompletionTransport
import LogicUnity.CrossRepo.RealizeCompletionConverse

/-!
# The projected front of one complete sweep contains all projected fronts

Every minimal endpoint along a partial schedule has a minimal extension
to settlement. Complete histories then transport the old coordinates
without loss, even if the old coordinates were not minimal.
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
variable {js : List ℕ}

def occurs (H : Leveled) (P : Pat) (ks xs : List ℕ) : Prop :=
  ∃ ys ∈ front H (endTape P ks), projectAll P ks ys = xs

theorem occurs_complete (v : Valid P) (l : allowed P ks) (c : Settled (endTape P ks))
    (q : allowed P js) (d : Settled (endTape P js)) (h : occurs H P ks xs) :
    occurs H P js xs := by
  obtain ⟨ys,m,rfl⟩ := h
  obtain ⟨D,t,e⟩ := present H v l ((exact_front H).mp m).1
  rw [←e] at m
  exact ⟨_,t.transport l c q d m,(t.run q).2⟩

theorem occurs_later (v : Valid P) (l : allowed P ks) (q : allowed P js)
    (d : Settled (endTape P js)) (h : occurs H P ks xs) : occurs H P js xs := by
  have w := allowed_valid v l
  let bs := schedule (endTape P ks)
  have b : allowed (endTape P ks) bs := schedule_allowed w
  have a := (allowed_append P ks bs).mpr ⟨l,b⟩
  have c : Settled (endTape P (ks++bs)) := by
    rw [end_append]
    exact schedule_settled w
  apply occurs_complete v a c q d
  obtain ⟨ys,m,e⟩ := h
  obtain ⟨zs,n,g⟩ := extend_front m b
  refine ⟨zs,?_,?_⟩
  · rwa [end_append]
  · rw [projectAll_append,g,e]

theorem sweep_union (H : Leveled) (v : Valid P) :
    occurs H P (schedule P) xs ↔ ∃ ks, allowed P ks ∧ occurs H P ks xs :=
  ⟨fun h => ⟨_,schedule_allowed v,h⟩,
    fun ⟨_,l,h⟩ => occurs_later v l (schedule_allowed v) (schedule_settled v) h⟩

def sweepReverse (H : Leveled) (P : Pat) :=
  (front H (endTape P (schedule P))).all fun ys =>
    decide (projectAll P (schedule P) ys ∈ front H P)

theorem sweepReverse_iff (H : Leveled) (v : Valid P) :
    sweepReverse H P = true ↔ ∀ ks, allowed P ks →
      ∀ ys ∈ front H (endTape P ks), projectAll P ks ys ∈ front H P := by
  simp only [sweepReverse,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h ks l ys m
    obtain ⟨zs,n,e⟩ := (sweep_union H v (xs:=projectAll P ks ys)).mpr
      ⟨ks,l,ys,m,rfl⟩
    exact e ▸ h zs n
  · exact fun h => h _ (schedule_allowed v)

theorem sweepReverse_step (s : Step P k) (h : sweepReverse H P = true) :
    Descends H P k := by
  intro ys m
  have b := (sweepReverse_iff H s.valid).mp h [k] ⟨⟨s.fit,s.suit⟩,trivial⟩ ys m
  simpa only [projectAll,if_neg s.active] using b

def bothChecks (H : Leveled) (P : Pat) :=
  (front H P).all (universalCheck P) && sweepReverse H P

theorem bothChecks_iff (H : Leveled) (v : Valid P) :
    bothChecks H P = true ↔
      (∀ xs ∈ front H P, ∀ ks, allowed P ks →
        result H P (deck P xs) ks ∈ front H (endTape P ks)) ∧
      (∀ ks, allowed P ks → ∀ ys ∈ front H (endTape P ks), projectAll P ks ys ∈ front H P) := by
  rw [bothChecks,Bool.and_eq_true,List.all_eq_true,sweepReverse_iff H v]
  exact and_congr_left' (forall_congr' fun _ => forall_congr' fun m => universalCheck_iff m)

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.sweep_union
#print axioms LogicUnity.CrossRepo.RealizeCompletion.sweepReverse_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.bothChecks_iff
