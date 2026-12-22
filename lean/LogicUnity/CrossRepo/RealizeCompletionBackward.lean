import LogicUnity.CrossRepo.RealizeCompletionAgreement

/-!
# One initial deck for an arbitrary terminal realization

Pull surviving labels backwards through the schedule, then run
the original scheduler without further changes. All names at the
endpoint and at every intermediate cut are recovered. The proof
works in any pointed model with composition laws.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {C : ComposeLaws E} {j : E.A} {D F G : Deck} {i : ℕ} {ks : List ℕ}
local notation "observe" => RealizeQiTrace.interpret C j

def undoStep (P : Pat) (k : ℕ) (F : Deck) :=
  if requests P k = [] then F else coarsen P k F

def backwards : Pat → List ℕ → Deck → Deck
  | _,[],F => F
  | P,k::ks,F => undoStep P k (backwards (target P k) ks F)

theorem undo_spec (v : Valid P) (b : k < P.length) (q : suitable P[k].1 = true)
    (h : Realized C j (target P k) F) :
    Realized C j P (undoStep P k F) ∧
      Agree C j (target P k) (RealizeQiTrace.complete P (undoStep P k F) k) F := by
  unfold undoStep
  split
  · rename_i e
    obtain ⟨a,d⟩ := empty_step b e
    rw [a] at h
    rw [a,d]
    exact ⟨h,.refl h⟩
  · rename_i e
    have s := Step.mk v b q e
    exact ⟨s.coarsened h,s.reconstruct h⟩

theorem backwards_spec (v : Valid P) (l : allowed P ks)
    (h : Realized C j (endTape P ks) F) :
    Realized C j P (backwards P ks F) ∧ Agree C j (endTape P ks)
      (RealizeQiTrace.finish ks P (backwards P ks F)) F := by
  induction ks generalizing P with
  | nil => exact ⟨h,.refl h⟩
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    obtain ⟨d,e⟩ := ih (fullcomp_post v b q).1 t h
    obtain ⟨a,c⟩ := undo_spec v b q d
    exact ⟨a,(c.finish t).trans e⟩

theorem end_append (P : Pat) (as bs : List ℕ) :
    endTape P (as++bs) = endTape (endTape P as) bs := List.foldl_append

theorem allowed_append (P : Pat) (as bs : List ℕ) :
    allowed P (as++bs) ↔ allowed P as ∧ allowed (endTape P as) bs := by
  induction as generalizing P with
  | nil => simp [allowed,endTape]
  | cons k as ih =>
    rw [List.cons_append,allowed,allowed,ih]
    exact and_assoc.symm

theorem allowed_valid (v : Valid P) (l : allowed P ks) : Valid (endTape P ks) := by
  induction ks generalizing P with
  | nil => exact v
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    exact ih (fullcomp_post v b q).1 t

theorem backwards_append (P : Pat) (as bs : List ℕ) (F : Deck) :
    backwards P (as++bs) F = backwards P as (backwards (endTape P as) bs F) := by
  induction as generalizing P with
  | nil => rfl
  | cons k as ih =>
    rw [List.cons_append,backwards,backwards,ih]
    rfl

theorem at_cut {as bs : List ℕ} (v : Valid P) (l : allowed P (as++bs))
    (h : Realized C j (endTape P (as++bs)) F) :
    Agree C j (endTape P as)
      (RealizeQiTrace.finish as P (backwards P (as++bs) F))
      (backwards (endTape P as) bs F) := by
  obtain ⟨a,b⟩ := (allowed_append P as bs).mp l
  rw [end_append] at h
  rw [backwards_append]
  exact (backwards_spec v a (backwards_spec (allowed_valid v a) b h).1).2

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.backwards_spec
#print axioms LogicUnity.CrossRepo.RealizeCompletion.at_cut
