import LogicUnity.CrossRepo.AppMovingCapDichotomy

/-! The actual promotions are a tail of the generator's
self-application iteration. This file isolates what an ordinal
comparison of that iteration would have to preserve. -/
namespace LogicUnity.CrossRepo.AppMovingIterationInterface

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppMovingRawLift AppMovingCapDichotomy AppFirstMovingCap
open RawMacroLeaves RawBLPWellFormed

theorem uWord_self {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (g : E.A) (n : ℕ) :
    E.app (uWord E g n) (uWord E g n)=uWord E g (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change E.app (E.app g (uWord E g n)) (E.app g (uWord E g n)) =
      E.app g (uWord E g (n+1))
    rw [←E.ld,ih]

theorem transition_iterates (E : EmbeddingAlgebra ℕ) (g : E.A) (n : ℕ) :
    transition E g (n+1)=E.app (transition E g n) (transition E g n) := by
  unfold transition
  exact (uWord_self E g (n+2)).symm

variable {H : Leveled}

/-- Coherent increasing ordinal charts of the critical levels
would settle the cap half of the moving-order obstruction. -/
theorem cap_wf_of_charts {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (place : ℕ → ℕ → α) (inc : ∀ n, StrictMono (place n))
    (glue : ∀ n k, place (n+1) ((canonicalAlgebra H).act
      (transition (canonicalAlgebra H) generator n) k)=place n k) :
    WellFounded (CapLT (H:=H)) := by
  let key (S : State H) := place S.stage S.localCap.top
  have next (S : State H) : key S.next=key S := glue _ _
  have future (S : State H) (d : ℕ) : key (S.future d)=key S := by
    induction d with
    | zero => rfl
    | succ d ih => exact (next (S.future d)).trans ih
  apply (InvImage.wf key wellFounded_lt).mono
  intro X Y go
  obtain ⟨d,stage,lt⟩ := go
  change key X<key Y
  rw [←future Y d]
  change place X.stage X.localCap.top < place (Y.future d).stage (Y.future d).localCap.top
  rw [stage]
  exact inc _ lt

/-- A coherent key for actual same-stage reverse observations
would settle the fixed-cap half, independently of the cap charts. -/
theorem observer_wf_of_charts {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (readKey : State H → α) (glue : ∀ S, readKey S.next=readKey S)
    (localRule : ∀ X Y, X.stage=Y.stage → X.localCap.top=Y.localCap.top →
      depth X.localCap<depth Y.localCap → readKey X<readKey Y) :
    WellFounded (SameCapLess (H:=H)) := by
  have future (S : State H) (d : ℕ) : readKey (S.future d)=readKey S := by
    induction d with
    | zero => rfl
    | succ d ih => exact (glue (S.future d)).trans ih
  apply (InvImage.wf readKey wellFounded_lt).mono
  intro X Y go
  obtain ⟨d,stage,top,lt⟩ := go
  change readKey X<readKey Y
  rw [←future Y d]
  exact localRule _ _ stage top lt

#print axioms transition_iterates
#print axioms cap_wf_of_charts
#print axioms observer_wf_of_charts

end LogicUnity.CrossRepo.AppMovingIterationInterface
