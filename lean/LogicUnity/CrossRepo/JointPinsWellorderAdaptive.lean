import LogicUnity.CrossRepo.JointPinsWellorderTail

/-!
# Every fixed finite padding supplies a range of well-founded steps

When the support required by the next factor grows, first extend the
name to that support. Then give the lift of this step an additional
fresh final coordinate. The lifted arrow agrees with the original one
through the chosen bound, and its probe strictly decreases. The most
recent added coordinate is retained for all later steps.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


open RealizeAbstractRestriction

variable {s : Finset (X ⊕ₗ ℕ) → B.A} (v : Roots B s)
include L v

theorem adaptive {n j : ℕ} (h : j < n) :
    WellFounded (RootStep B (padded s n) (bound B s n j)) := by
  let K := bound B s n j
  let Q := B.crit (s ∅)
  let R := RootStep B (padded s n) K
  let rank := probe B (s ∅)
  have wf : WellFounded (InvImage (· < ·) rank) := InvImage.wf rank wellFounded_lt
  have main (z : B.A) : ∀ m, n ≤ m → ∀ (F : Finset X) (x : B.A),
      (∃ t, z = term B (padded s m F) t) → Agree B K z x → Acc R (F,x) := by
    induction z using wf.induction with
    | h z ih =>
      intro m l F x named eq
      constructor
      rintro ⟨G,y⟩ ⟨e,_,active,d⟩
      change F ⊆ G at e
      change B.crit x < K at active
      change y = B.app x (padded s n G) at d
      subst y
      have live : B.crit z < Q :=
        (eq.crit (.inr active.le)).trans_lt (active.trans (v.below h))
      have atG := name_above L v (end_mono e m) named
      have decrease := v.fresh_drop (tip_high G m) z atG live
      let g := padded s (m+1) G
      refine ih (B.app z g) decrease (m+1) (l.trans (Nat.le_succ _)) G _ ?_
        (eq.app (v.padded_agree G h (l.trans (Nat.le_succ _))))
      have sub : endSupport G m ⊆ endSupport G (m+1) := Finset.subset_insert _ _
      obtain ⟨t,a⟩ := name_above L v sub atG
      exact ⟨.dot t .gen,by rw [a];rfl⟩
  refine ⟨fun ⟨F,x⟩ => ?_⟩
  by_cases e : ∃ t, x = term B (padded s n F) t
  · exact main x n le_rfl F x e (.refl _ _)
  exact .intro _ fun _ u => (e u.2.1).elim

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.adaptive
