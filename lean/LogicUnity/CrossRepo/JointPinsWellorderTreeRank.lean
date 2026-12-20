import LogicUnity.CrossRepo.JointPinsWellorderDerivation

/-!
# Monotone ranks for the failure calculus

The height of a derivation is the supremum of the successors of its
children's heights. Taking the minimum and extending by running
suprema gives a monotone ordinal function on all bounds.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}


namespace Bounds
variable {f : ℕ → α → α}


namespace Problem
variable {P : Problem} {i : ℕ} {a b : α}

open Order

noncomputable def Refutation.height : {i : ℕ} → {a : α} →
    Refutation P f i a → Ordinal.{v}
| _, _, .smaller _ a _ _ d => ⨆ y : Set.Iio a, succ (d _ y.prop).height
| _, _, .image _ a k _ _ d => ⨆ y : Set.Iic (f k a), succ (d _ y.prop).height

theorem Refutation.lower (m : ∀ i, Monotone (f i)) (l : b ≤ a)
    (d : Refutation P f i a) : ∃ e : Refutation P f i b, e.height ≤ d.height := by
  cases d with
  | smaller i a j u d =>
    refine ⟨.smaller i b j u (fun y w => d y (w.trans_le l)),?_⟩
    rw [height,height]
    exact Ordinal.iSup_le fun y => Ordinal.le_iSup _ (⟨y.val,y.prop.trans_le l⟩ : Set.Iio a)
  | image i a k j u d =>
    refine ⟨.image i b k j u (fun y w => d y (w.trans (m k l))),?_⟩
    rw [height,height]
    exact Ordinal.iSup_le fun y => Ordinal.le_iSup _
      (⟨y.val,y.prop.trans (m k l)⟩ : Set.Iic (f k a))

open Classical in
noncomputable def cost (P : Problem) (f : ℕ → α → α) (i : ℕ) (a : α) : Ordinal.{v} :=
  if _h : Nonempty (Refutation P f i a) then
    wellFounded_lt.min _ (Set.range_nonempty (@Refutation.height _ _ f P i a))
  else 0

noncomputable def rank (P : Problem) (f : ℕ → α → α) (i : ℕ) (a : α) : Ordinal.{v} :=
  ⨆ b : Set.Iic a, P.cost f i b.val

theorem monotone_rank (P : Problem) (f : ℕ → α → α) (i : ℕ) : Monotone (P.rank f i) := by
  intro a b l
  exact Ordinal.iSup_le fun y => Ordinal.le_iSup
    (fun x : Set.Iic b => P.cost f i x.val) ⟨y.val,y.prop.trans l⟩

theorem rank_le (m : ∀ i, Monotone (f i)) (d : Refutation P f i a) :
    P.rank f i a ≤ d.height := by
  apply Ordinal.iSup_le
  intro b
  obtain ⟨e,w⟩ := d.lower m b.prop
  have t : Nonempty (Refutation P f i b.val) := ⟨e⟩
  rw [cost,dif_pos t]
  exact (wellFounded_lt.min_le (Set.mem_range_self e)).trans w

theorem attained_rank (h : Nonempty (Refutation P f i a)) :
    ∃ d : Refutation P f i a, d.height ≤ P.rank f i a := by
  have u := wellFounded_lt.min_mem _ (Set.range_nonempty (@Refutation.height _ _ f P i a))
  obtain ⟨d,w⟩ := u
  have l : P.cost f i a ≤ P.rank f i a :=
    Ordinal.le_iSup (fun y : Set.Iic a => P.cost f i y.val) ⟨a,le_rfl⟩
  rw [cost,dif_pos h] at l
  exact ⟨d,w.trans_le l⟩

end Problem

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.Refutation.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.monotone_rank
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.rank_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.attained_rank
