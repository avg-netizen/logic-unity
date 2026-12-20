import LogicUnity.CrossRepo.JointPinsWellorderTreeRank

/-!
# Making the refutation choice countable

A failed bound selects one adjacent variable and a label. The
selected edge decreases the rank for every admissible next bound.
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
variable {P : Problem} {i : ℕ} {a : α}

abbrev Move := ℕ × Option ℕ

def Edge (P : Problem) (i : ℕ) : Move → Prop
| (j, none) => P.lt j i
| (j, some k) => P.move k i j

def Permits (f : ℕ → α → α) (a : α) : Option ℕ → α → Prop
| none, b => b < a
| some k, b => b ≤ f k a

def Wins (P : Problem) (f : ℕ → α → α) (i : ℕ) (a : α) (c : Move) :=
  P.Edge i c ∧ ∀ b, Permits f a c.2 b →
    Nonempty (Refutation P f c.1 b) ∧ P.rank f c.1 b < P.rank f i a

theorem wins (m : ∀ i, Monotone (f i)) (h : Nonempty (Refutation P f i a)) :
    ∃ c : Move, P.Wins f i a c := by
  obtain ⟨d,l⟩ := attained_rank h
  cases d with
  | smaller i a j u d =>
    refine ⟨(j,none),u,?_⟩
    intro b t
    change b < a at t
    refine ⟨⟨d b t⟩,(rank_le m (d b t)).trans_lt (lt_of_lt_of_le ?_ l)⟩
    rw [Refutation.height]
    exact (Order.lt_succ _).trans_le (Ordinal.le_iSup _ (⟨b,t⟩ : Set.Iio a))
  | image i a k j u d =>
    refine ⟨(j,some k),u,?_⟩
    intro b t
    change b ≤ f k a at t
    refine ⟨⟨d b t⟩,(rank_le m (d b t)).trans_lt (lt_of_lt_of_le ?_ l)⟩
    rw [Refutation.height]
    exact (Order.lt_succ _).trans_le (Ordinal.le_iSup _ (⟨b,t⟩ : Set.Iic (f k a)))

end Problem

end Bounds

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Bounds.Problem.wins
