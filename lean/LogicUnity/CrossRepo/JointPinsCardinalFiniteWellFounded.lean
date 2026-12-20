import LogicUnity.CrossRepo.JointPinsCardinalFiniteShort

/-!
# Well-foundedness for insertions in any bounded set of positions

An infinite descent eventually preserves one more final position,
by the short-prefix theorem. Iterating that conclusion would produce
a strictly decreasing sequence of positions in the given well-order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace Segment

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full
open Full.Limit
universe w
variable {X : Type v} [LinearOrder X] {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {F G T : Finset X} {a b : X} {x y t : State X} {i j n m k d : ℕ}

variable {p : WithTop X}
variable {f : ℕ → State X}

theorem Reach.peak (h : Reach z n x y)
    (u : ∀ t, Reach z n x t → Reach z n t y → Thick p n t.1) :
    Peak p x.1 b ↔ Peak p y.1 b := by
  unfold Reach at h
  induction h with
  | refl => rfl
  | @tail y t l r ih =>
    have d : Reach z n y t := Relation.ReflTransGen.single r
    have e : Reach z n x y := l
    exact (ih (fun a w v => u _ w (v.trans d))).trans
      (r.2.peak (u y e d) (u t (e.trans d) .refl))

theorem Along.peak (v : Along z n f i x)
    (h : ∀ t, Along z n f i t → Thick p n t.1) :
    Peak p x.1 b ↔ Peak p (f i).1 b := by
  obtain ⟨j,u⟩ := v.2
  exact v.1.peak fun t s₀ s₁ => h t ⟨s₁,j,u.trans s₀⟩

def Stable (z : D.A) (n : ℕ) (f : ℕ → State X) (p : WithTop X) :=
  ∃ (i : ℕ) (T : Finset X), ∀ x, Along z n f i x → large p x.1 = T

theorem Stable.smaller [WellFoundedLT X] (a : Stable z n f p)
    (v : Decreasing z n) (h : Descending z n f) :
    ∃ q < p, Stable z n f q := by
  obtain ⟨i,T,u⟩ := a
  obtain ⟨j,l,t⟩ := eventual v h u
  obtain ⟨b,d⟩ := (t (f j) (.base ..)).peak
  refine ⟨b,d.low,j,insert b T,fun x e => ?_⟩
  rw [((e.peak t).mpr d).split,u x (e.earlier h l)]

theorem wellFounded [WellFoundedLT X] (v : Decreasing z n) :
    WellFounded (Drop (X:=X) z n) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,d⟩
  have e : Stable z n f ⊤ := by
    refine ⟨0,∅,fun x _ => ?_⟩
    simp [large]
  have a : ∀ p, Stable z n f p → False := by
    intro p
    apply WellFounded.induction wellFounded_lt p
    intro q ih k
    obtain ⟨b,l,t⟩ := k.smaller v d
    exact ih b l t
  exact a _ e

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Reach.peak
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Stable.smaller
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.wellFounded
