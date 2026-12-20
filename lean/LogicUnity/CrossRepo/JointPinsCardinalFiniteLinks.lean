import LogicUnity.CrossRepo.JointPinsCardinalFiniteThin

/-!
# The strict comparison needed by a finite set of omissions

A reachability step can change the support at one of the permitted
positions, or stay in place. Values are compared in the original
common-support order throughout.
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

inductive Link (n : ℕ) : Finset X → Finset X → Prop
  | same (F : Finset X) : Link n F F
  | up (F : Finset X) (a : X) (l : pos F a ≤ n) : Link n F (insert a F)
  | down (F : Finset X) (a : X) (l : pos F a ≤ n) : Link n (insert a F) F

def Hop (z : D.A) (n : ℕ) (x y : State X) := Weak z x y ∧ Link n x.1 y.1

def Reach (z : D.A) (n : ℕ) (x y : State X) := Relation.ReflTransGen (Hop z n) x y

def Drop (z : D.A) (n : ℕ) (x y : State X) := Less z x y ∧ Reach z n x y

theorem Reach.refl : Reach z n x x := Relation.ReflTransGen.refl

theorem Reach.trans (h : Reach z n x y) (g : Reach z n y t) : Reach z n x t :=
  Relation.ReflTransGen.trans h g

theorem Reach.weak (h : Reach z n x y) : Weak z x y := by
  unfold Reach at h
  induction h with
  | refl => exact .refl
  | tail _ p ih => exact ih.trans p.1

theorem Reach.insert (z : D.A) (x : State X) (l : pos x.1 a ≤ n) :
    Reach z n x (add z x a) ∧ Reach z n (add z x a) x := by
  constructor
  · apply Relation.ReflTransGen.single
    refine ⟨?_,?_⟩
    · rw [Weak,add_left]
      exact refl_false _ _
    rw [mem_add]
    exact Link.up _ _ l
  apply Relation.ReflTransGen.single
  refine ⟨?_,?_⟩
  · rw [Weak,add_iff]
    exact refl_false _ _
  rw [mem_add]
  exact Link.down _ _ l

theorem Drop.along (z : D.A) (x y : State X) (l : pos x.1 a ≤ n) :
    Drop z n y (add z x a) ↔ Drop z n y x := by
  obtain ⟨p,q⟩ := Reach.insert z x l
  rw [Drop,Drop,add_iff]
  exact and_congr_right' ⟨fun h => h.trans q,fun h => h.trans p⟩

theorem Drop.fiber (z : D.A) (n : ℕ) (F : Finset X) (l : i < j) :
    Drop z n (F,i) (F,j) :=
  ⟨(Full.Limit.fiber z F _ _).mpr l,
    Relation.ReflTransGen.single ⟨fun h => l.asymm ((Full.Limit.fiber z F _ _).mp h),Link.same F⟩⟩

theorem Drop.trans (h : Drop z n x y) (g : Drop z n y t) : Drop z n x t :=
  ⟨Full.Limit.trans z h.1 g.1,h.2.trans g.2⟩

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Reach.weak
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Drop.along
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Drop.fiber
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Drop.trans
