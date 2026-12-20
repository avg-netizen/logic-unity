import LogicUnity.CrossRepo.JointPinsCardinalFiniteWellFounded

/-!
# A layout for the permitted insertions

The normal measure gives a bound for all the earlier small supports.
Recursion on the restricted well-founded comparison supplies the
same rank to either presentation across a permitted insertion.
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
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}
variable {a b : Ω} {F : Finset Ω} {n i j k r : ℕ}
variable {g : Ω → State Ω → Ω} {t : ℕ → Ω}
local notation "ax" => kappa D z
local notation "lev" => Blocks.floor (kappa D z)

structure Plan (z : D.A) (r : ℕ) (g : Ω → State Ω → Ω) : Prop where
  high : ∀ a x, a < g a x
  mono : ∀ a x y, Below a x.1 → Drop z r x y → g a x < g a y
  along : ∀ a x b, pos x.1 b ≤ r → g a (add z x b) = g a x

def options (a : Ω) (x : State Ω) (f : ∀ y, Drop z r y x → Ω) :=
  {b | a < b ∧ ∀ y, Below a y.1 → ∀ u, f y u < b}

theorem available (M : NormalMeasure Ω) (a : Ω) (x : State Ω) (f : ∀ y, Drop z r y x → Ω) :
    (options a x f).Nonempty := by
  classical
  let V (y : State Ω) := if u : Drop z r y x then f y u else a
  obtain ⟨b,l,m⟩ := M.U.nonempty_of_mem (M.U.inter_mem (M.tail a) (big M a V))
  refine ⟨b,l,fun y h u => ?_⟩
  simpa only [V,dif_pos u] using m y h

theorem plan (M : NormalMeasure Ω) (v : Decreasing z r) :
    ∃ g : Ω → State Ω → Ω, Plan z r g := by
  have w := wellFounded (X:=Ω) v
  let P (a : Ω) (x : State Ω) (f : ∀ y, Drop z r y x → Ω) :=
    wellFounded_lt.min (options a x f) (available M a x f)
  let g (a : Ω) := w.fix (P a)
  have eq (a x) : g a x = P a x (fun y _ => g a y) := w.fix_eq _ _
  have mem (a x) : g a x ∈ options (z:=z) (r:=r) a x (fun y _ => g a y) := by
    conv_rhs => rw [eq]
    exact wellFounded_lt.min_mem _ _
  have small (a x) (b : Ω) (h : b ∈ options (z:=z) (r:=r) a x (fun y _ => g a y)) : g a x ≤ b := by
    rw [eq]
    exact wellFounded_lt.min_le h
  refine ⟨g,fun a x => (mem a x).1,fun a x y l m => (mem a y).2 x l m,fun a x b h => ?_⟩
  apply le_antisymm
  · apply small
    exact ⟨(mem a x).1,fun y l u => (mem a x).2 y l ((Drop.along z x y h).mp u)⟩
  apply small
  exact ⟨(mem a (add z x b)).1,
    fun y l u => (mem a (add z x b)).2 y l ((Drop.along z x y h).mpr u)⟩

namespace Plan
variable (v : Plan z r g)
include v

theorem inc (l : Below a F) : StrictMono (fun i => g a (F,i)) :=
  fun _ _ b => v.mono a _ _ l (Drop.fiber z r F b)

theorem fresh_eq (h : b ∉ F) (l : pos F b ≤ r) (i : ℕ) :
    g a (insert b F,step z (pos F b) i) = g a (F,i) := by
  rw [←fresh z h,v.along _ _ _ l]

end Plan

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.plan
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Plan.inc
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.Plan.fresh_eq
