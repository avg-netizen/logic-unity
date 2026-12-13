import LogicUnity.Lanes.AstraA8.FloorBands

/-! In each of the run-nine tests both endpoints must lie outside
the actual floor. Record the global equivalence after each restriction. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA7 (Floor.F Stages.startTape)
open RawRelativeClosure RawNodeProjection RawUnderExact

def OutsideFloor (x : Checked) := ¬InFloor x

theorem outside_side (s : Side) (i : ℕ) :
    MovingSide s i=InRegion OutsideFloor (MovingSide s i) := by
  funext y x
  apply propext
  refine ⟨fun e=>?_,And.left⟩
  have a : FixedCut y x := e.1.1.1.1
  exact ⟨e,fun h=>floor_no_exposed h a.2.1,fun h=>floor_no_exposed h a.2.2.1⟩

theorem outside_remote : Remote=InRegion OutsideFloor Remote := by
  funext y x
  apply propext
  exact ⟨fun e=>⟨e,fun h=>floor_no_remote h e,fun h=>floor_no_exposed h e.1.2.2.1⟩,And.left⟩

theorem after_floor_split : LateClosure Six ↔
    (∀ i, WellFounded (MovingSide .early i) ∧
      WellFounded (InRegion OutsideFloor (MovingSide .split i))) ∧ WellFounded Remote := by
  simp only [split_ninth,←outside_side]

theorem after_floor_early : LateClosure Six ↔
    (∀ i, WellFounded (InRegion OutsideFloor (MovingSide .early i)) ∧
      WellFounded (InRegion OutsideFloor (MovingSide .split i))) ∧ WellFounded Remote := by
  simp only [split_ninth,←outside_side]

theorem after_floor_remote : LateClosure Six ↔
    (∀ i, WellFounded (InRegion OutsideFloor (MovingSide .early i)) ∧
      WellFounded (InRegion OutsideFloor (MovingSide .split i))) ∧
    WellFounded (InRegion OutsideFloor Remote) := by
  simp only [split_ninth,←outside_side,←outside_remote]

theorem floor_gap :
    ¬Six Floor.F ∧ Under Floor.F (Stages.startTape 1) ∧
    Raw.case (Stages.startTape 1)=.M ∧ Ranked (Stages.startTape 1).dropLast ∧
    ¬Six (Stages.startTape 1) :=
  ⟨fun h=>(show ¬Clean Floor.F by decide) h.2.1,
    .pre .self (List.prefix_append ..) (by decide),by decide,
    colored_ranked (by decide),fun h=>(show ¬Clean (Stages.startTape 1) by decide) h.2.1⟩

#print axioms outside_side
#print axioms outside_remote
#print axioms after_floor_split
#print axioms after_floor_early
#print axioms after_floor_remote
#print axioms floor_gap
end LogicUnity.Lanes.AstraA8.Transform

