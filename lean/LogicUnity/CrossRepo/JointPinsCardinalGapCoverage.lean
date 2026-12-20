import LogicUnity.CrossRepo.JointPinsCardinalGapNested

/-!
# Native realizations up to the first relevant gap

The critical construction allows every support below the cost at
two. Below the cost at one the same support sits in a completely
invariant critical carrier of a faithful entry realization. Both
assertions are equivalent to totality of the table function in
their respective size ranges.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full (Pattern Frame Solution NativeOn FaithfulOn Matches)
variable {c : Cardinal.{u}} {i : ℕ}

variable (l : ℵ₀ ≤ c) (b : #F ≤ c)
include l b

theorem native (d : c < cost M 2) : FTotal ↔ NativeOn ∅ F c := by
  constructor
  · intro t
    let L := leveled_of_F t
    obtain ⟨Y,m,h,w⟩ := PairSlots.reflect_hull l b
    obtain ⟨R,e,_⟩ := frames w.toSeedHull
    let a := e _ (((test (kappa_strictMono _ _) (Full.at_zero L) (critical L)).mpr d).mono h)
    let B := Full.algebra w.toSeedHull (Full.Source.chart a) (RealizeQiUniversality.initial L)
    let C := Full.composition w.toSeedHull (Full.Source.chart a) _ (ops L)
    have k : Laver (RealizeQiUniversality.initial L) (ops L) := laver _
    have p : Pattern Y _ B (root L) := Full.Source.pattern _ _ a w
    exact ⟨Y,_,B,C,root L,m,mk_range_le.trans h,p,Full.laws _ _ _ k,
      Subtype.strictMono_coe _,p.seeds,fun _ v => v.elim⟩
  rintro ⟨_,_,_,_,_,_,_,p,_⟩
  exact p.forces

theorem joint (d : c < cost M 1) : FTotal ↔
    ∃ (Y G A : Set I) (B : EmbeddingAlgebra.{u,0} G) (C : ComposeLaws B) (z : B.A)
      (D : EmbeddingAlgebra.{u,0} A) (e : ComposeLaws D) (x : D.A)
      (m : B.A → D.A), F ⊆ Y ∧ #A ≤ c ∧ Nested Y G A B C z D e x m := by
  constructor
  · intro t
    let L := leveled_of_F t
    obtain ⟨Y,m,h,w⟩ := PairSlots.reflect_hull l b
    obtain ⟨R,e,_⟩ := frames w.toSeedHull
    let a := e _ (((test (Full.generator L).mono (Full.generator L).zero (entry L)).mpr d).mono h)
    obtain ⟨B,C,z,D,k,x,j,u⟩ := nested L a w
    exact ⟨Y,_,_,B,C,z,D,k,x,j,m,mk_range_le.trans h,u⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,w⟩
  exact w.small.forces

theorem faithful (d : c < cost M 1) : FTotal ↔ FaithfulOn ∅ F c := by
  constructor
  · intro h
    obtain ⟨Y,_,A,_,_,_,D,k,x,_,m,r,w⟩ := (joint l b d).mp h
    exact ⟨Y,A,D,k,x,m,r,w.large,Subtype.strictMono_coe _,w.large.seeds,fun _ v => v.elim⟩
  intro t
  exact (native l b (d.trans_le (increasing M (by decide)))).mpr t.native

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.joint
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.faithful
