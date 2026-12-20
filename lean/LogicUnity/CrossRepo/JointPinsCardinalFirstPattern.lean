import LogicUnity.CrossRepo.JointPinsCardinalFirstSigned

/-!
# The algebra generator agrees on the entire new order

The critical sequence of every embedding algebra on the naturals
satisfies exactly the index equation used in the order recursion.
The resulting algebra retains its Laver identities and, when given,
the faithfulness of its action.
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

namespace First
variable {H F G K : Set (IterUlt M)} {x y : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full


variable (B : EmbeddingAlgebra.{0,v} ℕ) (z : B.A)
variable {f : H → IterUlt M}
local notation "p₀" => kappa B z

theorem indices (b : p₀ 0 = 0) : Axis p₀ (B.act z) :=
  ⟨⟨kappa_strictMono _ _,b⟩,B.act_strictMono z,fun _ => rfl⟩

variable (v : Frame (kappa B z) H f)
local notation "U" => algebra v.toSeedHull (Source.chart v) B

theorem track (b : ∀ x : H, f (v.act (B.act_strictMono z) x) = R (f x)) :
    Matches {0} (Set.range f) U z := by
  refine ⟨fun _ _ l => l,Source.orbit_seed B z v,?_⟩
  intro n h x
  obtain rfl : n = 0 := h
  obtain ⟨x,rfl⟩ := (Source.chart v).surjective x
  rw [PairSlots.old_zero]
  change (Full.push v.toSeedHull (Source.chart v) (B.act_strictMono z)
    (Source.chart v x)).val = R (Source.chart v x).val
  rw [Full.along]
  exact b x

theorem lift (d : PairSlots.Reflect H) (m : Small H)
    (b : p₀ 0 = 0) {L : ComposeLaws B} (j : Laver B L) :
    ∃ (X : Set I) (A : EmbeddingAlgebra.{u,v} X) (C : ComposeLaws A) (w : A.A),
      #X ≤ #H ∧ Pattern H X A w ∧ Laver A C ∧ Matches {0} X A w ∧
      (Function.Injective B.act → Solution H X A C w) := by
  obtain ⟨f,v,r⟩ := (indices B z b).frame m d.toSeedHull
  let D := algebra v.toSeedHull (Source.chart v) B
  have a : Pattern H (Set.range f) D z := Source.pattern _ _ v d
  have g := Full.laws v.toSeedHull (Source.chart v) B j
  refine ⟨_,D,_,z,mk_range_le,a,g,track B z v r,fun i => ?_⟩
  have k := Full.injective v.toSeedHull (Source.chart v) B i
  exact ⟨a,g,k,fun d b => k.eq_iff.trans (free D z (leveled_of_F a.forces) d b)⟩

end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.indices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.track
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.lift
