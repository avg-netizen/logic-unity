import LogicUnity.CrossRepo.JointPinsCardinalAnySigned

/-!
# Literal agreement with one omission, with arbitrary initial gaps

Every embedding algebra on the natural numbers with the prescribed
root at zero lifts to the desired reflective carrier and has the
given word acting as the actual omission on that whole carrier.
Faithful actions remain faithful.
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

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a b d t : IterUlt M} {k m : ℕ}

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full

variable (B : EmbeddingAlgebra.{0,v} ℕ) (z : B.A)
local notation "p₀" => kappa B z

theorem indices (b : p₀ 0 = 0) : Preserves n p₀ (B.act (uWord B z n)) := by
  refine ⟨⟨kappa_strictMono _ _,b⟩,B.act_strictMono _,?_,fun i => orbit_shift z n i⟩
  intro i h
  apply B.crit_fix
  rw [crit_uWord]
  exact h

theorem transport (d : PairSlots.Reflect H) (m : First.Small H)
    (b : p₀ 0 = 0) {L : ComposeLaws B} (j : Laver B L) :
    ∃ (X : Set I) (A : EmbeddingAlgebra.{u,v} X) (C : ComposeLaws A) (w : A.A),
      #X ≤ #H ∧ Pattern H X A w ∧ Laver A C ∧ Matches {n} X A w ∧
      (Function.Injective B.act → Solution H X A C w) := by
  obtain ⟨f,v,r⟩ := (indices B z (n:=n) b).frame m d.toSeedHull
  let D := algebra v.toSeedHull (Source.chart v) B
  have a : Pattern H (Set.range f) D z := Source.pattern _ _ v d
  have g := Full.laws v.toSeedHull (Source.chart v) B j
  refine ⟨_,D,_,z,mk_range_le,a,g,Later.track B z v r,fun i => ?_⟩
  have k := Full.injective v.toSeedHull (Source.chart v) B i
  exact ⟨a,g,k,fun d b => k.eq_iff.trans (free D z (leveled_of_F a.forces) d b)⟩

end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.indices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.transport
