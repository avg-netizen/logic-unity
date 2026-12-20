import LogicUnity.CrossRepo.JointPinsCardinalLaterOrder

/-!
# Literal omission on a full carrier after any consecutive prefix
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

namespace Later
open First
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

theorem indices (b : ∀ i ≤ n, p₀ i = i) : At n p₀ (B.act (uWord B z n)) := by
  refine ⟨kappa_strictMono _ _,B.act_strictMono _,b,?_,fun i => orbit_shift z n i⟩
  intro i h
  apply B.crit_fix
  rw [crit_uWord,b _ le_rfl]
  exact h

variable (v : Frame (kappa B z) H f)
local notation "U" => algebra v.toSeedHull (Source.chart v) B

theorem track (b : ∀ x : H, f (v.act (B.act_strictMono (uWord B z n)) x) =
    omitSlot M n (f x)) : Matches {n} (Set.range f) U z := by
  refine ⟨fun _ _ l => l,Source.orbit_seed B z v,?_⟩
  intro i h x
  obtain rfl : i = n := h
  obtain ⟨x,rfl⟩ := (Source.chart v).surjective x
  rw [Full.word]
  change (Full.push v.toSeedHull (Source.chart v) (B.act_strictMono (uWord B z i))
    (Source.chart v x)).val = omitSlot M i (Source.chart v x).val
  rw [Full.along]
  exact b x

theorem lift (d : PairSlots.Reflect H) (m : First.Small H)
    (b : ∀ i ≤ n, p₀ i = i) {L : ComposeLaws B} (j : Laver B L) :
    ∃ (X : Set I) (A : EmbeddingAlgebra.{u,v} X) (C : ComposeLaws A) (w : A.A),
      #X ≤ #H ∧ Pattern H X A w ∧ Laver A C ∧ Matches {n} X A w ∧
      (Function.Injective B.act → Solution H X A C w) := by
  obtain ⟨f,v,r⟩ := (indices B z b).frame m d.toSeedHull
  let D := algebra v.toSeedHull (Source.chart v) B
  have a : Pattern H (Set.range f) D z := Source.pattern _ _ v d
  have g := Full.laws v.toSeedHull (Source.chart v) B j
  refine ⟨_,D,_,z,mk_range_le,a,g,track B z v r,fun i => ?_⟩
  have k := Full.injective v.toSeedHull (Source.chart v) B i
  exact ⟨a,g,k,fun d b => k.eq_iff.trans (free D z (leveled_of_F a.forces) d b)⟩

end Later
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.indices
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.track
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Later.lift
