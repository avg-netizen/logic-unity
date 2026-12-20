import LogicUnity.CrossRepo.JointPinsCardinalPairThreshold

/-!
# The entire test is the application square inequality

The third map transports the two earlier maps simultaneously. Its
interaction with the square identity gives all mixed laws, including
transitivity of the weak comparison. No totality is used.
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

namespace Duo
variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
variable {V : Moves α} {W : Moves β}
variable {a b d x y z : α} {F G T : Set α} {f : α → β}

theorem square_iff (U : α → α) (u : StrictMono U)
    (a : ∀ x, V.K (V.J x) = V.J (V.J x))
    (b : ∀ x, U (V.J x) = V.J (V.K x))
    (d : ∀ x, U (V.K x) = V.K (V.K x)) :
    Laws V ↔ ∀ x, V.K x ≤ V.J x := by
  refine ⟨Laws.low,fun h => ⟨h,?_,?_,a,?_,?_⟩⟩
  · intro x y e
    have t : V.K x = V.J x := by
      apply V.jm.injective
      rw [←b,←a,e,d]
    exact V.km.injective (t.trans e)
  · intro x y z t
    by_contra! o
    have p : V.K y ≤ V.J x := le_of_not_gt o.1
    have q : V.K z ≤ V.J y := le_of_not_gt o.2
    have r := u.monotone q
    rw [d,b] at r
    exact t.not_ge (V.km.le_iff_le.mp ((r.trans (V.jm.monotone p)).trans_eq (a x).symm))
  · intro x
    unfold Moves.Still
    rw [←d,←b,u.injective.eq_iff]
  intro x y
  unfold Moves.Before
  rw [←b,←d,u.lt_iff_lt]


open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full

variable {B : EmbeddingAlgebra.{0,v} ℕ} {z : B.A} {e : ℕ → IterUlt M}

theorem square (B : EmbeddingAlgebra.{0,v} ℕ) (z : B.A) :
    Laws (pair B z) ↔ ∀ x, B.act (B.app z z) x ≤ B.act z x := by
  refine square_iff (B.act (uWord B z 2)) (B.act_strictMono _)
    (fun x => B.act_app z z x) (fun x => B.act_app z (B.app z z) x) ?_
  intro x
  change B.act (uWord B z 2) (B.act (uWord B z 1) x) =
    B.act (uWord B z 1) (B.act (uWord B z 1) x)
  rw [←Products.Abstract.jj z (le_refl 1),B.act_app]

variable (M) in
theorem tracks_square (b : kappa B z 0 = 0) :
    (∃ e : ℕ → I, Tracks {0,1} B z e) ↔ ∀ x, B.act (B.app z z) x ≤ B.act z x :=
  (tracks_iff M b).trans (square B z)

end Duo
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.square_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.square
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Duo.tracks_square
