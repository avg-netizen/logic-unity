import LogicUnity.CrossRepo.JointPinsCardinalUnaryChart

/-!
# Realization of arbitrary ordered embedding algebras on a shift domain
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

namespace Unary
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


variable {a b d t : IterUlt M} {k m : ℕ}

open RealizePair (slots slots_below slots_shift slots_seed slot_agree range_iff)
variable {e : ℕ → IterUlt M} {g h : Ω → Ω}

open Full.Thin (trim)
variable {B : Columns.Tails Ω}

variable {A : Atlas M H} {C : Atlas.Code A}
variable {X Y D Z T : Set (IterUlt M)} {w : ℕ → IterUlt M} {S : Set ℕ}
local notation "O" => AnySlot.zero M

namespace Domain
variable (v : Domain D) (L : D ≃o X)

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

variable (B : EmbeddingAlgebra.{0,v} ℕ)

def algebra : EmbeddingAlgebra.{u,v} X where
  A := B.A
  app := B.app
  ld := B.ld
  act a := v.act L (B.act_strictMono a)
  crit a := v.index L (B.crit a)
  act_strictMono a := v.strict L _
  crit_lt a := by rw [v.point];exact v.index_mono _ (B.crit_lt a)
  crit_fix a := v.fix L _ (B.crit_fix a)
  crit_app a b := by rw [v.point,B.crit_app]
  act_app a b := v.law L _ _ _ _ (B.act_app a b)

local notation "U" => v.algebra L B

def composition (C : ComposeLaws B) : ComposeLaws U where
  comp := C.comp
  act_comp a b x := by
    change v.act L (B.act_strictMono (C.comp a b)) x =
      v.act L (B.act_strictMono a) (v.act L (B.act_strictMono b) x)
    rw [←v.comp]
    exact congrFun ((v.faithful L _ _).mpr (funext (C.act_comp a b))) x
  crit_comp a b := by
    change v.index L (B.crit (C.comp a b)) = min (v.index L (B.crit a)) (v.index L (B.crit b))
    rw [C.crit_comp,(v.index_mono L).monotone.map_min]

theorem laws {C : ComposeLaws B} (h : Laver B C) :
    Laver U (v.composition L B C) := ⟨h.assoc,h.left,h.right,h.braid⟩

theorem injective (a : Function.Injective B.act) : Function.Injective (U).act :=
  fun _ _ e => a ((v.faithful L _ _).mp e)

theorem locally_finite : RealizePair.LocallyFinite (Set.range (U).crit) := by
  intro y
  apply (v.finite L y).subset
  rintro _ ⟨⟨a,rfl⟩,l⟩
  exact ⟨⟨B.crit a,rfl⟩,l⟩

theorem orbit (a : B.A) (n : ℕ) : kappa U a n = v.index L (kappa B a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kappa,ih]
    exact v.point L (B.act_strictMono a) _

theorem word (a : B.A) (n : ℕ) : uWord U a n = (uWord B a n : B.A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [uWord,ih];rfl

end Domain
end Unary
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Domain.algebra
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Domain.composition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Domain.laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Domain.injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Domain.locally_finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Domain.orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Unary.Domain.word
