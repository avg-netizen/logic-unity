import LogicUnity.CrossRepo.JointPinsCardinalBaseRun

/-!
# Carrying an arbitrary embedding algebra to the measured order

The action on elements of the algebra and the two operations are
unchanged. All critical labels are actual joint core points. Only
the critical points below an orbit point have to form a finite set.
The orbit itself can be bounded in the ambient measured order.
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

open ImageMover
variable {D : Set Ω} {p q : ℕ → ℕ} {t : ℕ → Ω} {x y : Ω} {i j : ℕ}


open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)

variable {u' : ℕ → Ω}

namespace Run
variable (R : Run t) (B : EmbeddingAlgebra.{0,v} ℕ)

def transport : EmbeddingAlgebra.{u,v} Ω where
  A := B.A
  app := B.app
  ld := B.ld
  act a := R.act (B.act_strictMono a)
  crit a := t (B.crit a)
  act_strictMono a := (R.elem _).mono
  crit_lt a := (R.moves _ _ (B.crit_fix a) (B.crit_lt a)).moves
  crit_fix a := (R.moves _ _ (B.crit_fix a) (B.crit_lt a)).fix
  crit_app a b := by rw [R.step,B.crit_app]
  act_app a b x := by
    have e : B.act (B.app a b) ∘ B.act a = B.act a ∘ B.act b := funext (B.act_app a b)
    exact congrFun ((R.comp (B.act_strictMono _) (B.act_strictMono _)).symm.trans
      (((R.faithful _ _).mpr e).trans (R.comp _ _))) x

def operation (C : ComposeLaws B) : ComposeLaws (R.transport B) where
  comp := C.comp
  act_comp a b x := congrFun ((((R.faithful _ _).mpr (funext (C.act_comp a b))).trans
    (R.comp _ _))) x
  crit_comp a b := by
    change t (B.crit (C.comp a b)) = min (t (B.crit a)) (t (B.crit b))
    rw [C.crit_comp,R.mono.monotone.map_min]

theorem laws {C : ComposeLaws B} (L : Laver B C) :
    Laver (R.transport B) (R.operation B C) := ⟨L.assoc,L.left,L.right,L.braid⟩

theorem inj (v : Function.Injective B.act) : Function.Injective (R.transport B).act :=
  fun a b h => v ((R.faithful (B.act_strictMono a) (B.act_strictMono b)).mp h)

theorem orbit (z : B.A) (n : ℕ) : kappa (R.transport B) z n = t (kappa B z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kappa,ih]
    exact R.step _ _

theorem finite (k : ℕ) :
    ((Set.range (R.transport B).crit) ∩ Set.Iic (t k)).Finite := by
  apply ((Finset.range (k+1)).finite_toSet.image t).subset
  rintro _ ⟨⟨a,rfl⟩,l⟩
  exact ⟨B.crit a,Finset.mem_range.mpr (Nat.lt_succ_of_le (R.mono.le_iff_le.mp l)),rfl⟩

theorem pin (a : B.A) : Mover ((R.transport B).act a) ((R.transport B).crit a) :=
  R.moves _ _ (B.crit_fix a) (B.crit_lt a)

theorem core (a : B.A) :
    Core ((R.transport B).crit a) ∧ CoreI ((R.transport B).crit a) := R.cores (B.crit a)

theorem image (a : B.A) : MoverI ((R.transport B).act a) ((R.transport B).crit a) :=
  R.images _ _ (B.crit_fix a) (B.crit_lt a)

theorem evaluation (a : B.A) (i : ℕ) : (R.transport B).act a (t i) = t (B.act a i) :=
  R.step _ _

end Run
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.transport
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.operation
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.inj
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.pin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Run.evaluation
