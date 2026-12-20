import LogicUnity.CrossRepo.JointPinsFullShift

/-!
# Lifting a whole embedding algebra and both operations

The carrier of elements is unchanged. Only their action and critical
points are moved into the new well-order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
variable {X : Type v} [LinearOrder X] [WellFoundedLT X]
  (h : SeedHull H) (e : H ≃o X)
variable (B : EmbeddingAlgebra.{0,w} ℕ)

def algebra : EmbeddingAlgebra.{v,w} X where
  A := B.A
  app := B.app
  ld := B.ld
  act a := push h e (B.act_strictMono a)
  crit a := point h e (B.crit a)
  act_strictMono a := (elementary h e _).mono
  crit_lt a := (mover h e _ (B.crit_fix a) (B.crit_lt a)).moves
  crit_fix a := (mover h e _ (B.crit_fix a) (B.crit_lt a)).fix
  crit_app a b := by rw [at_point,B.crit_app]
  act_app a b := law h e _ _ _ _ (B.act_app a b)

def composition (C : ComposeLaws B) : ComposeLaws (algebra h e B) where
  comp := C.comp
  act_comp a b x := by
    change push h e (B.act_strictMono (C.comp a b)) x =
      push h e (B.act_strictMono a) (push h e (B.act_strictMono b) x)
    rw [←comp]
    exact congrFun ((faithful h e _ _).mpr (funext (C.act_comp a b))) x
  crit_comp a b := by
    change point h e (B.crit (C.comp a b)) =
      min (point h e (B.crit a)) (point h e (B.crit b))
    rw [C.crit_comp,(point_mono h e).monotone.map_min]

theorem laws {C : ComposeLaws B} (L : Laver B C) :
    Laver (algebra h e B) (composition h e B C) := ⟨L.assoc,L.left,L.right,L.braid⟩

theorem eq_iff (a b : B.A) :
    (algebra h e B).act a = (algebra h e B).act b ↔ B.act a = B.act b :=
  faithful h e (B.act_strictMono a) (B.act_strictMono b)

theorem injective (b : Function.Injective B.act) : Function.Injective (algebra h e B).act :=
  fun a c l => b ((eq_iff h e B a c).mp l)

theorem locally_finite : LocallyFinite (Set.range (algebra h e B).crit) := by
  intro y
  apply (finite h e y).subset
  rintro _ ⟨⟨a,rfl⟩,l⟩
  exact ⟨⟨B.crit a,rfl⟩,l⟩

theorem joint (a : B.A) :
    Mover ((algebra h e B).act a) ((algebra h e B).crit a) :=
  mover h e _ (B.crit_fix a) (B.crit_lt a)

theorem elem (a : B.A) : Elementary ((algebra h e B).act a) :=
  elementary h e (B.act_strictMono a)

theorem image (a : B.A) : MoverI ((algebra h e B).act a) ((algebra h e B).crit a) :=
  (elem h e B a).mover (joint h e B a).fix (joint h e B a).moves

theorem orbit (a : B.A) (n : ℕ) :
    kappa (algebra h e B) a n = point h e (kappa B a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kappa,ih]
    exact at_point h e (B.act_strictMono a) _

theorem word (a : B.A) (n : ℕ) :
    uWord (algebra h e B) a n = (uWord B a n : B.A) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [uWord,ih];rfl

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.algebra
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.composition
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.laws
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.eq_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.locally_finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.joint
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.elem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.word
