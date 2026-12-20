import LogicUnity.CrossRepo.JointPinsIntervalReplies
import LogicUnity.CrossRepo.RealizePairCalibration

/-!
# A faithful action of every increasing slot map on a copy of a native hull

Order conjugacy carries the two mover structures and the whole
composition action. The named points detect equality and the strictly
bounded critical sets are finite.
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


def point := e ∘ h.point

def push (a : StrictMono p) := e ∘ h.act a ∘ e.symm

theorem along (a : StrictMono p) (x : H) : push h e a (e x) = e (h.act a x) := by
  simp [push]

theorem point_mono : StrictMono (point h e) := e.strictMono.comp h.point_strict

theorem at_point (a : StrictMono p) (i : ℕ) :
    push h e a (point h e i) = point h e (p i) := by
  rw [point,Function.comp_apply,along,h.act_point];rfl

theorem beyond (x : X) : ∃ i, x < point h e i := by
  obtain ⟨a,rfl⟩ := e.surjective x
  obtain ⟨i,l⟩ := h.cofinal a
  exact ⟨i,e.strictMono l⟩

theorem finite : LocallyFinite (Set.range (point h e)) :=
  (RealizePair.finite_range (point_mono h e)).mpr (beyond h e)

theorem faithful (a : StrictMono p) (b : StrictMono q) :
    push h e a = push h e b ↔ p = q := by
  refine ⟨fun l => ?_,by rintro rfl;rfl⟩
  funext i
  apply (point_mono h e).injective
  rw [←at_point h e a,←at_point h e b,l]

theorem comp (a : StrictMono p) (b : StrictMono q) (x : X) :
    push h e (a.comp b) x = push h e a (push h e b x) := by
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [along,along,along,h.act_comp]

theorem law (a : StrictMono p) (b : StrictMono q) (c : StrictMono r) {t : ℕ → ℕ}
    (d : StrictMono t) (w : ∀ i, p (q i) = r (t i)) (x : X) :
    push h e a (push h e b x) = push h e c (push h e d x) := by
  rw [←comp,←comp,(faithful h e _ _).mpr (show p ∘ q = r ∘ t from funext w)]

theorem elementary (a : StrictMono p) : Elementary (push h e a) := by
  have l : ∀ x : H, ∃ y, x < y := by
    intro x
    obtain ⟨i,v⟩ := h.cofinal x
    exact ⟨_,v⟩
  exact Products.elementary_under e l (h.elementary a) (along h e a)

theorem mover (a : StrictMono p) (l : ∀ j < i, p j = j) (m : i < p i) :
    Mover (push h e a) (point h e i) :=
  Products.move_under e (h.moverE a l m) (along h e a)

theorem signed (a : StrictMono p) (n : ℕ) (x y : ℕ → X) :
    E n x y ↔ E n (push h e a ∘ x) (push h e a ∘ y) :=
  (Products.iso_rows e.symm n x y).trans ((h.signed a n _ _).trans
    (Products.iso_rows e _ _ _))

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.at_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.beyond
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.law
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.elementary
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.mover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.signed
