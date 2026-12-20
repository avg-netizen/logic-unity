import LogicUnity.CrossRepo.JointPinsIntervalExtent

/-!
# Faithful realizations with the same boundary on larger domains

The finite test needs three seed arguments and at most one additional
paired point. Agreement on the extra point detects the missing squares.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
open PairSlots
variable {i j a b c d m n p q : ℕ} {x y z : Segment}
open JointPins ImageMover FactLogic Slots
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {A B : ℕ → X → X}
  {pnt : ℕ → X} {F : Segment → X → X}

structure Represents (pnt : ℕ → X) (F : Segment → X → X) : Prop where
  mono : StrictMono pnt
  carry : ∀ x i, F x (pnt i) = pnt (run x i)
  good : ∀ {x y z}, Hit x y z → Regular x y → ∀ a, Square F x y z a
  pins : ∀ x, Mover (F x) (pnt (P x.lo))
  elem : ∀ x, Elementary (F x)

namespace Represents
variable (v : Represents pnt F)
include v

theorem images (x : Segment) : MoverI (F x) (pnt (P x.lo)) :=
  (v.elem x).mover (v.pins x).fix (v.pins x).moves

theorem axis : Axis (pnt ∘ P) F := by
  refine ⟨v.mono.comp inc,?_,fun x => (v.pins x).mono.comp (v.mono.comp inc)⟩
  intro x i j
  simp only [Function.comp_apply,v.carry,v.mono.injective.eq_iff,graph.read]

theorem point (i : ℕ) : Square F x y z (pnt i) ↔ Square run x y z i := by
  simp only [Square,v.carry,v.mono.injective.eq_iff]

theorem fits :
    (F x (pnt (P y.lo)) = pnt (P z.lo) ∧ ∀ a, Square F x y z a) ↔
      x.prod y = some z ∧ Regular x y := by
  rw [v.carry,v.mono.injective.eq_iff]
  refine ⟨fun h => classification.mp ⟨h.1,fun i => (v.point i).mp (h.2 _)⟩,?_⟩
  rintro ⟨e,r⟩
  exact ⟨(Hit.iff_prod.mpr e).old,v.good (Hit.iff_prod.mpr e) r⟩

theorem finite :
    (Probe (pnt ∘ P) F x y z ∧ Square F x y z (pnt (test x y))) ↔
    F x (pnt (P y.lo)) = pnt (P z.lo) ∧ ∀ a, Square F x y z a := by
  refine ⟨fun h => ?_,fun h => ⟨⟨h.1,h.2 _,h.2 _,h.2 _⟩,h.2 _⟩⟩
  have l := h.1.recognized v.axis
  exact v.fits.mpr ⟨l,Classical.byContradiction fun r =>
    ((Hit.iff_prod.mpr l).bad r).ne ((v.point _).mp h.2)⟩

theorem realizes (h : m ≤ 3) (a : ∀ i, F (gen i) = A i) (b : ∀ i, F (twice i) = B i) :
    Extension m A B F :=
  ⟨a,b,fun {_ _ z} _ _ l t =>
    v.good (Hit.iff_prod.mpr t) ((Hit.iff_prod.mpr t).small (by unfold Short at *;omega))⟩

theorem transport {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
    {G : Segment → Y → Y} (e : X ≃o Y) (l : ∀ x : X, ∃ y, x < y)
    (w : ∀ x a, G x (e a) = e (F x a)) : Represents (e ∘ pnt) G := by
  refine ⟨e.strictMono.comp v.mono,?_,?_,fun x => Products.move_under e (v.pins x) (w x),
    fun x => Products.elementary_under e l (v.elem x) (w x)⟩
  · intro x i
    simp only [Function.comp_apply,w,v.carry]
  intro x y z h r b
  obtain ⟨a,rfl⟩ := e.surjective b
  simp only [Square,w]
  exact congrArg e (v.good h r a)

end Represents

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.images
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.fits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.realizes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Represents.transport
