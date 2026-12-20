import LogicUnity.CrossRepo.JointPinsIntervalTest

/-!
# Recognition by a cut and three square tests

The test at the left factor's cut detects a boundary jump of length
greater than one. The preceding seed detects separated intervals
in the wrong order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Intervals
universe u v
variable {X : Type u} [LinearOrder X] {s : ℕ → X} {F : Segment → X → X}
  {x y z : Segment}

def Square (F : Segment → X → X) (x y z : Segment) (p : X) :=
  F z (F x p) = F x (F y p)

structure Probe (s : ℕ → X) (F : Segment → X → X) (x y z : Segment) : Prop where
  cut : F x (s y.lo) = s z.lo
  first : Square F x y z (s y.lo)
  boundary : Square F x y z (s x.lo)
  previous : Square F x y z (s (x.lo-1))

namespace Probe
variable (p : Probe s F x y z) (v : Axis s F)
include p v

theorem next : F x (s y.hi) = s z.hi := by
  have e := p.first
  rw [Square,p.cut,v.first,v.first] at e
  exact e.symm

theorem near : x.lo ≤ y.hi := by
  by_contra! l
  have a := v.inc.injective ((v.early x (y.lt.trans l)).symm.trans p.cut)
  have b := v.inc.injective ((v.early x l).symm.trans (p.next v))
  have u := Segment.ext a b
  subst z
  have e := p.previous
  rw [Square,v.early x (by omega : x.lo - 1 < x.lo),v.late y (by omega : y.hi ≤ x.lo-1),
    Nat.sub_add_cancel (by omega : 1 ≤ x.lo),v.first] at e
  exact x.lt.ne (v.inc.injective e)

theorem adjacent (l : y.hi = x.lo) : x.hi = x.lo+1 := by
  have t := p.next v
  rw [l,v.first] at t
  have g := v.inc.injective t
  have e := p.boundary
  rw [Square,v.first,v.late z (by omega : z.hi ≤ x.hi),v.late y l.le] at e
  have h := (v.read _ _ _).mp e.symm
  have u := x.lt
  unfold Segment.acts at h
  omega

theorem recognized : x.prod y = some z :=
  Segment.arithmetic ((v.read _ _ _).mp p.cut) ((v.read _ _ _).mp (p.next v))
    (p.near v) (p.adjacent v)

end Probe

structure Complete (s : ℕ → X) (F : Segment → X → X) : Prop extends Axis s F where
  squares : ∀ x y z, x.prod y = some z → ∀ a, Square F x y z a

namespace Complete
variable (v : Complete s F)
include v

theorem probe : Probe s F x y z ↔ x.prod y = some z :=
  ⟨fun p => p.recognized v.toAxis,fun l =>
    ⟨(v.read _ _ _).mpr (Segment.hit l),v.squares _ _ _ l _,v.squares _ _ _ l _,
      v.squares _ _ _ l _⟩⟩

theorem fits : x.prod y = some z ↔ F x (s y.lo) = s z.lo ∧ ∀ a, Square F x y z a :=
  ⟨fun h => ⟨(v.probe.mpr h).cut,v.squares _ _ _ h⟩,
    fun h => v.probe.mp ⟨h.1,h.2 _,h.2 _,h.2 _⟩⟩

theorem none : x.prod y = none ↔ ∀ z, ¬ Probe s F x y z := by
  simp only [v.probe]
  cases x.prod y <;> simp

end Complete

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Probe.near
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Probe.adjacent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Probe.recognized
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Complete.probe
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Complete.fits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Complete.none
