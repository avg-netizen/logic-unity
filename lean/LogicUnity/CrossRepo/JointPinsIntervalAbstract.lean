import LogicUnity.CrossRepo.JointPinsIntervalAxis

/-!
# The complete partial multiplication table on all interval words

The finite test, actual equality and equality of actions agree in
every pointed algebra over a well-order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge RealizeQiSource
namespace Intervals
universe u v
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {B : EmbeddingAlgebra X}
  (z : B.A) {a b c d i q : ℕ}
local notation "ax" => kappa B z
local notation "J" => uWord B z
namespace Abstract
variable {x y t : Segment}


def name (x : Segment) := W z x.lo x.hi
def act (x : Segment) := B.act (name z x)

theorem critW (h : a < b) : B.crit (W z a b) = ax a := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst b
      rw [one,crit_uWord]
    rw [advance z e,B.crit_app,ih e,orbit_shift,if_pos (Nat.lt_succ_self _)]

theorem crit (x : Segment) : B.crit (name z x) = ax x.lo := critW z x.lt

theorem positive (p : x.prod y = some t) :
    B.app (name z x) (name z y) = name z t := by
  unfold Segment.prod at p
  split_ifs at p with l h m n r <;> cases p
  · exact far z x.lt l y.lt
  · change B.app (W z x.lo x.hi) (W z y.lo y.hi) = W z x.hi (y.hi+1)
    rw [←m,equal_start z x.lt h]
  · exact nested z x.lt n h
  change B.app (W z x.lo x.hi) (W z y.lo y.hi) = W z y.lo (y.hi+1)
  rw [r.2,one,←r.1,insert z y.lt le_rfl]

theorem graph : Axis (ax) (act z) := by
  apply axis (kappa_strictMono B z) (fun x => (B.act_strictMono _).comp (kappa_strictMono _ _))
  · intro x i h
    apply B.crit_fix
    rw [crit]
    exact kappa_strictMono _ _ h
  · intro x
    have t := congrArg B.crit (diagonal z x.lt)
    rw [B.crit_app,critW z x.lt,crit_uWord] at t
    exact t
  intro x i h
  have t := congrArg B.crit (subsequent z x.lt h)
  rw [B.crit_app,crit_uWord,crit_uWord] at t
  exact t

theorem complete : Complete (ax) (act z) := by
  refine ⟨graph z,?_⟩
  intro x y t p q
  simp only [Square,act,←positive z p,B.act_app]

theorem injective : Function.Injective (name z) :=
  fun _ _ h => (graph z).faithful (congrArg B.act h)

theorem actions :
    B.act (B.app (name z x) (name z y)) = B.act (name z t) ↔ x.prod y = some t := by
  refine ⟨fun e => ?_,fun p => congrArg B.act (positive z p)⟩
  apply (complete z).fits.mpr
  have p := Products.Abstract.crit_same e
  rw [B.crit_app,crit,crit] at p
  refine ⟨p,fun q => ?_⟩
  simp only [Square,act,←e,B.act_app]

theorem exact : B.app (name z x) (name z y) = name z t ↔ x.prod y = some t :=
  ⟨fun e => (actions z).mp (congrArg B.act e),positive z⟩

theorem transfer {Y : Type v} [LinearOrder Y] {s : ℕ → Y} {F : Segment → Y → Y}
    (v : Complete s F) :
    B.app (name z x) (name z y) = name z t ↔ Probe s F x y t :=
  (exact z).trans v.probe.symm

end Abstract

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Abstract.crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Abstract.positive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Abstract.complete
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Abstract.injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Abstract.actions
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Abstract.exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Abstract.transfer
