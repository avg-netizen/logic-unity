import LogicUnity.CrossRepo.JointPinsClosureMovingCut

/-!
# The age following an arbitrary controlled moving input
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}

structure MovingInterval (q d a p c t δ b r u w v : Ω) : Prop extends
    MovingCut hreg q d a p c t δ b r u w where
  age : Age a w v
  upper : v ≤ t
  high : ∀ z < v, z ≤ c
  short : c < v → u = c ∧ w = v
  level : PrefixLevel a v

theorem BeforeCap.interval (D : BeforeCap hreg q d a p c t δ b r u w v) :
    MovingInterval hreg q d a p c t δ b r u w v :=
  ⟨D.moving hreg,D.age,D.upper,D.high,D.short,D.level⟩

theorem MovingCut.roof (D : MovingCut hreg q d a p c t δ b r u w) :
    ∃ v, Age a w v ∧ v ≤ t ∧ (∀ z < v, z ≤ c) ∧
      (c < v → u = c ∧ w = v) ∧ PrefixLevel a v := by
  have a' := D.start hreg
  have c' : PrefixLevel a c := by
    obtain ⟨A,L,J⟩ := D.band.level
    exact ⟨A,L,fun _ X _ _ _ H V =>
      J _ X _ _ _ H (fun _ m g => V _ m (g.trans D.first.1.le))⟩
  rcases D.low.eq_or_lt with v|v
  · have Y := (D.low.trans D.band.high).lt_of_ne fun z => D.stuck.no_top hreg (z ▸ D.motion)
    have A : Age a w w := age_no_level hreg (a'.trans D.step.lt) le_rfl
      (fun _ g l => (l.not_ge g).elim)
    exact ⟨w,A,le_of_not_gt (D.step.2 Y),
      fun _ h => (D.step.le_of_lt h).trans D.low,fun _ => ⟨v,rfl⟩,
      c'.next (v ▸ D.step)⟩
  have z := le_of_not_gt (D.step.2 v)
  obtain ⟨s,⟨l,L⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {s | w ≤ s ∧ PrefixLevel a s} ⟨c,z,c'⟩
  have k := le_of_not_gt (K _ ⟨z,c'⟩)
  have A := age_no_level hreg (a'.trans D.step.lt) l
    (fun _ g h V => K _ ⟨g,V⟩ h)
  exact ⟨_,A,k.trans D.band.high,fun _ h => h.le.trans k,fun z => (z.not_ge k).elim,L⟩

theorem MovingCut.interval (D : MovingCut hreg q d a p c t δ b r u w) :
    ∃ v, MovingInterval hreg q d a p c t δ b r u w v := by
  obtain ⟨v,A,H,B,T,L⟩ := D.roof hreg
  exact ⟨v,D,A,H,B,T,L⟩

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.brief : ShortMotions a v := (D.closed hreg).short.transport D.age

theorem MovingInterval.open_actions : OpenActions a v :=
  (D.closed hreg).open_actions D.age

theorem MovingInterval.long (g : w < v) : v ≤ c :=
  le_of_not_gt fun l => g.ne (D.short l).2

theorem MovingInterval.last_at (g : w < v) (M : AnyMotion (o) d j) (k : j ≤ v) :
    j ≤ u := by
  have A := age_predecessor (D.start hreg) D.step D.age g
  exact le_of_not_gt fun l => D.band.separate hreg D.stuck D.prior D.first M
    (k.trans (D.long hreg g)) ⟨_,D.motion⟩ l (age_part hreg A le_rfl l.le k)

theorem MovingInterval.last (M : AnyMotion (o) d j) (k : j ≤ v) : j ≤ u := by
  rcases D.age.le.eq_or_lt with h|h
  · obtain ⟨_,M⟩ := M
    exact D.step.le_of_lt ((k.trans_eq h.symm).lt_of_ne fun f =>
      D.motion.1.ne (D.stuck.quiet_at hreg M (k.trans D.upper) _ _ _ D.motion.2
        f.symm 1 (by decide) D.stuck.limit.1.le))
  exact D.last_at hreg h M k

theorem MovingInterval.before (M : AnyMotion (o) d j) (k : u < j) : v < j :=
  lt_of_not_ge fun l => k.not_ge (D.last hreg M l)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.interval
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.roof
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.interval
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.brief
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.open_actions
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.long
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.last_at
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.last
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.before
