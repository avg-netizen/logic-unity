import LogicUnity.CrossRepo.JointPinsClosureBeforeRestart

/-!
# A crossing at the first level forces the original top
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

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.crossing (M : Motion a l j k) (X : j ≤ v) (Y : v < l) :
    w < v ∧ u < j ∧ k < v ∧ Age a k v := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,h⟩ := exists_covBy_of_noMaxOrder k
  have z := (D.level.blocks (age_motion M) X).lt_of_ne (by
    intro e
    exact h.lt.not_ge ((show PrefixLevel a k from e.symm ▸ D.level).blocks
      (motion_roof_age (M.trim h) h) M.1.le))
  have K := le_of_not_gt fun x => (D.below hreg M x).not_ge
    (D.step.le.trans (D.age.le.trans Y.le))
  have L := K.trans_lt M.1
  have g := (le_of_not_gt (D.step.2 L)).trans_lt z
  have A := age_predecessor (D.start hreg) D.step D.age g
  have H := D.band.far_output hreg D.stuck D.prior D.first D.motion D.low M K D.step
    (age_part hreg A le_rfl L.le z.le)
  exact ⟨g,K.lt_of_ne (fun e => H (e ▸ FiniteLayer.base _)),z,age_part hreg A L.le z.le le_rfl⟩

theorem MovingInterval.cross_top (M : Motion a l j k) (X : j ≤ v) (Y : v < l) :
    v = t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,h⟩ := exists_covBy_of_noMaxOrder v
  obtain ⟨s',h'⟩ := exists_covBy_of_noMaxOrder s
  obtain ⟨g,G,z,A⟩ := D.crossing hreg M X Y
  have P := high_shorten M D.level A z Y h
  have R := D.local_restart hreg g h h'
  have N : ¬FixedBetween u v s' := fun J =>
    M.1.ne (J _ _ _ P.motion.2 h.lt h'.lt 1 (by decide) G X)
  obtain ⟨_,_,T,B⟩ := R.local_child hreg N
  exact D.upper.eq_or_lt.resolve_right fun l =>
    (finite_end_bound hreg D.stuck D.least).1 _ _ (T.sub.trans_lt l) _ B

theorem MovingInterval.blocks (z : v < t) : NoOver a v :=
  fun _ _ _ M l h => z.ne (D.cross_top hreg M l h)

omit D in
theorem BeforeCap.early (D : BeforeCap hreg q d a p c t δ b r u w v) (z : v < t) : c = t ∧ Passage d a v t δ :=
  D.total hreg ((D.interval hreg).blocks hreg z)

omit D in
theorem BeforeCap.at_end (D : BeforeCap hreg q d a p c t δ b r u w v) (H : v = t) : w < v ∧ c = t := by
  have g := D.age.le.lt_of_ne (by
    intro e
    have N : NoOver a v := fun _ _ _ M l h => e.not_lt ((D.interval hreg).crossing hreg M l h).1
    exact ((D.total hreg N).2.restart.upper).ne H)
  exact ⟨g,le_antisymm D.band.high (H.ge.trans ((D.interval hreg).long hreg g))⟩

omit D in
theorem BeforeCap.full (D : BeforeCap hreg q d a p c t δ b r u w v) : c = t := D.upper.eq_or_lt.elim
  (fun h => (D.at_end hreg h).2) (fun h => (D.early hreg h).1)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.crossing
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.cross_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.blocks
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.early
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.at_end
#print axioms LogicUnity.CrossRepo.JointPinsClosure.BeforeCap.full
