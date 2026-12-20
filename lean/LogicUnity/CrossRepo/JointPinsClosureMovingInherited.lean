import LogicUnity.CrossRepo.JointPinsClosureMovingBelow

/-!
# Every earlier moving input inherits the local hypotheses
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
variable {s' z' y' : Ω}

variable (D : MovingCut hreg q d a p c t δ b r u w)
include D

theorem MovingCut.cover (g : a ≤ j) (k : j < u) :
    PrefixLevel a j ∨ ∃ z, AnyMotion (o) d z ∧ Age a z j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases lt_or_ge j b with h|h
  · exact .inl ((D.layer.all _ h).resolve_left g.not_gt).level
  obtain ⟨z,z',m,M,T⟩ := D.greatest_before hreg h k.le
  by_cases J : Age a z j
  · exact .inr ⟨z,M,J⟩
  obtain ⟨s,H,W,L⟩ := missing_age hreg (D.layer.lt.trans_le z') m J
  have X : ∀ t, z < t → t < j → PrefixLevel a t → False := by
    intro t l p V
    obtain ⟨t',E⟩ := exists_covBy_of_noMaxOrder t
    have r' := (le_of_not_gt ((D.stuck.immediate hreg D.next).2 (z'.trans_lt l))).trans_lt E.lt
    have t' := le_of_not_gt (E.2 p)
    have N : ¬AnyMotion (o) d t := fun Q => l.not_ge (T _ Q p.le)
    exact (l.trans E.lt).not_ge (T _
      (D.next_input hreg ⟨_,D.motion⟩ r' (t'.trans k.le) le_rfl E V N) t')
  obtain rfl := H.eq_or_lt.resolve_right (fun e => X _ e W L)
  obtain ⟨z',E⟩ := exists_covBy_of_noMaxOrder z
  have z' := le_of_not_gt (E.2 W)
  exact .inl ((z'.eq_or_lt.resolve_right fun h => X _ E.lt h (L.next E)) ▸ L.next E)

theorem MovingCut.earlier_clear (M : AnyMotion (o) d j) (k : j ≤ u)
    (s : l < j) (A : Age a l j) : False := by
  rcases D.cover hreg A.lo.le (s.trans_le k) with L|⟨z,N,H⟩
  · exact s.not_ge (L.blocks A le_rfl)
  exact D.band.separate hreg D.stuck D.prior D.first M (k.trans D.low) N
    (H.le.trans_lt s) (E.comp H A)

theorem MovingCut.earlier (M : Motion (o) l d j) (g : b ≤ j) (k : j ≤ u) :
    MovingCut hreg q d a p c t δ b r j l :=
  ⟨D.band,D.stuck,D.prior,D.least,D.first,D.layer,D.next,g,k.trans D.low,
    D.stuck.immediate hreg M,M,fun _ s => D.earlier_clear hreg ⟨_,M⟩ k s,
    D.actions.lower k⟩

theorem MovingCut.earlier_interval (M : Motion (o) l d j) (g : b ≤ j) (k : j < u) :
    ∃ t', MovingInterval hreg q d a p c t δ b r j l t' ∧ t' < u ∧ ClosedActions a t' := by
  obtain ⟨s,J⟩ := (D.earlier hreg M g k.le).interval hreg
  have p := J.before hreg ⟨_,D.motion⟩ k
  exact ⟨s,J,p,fun _ _ _ Q h => D.actions.immediate _ _ _ Q (h.trans_lt p),
    fun _ _ _ _ Q h z => D.actions.stop _ _ _ _ Q h (z.trans_lt p)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.cover
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.earlier_clear
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.earlier
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingCut.earlier_interval
