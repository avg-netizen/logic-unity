import LogicUnity.CrossRepo.JointPinsClosureShieldedExit

/-!
# Protecting the interior of a reachable interval with many moving inputs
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

/-- Reach from this point is confined to the point and its successor. -/
def EndsNext (j : Ω) :=
  ∀ ⦃y z⦄, j < y → y < z → ¬Reach j z

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.no_land (P : PosCopy l d F f)
    (O : o ∈ F) (X : d ∈ F) (A : a ∈ F) (U : u ∈ F) (W : w ∈ F)
    (m : f u ≤ v) : f d ≠ u := by
  intro e
  have M := D.motion.map P O X U W
  rw [P.fix _ O D.first.lo,e] at M
  have N := moves_chain hreg ⟨_,D.motion⟩ ⟨_,M⟩
  have h := e.symm.trans_lt (P.mono _ X _ A D.first.1)
  have g := P.mono _ A _ U (D.start hreg)
  have Q : Reach (f a) (f u) := P.keep _ _ _
    (Reach.lower D.band.top.1 (D.start hreg).le D.low) (fun _ _ => ⟨A,U⟩)
  exact h.ne (D.unique N (m.trans D.inside) (D.start hreg) (h.trans g)
    ((D.reach hreg).lower (h.trans g).le m) ((D.start hreg).trans h) g Q).symm

theorem ShieldedWindow.skips (P : PosCopy l d F f)
    (O : o ∈ F) (X : d ∈ F) (A : a ∈ F) (U : u ∈ F) (W : w ∈ F)
    (m : f u ≤ v) (z : u ≤ f d) :
    u < f d ∧ ¬EndsNext (f d) := by
  have R : Reach (f d) (f u) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower D.motion.1.le (D.low.trans D.band.high))
    (fun _ _ => ⟨X,U⟩)
  exact ⟨z.lt_of_ne (Ne.symm (D.no_land hreg P O X A U W m)),fun H =>
    H (P.mono _ X _ A D.first.1) (P.mono _ A _ U (D.start hreg)) R⟩

theorem ShieldedWindow.guarded_before (k : w < l) (V : l ≤ v)
    (L : ∀ z < l, AnyMotion (o) d z → ∃ y, z < y ∧ y < l) (Y : j < l) :
    ∃ s, s < l ∧ InputGuard d a u s j := by
  by_cases T : ∀ z, AnyMotion (o) d z → z ≤ j → z ≤ u
  · have H := D.band.unique_last hreg D.stuck D.first D.unique D.motion (D.start hreg) D.low T
    exact ⟨w,k,by simpa only [min_eq_left (Y.le.trans (V.trans D.inside))] using H⟩
  push Not at T
  obtain ⟨z,⟨s,M⟩,p,g⟩ := T
  obtain ⟨_,h,m⟩ := L _ (p.trans_lt Y) ⟨_,M⟩
  have H := (le_of_not_gt ((D.stuck.immediate hreg M).2 h)).trans_lt m
  have C' := Y.le.trans (V.trans D.inside)
  have K := p.trans C'
  obtain ⟨A,B,P⟩ := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique M (D.start hreg) g K
      ((D.reach hreg).lower g.le (p.trans (Y.le.trans V))))
    (D.start hreg) g.le K M.hi.le
  exact ⟨s,H,A,B,fun _ I _ _ Q n => P _ I _ _ Q (n.trans C')⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.no_land
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.skips
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.guarded_before
