import LogicUnity.CrossRepo.JointPinsClosureShieldedFinal
import LogicUnity.CrossRepo.JointPinsClosureOverlapRigidity
import LogicUnity.CrossRepo.JointPinsClosureBandMask

/-!
# Repairing the exit at the upper member of an isolated reachable pair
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
variable {u' w' : Ω}
variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

open JointPinsClosureOverlapRigidity (overlap_finite_of_between overlap_prefix_level_u_l)

theorem ShieldedWindow.past_second (O' : Overlap hreg q d a p c t δ u w u' w')
    (k : u' ≤ v) (P : PosCopy l d F f)
    (O : o ∈ F) (X : d ∈ F) (A : a ∈ F) (U : u ∈ F) (W : w ∈ F)
    (m : f u ≤ v) (p' : u ≤ f d) : w' ≤ f d := by
  have B := D.band
  have H := (D.stuck.limit.reach hreg D.stuck.lt.le).2
  have h := P.mono _ X _ A D.first.1
  have g := P.mono _ A _ U (D.start hreg)
  have R : Reach (f d) (f u) :=
    P.keep _ _ _ (H.lower D.motion.1.le (D.low.trans B.high)) (fun _ _ => ⟨X,U⟩)
  have Q := (D.reach hreg).lower O'.lt.le k
  have L := D.stuck.immediate hreg O'.high
  refine le_of_not_gt ?_
  intro z
  rcases p'.eq_or_lt with e|e
  · have M := D.motion.map P O X U W
    rw [P.fix _ O D.first.lo,←e] at M
    have N := moves_chain hreg ⟨_,D.motion⟩ ⟨_,M⟩
    have s := D.last_above hreg (D.band.spaced hreg D.stuck D.first O'.prior) O'.lt ⟨_,O'.high⟩ N m
    have t := e.trans_lt h
    have y := s.eq_or_lt.resolve_right fun r => O'.empty hreg (t.trans g) r N
    have V : Reach (f a) (f u) := P.keep _ _ _
      (Reach.lower B.top.1 (D.start hreg).le D.low) (fun _ _ => ⟨A,U⟩)
    exact t.ne (O'.unique hreg ((D.start hreg).trans t) (g.trans_eq y) (y ▸ V)).symm
  rcases (L.le_of_lt z).eq_or_lt with y|y
  · rw [y] at R h
    exact L.2 h (g.trans_le (O'.cap hreg R))
  exact (overlap_finite_of_between hreg O' Q e.le y).no_reach e (h.trans g) R

theorem ShieldedWindow.pair_exit (O' : Overlap hreg q d a p c t δ u w u' w')
    (k : u' ≤ v) : ShieldedExit hreg q d a p c t δ b r u w v u' w' := by
  have Q := (D.reach hreg).lower O'.lt.le k
  have J := D.band.pre_guard hreg
    (D.band.pair_guard hreg D.first D.unique O'.high (D.start hreg) O'.lt O'.inside Q)
    (D.start hreg) O'.lt.le O'.inside O'.high.hi.le
  have H : ∀ {j}, u ≤ j → j ≤ u' → InputBlock d u j := by
    intro j h g
    rcases g.eq_or_lt with e|g
    · subst j
      exact (InputBlock.base d u).mover hreg O'.high O'.lt
        (O'.stuck.immediate hreg O'.high) (fun _ i y => O'.empty hreg i y)
    exact (InputBlock.base d u).finite (overlap_finite_of_between hreg O' Q h g)
  refine D.immediate_exit O'.lt.le O'.high k
    (fun M => D.last_above hreg (D.band.spaced hreg D.stuck D.first O'.prior) O'.lt ⟨_,O'.high⟩ M)
    (overlap_prefix_level_u_l hreg O') H ?_ (fun P => D.past_second hreg O' k P)
  intro j _
  obtain ⟨A,L,T⟩ := J
  exact ⟨A,L,fun _ I _ _ P m => T _ I _ _ P (m.trans (min_le_right _ _))⟩

theorem ShieldedWindow.exit (K : PriorDoubles q d t δ) :
    ShieldedExit hreg q d a p c t δ b r u w v u w ∨
      ∃ u' w', ShieldedExit hreg q d a p c t δ b r u w v u' w' ∧
        Overlap hreg q d a p c t δ u w u' w' := by
  by_cases J : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ u
  · exact .inl (D.same_exit hreg J)
  push Not at J
  obtain ⟨u',⟨w',M⟩,k,g⟩ := J
  have Q := (D.reach hreg).lower g.le k
  have O' : Overlap hreg q d a p c t δ u w u' w' :=
    ⟨D.band,D.stuck,K,D.first,D.motion,M,g,k.trans D.inside,Q.param (D.start hreg)⟩
  exact .inr ⟨_,_,D.pair_exit hreg O' k,O'⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.past_second
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.pair_exit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.exit
