import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalResidual
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauWitness

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationGlue
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationFrameTransition
open DotJointPinsAccumulationFrameShield DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationPlateauTerminalResidual DotJointPinsAccumulationPlateauTerminalTransfer
open DotJointPinsAccumulationUltimatePin DotJointPinsAccumulationShellTransition

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r a w h : Ω}
include hreg

/-- Above the pinned child, no terminal stop can fail. A base landing
between the plateau and its pinned child would reach that child, and
a landing at or above the child has no room for a later copied point. -/
theorem terminal_stops_from_child (U : QuietObstruction q d t δ)
    (dr : d < r) (ra : r < a) (ht : h < t)
    (Top : IsGreatest {v | Reach a v} h)
    (Pa : ReachParent a w) (K : w ⋖ h)
    {v j k : Ω} (wv : w ≤ v) (vh : v ≤ h) (hj : h < j) (jk : j < k) :
    ChainStop d a v k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder h
  have ut := le_of_not_gt (Uu.2 ht)
  have uj := le_of_not_gt (Uu.2 hj)
  let F : Finset Ω := {d,r,u}
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl
    exacts [dr.trans (ra.trans (Pa.lt.trans (K.lt.trans (Uu.lt.trans (uj.trans_lt jk))))),
      ra.trans (Pa.lt.trans (K.lt.trans (Uu.lt.trans (uj.trans_lt jk)))),uj.trans_lt jk]
  intro A b f I Q R
  by_contra! Df
  have W : w ≤ f d := le_of_not_gt fun L => Pa.gap _ Df L (R.lower L.le wv)
  have H : f d ≤ h := (reach_le R).trans vh
  have A' : Reach a (f d) := (show Reach a h from Top.1).lower Df.le H
  have Du := (U.limit.reach hreg U.lt.le).2.lower
    ((dr.trans (ra.trans (Pa.lt.trans (K.lt.trans Uu.lt)))).le) ut
  have Fu := Q.keep _ _ _ Du (fun _ _ => ⟨I (by simp [F]),I (by simp [F])⟩)
  have Fh := Top.2 (reach_trans A' Fu)
  have Fr := W.trans_lt (Q.mono _ (I (by simp [F])) _ (I (by simp [F])) dr)
  have Hr := le_of_not_gt (K.2 Fr)
  exact (Hr.trans_lt (Q.mono _ (I (by simp [F])) _ (I (by simp [F]))
    (ra.trans (Pa.lt.trans (K.lt.trans Uu.lt))))).not_ge Fh

/-- Both ways the terminal shield can fail are confined to the open
interval between the cofinal source and its unique pinned child. -/
theorem terminal_badness_lives_in_side (U : QuietObstruction q d t δ)
    (F : BadShell hreg q d t δ r h) (ra : r < a)
    (Top : IsGreatest {v | Reach a v} h) (C : ReachCofinal a a) (Ma : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (Before : FrameBefore d a δ) (Outside : OutsideGuard d a h δ)
    (Segs : PlateauSegments d r a h δ)
    (aw : a < w) (K : w ⋖ h) (Pin : DirectPin a w h) :
    (∃ v j k, a < v ∧ v < w ∧ h < j ∧ j < k ∧ ¬ChainStop d a v k) ∨
      ∃ (n i : ℕ) (x y : ℕ → Ω), E n x y ∧ y n < δ ∧ h < y n ∧ i < n ∧
        Marked (Response n x y E E) (y n) d d ∧ a < x i ∧ x i < w ∧ x i < y i ∧ y i ≤ h := by
  classical
  have ht := F.shell.bound
  have da := F.low.trans ra
  have Pa := plateau_pin_parent hreg U da ((reach_le Top.1).trans ht) Pr
    (show PinnedFrom d a w from ⟨da,aw,h,Pin⟩)
  have Bad : ¬FrameShield d a h t δ := fun H =>
    F.shield_bad (terminal_plateau_shield_transfer hreg U F.moves ra
      (aw.trans K.lt) ht Top Pr aw K Pin Before Segs H)
  by_cases EStop : ∃ v j k, a < v ∧ v < w ∧ h < j ∧ j < k ∧ ¬ChainStop d a v k
  · exact .inl EStop
  right
  have Stops (lt : h < t) : FrameStops d a h := by
    intro v j k av vh hj jk
    rcases av.eq_or_lt with rfl | av
    · exact ChainStop.base d a _
    rcases le_or_gt w v with wv | vw
    · exact terminal_stops_from_child hreg U F.low ra lt Top Pa K wv vh hj jk
    exact Classical.byContradiction fun N => EStop ⟨v,j,k,av,vw,hj,jk,N⟩
  have Fail : ¬HorizonFixed d a h δ := fun Fix => Bad ⟨Fix,Stops⟩
  unfold HorizonFixed at Fail
  push Not at Fail
  obtain ⟨n,i,x,y,e,V,hy,Md,si,ax,xh,NE⟩ := Fail
  have Move := (e.shape.le _ si.le).lt_of_ne NE
  obtain ⟨AX,XW,Y⟩ := terminal_motion_starts_inside hreg U F.moves ra ht Top C Ma Pr NP Good
    aw K Pin Outside Stops e V hy si Md ax xh Move
  exact ⟨n,i,x,y,e,V,hy,si,Md,AX,XW,Move,Y⟩

/-- A missing test in the terminal side cannot send the base back into the
parent horizon. Arbitrarily enriched finite supports have a reply in a
branch with an exact strictly smaller greatest reach. -/
theorem terminal_missing_stop_images (Pa : ReachParent a w)
    {v k : Ω} (vw : v < w) (Missing : ¬ChainStop d a v k) :
    ∀ A : Finset Ω, (∀ z ∈ A, z < k) →
      ∃ (F : Finset Ω) (b : Ω) (f : Ω → Ω) (l : Ω), A ⊆ F ∧
        PosCopy b d F f ∧ a < f d ∧ Reach (f d) v ∧ l < w ∧
        IsGreatest {z | Reach (f d) z} l := by
  classical
  intro A AL
  unfold ChainStop at Missing
  push Not at Missing
  obtain ⟨F,b,f,S,P,R,L⟩ := Missing A AL
  have FW := (reach_le R).trans_lt vw
  have B (z : Ω) (T : Reach (f d) z) : z < w :=
    lt_of_not_ge fun H => Pa.gap _ L FW (T.lower FW.le H)
  obtain ⟨l,T⟩ := bounded_reach_top (fun z R' => (B z R').le)
  exact ⟨F,b,f,l,S,P,L,R,B l T.1,T⟩

#print axioms terminal_missing_stop_images
#print axioms terminal_stops_from_child
#print axioms terminal_badness_lives_in_side
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide
