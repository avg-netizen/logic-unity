import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauShield

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSinglePin

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationRelativeBoundary

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
variable {q d t δ a v w k : Ω}
include hreg

/-- A later pin would transport an earlier entire pin into the plain
ancestry below the plateau. It cannot transport its own tight roof. -/
theorem plateau_no_two_pins (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (Pr : PlainPrior d a t δ)
    (P : PinnedFrom d a v) (Q : PinnedFrom d a w) (vw : v < w) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder v
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder w
  have P' := pin_shorten_to_successor P.pin.choose_spec J
  have Q' := pin_shorten_to_successor Q.pin.choose_spec K
  have jw := le_of_not_gt (J.2 vw)
  let F : Finset Ω := {d,a,v,j,w}
  have D : d ∈ F := by simp [F]
  have A : a ∈ F := by simp [F]
  have V : v ∈ F := by simp [F]
  have J' : j ∈ F := by simp [F]
  have W : w ∈ F := by simp [F]
  obtain ⟨f,H⟩ := Q'.respond F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    exacts [da.trans (Q.lt.trans K.lt),Q.lt.trans K.lt,vw.trans K.lt,jw.trans_lt K.lt,K.lt])
  have Fa : f w = a := H.pin 0 (by decide) W
  have Fd : f d = d := H.fix _ D da
  have Fr := Fd.symm.trans_lt (H.mono _ D _ A da)
  have fv := (H.mono _ V _ W vw).trans_eq Fa
  have fav := H.mono _ A _ V P.lt
  have R0 : Reach (f a) (f w) := H.keep _ _ _ Q.reach (fun _ _ => ⟨A,W⟩)
  have R : Reach (f a) a := Fa ▸ R0
  have An := Pr _ Fr (fav.trans fv) R
  have Pc : PosCopy k d F f := ⟨H.mono,fun z m zd => H.fix _ m (zd.trans da),H.bound,H.keep⟩
  have Map := P'.map Pc A V J'
  exact plain_root_has_no_outpin hreg U Fr An fav fv at' Map.reach ⟨Fr,fav,_,Map⟩

theorem plateau_pin_unique (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (Pr : PlainPrior d a t δ)
    (P : PinnedFrom d a v) (Q : PinnedFrom d a w) : v = w := by
  rcases lt_trichotomy v w with L | E | L
  · exact (plateau_no_two_pins hreg U da at' Pr P Q L).elim
  · exact E
  exact (plateau_no_two_pins hreg U da at' Pr Q P L).elim

theorem plateau_pin_parent (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (Pr : PlainPrior d a t δ)
    (P : PinnedFrom d a w) : ReachParent a w := by
  refine ⟨P.lt,P.reach,?_⟩
  intro v av vw R
  exact vw.ne (plateau_pin_unique hreg U da at' Pr (P.trim hreg av R) P)

theorem plateau_pin_only_origin (U : QuietObstruction q d t δ)
    (da : d < a) (at' : a ≤ t) (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (P : PinnedFrom d a w) {b : Ω} (Q : PinnedFrom d b w) : b = a := by
  rcases lt_trichotomy b a with L | E | L
  · exact (NP ⟨_,Q.trim hreg L P.reach⟩).elim
  · exact E
  exact ((plateau_pin_parent hreg U da at' Pr P).gap _ L Q.lt Q.reach).elim

#print axioms plateau_no_two_pins
#print axioms plateau_pin_parent
#print axioms plateau_pin_only_origin
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSinglePin
