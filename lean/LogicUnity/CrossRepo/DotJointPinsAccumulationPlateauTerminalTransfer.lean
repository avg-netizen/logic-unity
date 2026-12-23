import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSinglePin

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalTransfer

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlateauShield DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPocketBelow
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationFrameShield

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r a h : Ω}


/-- When the unique short pin roof is the horizon, a landing exactly
at the plateau is impossible. Its transported short original-base pin
would force a point beyond that horizon. -/
theorem no_lift_terminal_plateau (U : QuietObstruction q d t δ)
    (Mr : AnyMotion (o) d r) (ra : r < a) (ht : h ≤ t)
    (Top : IsGreatest {v | Reach a v} h) (Pr : PlainPrior d a t δ)
    {w : Ω} (aw : a < w) (K : w ⋖ h) (Pin : DirectPin a w h)
    {j k : Ω} (hj : h < j) (jt : j ≤ t) (jk : j < k) :
    NoLift d a k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,S⟩ := exists_covBy_of_noMaxOrder r
  have dr := Mr.choose_spec.1
  have sh := (le_of_not_gt (S.2 ra)).trans ((reach_le Top.1))
  have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim S) (sh.trans ht)
  let F : Finset Ω := {d,r,s,j}
  refine ⟨F,?_,?_⟩
  · intro v m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [dr.trans (ra.trans (aw.trans (K.lt.trans (hj.trans jk)))),
      ra.trans (aw.trans (K.lt.trans (hj.trans jk))),sh.trans_lt (hj.trans jk),jk]
  intro A b f I Q E
  have dA := I (show d ∈ F by simp [F])
  have rA := I (show r ∈ F by simp [F])
  have sA := I (show s ∈ F by simp [F])
  have jA := I (show j ∈ F by simp [F])
  have Dj := (U.limit.reach hreg U.lt.le).2.lower
    ((dr.trans (ra.trans (aw.trans (K.lt.trans hj)))).le) jt
  have Fj : Reach a (f j) := E ▸ Q.keep _ _ _ Dj (fun _ _ => ⟨dA,jA⟩)
  have Fr : a < f r := E ▸ Q.mono _ dA _ rA dr
  have Pm : DirectPin a (f r) (f s) := E ▸ D.map Q dA rA sA
  have da := dr.trans ra
  have Fw := plateau_pin_unique hreg U da ((reach_le Top.1).trans ht) Pr
    (show PinnedFrom d a (f r) from ⟨da,Fr,_,Pm⟩) (show PinnedFrom d a w from ⟨da,aw,_,Pin⟩)
  have Ws := Fw.symm.trans_lt (Q.mono _ rA _ sA S.lt)
  exact ((le_of_not_gt (K.2 Ws)).trans_lt (Q.mono _ sA _ jA (sh.trans_lt hj))).not_ge (Top.2 Fj)

theorem terminal_plateau_shield_transfer (U : QuietObstruction q d t δ)
    (Mr : AnyMotion (o) d r) (ra : r < a) (ah : a < h) (ht : h ≤ t)
    (Top : IsGreatest {v | Reach a v} h)
    (Pr : PlainPrior d a t δ)
    {w : Ω} (aw : a < w) (K : w ⋖ h) (Pin : DirectPin a w h)
    (Before : FrameBefore d a δ)
    (Segments : ∀ v, r ≤ v → v < a → ∃ s u, s ≤ v ∧ v < u ∧ u ≤ a ∧
      PocketBelow d s u h δ ∧ IsGreatest {z | Reach s z} h)
    (Good : FrameShield d a h t δ) :
    FrameShield d r h t δ := by
  classical
  refine ⟨?_,?_⟩
  · intro n i x y e V hy Md si rx xh
    rcases lt_or_ge (x i) a with xa | ax
    · exact Before e V (ah.trans hy) Md si (Mr.choose_spec.1.le.trans rx) xa
    exact Good.fixed e V hy Md si ax xh
  intro ht' v j k rv vh hj jk
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨j',J⟩ := exists_covBy_of_noMaxOrder h
  have j't := le_of_not_gt (J.2 ht')
  have j'k := (le_of_not_gt (J.2 hj)).trans_lt jk
  obtain ⟨B,BL,BT⟩ := no_plain_landing_same_horizon hreg U Mr (ra.trans ah) ht J j't j'k
  obtain ⟨A,AL,AT⟩ := no_lift_terminal_plateau hreg U Mr ra ht Top Pr aw K Pin J.lt j't j'k
  have Local : ∃ c, c ≤ a ∧ c ≤ v ∧ Reach c a ∧ ChainStop d c v k := by
    rcases lt_or_ge v a with va | av
    · obtain ⟨s,u,sv,vu,ua,P,S⟩ := Segments v rv va
      exact ⟨s,sv.trans va.le,sv,(show Reach s h from S.1).lower (sv.trans va.le) ah.le,
        P.stop sv vu (ua.trans (ah.le.trans hj.le)) (.inl jk)⟩
    exact ⟨a,le_rfl,av,reach_refl _,Good.stops ht' av vh hj jk⟩
  obtain ⟨c,ca,cv,Rc,L,LL,LT⟩ := Local
  refine ⟨(B ∪ L) ∪ A,fun z m => (Finset.mem_union.mp m).elim
    (fun m => (Finset.mem_union.mp m).elim (BL z) (LL z)) (AL z),?_⟩
  intro F b f I Q R
  by_contra! rf
  have Sub := Finset.subset_union_left.trans I
  have fc := LT (Finset.subset_union_right.trans Sub) Q R
  have dv := Mr.choose_spec.1.trans rf
  have Rfa := reach_trans (R.lower fc cv) Rc
  have Lfa := (fc.trans ca).lt_of_ne (AT (Finset.subset_union_right.trans I) Q)
  have PA := Pr _ dv Lfa Rfa
  obtain ⟨s,u,sv,vu,ua,Ps,Ts⟩ := Segments (f d) rf.le Lfa
  have Tsf := (show Reach s h from Ts.1).lower sv (Lfa.le.trans ah.le)
  have FT : IsGreatest {z | Reach (f d) z} h :=
    ⟨reach_trans Rfa Top.1,fun _ Rz => Ts.2 (reach_trans Tsf Rz)⟩
  exact BT (Finset.subset_union_left.trans Sub) Q dv PA FT


#print axioms no_lift_terminal_plateau
#print axioms terminal_plateau_shield_transfer
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalTransfer
