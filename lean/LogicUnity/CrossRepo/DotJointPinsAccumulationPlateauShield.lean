import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauRow

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauShield

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPocketBelow
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationFrameShield

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r a h : Ω}

/-- One finite test excludes *all* plain landings sharing an exact horizon,
not just a specified or finite list of possible landing roots. -/
theorem no_plain_landing_same_horizon (U : QuietObstruction q d t δ)
    (Mr : AnyMotion (o) d r) (rh : r < h) (ht : h ≤ t)
    {j k : Ω} (K : h ⋖ j) (jt : j ≤ t) (jk : j < k) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < k) ∧
      ∀ ⦃F : Finset Ω⦄ ⦃b : Ω⦄ ⦃f : Ω → Ω⦄, A ⊆ F → PosCopy b d F f →
        d < f d → PlainAnchor d (f d) t δ →
        IsGreatest {v | Reach (f d) v} h → False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,S⟩ := exists_covBy_of_noMaxOrder r
  have dr := Mr.choose_spec.1
  have sh := le_of_not_gt (S.2 rh)
  have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim S) (sh.trans ht)
  let A : Finset Ω := {d,r,s,j}
  refine ⟨A,?_,?_⟩
  · intro z m
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [dr.trans (rh.trans (K.lt.trans jk)),rh.trans (K.lt.trans jk),sh.trans_lt (K.lt.trans jk),jk]
  intro F b f I Q df P Top
  have D := I (show d ∈ A by simp [A])
  have R := I (show r ∈ A by simp [A])
  have S' := I (show s ∈ A by simp [A])
  have J := I (show j ∈ A by simp [A])
  have Rd : Reach d j := (U.limit.reach hreg U.lt.le).2.lower
    (dr.trans (rh.trans K.lt)).le jt
  have Fj := Top.2 (Q.keep _ _ _ Rd (fun _ _ => ⟨D,J⟩))
  have Fr := Q.mono _ D _ R dr
  have Fh := (Q.mono _ R _ J (rh.trans K.lt)).trans_le Fj
  have Pm := Pin.map Q D R S'
  exact plain_root_has_no_outpin hreg U df P Fr Fh ht Pm.reach ⟨df,Fr,_,Pm⟩

/-- Coherent half-open segments can be fused across their accumulation,
conditional on an ordinary row there. This needs no bounded ancestry. -/
theorem plateau_shield_transfer (U : QuietObstruction q d t δ)
    (Mr : AnyMotion (o) d r) (ra : r < a) (ah : a < h) (ht : h ≤ t)
    (Top : IsGreatest {v | Reach a v} h)
    (Pr : PlainPrior d a t δ) (A : PlainAnchor d a t δ)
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
  obtain ⟨j',K⟩ := exists_covBy_of_noMaxOrder h
  have j't := le_of_not_gt (K.2 ht')
  have j'k := (le_of_not_gt (K.2 hj)).trans_lt jk
  obtain ⟨B,BL,BT⟩ := no_plain_landing_same_horizon hreg U Mr (ra.trans ah) ht K j't j'k
  have Local : ∃ c, c ≤ a ∧ c ≤ v ∧ Reach c a ∧ ChainStop d c v k := by
    rcases lt_or_ge v a with va | av
    · obtain ⟨s,u,sv,vu,ua,P,S⟩ := Segments v rv va
      exact ⟨s,sv.trans va.le,sv,(show Reach s h from S.1).lower (sv.trans va.le) ah.le,
        P.stop sv vu (ua.trans (ah.le.trans hj.le)) (.inl jk)⟩
    exact ⟨a,le_rfl,av,reach_refl _,Good.stops ht' av vh hj jk⟩
  obtain ⟨c,ca,cv,Rc,L,LL,LT⟩ := Local
  refine ⟨B ∪ L,fun z m => (Finset.mem_union.mp m).elim (BL z) (LL z),?_⟩
  intro F b f I Q R
  by_contra! rf
  have fc := LT (Finset.subset_union_right.trans I) Q R
  have dv := Mr.choose_spec.1.trans rf
  have Rfa := reach_trans (R.lower fc cv) Rc
  have PA : PlainAnchor d (f d) t δ := by
    rcases (fc.trans ca).eq_or_lt with E | L
    · exact E.symm ▸ A
    exact Pr _ dv L Rfa
  have FT : IsGreatest {z | Reach (f d) z} h := by
    -- Before a, the landing belongs to a cofinal frame's ancestry, but
    -- its upper reach bound also requires locating its enclosing segment.
    rcases (fc.trans ca).eq_or_lt with E | L
    · exact E.symm ▸ Top
    obtain ⟨s,u,sv,vu,ua,Ps,Ts⟩ := Segments (f d) rf.le L
    exact ⟨reach_trans Rfa Top.1,fun z Rz =>
      Ts.2 (reach_trans ((show Reach s h from Ts.1).lower sv (L.le.trans ah.le)) Rz)⟩
  exact BT (Finset.subset_union_left.trans I) Q dv PA FT

#print axioms no_plain_landing_same_horizon
#print axioms plateau_shield_transfer
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauShield
