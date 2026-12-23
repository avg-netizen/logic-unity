import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedLimit

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateauTransfer

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlateauShield DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationUltimatePin DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationCappedDefect
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPocketBelow
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationFrameShield

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
include hreg
variable {q d t δ r a h c v w : Ω}



/-- A later pin would transport an earlier entire pin into the plain
ancestry below the plateau. It cannot transport its own tight roof. -/
theorem capped_plateau_no_two_pins (U : QuietObstruction q d t δ)
    (da : d < a) (ac : a ≤ c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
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
  exact capped_ancestor_no_pin hreg U Fr An (fv.trans_le ac) ct ⟨Fr,fav,_,Map⟩

theorem capped_plateau_pin_unique (U : QuietObstruction q d t δ)
    (da : d < a) (ac : a ≤ c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
    (P : PinnedFrom d a v) (Q : PinnedFrom d a w) : v = w := by
  rcases lt_trichotomy v w with L | E | L
  · exact (capped_plateau_no_two_pins hreg U da ac ct Pr P Q L).elim
  · exact E
  exact (capped_plateau_no_two_pins hreg U da ac ct Pr Q P L).elim

/-- Two distinct old active inputs give a single finite test excluding an
exact landing at the plateau. It would transport both direct pins from
the original base to distinct outgoing pins of the plateau. -/
theorem no_exact_capped_plateau_lift (U : QuietObstruction q d t δ)
    {r₀ r₁ k : Ω} (rr : r₀ < r₁) (ra : r₁ < a) (ak : a < k) (ac : a ≤ c) (ct : c ≤ t)
    (Pr : CappedPrior d a c t δ)
    (M₀ : AnyMotion (o) d r₀) (M₁ : AnyMotion (o) d r₁) : NoLift d a k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s₀,K₀⟩ := exists_covBy_of_noMaxOrder r₀
  obtain ⟨s₁,K₁⟩ := exists_covBy_of_noMaxOrder r₁
  have s₀a := le_of_not_gt (K₀.2 (rr.trans ra))
  have s₁a := le_of_not_gt (K₁.2 ra)
  have d₀ := M₀.choose_spec.1
  have d₁ := M₁.choose_spec.1
  have D₀ := QuietObstruction.direct hreg U (M₀.choose_spec.trim K₀) (s₀a.trans (ac.trans ct))
  have D₁ := QuietObstruction.direct hreg U (M₁.choose_spec.trim K₁) (s₁a.trans (ac.trans ct))
  let S : Finset Ω := {d,r₀,r₁,s₀,s₁}
  refine ⟨S,?_,?_⟩
  · intro v m
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    exacts [d₁.trans (ra.trans ak),rr.trans (ra.trans ak),ra.trans ak,s₀a.trans_lt ak,s₁a.trans_lt ak]
  intro F b f I Q E
  have dF := I (show d ∈ S by simp [S])
  have r₀F := I (show r₀ ∈ S by simp [S])
  have r₁F := I (show r₁ ∈ S by simp [S])
  have P₀ : DirectPin a (f r₀) (f s₀) := E ▸ D₀.map Q dF r₀F (I (by simp [S]))
  have P₁ : DirectPin a (f r₁) (f s₁) := E ▸ D₁.map Q dF r₁F (I (by simp [S]))
  have A₀ : a < f r₀ := E ▸ Q.mono _ dF _ r₀F d₀
  have A₁ : a < f r₁ := E ▸ Q.mono _ dF _ r₁F d₁
  exact (Q.mono _ r₀F _ r₁F rr).ne
    (capped_plateau_pin_unique hreg U (d₁.trans ra) ac ct Pr ⟨d₁.trans ra,A₀,_,P₀⟩ ⟨d₁.trans ra,A₁,_,P₁⟩)

/-- One finite test excludes *all* plain landings sharing an exact horizon,
not just a specified or finite list of possible landing roots. -/
theorem no_capped_landing_same_horizon (U : QuietObstruction q d t δ)
    (Mr : AnyMotion (o) d r) (rh : r < h) (hc : h < c) (ct : c ≤ t)
    {j k : Ω} (K : h ⋖ j) (jt : j ≤ t) (jk : j < k) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < k) ∧
      ∀ ⦃F : Finset Ω⦄ ⦃b : Ω⦄ ⦃f : Ω → Ω⦄, A ⊆ F → PosCopy b d F f →
        d < f d → CappedAncestor d (f d) c t δ →
        IsGreatest {v | Reach (f d) v} h → False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,S⟩ := exists_covBy_of_noMaxOrder r
  have dr := Mr.choose_spec.1
  have sh := le_of_not_gt (S.2 rh)
  have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim S) (sh.trans (hc.le.trans ct))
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
  exact capped_ancestor_no_pin hreg U df P (Fh.trans hc) ct ⟨df,Fr,_,Pm⟩


def CappedBefore (d a c δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → a < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → d ≤ x i → x i < a → y i < c → x i = y i

def CappedSegments (d r a h c δ : Ω) : Prop :=
  ∀ v, r ≤ v → v < a → ∃ s u, s ≤ v ∧ v < u ∧ u ≤ a ∧
    CappedPocket d s u c δ ∧ IsGreatest {z | Reach s z} h

theorem capped_plateau_shield_transfer (U : QuietObstruction q d t δ)
    (Mr : AnyMotion (o) d r) (ra : r < a) (ah : a < h) (hc : h < c) (ct : c ≤ t)
    (Top : IsGreatest {v | Reach a v} h)
    (Pr : CappedPrior d a c t δ)
    (NoExact : ∀ k, a < k → NoLift d a k)
    (Before : CappedBefore d a c δ)
    (Segments : CappedSegments d r a h c δ)
    (Good : CappedShield d a h c t δ) : CappedShield d r h c t δ := by
  classical
  refine ⟨?_,?_⟩
  · intro n i x y e V hy Md si rx xh yc
    rcases lt_or_ge (x i) a with xa | ax
    · exact Before e V (ah.trans hy) Md si (Mr.choose_spec.1.le.trans rx) xa yc
    exact Good.fixed e V hy Md si ax xh yc
  intro ht' v j k rv vh hj jk
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨j',J⟩ := exists_covBy_of_noMaxOrder h
  have j't := le_of_not_gt (J.2 ht')
  have j'k := (le_of_not_gt (J.2 hj)).trans_lt jk
  obtain ⟨B,BL,BT⟩ := no_capped_landing_same_horizon hreg U Mr (ra.trans ah) hc ct J j't j'k
  obtain ⟨A,AL,AT⟩ := NoExact k (ah.trans (J.lt.trans j'k))
  have Local : ∃ b, b ≤ a ∧ b ≤ v ∧ Reach b a ∧ ChainStop d b v k := by
    rcases lt_or_ge v a with va | av
    · obtain ⟨s,u,sv,vu,ua,P,S⟩ := Segments v rv va
      exact ⟨s,sv.trans va.le,sv,(show Reach s h from S.1).lower (sv.trans va.le) ah.le,
        P.stop sv vu (ua.trans (ah.le.trans hj.le)) (.inl jk)⟩
    exact ⟨a,le_rfl,av,reach_refl _,Good.stops ht' av vh hj jk⟩
  obtain ⟨b₀,ca,cv,Rc,L,LL,LT⟩ := Local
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




#print axioms capped_plateau_pin_unique
#print axioms no_exact_capped_plateau_lift
#print axioms capped_plateau_shield_transfer
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateauTransfer
