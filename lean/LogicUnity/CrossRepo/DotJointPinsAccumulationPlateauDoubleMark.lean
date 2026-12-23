import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauSinglePin
import LogicUnity.CrossRepo.DotJointPinsAccumulationUltimatePin

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans reach_refl)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlateauShield DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationUltimatePin DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPocketBelow
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationFrameShield

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r a h : Ω}



/-- Two distinct old active inputs give a single finite test excluding an
exact landing at the plateau. It would transport both direct pins from
the original base to distinct outgoing pins of the plateau. -/
theorem no_exact_plateau_lift_of_two_movers (U : QuietObstruction q d t δ)
    {r₀ r₁ k : Ω} (rr : r₀ < r₁) (ra : r₁ < a) (ak : a < k) (at' : a ≤ t)
    (Pr : PlainPrior d a t δ)
    (M₀ : AnyMotion (o) d r₀) (M₁ : AnyMotion (o) d r₁) : NoLift d a k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s₀,K₀⟩ := exists_covBy_of_noMaxOrder r₀
  obtain ⟨s₁,K₁⟩ := exists_covBy_of_noMaxOrder r₁
  have s₀a := le_of_not_gt (K₀.2 (rr.trans ra))
  have s₁a := le_of_not_gt (K₁.2 ra)
  have d₀ := M₀.choose_spec.1
  have d₁ := M₁.choose_spec.1
  have D₀ := QuietObstruction.direct hreg U (M₀.choose_spec.trim K₀) (s₀a.trans at')
  have D₁ := QuietObstruction.direct hreg U (M₁.choose_spec.trim K₁) (s₁a.trans at')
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
    (plateau_pin_unique hreg U (d₁.trans ra) at' Pr ⟨d₁.trans ra,A₀,_,P₀⟩ ⟨d₁.trans ra,A₁,_,P₁⟩)

theorem plateau_shield_transfer_no_exact_lift (U : QuietObstruction q d t δ)
    (Mr : AnyMotion (o) d r) (ra : r < a) (ah : a < h) (ht : h ≤ t)
    (Top : IsGreatest {v | Reach a v} h)
    (Pr : PlainPrior d a t δ)
    (NoExact : ∀ k, a < k → NoLift d a k)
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
  obtain ⟨A,AL,AT⟩ := NoExact k (ah.trans (J.lt.trans j'k))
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



/-- Thus a first-bad-shell plateau furnished by the maximal continuation
has a genuine bad relative shield, regardless of where its pin roof sits. -/
theorem plateau_bad_shield_from_two_frames (U : QuietObstruction q d t δ)
    (F : BadShell hreg q d t δ r h) (ra : r < a) (ah : a < h)
    (Top : IsGreatest {v | Reach a v} h) (Pr : PlainPrior d a t δ)
    (Before : FrameBefore d a δ) (Segs : PlateauSegments d r a h δ)
    (Moves : ∀ z < a, ∃ v, z < v ∧ v < a ∧ AnyMotion (o) d v) :
    ¬FrameShield d a h t δ := by
  intro H
  obtain ⟨s,rs,sa,M⟩ := Moves r ra
  have HT := F.shell.bound
  have No (k : Ω) (ak : a < k) : NoLift d a k :=
    no_exact_plateau_lift_of_two_movers hreg U rs sa ak (ah.le.trans HT) Pr F.moves M
  exact F.shield_bad (plateau_shield_transfer_no_exact_lift hreg U F.moves ra ah HT Top Pr No Before Segs H)

#print axioms no_exact_plateau_lift_of_two_movers
#print axioms plateau_shield_transfer_no_exact_lift
#print axioms plateau_bad_shield_from_two_frames
end LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark
