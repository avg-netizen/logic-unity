import LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedChildGeometry

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedBand

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationGlue
open DotJointPinsAccumulationFrameRestore DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationPlateauExactRoof DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationPinnedChild
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationPocketBelow

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w k h l : Ω}

theorem pinned_band_stops (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (Pa : ReachParent a w) (K : w ⋖ k) (wt : w ≤ t)
    (P : CappedPocket d a w w δ) : FrameStops d a k := by
  classical
  intro v j z av vk kj jz
  rcases lt_or_ge v w with vw | wv
  · exact P.stop av vw (K.lt.le.trans kj.le) (.inl jz)
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder a
  have da := M.choose_spec.1
  have uw := le_of_not_gt (Uu.2 Pa.lt)
  have A := QuietObstruction.direct hreg U (M.choose_spec.trim Uu) (uw.trans wt)
  let F : Finset Ω := {d,a,u}
  refine ⟨F,?_,?_⟩
  · intro b m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [da.trans (Pa.lt.trans (K.lt.trans (kj.trans jz))),
      Pa.lt.trans (K.lt.trans (kj.trans jz)),uw.trans_lt (K.lt.trans (kj.trans jz))]
  intro T b f I Q R
  by_contra! Df
  have W : w ≤ f d := le_of_not_gt fun L => Pa.gap _ Df L (R.lower L.le wv)
  have H : f d ≤ k := (reach_le R).trans vk
  have Pin := A.map Q (I (by simp [F])) (I (by simp [F])) (I (by simp [F]))
  have Strict := Q.mono _ (I (by simp [F])) _ (I (by simp [F])) da
  rcases W.eq_or_lt with E | L
  · exact Pa.no_cofinal (E.symm ▸ Pin.cofinal Strict)
  have Eq := le_antisymm H (le_of_not_gt (K.2 L))
  exact no_step_of_reach (Eq ▸ Pin.reach) (Eq ▸ Strict) ⟨w,K⟩

/-- The unique pin does not prevent protection through its finite roof.
Only the one literal row is omitted; every later marked row fixes the
entire short band. -/
theorem pinned_band_fixed (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t) (kh : k ≤ h)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (Outside : OutsideGuard d a h δ)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) (P : CappedPocket d a w w δ) :
    HorizonFixed d a k δ := by
  classical
  have da := M.choose_spec.1
  have at' := (reach_le Top.1).trans ht
  have wt := K.lt.le.trans (kh.trans ht)
  have Pa := plateau_pin_parent hreg U da at' Pr (show PinnedFrom d a w from ⟨da,aw,k,Pin⟩)
  have B := plateau_row_inside_cap hreg U Top ht C M Pr NP Good aw K Pin
  intro n i x y e V ky Md si ax xk
  rcases le_or_gt (y i) h with yh | hy
  · have R := (show Reach a h from Top.1).lower (ax.trans (e.shape.le _ si.le)) yh
    have Mark := ((plateau_row_or_literal_roof hreg U Top ht C M Pr NP Good aw K Pin
      e V si R (yh.trans ht) Md).resolve_right (fun H => ky.ne H.1.symm)).1
    rcases lt_or_ge (x i) w with xw | wx
    · exact capped_cover_fixes_left_with_plateau_mark hreg U M aw wt Pa.reach Pr B NoExact P
        e V (K.lt.le.trans ky.le) si Md Mark ax xw
    have Single : SinglePin a := by
      intro b u c v Pb Ab Pc Ac
      exact plateau_pin_unique hreg U da at' Pr ⟨da,Ab,_,Pb⟩ ⟨da,Ac,_,Pc⟩
    have MarkW := Single.mark hreg Pin aw K e si wx R ky Mark
    exact marked_finite e MarkW si.le (((FiniteLayer.base w).next K).lower wx xk)
  exfalso
  have Y := kh.trans_lt hy
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (da.le.trans ax)) (xk.trans (kh.trans ht))
  have yY := e.shape.right _ _ si le_rfl
  have Fix : FixThrough d n x y := by
    by_contra N
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨A,AL,AT⟩ := pinned_band_stops hreg U M Pa K wt P ax xk Y yY
    obtain ⟨L,LL,LT⟩ := NoExact _ (aw.trans (K.lt.trans (Y.trans yY)))
    obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder a
    have uw := le_of_not_gt (Uu.2 aw)
    have D := QuietObstruction.direct hreg U (M.choose_spec.trim Uu) (uw.trans wt)
    let T := {d,a,u,y i} ∪ (A ∪ L)
    have Sub : A ∪ L ⊆ T := Finset.subset_union_right
    obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
      (da.trans (aw.trans (K.lt.trans Y))) yt Md N T (by
        intro z m
        simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with (rfl|rfl|rfl|rfl)|m|m
        exacts [da.trans (aw.trans (K.lt.trans (Y.trans yY))),
          aw.trans (K.lt.trans (Y.trans yY)),uw.trans_lt (K.lt.trans (Y.trans yY)),yY,AL _ m,LL _ m])
    have Fa := (AT (Finset.subset_union_left.trans Sub) Q R).lt_of_ne
      (LT (Finset.subset_union_right.trans Sub) Q)
    have An := Pr _ df Fa (R.lower Fa.le ax)
    have Map := D.map Q (by simp [T]) (by simp [T]) (by simp [T])
    have Fd := Q.mono _ (by simp [T]) _ (by simp [T]) da
    have Fh := ((Q.mono _ (by simp [T]) _ (by simp [T]) (aw.trans (K.lt.trans Y))).trans_eq Fy).trans_le
      (xk.trans kh)
    exact plain_root_has_no_outpin hreg U df An Fd Fh ht Map.reach ⟨df,Fd,_,Map⟩
  exact Outside e V si ax (xk.trans kh) hy Md Fix

theorem pinned_child_seed_past_roof (D : SourceGeometry (o) d a w t δ l)
    (K : w ⋖ k) (kl : k < l) (Stops : FrameStops d a k)
    (Fix : HorizonFixed d a k δ) {u : Ω} (Ku : k ⋖ u) :
    PocketBelow d w u l δ := by
  have W : PocketThrough d w k l δ := by
    refine ⟨K.lt,kl,(PrefixLevel.base w).next K,?_,?_,?_⟩
    · intro b z wb bk R
      have E := le_antisymm bk (le_of_not_gt (K.2 wb))
      exact le_of_not_gt fun kz => no_step_of_reach (E ▸ R) kz ⟨_,K⟩
    · intro v j z wv vk kj jz
      obtain ⟨F,FL,FT⟩ := Stops (D.parent.lt.le.trans wv) vk kj jz
      exact ⟨F,FL,fun {_ _ _} I Q R => (FT I Q R).trans D.parent.lt.le⟩
    · intro n i x y e V ky Md si wx xk
      exact Fix e V ky Md si (D.parent.lt.le.trans wx) xk
  exact PocketBelow.of_through W Ku

#print axioms pinned_band_stops
#print axioms pinned_band_fixed
#print axioms pinned_child_seed_past_roof
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedBand
