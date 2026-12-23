import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedGeometry

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedContinuation

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_refl)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationCappedPinnedGeometry DotJointPinsAccumulationCappedNarrow
open DotJointPinsAccumulationCappedPlateauTransfer DotJointPinsAccumulationCappedTerminal
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationCappedMax
open DotJointPinsAccumulationCappedDefect DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationFrameRestore DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationGlue
open DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationPinnedChildGeometry
open DotJointPinsAccumulationPinnedBand DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationPocketBelow

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w k h l c : Ω}

theorem capped_pinned_child_safe_guard (U : QuietObstruction q d t δ)
    (Ma : AnyMotion (o) d a) (wc : w ≤ c) (ct : c ≤ t)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k)
    (S : SourceGeometry (o) d a w t δ l) (kl : k ≤ l) :
    RootGuard (o) d w k l := by
  have da := Ma.choose_spec.1
  have P : PinnedFrom d a w := ⟨da,aw,k,Pin⟩
  have Mw := Pin.active hreg Ma aw
  have W := QuietObstruction.safe_succ hreg U Mw K (kl.trans S.bound)
  refine ⟨da.le.trans aw.le,.inr K,S.top.1,W,?_⟩
  intro n x y i e ky yl si wy Md
  have V := yl.trans_lt (S.bound.trans_lt U.base.bound)
  have yi := (e.shape.right _ _ si le_rfl).le.trans yl
  have R := (show Reach w l from S.top.1).lower wy yi
  obtain ⟨Mark,Fix⟩ := (S.row e V si wy (yi.trans S.bound) R Md).resolve_right (by
    rintro ⟨H,_,b,bw,Pb,Nb⟩
    rcases bw.eq_or_lt with E | bw
    · exact S.parent.no_cofinal ((E ▸ Pb).cofinal)
    have Pw := Pb.trim hreg bw R
    have ac := aw.le.trans wc
    have Pa := narrow_pin_parent hreg U da ac ct Pr P
    have ba : b = a := by
      rcases lt_trichotomy b a with L | E | L
      · exact (NP ⟨_,Pw.trim hreg L Pa.reach⟩).elim
      · exact E
      exact (Pa.gap _ L Pw.lt Pw.reach).elim
    have Ey := capped_plateau_pin_unique hreg U da ac ct Pr (ba ▸ Pb) P
    exact H.2 (Ey.symm ▸ K.lt) ky)
  refine ⟨Mark.here,fun m hm xk => ?_⟩
  rcases le_or_gt (x m) w with xw | wx
  · exact Fix _ hm xw
  exact marked_finite e Mark.here hm (((FiniteLayer.base w).next K).lower wx.le xk)

theorem capped_pinned_short_seal (P : CappedPocket d a w w δ) (aw : a < w) (K : w ⋖ k)
    (kc : k < c) (Bound : ∀ z, Reach w z → z ≤ k)
    (Lev : PrefixLevel a k) (Stops : FrameStops d a k) (Fix : CappedHorizonFixed d a k c δ) :
    CappedThrough d a k c δ := by
  refine ⟨aw.trans K.lt,kc,Lev,?_,Stops,Fix⟩
  intro b z ab bk R
  rcases lt_trichotomy b w with L | E | L
  · exact (P.closed ab L R).le.trans K.lt.le
  · exact Bound _ (E ▸ R)
  have E := le_antisymm bk (le_of_not_gt (K.2 L))
  exact le_of_not_gt fun H => no_step_of_reach (E ▸ R) H ⟨w,K⟩


theorem capped_pinned_child_seed (D : SourceGeometry (o) d a w t δ l)
    (K : w ⋖ k) (kc : k < c) (Stops : FrameStops d a k)
    (Fix : CappedHorizonFixed d a k c δ) {u : Ω} (Ku : k ⋖ u) :
    CappedPocket d w u c δ := by
  have W : CappedThrough d w k c δ := by
    refine ⟨K.lt,kc,(PrefixLevel.base w).next K,?_,?_,?_⟩
    · intro b z wb bk R
      have E := le_antisymm bk (le_of_not_gt (K.2 wb))
      exact le_of_not_gt fun kz => no_step_of_reach (E ▸ R) kz ⟨_,K⟩
    · intro v j z wv vk kj jz
      obtain ⟨F,FL,FT⟩ := Stops (D.parent.lt.le.trans wv) vk kj jz
      exact ⟨F,FL,fun {_ _ _} I Q R => (FT I Q R).trans D.parent.lt.le⟩
    · intro n i x y e V ky Md si wx xk yc
      exact Fix e V ky Md si (D.parent.lt.le.trans wx) xk yc
  exact CappedPocket.of_through W Ku

theorem capped_high_pin_continuation (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (hc : h < c) (ct : c ≤ t) (kh : k < h)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (Outside : CappedOutside d a h c δ)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) (P : CappedPocket d a w w δ) :
    CappedThrough d a k c δ ∨
      ∃ l u, k < l ∧ l ≤ h ∧ k ⋖ u ∧ SourceGeometry (o) d a w t δ l ∧
        PrefixLevel a l ∧ RootGuard (o) d w k l ∧ CappedPocket d w u c δ ∧ u ≤ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have kc := kh.trans hc
  have wc := K.lt.le.trans kc.le
  have wt := wc.trans ct
  have Pa := narrow_pin_parent hreg U M.choose_spec.1 (aw.le.trans wc) ct Pr
    (show PinnedFrom d a w from ⟨M.choose_spec.1,aw,k,Pin⟩)
  have Stops := pinned_band_stops hreg U M Pa K wt P
  have Fix := capped_pinned_band_fixed hreg U Top hc ct kh.le C M Pr NP Good NoExact Outside aw K Pin P
  by_cases StepW : Step w
  · obtain ⟨c,Cc⟩ := StepW
    have ac := Cc.le_of_lt aw
    obtain ⟨b,cb,bw,Lev⟩ := P.level ac Cc.lt
    have Eq := le_antisymm cb (Cc.le_of_lt bw)
    have L : PrefixLevel a c := Eq ▸ Lev
    refine .inl (capped_pinned_short_seal P aw K kc (fun z R => ?_) ((L.next Cc).next K) Stops Fix)
    exact (le_of_not_gt fun H => no_step_of_reach R H ⟨c,Cc⟩).trans K.le
  obtain ⟨l,S,lh,Lev⟩ := capped_pinned_child_geometry hreg U Top hc ct wt C M Pr NP Good NoExact aw K Pin P StepW
  have kl := le_of_not_gt (K.2 S.longer)
  rcases kl.eq_or_lt with E | L
  · subst l
    exact .inl (capped_pinned_short_seal P aw K kc (fun _ R => S.top.2 R) Lev Stops Fix)
  have Guard := capped_pinned_child_safe_guard hreg U M wc ct Pr NP aw K Pin S L.le
  obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder k
  exact .inr ⟨l,u,L,lh,Uu,S,Lev,Guard,capped_pinned_child_seed hreg S K kc Stops Fix Uu,le_of_not_gt (Uu.2 L)⟩


#print axioms capped_pinned_child_safe_guard
#print axioms capped_high_pin_continuation
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPinnedContinuation
