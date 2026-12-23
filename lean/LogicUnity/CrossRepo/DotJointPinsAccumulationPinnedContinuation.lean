import LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedBand

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedContinuation

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_refl)
open DotJointPinsReachLimitGeometryWindow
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
variable {q d t δ a w k h l : Ω}

/-- Literal-pin escape is below the safe restoration point at the pinned
child. RootGuard deliberately needs its source row only above that point. -/
theorem pinned_child_safe_guard (U : QuietObstruction q d t δ)
    (Ma : AnyMotion (o) d a) (at' : a ≤ t)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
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
    have ba := plateau_pin_only_origin hreg U da at' Pr NP P Pw
    have Ey := plateau_pin_unique hreg U da at' Pr (ba ▸ Pb) P
    exact H.2 (Ey.symm ▸ K.lt) ky)
  refine ⟨Mark.here,fun m hm xk => ?_⟩
  rcases le_or_gt (x m) w with xw | wx
  · exact Fix _ hm xw
  exact marked_finite e Mark.here hm (((FiniteLayer.base w).next K).lower wx.le xk)

theorem pinned_full_short_seal (P : CappedPocket d a w w δ) (aw : a < w) (K : w ⋖ k)
    (kh : k < h) (Bound : ∀ z, Reach w z → z ≤ k)
    (Lev : PrefixLevel a k) (Stops : FrameStops d a k) (Fix : HorizonFixed d a k δ) :
    PocketThrough d a k h δ := by
  refine ⟨aw.trans K.lt,kh,Lev,?_,Stops,Fix⟩
  intro b z ab bk R
  rcases lt_trichotomy b w with L | E | L
  · exact (P.closed ab L R).le.trans K.lt.le
  · exact Bound _ (E ▸ R)
  have E := le_antisymm bk (le_of_not_gt (K.2 L))
  exact le_of_not_gt fun H => no_step_of_reach (E ▸ R) H ⟨w,K⟩

/-- With the left side covered, a high pin is not a terminal obstruction:
either its short roof is sealed, or work can genuinely restart at its
pinned child with a safe guard and a pocket strictly past that roof. -/
theorem high_pin_covered_left_continuation (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (ht : h ≤ t) (kh : k < h)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : PlainPrior d a t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (Outside : OutsideGuard d a h δ)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) (P : CappedPocket d a w w δ) :
    PocketThrough d a k h δ ∨
      ∃ l u, k < l ∧ l ≤ h ∧ k ⋖ u ∧ SourceGeometry (o) d a w t δ l ∧
        PrefixLevel a l ∧ RootGuard (o) d w k l ∧ PocketBelow d w u l δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have wt := K.lt.le.trans (kh.le.trans ht)
  have Pa := plateau_pin_parent hreg U M.choose_spec.1 ((reach_le Top.1).trans ht) Pr
    (show PinnedFrom d a w from ⟨M.choose_spec.1,aw,k,Pin⟩)
  have Stops := pinned_band_stops hreg U M Pa K wt P
  have Fix := pinned_band_fixed hreg U Top ht kh.le C M Pr NP Good NoExact Outside aw K Pin P
  by_cases StepW : Step w
  · obtain ⟨c,Cc⟩ := StepW
    have ac := Cc.le_of_lt aw
    obtain ⟨b,cb,bw,Lev⟩ := P.level ac Cc.lt
    have Eq := le_antisymm cb (Cc.le_of_lt bw)
    have L : PrefixLevel a c := Eq ▸ Lev
    refine .inl (pinned_full_short_seal P aw K kh (fun z R => ?_) ((L.next Cc).next K) Stops Fix)
    exact (le_of_not_gt fun H => no_step_of_reach R H ⟨c,Cc⟩).trans K.le
  obtain ⟨l,S,lh,Lev⟩ := pinned_child_geometry hreg U Top ht wt C M Pr NP Good NoExact aw K Pin P StepW
  have kl := le_of_not_gt (K.2 S.longer)
  rcases kl.eq_or_lt with E | L
  · subst l
    exact .inl (pinned_full_short_seal P aw K kh (fun _ R => S.top.2 R) Lev Stops Fix)
  have Guard := pinned_child_safe_guard hreg U M ((reach_le Top.1).trans ht) Pr NP aw K Pin S L.le
  obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder k
  exact .inr ⟨l,u,L,lh,Uu,S,Lev,Guard,pinned_child_seed_past_roof hreg S K L Stops Fix Uu⟩

#print axioms pinned_child_safe_guard
#print axioms high_pin_covered_left_continuation
end LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedContinuation
