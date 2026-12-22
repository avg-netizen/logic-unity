import LogicUnity.CrossRepo.DotJointPinsReachLimitLowExactClip

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitLowRoofSeam
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitLowExactClip DotJointPinsReachLimitInteriorExact
open DotJointPinsReachLimitBoundedInteriorClip DotJointPinsReachLimitRelativeInteriorLift
open DotJointPinsReachLimitAllOriginFloor DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d q t δ w k L R : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
theorem low_left_interior_has_low_right_roof
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (ReachY : Reach a (y i))
    (Yt : y i ≤ t) (XL : x n ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u) :
    y n ≤ t := by
  have AJ : SourceRowsBefore (o) d a t δ :=
    fun _ g A R => Rows _ g (no_step_of_reach R g) A
  have AX := (all_origin_floor hreg Q U M AJ e V s ReachY Yt Md Marks).1
  have NL := (U.limit.1.trans (M.choose_spec.1.trans_le AX)).trans (e.shape.left _ _ s le_rfl)
  obtain ⟨_,_,Ext⟩ := U.base.out
  exact le_of_not_gt fun R => (U.limit.1.trans_le (M.choose_spec.1.le.trans (reach_le ReachY))).not_gt
    ((Ext _ _ _ e V NL XL R).2.1 _ s)

include hreg in
theorem canonical_pin_row_origin_marks
    (U : QuietObstruction q d t δ) (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (M : AnyMotion (o) d a) (AW : a < w) (K : w ⋖ k) (KR : k < R)
    (P : DirectPin a w k) (E : JointPins.E 2 (triple d a L) (triple d w R))
    (WT : w ≤ t) (V : R < δ) :
    Marked (Response 2 (triple d a L) (triple d w R) JointPins.E JointPins.E) R d d ∧
    ∀ u, PinnedFrom d u a → Marked (Response 2 (triple d a L) (triple d w R) JointPins.E JointPins.E) R u u := by
  have Md : Marked (Response 2 (triple d a L) (triple d w R) JointPins.E JointPins.E) R d d :=
    ⟨{d},by simpa using M.choose_spec.1.trans (AW.trans (K.lt.trans KR)),
      fun _ _ Q I => (Q.pin 0 (by decide) (I (Finset.mem_singleton_self _))).ge⟩
  refine ⟨Md,?_⟩
  intro u Pin
  have ReachW := reach_trans Pin.reach P.reach
  rcases Rows _ Pin.lt (no_step_of_reach Pin.reach Pin.lt) (Pin.above hreg M) E V
    (i:=1) (by decide) (reach_le ReachW) WT ReachW Md with ⟨Mk,_⟩|Esc
  · exact Mk.here
  exact (Esc.step.2 K.lt KR).elim

/-- Lowering the left roof along a genuine relative Age
does not alter a literal interior exact drop. -/
theorem literal_exact_left_age
    (DA : d < a) (AW : a < w) (WR : w < R) (Age : Age a c L)
    (Exact : ExactDrop a w 2 (triple d a L) (triple d w R)) :
    (c ≤ R → E 2 (triple d a c) (triple d w R)) ∧
    ExactDrop a w 2 (triple d a c) (triple d w R) := by
  classical
  have Work : ExactDrop a w 2 (triple d a c) (triple d w R) := by
    intro F FL
    let F₀ := {a,w} ∪ F
    have I₀ : F ⊆ F₀ := Finset.subset_union_right
    have a0 : a ∈ F₀ := by simp [F₀]
    have w0 : w ∈ F₀ := by simp [F₀]
    obtain ⟨G,f,H,S,FA,FW⟩ := Exact F₀ (by
      intro z m
      simp only [F₀,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl)|m
      exacts [AW.trans WR,WR,FL _ m])
    let J := F₀.image f
    have I (a) (m : a ∈ F₀) : f a ∈ J := Finset.mem_image_of_mem _ m
    obtain ⟨g,P⟩ := JointPins.E.respond Age J (by
      intro z m
      change z ∈ F₀.image f at m
      obtain ⟨u,mem,rfl⟩ := Finset.mem_image.mp m
      exact H.bound _ (S mem))
    have GA : g a = a := P.pin 0 (by decide) (FW ▸ I _ w0)
    have Fa := P.fix _ (I _ a0) FA
    have FJ (z) (m : z ∈ F) := I _ (I₀ m)
    have FG (z) (m : z ∈ F) := S (I₀ m)
    refine ⟨F,g ∘ f,⟨?_,?_,?_,fun _ m => P.bound _ (FJ _ m),?_⟩,
      Finset.Subset.refl _,?_,?_⟩
    · intro z m u w L
      exact P.mono _ (FJ _ m) _ (FJ _ w) (H.mono _ (FG _ m) _ (FG _ w) L)
    · intro z m L
      have Eq : f z = z := H.fix _ (FG _ m) L
      exact (congrArg g Eq).trans (P.fix _ (Eq ▸ FJ _ m) (L.trans DA))
    · intro z m W
      interval_cases z
      · have Eq : f d = d := H.pin 0 (by decide) (FG _ W)
        exact (congrArg g Eq).trans (P.fix _ (Eq ▸ FJ _ W) DA)
      · exact (congrArg g FW).trans GA
      · exact (lt_irrefl _ (FL _ W)).elim
    · intro n x y e On
      exact P.keep _ _ _ (H.keep _ _ _ e (fun a m => ⟨FG _ (On _ m).1,FG _ (On _ m).2⟩))
        (fun a m => ⟨FJ _ (On _ m).1,FJ _ (On _ m).2⟩)
    · exact Fa.trans_lt FA
    · exact (congrArg g FW).trans GA
  refine ⟨fun C => unfold_E.mpr ⟨⟨(trip_shape DA le_rfl Age.lo).left,(trip_shape DA AW.le WR).right,?_⟩,?_⟩,Work⟩
  · intro z h
    interval_cases z
    exacts [le_rfl,AW.le,C]
  · intro F FL
    obtain ⟨G,f,P,I,_,_⟩ := Work F FL
    exact ⟨f,⟨fun _ m _ w => P.mono _ (I m) _ (I w),fun _ m => P.fix _ (I m),
      fun _ L m => P.pin _ L (I m),fun _ m => P.bound _ (I m),
      fun _ _ _ e On => P.keep _ _ _ e (fun _ J => ⟨I (On _ J).1,I (On _ J).2⟩)⟩⟩

include hreg in
theorem low_exact_roof_location
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (ReachY : Reach a (y i))
    (Yt : y i ≤ t) (XL : x n ≤ t) (AW : a < w) (WY : w ≤ y i)
    (K : w ⋖ k) (KY : k < y n) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y) :
    y n ≤ t ∧ PrefixLevel w (y n) ∧
    ((x n = y n ∧ (∀ c, k < c → c < x n → ¬Age a c (x n))) ∨
      (x n ≤ k ∧ k ⋖ y n)) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have B := low_left_interior_has_low_right_roof hreg U M Q Rows e V s ReachY Yt XL Md Marks
  obtain ⟨E,Ex⟩ := low_exact_interior_canonical_row hreg U M Q Rows e V s ReachY AW WY B Md Marks Exact
  have WT := WY.trans Yt
  obtain ⟨Md',Marks'⟩ := canonical_pin_row_origin_marks hreg U Rows M AW K KY P E WT V
  obtain ⟨b,Next⟩ := exists_covBy_of_noMaxOrder (y n)
  have L : PrefixLevel w (y n) := by
    exact bounded_exact_interior_forces_prefix_level (n:=2) (x:=triple d a (x n))
      (y:=triple d w (y n)) hreg U M Q Rows E (i:=1) (by decide)
      P.reach WT AW K P (fun j J => by interval_cases j; exacts [(M.choose_spec.1.trans AW).le,le_rfl])
      KY B Next (U.room B Next) Md' Marks' Ex
  refine ⟨B,L,?_⟩
  rcases (e.shape.le _ le_rfl).eq_or_lt with Eq|LT
  · left
    refine ⟨Eq,?_⟩
    intro c CK CX Age
    have CR := CX.trans_le (e.shape.le _ le_rfl)
    obtain ⟨New,Norm⟩ := literal_exact_left_age M.choose_spec.1 AW (K.lt.trans KY) Age Ex
    obtain ⟨MD,MS⟩ := canonical_pin_row_origin_marks hreg U Rows M AW K KY P (New CR.le) WT V
    exact no_exact_interior_pin_below_earlier_clip hreg U M Q Rows (New CR.le) V (i:=1)
      (by decide) P.reach WT AW K P CK CR le_rfl (CR.le.trans B) MD MS Norm
  have KX : x n ≤ k := le_of_not_gt fun X =>
    no_exact_interior_pin_below_earlier_clip hreg U M Q Rows e V s ReachY Yt
      AW K P X LT le_rfl XL Md Marks Exact
  obtain ⟨c,C⟩ := exists_covBy_of_noMaxOrder k
  have CY := (le_of_not_gt (C.2 KY)).eq_or_lt.resolve_right fun Y =>
    no_exact_interior_pin_below_earlier_clip hreg U M Q Rows e V s ReachY Yt
      AW K P C.lt Y (KX.trans C.le) (Y.le.trans B) Md Marks Exact
  exact .inr ⟨KX,CY ▸ C⟩

include hreg in
/-- The low exact branch cannot end at a recurrent roof.
In the equal-roof case no strict source above the hinge
successor can reach that roof either. -/
theorem low_exact_roof_has_no_future_reach
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (Q : ReachCofinal a a)
    (Rows : ∀ u < a, ¬Step u → AnyMotion (o) d u → SourceRow (o) d u t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (ReachY : Reach a (y i))
    (Yt : y i ≤ t) (XL : x n ≤ t) (AW : a < w) (WY : w ≤ y i)
    (K : w ⋖ k) (KY : k < y n) (P : DirectPin a w k)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Marks : ∀ u, PinnedFrom d u a → Marked (Response n x y E E) (y n) u u)
    (Exact : ExactDrop a w n x y) :
    IsGreatest {c | Reach (y n) c} (y n) ∧
      (∀ c, k < c → c < y n → ¬Reach c (y n)) := by
  obtain ⟨_,Lev,Cases⟩ := low_exact_roof_location hreg U M Q Rows e V s ReachY Yt XL AW WY
    K KY P Md Marks Exact
  refine ⟨⟨reach_refl _,?_⟩,?_⟩
  · intro z R
    exact Lev.blocks ((show Reach (y n) z from R).param (K.lt.trans KY)) le_rfl
  intro c CK CY R
  rcases Cases with ⟨Eq,No⟩|⟨_,Step⟩
  · have T := No _ CK (CY.trans_eq Eq.symm)
    exact T (Eq.symm ▸ R.param (AW.trans (K.lt.trans CK)))
  exact Step.2 CK CY

#print axioms low_left_interior_has_low_right_roof
#print axioms literal_exact_left_age
#print axioms low_exact_roof_location
#print axioms low_exact_roof_has_no_future_reach
end LogicUnity.CrossRepo.DotJointPinsReachLimitLowRoofSeam
