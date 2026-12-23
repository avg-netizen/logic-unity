import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPlateauTransfer
import LogicUnity.CrossRepo.DotJointPinsAccumulationPinnedBand

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminal

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_refl reach_trans)
open JointPinsStageOne
open DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationShellTransition DotJointPinsAccumulationFrameLimit DotJointPinsAccumulationPlateauShield DotJointPinsAccumulationFramePlateau
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsAccumulationPlateauSinglePin
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOutgoingHorizon
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationFrameTransition
open DotJointPinsAccumulationCappedCompress DotJointPinsAccumulationCappedPlateauTransfer
open DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationCappedDefect
open DotJointPinsAccumulationCappedTerminalCover DotJointPinsAccumulationPinnedBand

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a h c : Ω}

theorem capped_row_or_literal_roof (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (hc : h < c) (ct : c ≤ t)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (P : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    {w k : Ω} (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (R : Reach a (y i)) (yc : y i < c) (Md : Marked (Response n x y E E) (y n) d d) :
    (Marked (Response n x y E E) (y n) a a ∧ ∀ m ≤ n, x m ≤ a → x m = y m) ∨
      (y n = k ∧ y i = w) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have ay := reach_le R
  have Fix (m : ℕ) (sm : m ≤ n) (xm : x m < a) : x m = y m := by
    obtain ⟨b,Z,A,Rb⟩ := C _ (max_lt xm M.choose_spec.1)
    have Anc := P _ ((le_max_right _ _).trans_lt Z) A Rb
    exact (Anc.row e V si yc (yc.le.trans ct) (reach_trans Rb R) Md).2 _ sm
      ((le_max_left _ _).trans Z.le)
  have Floor : a ≤ x i := le_of_not_gt fun X => X.not_ge (ay.trans_eq (Fix _ si.le X).symm)
  have Origins : ∀ a', PinnedFrom d a' a → Marked (Response n x y E E) (y n) a' a' :=
    fun _ T => (NP ⟨_,T⟩).elim
  have Land : Marked (Response n x y E E) (y n) a (y i) :=
    ⟨{y i}, by simpa using e.shape.right _ _ si le_rfl,
      fun _ _ H S => Floor.trans_eq (H.pin _ si.le (S (Finset.mem_singleton_self _))).symm⟩
  obtain ⟨u,⟨au,W⟩,Min⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | a ≤ w ∧ Marked (Response n x y E E) (y n) a w} ⟨y i,reach_le R,Land⟩
  have uy : u ≤ y i := le_of_not_gt (Min _ ⟨reach_le R,Land⟩)
  rcases au.eq_or_lt with rfl | au
  · refine .inl ⟨W,fun m sm xm => ?_⟩
    rcases xm.eq_or_lt with E | L
    · exact marked_finite e W sm (E.symm ▸ FiniteLayer.base _)
    exact Fix _ sm L
  obtain ⟨v,Vv⟩ := exists_covBy_of_noMaxOrder u
  have Pin' := capped_first_mark_pin hreg C M U P ct
    Good e V yc si R (yc.le.trans ct) au uy Vv Md Origins W (fun z az zw Z => Min _ ⟨az,Z⟩ zw)
  have da := M.choose_spec.1
  have ac := (reach_le Top.1).trans hc.le
  have Eu := capped_plateau_pin_unique hreg U da ac ct P
    (show PinnedFrom d a u from ⟨da,au,_,Pin'⟩) (show PinnedFrom d a w from ⟨da,aw,_,Pin⟩)
  have wy : w ≤ y i := Eu.symm.trans_le uy
  have yY := e.shape.right _ _ si le_rfl
  have ky := le_of_not_gt (K.2 (wy.trans_lt yY))
  rcases ky.eq_or_lt with E' | L
  · exact .inr ⟨E'.symm,wy.eq_or_lt.resolve_right (fun g => K.2 g (yY.trans_eq E'.symm)) |>.symm⟩
  left
  have MarkA : Marked (Response n x y E E) (y n) a a := by
    obtain ⟨S,SL,ST⟩ := Md
    let T := {d,a,w,k,y i} ∪ S
    refine ⟨T, ?_, ?_⟩
    · intro z m
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl)|m
      exacts [da.trans (aw.trans (K.lt.trans L)),aw.trans (K.lt.trans L),K.lt.trans L,L,yY,SL _ m]
    intro F f Q I
    by_contra! Fa
    have dF := I (show d ∈ T by simp [T])
    have aF := I (show a ∈ T by simp [T])
    have wF := I (show w ∈ T by simp [T])
    have kF := I (show k ∈ T by simp [T])
    have yF := I (show y i ∈ T by simp [T])
    have Df := ST _ _ Q (Finset.subset_union_right.trans I)
    have Da := Df.trans_lt (Q.mono _ dF _ aF da)
    have Fx0 : Reach (f a) (f (y i)) := Q.keep _ _ _ R (fun _ _ => ⟨aF,yF⟩)
    have Fx : Reach (f a) (x i) := (Q.pin _ si.le yF) ▸ Fx0
    have PA := P _ Da Fa (Fx.lower Fa.le Floor)
    have Fw : f w ≤ x i := (wy.eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun E => (Q.mono _ wF _ yF E).le)).trans_eq (Q.pin _ si.le yF)
    have Pc : PosCopy (x n) (x 0) F f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
    have Pm := Pin.map Pc aF wF kF
    have Faw := Q.mono _ aF _ wF aw
    have Fk := (Q.bound _ kF).trans_le (e.shape.le _ le_rfl)
    have Md' : Marked (Response 1 (cons (f a) (fun _ => f k)) (cons (f w) (fun _ => f k)) E E)
        (f k) d d := by
      refine ⟨{d},fun z m => ?_,fun _ _ H I => (H.fix _ (I (by simp)) Da).ge⟩
      obtain rfl := Finset.mem_singleton.mp m
      exact Da.trans (Faw.trans (Q.mono _ wF _ kF K.lt))
    have X := PA.row Pm (Fk.trans V) (i:=0) (by decide)
      (Fw.trans_lt ((e.shape.le _ si.le).trans_lt yc))
      (Fw.trans ((e.shape.le _ si.le).trans (yc.le.trans ct))) Pm.reach Md'
    exact Faw.ne (X.2 0 (by decide) le_rfl)
  refine ⟨MarkA,fun m sm xm => ?_⟩
  rcases xm.eq_or_lt with Eq | L'
  · exact marked_finite e MarkA sm (Eq.symm ▸ FiniteLayer.base _)
  exact Fix _ sm L'

/-- A capped cover and the plateau mark forbid any motion starting in
the open left wing, even if the distinguished output crosses the cap. -/
theorem covered_left_with_capped_ancestry (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (aw : a < w) (wc : w ≤ c) (ct : c ≤ t) (Rw : Reach a w)
    (Pr : CappedPrior d a c t δ) (B : RowBelowCap d a w t δ)
    (NoExact : ∀ u, a < u → NoLift d a u) (P : CappedPocket d a w w δ)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (wy : w ≤ y n) (si : i < n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Ma : Marked (Response n x y E E) (y n) a a)
    (ax : a ≤ x i) (xw : x i < w) : x i = y i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases lt_or_ge (y i) w with Y | Y
  · exact P.fixed e V wy Md si ax xw Y
  have wt := wc.trans ct
  have da := M.choose_spec.1
  obtain ⟨c,xc,cw,Lev⟩ := P.level ax xw
  by_cases ac : a = c
  · have E : x i = a := le_antisymm (xc.trans_eq ac.symm) ax
    exact marked_finite e Ma si.le (E.symm ▸ FiniteLayer.base _)
  have ac' := (ax.trans xc).lt_of_ne ac
  have cy := cw.trans_le Y
  have yY := e.shape.right _ _ si le_rfl
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (da.le.trans ax)) (xw.le.trans wt)
  have Fix : FixThrough d n x y := by
    by_contra N
    obtain ⟨A,AL,AT⟩ := P.stop ax xw le_rfl (.inl (Y.trans_lt yY))
    obtain ⟨L,LL,LT⟩ := NoExact _ (aw.trans (Y.trans_lt yY))
    obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder a
    have uw := le_of_not_gt (K.2 aw)
    have D := QuietObstruction.direct hreg U (M.choose_spec.trim K) (uw.trans wt)
    let T := {d,a,u,y i} ∪ (A ∪ L)
    have Sub : A ∪ L ⊆ T := Finset.subset_union_right
    obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
      (da.trans (aw.trans_le Y)) yt Md N T (by
        intro z m
        simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with (rfl|rfl|rfl|rfl)|m|m
        exacts [da.trans (aw.trans (Y.trans_lt yY)),aw.trans (Y.trans_lt yY),
          uw.trans_lt (Y.trans_lt yY),yY,AL _ m,LL _ m])
    have Fa := (AT (Finset.subset_union_left.trans Sub) Q R).lt_of_ne
      (LT (Finset.subset_union_right.trans Sub) Q)
    have An := Pr _ df Fa (R.lower Fa.le ax)
    have Pin := D.map Q (by simp [T]) (by simp [T]) (by simp [T])
    have Fd := Q.mono _ (by simp [T]) _ (by simp [T]) da
    have Fw := ((Q.mono _ (by simp [T]) _ (by simp [T]) (aw.trans_le Y)).trans_eq Fy).trans xw
    exact capped_ancestor_no_pin hreg U df An (Fw.trans_le wc) ct ⟨df,Fd,_,Pin⟩
  exact (capped_marked_crossing_impossible hreg U da B (Rw.lower ac'.le cw.le) cw
    (cw.le.trans wt) M ac' Lev e si xc cy Ma Fix).elim

/-- The unique pin does not prevent protection through its finite roof.
Only the one literal row is omitted; every later marked row fixes the
entire short band. -/
theorem capped_pinned_band_fixed (U : QuietObstruction q d t δ)
    (Top : IsGreatest {v | Reach a v} h) (hc : h < c) (ct : c ≤ t) (kh : k ≤ h)
    (C : ReachCofinal a a) (M : AnyMotion (o) d a)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Good : ∀ z < a, ∃ b, z < b ∧ b < a ∧ Reach b a ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (NoExact : ∀ u, a < u → NoLift d a u) (Outside : CappedOutside d a h c δ)
    (aw : a < w) (K : w ⋖ k) (Pin : DirectPin a w k) (P : CappedPocket d a w w δ) :
    CappedHorizonFixed d a k c δ := by
  classical
  have ht := hc.le.trans ct
  have da := M.choose_spec.1
  have at' := (reach_le Top.1).trans ht
  have wt := K.lt.le.trans (kh.trans ht)
  have Single : SinglePin a := by
    intro b u v j P₁ A₁ P₂ A₂
    exact capped_plateau_pin_unique hreg U da ((reach_le Top.1).trans hc.le) ct Pr
      ⟨da,A₁,_,P₁⟩ ⟨da,A₂,_,P₂⟩
  have Pa := Single.parent hreg Pin aw
  have B : RowBelowCap d a w t δ := by
    intro n i x y e V si yw yt R Md
    exact (capped_row_or_literal_roof hreg U Top hc ct C M Pr NP Good aw K Pin
      e V si R (yw.trans (K.lt.trans_le (kh.trans hc.le))) Md).resolve_right (fun E => yw.ne E.2)
  intro n i x y e V ky Md si ax xk yc
  rcases le_or_gt (y i) h with yh | hy
  · have R := (show Reach a h from Top.1).lower (ax.trans (e.shape.le _ si.le)) yh
    have Mark := ((capped_row_or_literal_roof hreg U Top hc ct C M Pr NP Good aw K Pin
      e V si R yc Md).resolve_right (fun H => ky.ne H.1.symm)).1
    rcases lt_or_ge (x i) w with xw | wx
    · exact covered_left_with_capped_ancestry hreg U M aw (K.lt.le.trans (kh.trans hc.le)) ct Pa.reach Pr B NoExact P
        e V (K.lt.le.trans ky.le) si Md Mark ax xw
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
    exact capped_ancestor_no_pin hreg U df An (Fh.trans hc) ct ⟨df,Fd,_,Map⟩
  exact Outside e V si ax (xk.trans kh) hy yc Md Fix


#print axioms capped_row_or_literal_roof
#print axioms capped_pinned_band_fixed
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminal
