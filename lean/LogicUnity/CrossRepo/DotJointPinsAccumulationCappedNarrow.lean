import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminal

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedNarrow

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationCappedWindowBad DotJointPinsAccumulationCappedPlateauTransfer
open JointPinsRoom (Age next_iff)
open DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationFrameShield
open DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationCappedWindow
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationCappedCross
open DotJointPinsAccumulationCappedDefect DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationCappedSeedDescent DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedMax DotJointPinsAccumulationRelativeBoundary

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h w l c : Ω}
include hreg



theorem restrict_capped_ancestor (A : CappedAncestor d r c t δ) (wc : w ≤ c) :
    CappedAncestor d r w t δ :=
  ⟨fun {_ _ _ _} e V si yw yt R Md => A.row e V si (yw.trans_le wc) yt R Md,A.no_incoming⟩

theorem narrow_pin_parent (U : QuietObstruction q d t δ)
    (da : d < r) (rc : r ≤ c) (ct : c ≤ t) (Pr : CappedPrior d r c t δ)
    (Pin : PinnedFrom d r w) : ReachParent r w := by
  refine ⟨Pin.lt,Pin.reach,?_⟩
  intro v rv vw R
  exact vw.ne (capped_plateau_pin_unique hreg U da rc ct Pr (Pin.trim hreg rv R) Pin)

variable {a : Ω}
theorem narrow_cut_plain (U : QuietObstruction q d t δ)
    (da : d < a) (wc : w ≤ c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
    (NP : ¬IncomingPin d a) (Pin : PinnedFrom d a w)
    (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ) (sw : s < w) :
    PlainAnchor d s t δ := by
  have ac := Pin.lt.le.trans wc
  have Pa := narrow_pin_parent hreg U da ac ct Pr Pin
  have Ps := capped_parent hreg Pa P
  have No : ¬IncomingPin d s := by
    rintro ⟨b,Q⟩
    rcases lt_trichotomy b a with ba | E | ab
    · exact NP ⟨_,Q.trim hreg ba Ps.reach⟩
    · exact sw.ne (capped_plateau_pin_unique hreg U da ac ct Pr (E ▸ Q) Pin)
    exact (lt_irrefl s) (P.closed ab Q.lt Q.reach)
  refine ⟨?_,No⟩
  intro n x y i e V si sy yt R Md
  have yw : y i < w := lt_of_not_ge fun W => Pa.gap _ P.low sw (R.lower sw.le W)
  obtain ⟨Ma,Fix⟩ := B e V si yw yt (reach_trans Ps.reach R) Md
  have Roof := sy.trans_lt (e.shape.right _ _ si le_rfl)
  have Xi : s ≤ x i := le_of_not_gt fun X => by
    have E : x i = y i := by
      rcases le_or_gt (x i) a with L | L
      · exact Fix _ si.le L
      exact P.fixed e V Roof.le Md si L.le X yw
    exact X.not_ge (sy.trans_eq E.symm)
  have Ms := Ps.mark e si Xi R Ma
  refine ⟨Ms,fun m mi xm => ?_⟩
  rcases xm.eq_or_lt with E | X
  · exact marked_finite e Ms mi (E.symm ▸ FiniteLayer.base _)
  have mI : m < i := lt_of_not_ge fun I => by
    have Xle : x i ≤ x m := I.eq_or_lt.elim (fun E => (congrArg x E).le)
      (fun L => (e.shape.left _ _ L mi).le)
    exact X.not_ge (Xi.trans Xle)
  have yw' := (e.shape.right _ _ mI si.le).trans yw
  rcases le_or_gt (x m) a with L | L
  · exact Fix _ mi L
  exact P.fixed e V Roof.le Md (mI.trans si) L.le X yw'

theorem narrow_child_geometry (U : QuietObstruction q d t δ)
    (da : d < a) (wc : w ≤ c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ)
    (NP : ¬IncomingPin d a) (Pin : PinnedFrom d a w)
    (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ)
    (sw : s < w) (NS : ¬Step s) :
    ∃ l, s < l ∧ l < w ∧ SourceGeometry (o) d a s t δ l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have wt := wc.trans ct
  have ac := Pin.lt.le.trans wc
  have Pa := narrow_pin_parent hreg U da ac ct Pr Pin
  have Ps := capped_parent hreg Pa P
  have Flat := capped_cut_flat hreg U da wt Pa B P NS
  have H (z : Ω) (R : Reach s z) : z < w :=
    lt_of_not_ge fun W => Pa.gap _ P.low sw (R.lower sw.le W)
  obtain ⟨l,T⟩ := bounded_reach_top (fun z R => (H z R).le)
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder s
  have sl := K.lt.trans_le (T.2 ((next_iff K).mpr
    (Flat.recurrent_of_limit Ps.lt Ps.reach NS)))
  have lw := H _ T.1
  exact ⟨l,sl,lw,⟨Ps,NS,(narrow_cut_plain hreg U da wc ct Pr NP Pin B P sw).source,
    Flat,sl,T,lw.le.trans wt⟩⟩

theorem narrow_sources_before (U : QuietObstruction q d t δ)
    (da : d < a) (wc : w ≤ c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Pin : PinnedFrom d a w) (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ) :
    SourceRowsBefore (o) d s t w := by
  have ac := Pin.lt.le.trans wc
  have wt := wc.trans ct
  have Pa := narrow_pin_parent hreg U da ac ct Pr Pin
  intro b bs M R
  rcases lt_trichotomy b a with ba | E | ab
  · exact CappedAncestor.source_rows hreg (restrict_capped_ancestor hreg (Pr _ M.choose_spec.1 ba
      (R.lower ba.le P.low.le)) wc) (wt.trans_lt U.base.bound).le
  · subst b
    intro n x y i e V si bx yt R' Md
    obtain ⟨Mark,Fix⟩ := B e (V.trans ((wc.trans ct).trans_lt U.base.bound)) si
      ((e.shape.right _ _ si le_rfl).trans V) yt R' Md
    exact .inl ⟨⟨Mark,fun _ Pin' => (NP ⟨_,Pin'⟩).elim⟩,Fix⟩
  exact ((lt_irrefl s) (P.closed ab bs R)).elim

theorem narrow_cut_exact_level (U : QuietObstruction q d t δ)
    (da : d < a) (wc : w ≤ c) (ct : c ≤ t) (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Pin : PinnedFrom d a w) (B : RowBelowCap d a w t δ) (P : CappedPocket d a s w δ)
    (sw : s < w) (NS : ¬Step s) (M : AnyMotion (o) d a) :
    ∃ l, SourceGeometry (o) d a s t δ l ∧ l < w ∧
      IsLeast {v | s ≤ v ∧ PrefixLevel a v} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l,sl,lw,S⟩ := narrow_child_geometry hreg U da wc ct Pr NP Pin B P sw NS
  have SW : SourceGeometry (o) d a s t w l := by
    refine ⟨S.parent,S.nonstep,?_,S.flat,S.longer,S.top,S.bound⟩
    intro n x y i e V si sx yt R Md
    exact S.row e (V.trans ((wc.trans ct).trans_lt U.base.bound)) si sx yt R Md
  have SB := narrow_sources_before hreg U da wc ct Pr NP Pin B P
  have NoAge : ∀ v, l < v → ¬Age a s v := fun _ lv =>
    thin_skip_parent_child_no_age hreg U (.inr M) SW lw SB (fun _ av vs => P.level av.le vs) lv
  have R : Reach s l := S.top.1
  refine ⟨l,S,lw,⟨⟨sl.le,?_⟩,?_⟩⟩
  · obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
    exact (prefix_level_iff (P.low.trans sl) K).mpr fun H =>
      NoAge _ K.lt (E.comp (R.param P.low) H)
  · intro v V
    change s ≤ v ∧ PrefixLevel a v at V
    apply le_of_not_gt
    intro vl
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    exact (prefix_level_iff (P.low.trans_le V.1) K).mp V.2
      (age_part hreg (R.param P.low) V.1 K.le (le_of_not_gt (K.2 vl)))

theorem narrow_extend_successor (U : QuietObstruction q d t δ)
    (dr : d < r) (wc : w ≤ c) (ct : c ≤ t) (Pr : CappedPrior d r c t δ)
    (B : RowBelowCap d r w t δ) (Rw : Reach r w)
    (P : CappedPocket d r s w δ) (sw : s < w) (Ns : Step s)
    (Mr : AnyMotion (o) d r) (NoExact : ∀ k, r < k → NoLift d r k) :
    CappedThrough d r s w δ := by
  classical
  have wt := wc.trans ct
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,C⟩ := Ns
  obtain ⟨a,ca,as',L⟩ := P.level (C.le_of_lt P.low) C.lt
  have ac := le_antisymm (C.le_of_lt as') ca
  have Lev : PrefixLevel r s := ((ac ▸ L : PrefixLevel r c).next C)
  have Stop : ∀ ⦃v j l⦄, r ≤ v → v ≤ s → s < j → j < l → ChainStop d r v l := by
    intro v j l rv vs sj jl
    rcases vs.eq_or_lt with E | vs
    · subst v
      obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
      have kw := le_of_not_gt (K.2 sw)
      have kl := (le_of_not_gt (K.2 sj)).trans_lt jl
      refine ⟨{d,k}, ?_, ?_⟩
      · intro z m
        simp only [Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl | rfl
        exacts [dr.trans (P.low.trans (K.lt.trans kl)),kl]
      intro F a f I Q R
      by_contra! df
      have sf := le_of_not_gt fun fs => (lt_irrefl _) (P.closed df fs R)
      have Fd := le_antisymm (reach_le R) sf
      have Dj := (U.limit.reach hreg U.lt.le).2.lower (dr.trans (P.low.trans K.lt)).le
        (kw.trans wt)
      have Rf : Reach s (f k) := Fd ▸ Q.keep _ _ _ Dj (fun _ _ => ⟨I (by simp),I (by simp)⟩)
      have H := (Q.mono _ (I (by simp)) _ (I (by simp)) (dr.trans (P.low.trans K.lt)))
      exact no_step_of_reach Rf (Fd ▸ H) ⟨c,C⟩
    exact P.stop rv vs sj.le (.inl jl)
  refine ⟨P.low, sw, Lev, ?_, Stop, ?_⟩
  · intro u z ru us R
    rcases us.eq_or_lt with E | E
    · subst u
      exact le_of_not_gt fun H => no_step_of_reach R H ⟨c,C⟩
    exact (P.closed ru E R).le
  intro n i x y e V sy Md si rx xs yw
  rcases xs.eq_or_lt with X | X
  · refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    have Y := X.symm.trans_lt M
    have yY := e.shape.right _ _ si le_rfl
    have yt := yw.le.trans wt
    have Fix : FixThrough d n x y := by
      by_contra No
      obtain ⟨A, AL, AT⟩ := Stop rx X.le Y yY
      obtain ⟨D, DL, DT⟩ := NoExact _ (P.low.trans (Y.trans yY))
      obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
      have r's := le_of_not_gt (K.2 P.low)
      have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim K)
        (r's.trans (sw.le.trans wt))
      let T := {d,r,r',y i} ∪ (A ∪ D)
      have Sub : A ∪ D ⊆ T := Finset.subset_union_right
      have dy := dr.trans (P.low.trans Y)
      obtain ⟨f, _, Q, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
        intro z m
        simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with (rfl | rfl | rfl | rfl) | m | m
        exacts [dy.trans yY,(P.low.trans Y).trans yY,r's.trans_lt (Y.trans yY),yY,AL _ m,DL _ m])
      have Fr := (AT (Finset.subset_union_left.trans Sub) Q R).lt_of_ne
        (DT (Finset.subset_union_right.trans Sub) Q)
      have A' := Pr _ db Fr (R.lower Fr.le rx)
      have Map := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fd := Q.mono _ (by simp [T]) _ (by simp [T]) dr
      have Fs := (Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans Y)).trans_eq (Fy.trans X)
      exact capped_ancestor_no_pin hreg U db A' (Fs.trans (sw.trans_le wc)) ct ⟨db,Fd,_,Map⟩
    exact capped_fixed_crossing_impossible hreg U dr B (Rw.lower (P.low.trans Y).le yw.le)
      yw yt Mr P.low Y.le Lev e V si rx X.le Y le_rfl Md Fix
  exact P.fixed e V sy.le Md si rx X yw

theorem narrow_max_nonstep (U : QuietObstruction q d t δ)
    (dr : d < r) (wc : w ≤ c) (ct : c ≤ t) (Pr : CappedPrior d r c t δ)
    (B : RowBelowCap d r w t δ) (Rw : Reach r w)
    (P : CappedPocket d r s w δ) (sw : s < w) (Mr : AnyMotion (o) d r)
    (NoExact : ∀ k, r < k → NoLift d r k)
    (Max : ∀ u, CappedPocket d r u w δ → u ≤ s) : ¬Step s := by
  intro N
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  exact K.lt.not_ge (Max _ (CappedPocket.of_through
    (narrow_extend_successor hreg U dr wc ct Pr B Rw P sw N Mr NoExact) K))

theorem narrow_inactive_has_shield (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r) (wc : w ≤ c) (ct : c ≤ t)
    (Pr : CappedPrior d r c t δ) (P : CappedPocket d r s w δ)
    (S : SourceGeometry (o) d r s t δ l) (lw : l < w)
    (N : ¬AnyMotion (o) d s) (Mr : AnyMotion (o) d r)
    (NoExact : ∀ k, r < k → NoLift d r k) (Out : CappedOutside d s l w δ) :
    CappedShield d s l w t δ := by
  classical
  have wt := wc.trans ct
  have lt := lw.trans_le wt
  have Stop (lt' : l < t) := capped_inactive_stops hreg U dr P S N lt'
  refine ⟨?_,?_⟩
  · intro n i x y e V ly Md si sx xl yw
    refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    have Y : l < y i := lt_of_not_ge fun B =>
      M.ne (capped_inactive_quiet hreg U J dr P S N lt e V si sx B ly)
    have yY := e.shape.right _ _ si le_rfl
    have yt := yw.le.trans wt
    have F : FixThrough d n x y := by
      by_contra NF
      obtain ⟨A,AL,AT⟩ := Stop lt (P.low.le.trans sx) xl Y yY
      obtain ⟨L,LL,LT⟩ := NoExact _ (P.low.trans (S.longer.trans (Y.trans yY)))
      haveI : NoMaxOrder Ω := hreg.noMaxOrder
      obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder r
      have us := le_of_not_gt (K.2 P.low)
      have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (us.trans (S.longer.le.trans S.bound))
      let T := {d,r,u,y i} ∪ (A ∪ L)
      have Sub : A ∪ L ⊆ T := Finset.subset_union_right
      obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
        (dr.trans (P.low.trans (S.longer.trans Y))) yt Md NF T (by
          intro z m
          simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with (rfl|rfl|rfl|rfl)|m|m
          exacts [dr.trans (P.low.trans (S.longer.trans (Y.trans yY))),
            P.low.trans (S.longer.trans (Y.trans yY)),us.trans_lt (S.longer.trans (Y.trans yY)),
            yY,AL _ m,LL _ m])
      have Fa := (AT (Finset.subset_union_left.trans Sub) Q R).lt_of_ne
        (LT (Finset.subset_union_right.trans Sub) Q)
      have An := Pr _ df Fa (R.lower Fa.le (P.low.le.trans sx))
      have Pm := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fr := Q.mono _ (by simp [T]) _ (by simp [T]) dr
      have Fx := ((Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans (S.longer.trans Y))).trans_eq Fy).trans_le xl
      exact capped_ancestor_no_pin hreg U df An (Fx.trans (lw.trans_le wc)) ct ⟨df,Fr,_,Pm⟩
    exact Out e V si sx xl Y yw Md F
  · intro lt' v j k sv vl lj jk
    obtain ⟨A,AL,AT⟩ := Stop lt' (P.low.le.trans sv) vl lj jk
    exact ⟨A,AL,fun {_ _ _} I Q R => (AT I Q R).trans P.low.le⟩

theorem narrow_child_seed (U : QuietObstruction q d t δ)
    (dr : d < r) (wc : w ≤ c) (ct : c ≤ t) (Pr : CappedPrior d r c t δ)
    (P : CappedPocket d r s w δ) (S : SourceGeometry (o) d r s t δ l) (lw : l < w)
    (Mr : AnyMotion (o) d r) (PS : PlainAnchor d s t δ)
    (NoExact : ∀ k, r < k → NoLift d r k) (Out : CappedOutside d s l w δ)
    {u : Ω} (K : s ⋖ u) : CappedPocket d s u w δ where
  low := K.lt
  bound := le_of_not_gt (K.2 (S.longer.trans lw))
  closed := fun _ _ su zU _ => (su.not_ge (K.le_of_lt zU)).elim
  level := fun _ _ zU => ⟨s,K.le_of_lt zU,K.lt,PrefixLevel.base _⟩
  stop := fun _ _ _ su zU _ _ => (le_antisymm (K.le_of_lt zU) su) ▸ ChainStop.base d s _
  fixed := by
    classical
    intro n i x y e V Uy Md si sx xu yw
    have X := le_antisymm (K.le_of_lt xu) sx
    refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun N => ?_
    have Y := X.symm.trans_lt N
    rcases le_or_gt (y i) l with yl | yl
    · exact N.ne ((PS.row e V si Y.le (yl.trans S.bound)
        ((show Reach s l from S.top.1).lower Y.le yl) Md).2 _ si.le X.le)
    have F : FixThrough d n x y := by
      by_contra NF
      have yY := e.shape.right _ _ si le_rfl
      obtain ⟨L,LL,LT⟩ := NoExact _ (P.low.trans (Y.trans yY))
      haveI : NoMaxOrder Ω := hreg.noMaxOrder
      obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder r
      have js := le_of_not_gt (J.2 P.low)
      have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim J)
        (js.trans (S.longer.le.trans S.bound))
      let T := {d,r,j,y i} ∪ L
      obtain ⟨f,_,Q,df,fx,R,Fy⟩ := rising_replies hreg U e V si
        (dr.trans (P.low.trans Y)) (yw.le.trans (wc.trans ct)) Md NF T (by
          intro z m
          simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with (rfl|rfl|rfl|rfl)|m
          exacts [dr.trans (P.low.trans (Y.trans yY)),P.low.trans (Y.trans yY),
            js.trans_lt (Y.trans yY),yY,LL _ m])
      have Rs : Reach (f d) s := X ▸ R
      have Fr : f d ≤ r := le_of_not_gt fun rr =>
        (lt_irrefl _) (P.closed rr (fx.trans_eq X) Rs)
      have Fr' := Fr.lt_of_ne (LT Finset.subset_union_right Q)
      have An := Pr _ df Fr' (Rs.lower Fr'.le P.low.le)
      have Pm := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fa := Q.mono _ (by simp [T]) _ (by simp [T]) dr
      have Fs := (Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans Y)).trans_eq (Fy.trans X)
      exact capped_ancestor_no_pin hreg U df An (Fs.trans (S.longer.trans (lw.trans_le wc))) ct ⟨df,Fa,_,Pm⟩
    exact Out e V si sx (X.trans_le S.longer.le) yl yw Md F

/-- Genuine smaller-side restart data, not merely a smaller pin. The
distinguished older plateau is present only as a cap-sensitive anchor. -/
theorem narrow_active_seed (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r) (wc : w ≤ c) (ct : c ≤ t)
    (B : RowBelowCap d r w t δ) (NP : ¬IncomingPin d r) (Rw : Reach r w)
    (Pr : CappedPrior d r c t δ) (P : CappedPocket d r s w δ)
    (S : SourceGeometry (o) d r s t δ l) (lw : l < w)
    (Mr : AnyMotion (o) d r) (PS : PlainAnchor d s t δ) (Lev : PrefixLevel r l)
    (NoExact : ∀ k, r < k → NoLift d r k) (Bad : ¬CappedShield d s l w t δ) :
    AnyMotion (o) d s ∧ CappedPrior d s w t δ ∧ CappedOutside d s l w δ ∧
      ∃ u, u ≤ l ∧ CappedPocket d s u w δ := by
  have Out := capped_outside_from_parent hreg U dr (wc.trans ct) B Rw P.low S.longer.le lw Lev Mr
  have M : AnyMotion (o) d s := Classical.byContradiction fun N =>
    Bad (narrow_inactive_has_shield hreg U J dr wc ct Pr P S lw N Mr NoExact Out)
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder s
  refine ⟨M,?_,Out,u,le_of_not_gt (K.2 S.longer),
    narrow_child_seed hreg U dr wc ct Pr P S lw Mr PS NoExact Out K⟩
  intro b db bs R
  rcases lt_trichotomy b r with br | E | rb
  · have A := Pr _ db br (R.lower br.le P.low.le)
    exact restrict_capped_ancestor hreg A wc
  · exact E.symm ▸ (show CappedAncestor d r w t δ from ⟨B,NP⟩)
  exact ((lt_irrefl s) (P.closed rb bs R)).elim

theorem no_cover_forces_narrow_defect (U : QuietObstruction q d t δ)
    (dr : d < r) (wc : w ≤ c) (ct : c ≤ t) (Pr : CappedPrior d r c t δ)
    (NP : ¬IncomingPin d r) (Pin : PinnedFrom d r w)
    (B : RowBelowCap d r w t δ) (M : AnyMotion (o) d r)
    (Moves : ∀ z < r, ∃ s, z < s ∧ s < r ∧ AnyMotion (o) d s)
    (NoCover : ¬CappedPocket d r w w δ) :
    ∃ s l, r < s ∧ s < l ∧ l < w ∧ PlainAnchor d s t δ ∧
      SourceGeometry (o) d r s t δ l ∧ PrefixLevel r l ∧
      CappedPocket d r s w δ ∧ ¬CappedShield d s l w t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rc := Pin.lt.le.trans wc
  have wt := wc.trans ct
  have Pa := narrow_pin_parent hreg U dr rc ct Pr Pin
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨s,P,Max⟩ := CappedPocket.exists_max ⟨u,capped_seed hreg Pa wt B K⟩
  have sw := P.bound.lt_of_ne fun E => NoCover (E ▸ P)
  have NoExact (k : Ω) (rk : r < k) : NoLift d r k := by
    obtain ⟨r₀,D,S,M₀⟩ := Moves d dr
    obtain ⟨r₁,L,T,M₁⟩ := Moves r₀ S
    exact no_exact_capped_plateau_lift hreg U L T rk rc ct Pr M₀ M₁
  have NS := narrow_max_nonstep hreg U dr wc ct Pr B Pin.reach P sw M NoExact Max
  obtain ⟨l,S,lw,L⟩ := narrow_cut_exact_level hreg U dr wc ct Pr NP Pin B P sw NS M
  have A := narrow_cut_plain hreg U dr wc ct Pr NP Pin B P sw
  refine ⟨s,l,P.low,S.longer,lw,A,S,L.1.2,P,?_⟩
  intro H
  have G := capped_child_shield_glue hreg U dr P S A.row M H
  have W : CappedThrough d r l w δ := by
    refine ⟨P.low.trans S.longer,lw,L.1.2,?_,G.stops (lw.trans_le wt),G.fixed⟩
    intro b z rb bl R
    rcases lt_or_ge b s with bs | sb
    · exact (P.closed rb bs R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower sb bl) R)
  obtain ⟨j',J'⟩ := exists_covBy_of_noMaxOrder l
  exact (S.longer.trans J'.lt).not_ge (Max _ (CappedPocket.of_through W J'))


#print axioms no_cover_forces_narrow_defect
#print axioms narrow_active_seed
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedNarrow
