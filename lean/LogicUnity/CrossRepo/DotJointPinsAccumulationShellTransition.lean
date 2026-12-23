import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauShield

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationShellTransition

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsRoom (Age next_iff)
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationFrameGlue
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPlainFrameGeometry
open DotJointPinsAccumulationFrameRestore DotJointPinsAccumulationNestedGlue
open DotJointPinsAccumulationGlue DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationHorizon
open DotJointPinsAccumulationFrameInactive DotJointPinsAccumulationFrameShield DotJointPinsAccumulationFrameSeed DotJointPinsAccumulationFrameSuccessor DotJointPinsAccumulationSafeRootRestore DotJointPinsAccumulationRelativeBoundary

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ b r s h l : Ω}


/-- Data actually used about the enclosing component. In particular, a
cofinal root may have a shell even though it has no reach parent. -/
structure Shell (r h t : Ω) : Prop where
  longer : r < h
  top : IsGreatest {v | Reach r v} h
  bound : h ≤ t

theorem Shell.of_geometry {z d a r t δ h : Ω} (G : SourceGeometry z d a r t δ h) :
    Shell r h t := ⟨G.longer,G.top,G.bound⟩

include hreg

theorem shell_parent (P : PocketBelow d r s h δ)
    (G : Shell r h t) : ReachParent r s :=
  ⟨P.low,(show Reach r h from G.top.1).lower P.low.le P.bound,
    fun _ ru us R => (lt_irrefl s) (P.closed ru us R)⟩

theorem shell_cut_row (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (sh : s < h) : SourceRow (o) d s t δ := by
  intro n x y i e V si sy yt R Md
  have Rr := reach_trans (shell_parent hreg P G).reach R
  have yh := G.top.2 Rr
  obtain ⟨Mr, Fixr⟩ := Anchor.row e V si
    (P.low.le.trans sy) yt Rr Md
  have roof := sy.trans_lt (e.shape.right _ _ si le_rfl)
  have Low : ∀ m < n, x m < s → x m = y m := by
    intro m mi xs
    rcases le_or_gt (x m) r with xr | rx
    · exact Fixr _ mi.le xr
    exact P.fixed e V roof.le Md mi rx.le xs
  have sx := le_of_not_gt fun X => X.not_ge (sy.trans_eq (Low _ si X).symm)
  have Ms := (shell_parent hreg P G).mark e si sx R Mr
  refine .inl ⟨⟨Ms, fun _ B => (frame_cut_no_incoming hreg U dr Anchor P G.bound (shell_parent hreg P G).reach sh ⟨_,B⟩).elim⟩,?_⟩
  intro m mi xs
  rcases xs.eq_or_lt with E | X
  · exact marked_finite e Ms mi (E.symm ▸ FiniteLayer.base _)
  rcases mi.eq_or_lt with E | M
  · exact (X.not_ge (E ▸ sx.trans (e.shape.left _ _ si le_rfl).le)).elim
  exact Low _ M X

theorem shell_cut_flat (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (N : ¬Step s) : FlatRoof r s := by
  intro n x y e X Y i si ry m mi
  have yt := ((e.shape.right _ _ si le_rfl).trans_eq Y).le.trans (P.bound.trans G.bound)
  have V := Y.trans_lt (P.bound.trans_lt (G.bound.trans_lt U.base.bound))
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have D := QuietObstruction.exceptional hreg U e V si (dr.le.trans ry) yt M
    exact N ⟨_, Y ▸ U.immediate hreg D.motion⟩
  have R := (show Reach r h from G.top.1).lower ry
    (((e.shape.right _ _ si le_rfl).trans_eq Y).le.trans P.bound)
  obtain ⟨_, Fix⟩ := Anchor.row e V si ry yt R Md
  rcases mi.eq_or_lt with rfl | m'
  · exact X.trans Y.symm
  rcases le_or_gt (x m) r with xr | xr
  · exact Fix _ mi xr
  exact P.fixed e V Y.ge Md m' xr.le ((e.shape.left _ _ m' le_rfl).trans_eq X)

theorem shell_cut_geometry (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (sh : s < h) (N : ¬Step s) :
    ∃ l, SourceGeometry (o) d r s t δ l ∧ l ≤ h := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have A := shell_parent hreg P G
  have B := shell_cut_flat hreg U dr Anchor G P N
  have H (z) (R : Reach s z) := G.top.2 (reach_trans A.reach R)
  obtain ⟨l, T⟩ := bounded_reach_top H
  obtain ⟨k, K⟩ := exists_covBy_of_noMaxOrder s
  have kl := T.2 ((next_iff K).mpr (B.recurrent_of_limit A.lt A.reach N))
  have lh := H _ T.1
  exact ⟨l, ⟨A, N, shell_cut_row hreg U dr Anchor G P sh, B, K.lt.trans_le kl, T, lh.trans G.bound⟩, lh⟩

theorem shell_cut_exact_level (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (sh : s < h) (N : ¬Step s)
    (Mr : AnyMotion (o) d r) :
    ∃ l, SourceGeometry (o) d r s t δ l ∧ l ≤ h ∧
      IsLeast {v | s ≤ v ∧ PrefixLevel r v} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨l, S, lh⟩ := shell_cut_geometry hreg U dr Anchor G P sh N
  have NoAge : ∀ v, l < v → ¬Age r s v := fun _ lv =>
    thin_skip_parent_child_no_age hreg U (.inr Mr) S (lh.trans_lt (G.bound.trans_lt U.base.bound))
      ((Pr.extend P (shell_parent hreg P G).reach Anchor).source_rows (hreg := hreg)) (fun _ rv vs => P.level rv.le vs) lv
  have R : Reach s l := S.top.1
  refine ⟨l, S, lh, ⟨⟨S.longer.le, ?_⟩, ?_⟩⟩
  · obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
    exact (prefix_level_iff (P.low.trans S.longer) K).mpr fun H =>
      NoAge _ K.lt (E.comp (R.param P.low) H)
  · intro v V
    change s ≤ v ∧ PrefixLevel r v at V
    apply le_of_not_gt
    intro vl
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder v
    exact (prefix_level_iff (P.low.trans_le V.1) K).mp V.2
      (age_part hreg (R.param P.low) V.1 K.le (le_of_not_gt (K.2 vl)))


theorem shell_cut_plain (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : Shell r h t) (P : PocketBelow d r s h δ)
    (sh : s < h) : PlainAnchor d s t δ := by
  have N := frame_cut_no_incoming hreg U dr Anchor P G.bound (shell_parent hreg P G).reach sh
  exact ⟨(shell_cut_row hreg U dr Anchor G P sh).plain hreg N (relative_cut_not_cofinal P), N⟩

theorem shell_cap_crossing_impossible (U : QuietObstruction q d t δ)
    (dr : d < r) (Anchor : PlainAnchor d r t δ)
    (G : Shell r h t)
    (Mr : AnyMotion (o) d r) (rl : r < l) (lh : l ≤ h) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (rx : x i ≥ r) (xl : x i ≤ l) (ly : l < y i) (yh : y i ≤ h)
    (Md : Marked (Response n x y E E) (y n) d d) (Fix : FixThrough d n x y) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder h
  have kl := le_of_not_gt (K.2 rl)
  have kh := kl.trans lh
  have Safe := QuietObstruction.safe_succ hreg U Mr K (kh.trans G.bound)
  have Guard := Anchor.row.restrict dr.le G.top.1
    (G.bound.trans_lt U.base.bound) G.bound (.inr K) Safe
  have Below := Guard.fix_below hreg U G.bound b (fun _ z => B.le_of_lt z)
  obtain ⟨A, AL, AT⟩ := Lev
  have ry := rl.trans ly
  have yY := e.shape.right _ _ si le_rfl
  have RY := (show Reach r h from G.top.1).lower ry.le yh
  obtain ⟨M, ML, MT⟩ := (Anchor.row e V si ry.le
    (yh.trans G.bound) RY Md).1
  let T := {o,d,r,k,l,y i} ∪ (M ∪ A)
  have Sub : A ⊆ T := fun _ z => by simp [T,z]
  have dT : d ∈ T := by simp [T]
  have rT : r ∈ T := by simp [T]
  have kT : k ∈ T := by simp [T]
  have lT : l ∈ T := by simp [T]
  have yT : y i ∈ T := by simp [T]
  obtain ⟨f,P,Z⟩ := Fix T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [(botElem_le hreg _).trans_lt (ry.trans yY), dr.trans (ry.trans yY),
      ry.trans yY, kl.trans_lt (ly.trans yY), ly.trans yY, yY, ML _ m,
      (AL _ m).trans_lt (ly.trans yY)])
  have C : PosCopy (x n) d T f := ⟨P.mono, fun _ m z => Z _ m z.le, P.bound, P.keep⟩
  have Fr := MT _ _ P (fun _ z => by simp [T,z])
  have Fk := Guard.raise P.mono rT kT Fr
  have Fd : f d ≤ k := (Z _ dT le_rfl).le.trans (dr.le.trans K.le)
  have Fy := P.pin _ si.le yT
  have Fl := (C.mono _ lT _ yT ly).trans_eq Fy
  let g := restoreThrough k f
  have Q : PosCopy (x n) r A g := by
    refine ⟨fun _ z _ w u => restore_order P.mono kT Fk _ (Sub z) _ (Sub w) u,
      fun _ _ z => if_pos (z.le.trans K.le), ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with L | L
      · exact (show g z = z from if_pos L).trans_lt (L.trans_lt (Fk.trans_lt (C.bound _ kT)))
      exact (show g z = f z from if_neg L.not_ge).trans_lt (C.bound _ (Sub m))
    intro n x y e On
    have Ay := AL _ (On _ le_rfl).2
    have Fyh : f (y n) ≤ h := ((C.mono _ (Sub (On _ le_rfl).2) _ yT (Ay.trans_lt ly)).trans_eq Fy).le.trans
      (xl.trans lh)
    exact Guard.keep hreg U G.bound e (fun _ j => ⟨Sub (On _ j).1,Sub (On _ j).2⟩)
      C (by simp [T]) dT rT kT Fr Fd (Ay.trans lh) Fyh (Ay.trans_lt (lh.trans_lt B.lt)) Below
  have Gl := AT A (Finset.Subset.refl _) _ _ _ Q (fun _ _ z => if_pos (z.trans K.le))
  rcases kl.eq_or_lt with E | E
  · exact xl.not_gt ((E.symm.trans_le Fk).trans_lt (E.symm ▸ Fl))
  exact xl.not_gt (Gl.trans_lt ((show g l = f l from if_neg E.not_ge).trans_lt Fl))


theorem shell_child_outside_guard (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (G : Shell r h t) (Mr : AnyMotion (o) d r)
    (rs : r < s) (sl : s ≤ l) (lh : l ≤ h) (L : PrefixLevel r l)
    (Outer : OutsideGuard d r h δ) : OutsideGuard d s l δ := by
  intro n i x y e V si sx xl ly Md Fix
  rcases le_or_gt (y i) h with yh | hy
  · exact shell_cap_crossing_impossible hreg U dr A G Mr (rs.trans_le sl) lh L
      e V si (rs.le.trans sx) xl ly yh Md Fix
  exact Outer e V si (rs.le.trans sx) (xl.trans lh) hy Md Fix

theorem shell_cut_marked_fixed (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (sh : s < h) (lh : l ≤ h) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (Outer : OutsideGuard d r h δ)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (X : x i = s) (Md : Marked (Response n x y E E) (y n) d d) : x i = y i := by
  classical
  refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
  have sy := X.symm.trans_lt M
  have yY := e.shape.right _ _ si le_rfl
  have dx := (dr.trans P.low).le.trans_eq X.symm
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans dx) (X.trans_le (P.bound.trans G.bound))
  have Fix : FixThrough d n x y := by
    by_contra No
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨p,K⟩ := exists_covBy_of_noMaxOrder r
    have ps := le_of_not_gt (K.2 P.low)
    have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (ps.trans (P.bound.trans G.bound))
    let F : Finset Ω := {d,r,p,y i}
    obtain ⟨f, _, Q, df, fx, R, Fy⟩ := rising_replies hreg U e V si ((dr.trans P.low).trans sy)
      yt Md No F (by
        intro z m
        simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl | rfl | rfl | rfl
        exacts [(dr.trans (P.low.trans sy)).trans yY,(P.low.trans sy).trans yY,
          ps.trans_lt (sy.trans yY),yY])
    have R' : Reach (f d) s := X ▸ R
    have Fr := (Q.mono _ (by simp [F]) _ (by simp [F]) dr)
    have H := (Q.mono _ (by simp [F]) _ (by simp [F]) (P.low.trans sy)).trans_eq (Fy.trans X)
    have Pin := D.map Q (by simp [F]) (by simp [F]) (by simp [F])
    rcases lt_trichotomy (f d) r with L | E | L
    · have A' := Pr _ df L (R'.lower L.le P.low.le)
      exact plain_root_has_no_outpin hreg U df A' Fr H (P.bound.trans G.bound)
        Pin.reach ⟨df,Fr,_,Pin⟩
    · have A' : PlainAnchor d (f d) t δ := E.symm ▸ A
      exact plain_root_has_no_outpin hreg U df A' Fr H (P.bound.trans G.bound)
        Pin.reach ⟨df,Fr,_,Pin⟩
    exact (fx.trans_eq X).not_ge (le_of_not_gt fun fs => (lt_irrefl s) (P.closed L fs R'))
  rcases le_or_gt (y i) l with yl | ly
  · have R := (show Reach s l from S.top.1).lower sy.le yl
    have A' := ((shell_cut_plain hreg U dr A G P sh).row) e V si sy.le (yl.trans S.bound) R Md
    exact M.ne (A'.2 _ si.le X.le)
  exact shell_child_outside_guard hreg U dr A G Mr P.low S.longer.le lh Lev Outer e V si
    X.ge (X.trans_le S.longer.le) ly Md Fix

theorem shell_nested_seed (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (sh : s < h) (lh : l ≤ h) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (Outer : OutsideGuard d r h δ) {k : Ω} (K : s ⋖ k) :
    PocketBelow d s k l δ where
  low := K.lt
  bound := le_of_not_gt (K.2 S.longer)
  closed := fun _ _ su uk _ => (su.not_ge (K.le_of_lt uk)).elim
  level := fun _ _ uk => ⟨s,K.le_of_lt uk,K.lt,PrefixLevel.base _⟩
  stop := fun _ _ _ su uk _ _ => (le_antisymm (K.le_of_lt uk) su) ▸ ChainStop.base d s _
  fixed := fun _ _ _ _ e V _ Md si sx xk =>
    shell_cut_marked_fixed hreg U dr A Pr G P S sh lh Mr Lev Outer e V si
      (le_antisymm (K.le_of_lt xk) sx) Md

theorem shell_extend_frame_successor (U : QuietObstruction q d t δ)
    (dr : d < r) (A₀ : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (sh : s < h) (Ns : Step s)
    (Mr : AnyMotion (o) d r) (Outer : OutsideGuard d r h δ) :
    PocketThrough d r s h δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,C⟩ := Ns
  obtain ⟨a, ca, as', L⟩ := P.level (C.le_of_lt P.low) C.lt
  have ac := le_antisymm (C.le_of_lt as') ca
  have Lev : PrefixLevel r s := ((ac ▸ L : PrefixLevel r c).next C)
  have Stop : ∀ ⦃v j l⦄, r ≤ v → v ≤ s → s < j → j < l → ChainStop d r v l := by
    intro v j l rv vs sj jl
    rcases vs.eq_or_lt with E | vs
    · subst v
      obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
      have kh := le_of_not_gt (K.2 sh)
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
        (kh.trans G.bound)
      have Rf : Reach s (f k) := Fd ▸ Q.keep _ _ _ Dj (fun _ _ => ⟨I (by simp),I (by simp)⟩)
      have H := (Q.mono _ (I (by simp)) _ (I (by simp)) (dr.trans (P.low.trans K.lt)))
      exact no_step_of_reach Rf (Fd ▸ H) ⟨c,C⟩
    exact P.stop rv vs sj.le (.inl jl)
  refine ⟨P.low, sh, Lev, ?_, Stop, ?_⟩
  · intro u z ru us R
    rcases us.eq_or_lt with E | E
    · subst u
      exact le_of_not_gt fun H => no_step_of_reach R H ⟨c,C⟩
    exact (P.closed ru E R).le
  intro n i x y e V sy Md si rx xs
  rcases xs.eq_or_lt with X | X
  · refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    have Y := X.symm.trans_lt M
    have yY := e.shape.right _ _ si le_rfl
    have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (dr.le.trans rx)) (X.trans_le (P.bound.trans G.bound))
    have Fix : FixThrough d n x y := by
      by_contra No
      obtain ⟨A, AL, AT⟩ := Stop rx X.le Y yY
      obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
      have r's := le_of_not_gt (K.2 P.low)
      have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (r's.trans (P.bound.trans G.bound))
      let T := {d,r,r',y i} ∪ A
      have dy := dr.trans (P.low.trans Y)
      obtain ⟨f, _, Q, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
        intro z m
        simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with (rfl | rfl | rfl | rfl) | m
        exacts [dy.trans yY,(P.low.trans Y).trans yY,r's.trans_lt (Y.trans yY),yY,AL _ m])
      have Fdr := AT Finset.subset_union_right Q R
      have A' : PlainAnchor d (f d) t δ := by
        rcases Fdr.eq_or_lt with E | L
        · exact E.symm ▸ A₀
        exact Pr _ db L (R.lower L.le rx)
      have Pin := D.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have fr := Q.mono _ (by simp [T]) _ (by simp [T]) dr
      have py := (Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans Y)).trans_eq (Fy.trans X)
      exact plain_root_has_no_outpin hreg U db A' fr py (P.bound.trans G.bound)
        Pin.reach ⟨db,fr,_,Pin⟩
    rcases le_or_gt (y i) h with Yh | Hy
    · exact shell_cap_crossing_impossible hreg U dr A₀ G Mr P.low P.bound Lev
        e V si rx X.le Y Yh Md Fix
    exact Outer e V si rx (X.trans_le P.bound) Hy Md Fix
  exact P.fixed e V sy.le Md si rx X

theorem shell_maximal_frame_cut_nonstep (U : QuietObstruction q d t δ)
    (dr : d < r) (A₀ : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (sh : s < h) (Mr : AnyMotion (o) d r)
    (Outer : OutsideGuard d r h δ) (Max : ∀ u, PocketBelow d r u h δ → u ≤ s) :
    ¬Step s := by
  intro N
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  exact K.lt.not_ge (Max _ (PocketBelow.of_through
    (shell_extend_frame_successor hreg U dr A₀ Pr G P sh N Mr Outer) K))

theorem no_lift_shell_top (U : QuietObstruction q d t δ) (ds : d < s)
    (S : Shell s l t) {j k : Ω} (lj : l < j) (jt : j ≤ t) (jk : j < k) :
    NoLift d l k := by
  classical
  have dl := ds.trans S.longer
  refine ⟨{d,j}, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl
    exacts [dl.trans (lj.trans jk), jk]
  intro F a f I Q Fd
  have R := (U.limit.reach hreg U.lt.le).2.lower (dl.trans lj).le jt
  have Rf : Reach l (f j) := Fd ▸ Q.keep _ _ _ R (fun _ _ => ⟨I (by simp), I (by simp)⟩)
  have fj := Q.mono _ (I (by simp)) _ (I (by simp)) (dl.trans lj)
  rw [Fd] at fj
  exact fj.not_ge (S.top.2 (reach_trans S.top.1 Rf))

/-- Once the nested component is relatively covered, all stops through its
end descend again to the old allowed root r. -/
theorem shell_shield_of_cover (U : QuietObstruction q d t δ) (dr : d < r)
    (G : Shell r h t)
    (P : PocketBelow d r h h δ) (Outer : OutsideGuard d r h δ)
    (A₀ : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ) (Mr : AnyMotion (o) d r) :
    FrameShield d r h t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Stop : h < t → FrameStops d r h := by
    intro ht v j k rv vh hj jk
    rcases vh.eq_or_lt with E | vh
    · subst v
      obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder h
      have ut := le_of_not_gt (K.2 ht)
      have uk := (le_of_not_gt (K.2 hj)).trans_lt jk
      obtain ⟨A,AL,AT⟩ := no_lift_shell_top hreg U dr G K.lt ut uk
      refine ⟨A,AL,?_⟩
      intro F b f I Q R
      by_contra! rf
      have Fh := (reach_le R).eq_or_lt.resolve_right fun fh =>
        (lt_irrefl h) (P.closed rf fh R)
      exact AT I Q Fh
    exact P.stop rv vh hj.le (.inl jk)
  refine ⟨?_,Stop⟩
  intro n i x y e V hy Md si rx xh
  rcases xh.eq_or_lt with E | X
  · have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (dr.le.trans rx)) (xh.trans G.bound)
    rcases G.bound.eq_or_lt with H | ht
    · exact (e.shape.le _ si.le).antisymm (yt.trans_eq (E.trans H).symm)
    refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    have Y := E.symm.trans_lt M
    have Fix : FixThrough d n x y := by
      by_contra N
      obtain ⟨A,AL,AT⟩ := Stop ht rx xh Y (e.shape.right _ _ si le_rfl)
      obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder r
      have uh := le_of_not_gt (K.2 G.longer)
      have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (uh.trans G.bound)
      have yY := e.shape.right _ _ si le_rfl
      let F := {d,r,u,y i} ∪ A
      obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
        (dr.trans (G.longer.trans Y)) yt Md N F (by
          intro z m
          simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with (rfl | rfl | rfl | rfl) | m
          exacts [dr.trans (G.longer.trans (Y.trans yY)),G.longer.trans (Y.trans yY),
            uh.trans_lt (Y.trans yY),yY,AL _ m])
      have Fdr := AT Finset.subset_union_right Q R
      have A' : PlainAnchor d (f d) t δ := by
        rcases Fdr.eq_or_lt with E' | L
        · exact E'.symm ▸ A₀
        exact Pr _ df L (R.lower L.le rx)
      have Pin := D.map Q (by simp [F]) (by simp [F]) (by simp [F])
      have fr := Q.mono _ (by simp [F]) _ (by simp [F]) dr
      have fh := (Q.mono _ (by simp [F]) _ (by simp [F]) (G.longer.trans Y)).trans_eq (Fy.trans E)
      exact plain_root_has_no_outpin hreg U df A' fr fh G.bound Pin.reach ⟨df,fr,_,Pin⟩
    exact Outer e V si rx xh Y Md Fix
  exact P.fixed e V hy.le Md si rx X

theorem shell_child_shield_impossible (U : QuietObstruction q d t δ) (dr : d < r)
    (G : Shell r h t)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (lh : l ≤ h)
    (M : ∀ u, PocketBelow d r u h δ → u ≤ s)
    (Bad : ¬FrameShield d r h t δ) : ¬FrameShield d s l t δ := by
  intro H
  have Parent := frame_shield_glue hreg U dr P S PS Mr H
  rcases lh.eq_or_lt with E | L
  · exact Bad (E ▸ Parent)
  have W : PocketThrough d r l h δ := by
    refine ⟨P.low.trans S.longer,L,Lev,?_,Parent.stops (L.trans_le G.bound),Parent.fixed⟩
    intro u z ru ul R
    rcases lt_or_ge u s with us | su
    · exact (P.closed ru us R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower su ul) R)
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  exact (S.longer.trans K.lt).not_ge (M _ (PocketBelow.of_through W K))

theorem shell_inactive_crossing_below_top (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r)
    (A₀ : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    (G : Shell r h t) (P : PocketBelow d r s h δ)
    (S : SourceGeometry (o) d r s t δ l) (N : ¬AnyMotion (o) d s) (lt : l < t)
    (Mr : AnyMotion (o) d r)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (xl : x i ≤ l) (ly : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d) (Move : x i < y i) :
    l < y i ∧ FixThrough d n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Y : l < y i := lt_of_not_ge fun B =>
    Move.ne (frame_inactive_quiet hreg U J dr P S N lt e V si sx B ly)
  have rx := P.low.le.trans sx
  have yl := e.shape.right _ _ si le_rfl
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (dr.le.trans rx))
    (xl.trans S.bound)
  have Fix : FixThrough d n x y := by
    by_contra No
    obtain ⟨A, AL, AT⟩ := frame_inactive_stops hreg U dr P S N lt rx xl Y yl
    obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
    have r's := le_of_not_gt (K.2 P.low)
    have dy := dr.trans (P.low.trans (S.longer.trans Y))
    have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (r's.trans (S.longer.le.trans S.bound))
    let T := {d,r,r',y i} ∪ A
    obtain ⟨f, _, W, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
      intro z m
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl | rfl) | m
      exacts [dy.trans yl, (P.low.trans (S.longer.trans Y)).trans yl,
        r's.trans_lt (S.longer.trans (Y.trans yl)), yl, AL _ m])
    have Fdr := AT Finset.subset_union_right W R
    have A' : PlainAnchor d (f d) t δ := by
      rcases Fdr.eq_or_lt with E | L
      · exact E.symm ▸ A₀
      exact Pr _ db L (R.lower L.le rx)
    have Map := D.map W (by simp [T]) (by simp [T]) (by simp [T])
    have frr := W.mono _ (by simp [T]) _ (by simp [T]) dr
    have fh := (W.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans (S.longer.trans Y))).trans_eq Fy
    exact plain_root_has_no_outpin hreg U db A' frr ((fh.trans_le xl).trans lt)
      (le_refl t) Map.reach ⟨db,frr,_,Map⟩
  exact ⟨Y, Fix⟩

theorem shell_inactive_shield (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r) (A : PlainAnchor d r t δ)
    (Pr : PlainPrior d r t δ) (G : Shell r h t)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (N : ¬AnyMotion (o) d s) (lt : l < t) (Mr : AnyMotion (o) d r)
    (Guard : OutsideGuard d s l δ) : FrameShield d s l t δ := by
  refine ⟨?_,?_⟩
  · intro n i x y e V ly Md si sx xl
    refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    obtain ⟨Y,F⟩ := shell_inactive_crossing_below_top hreg U J dr A Pr G P S N lt Mr
      e V si sx xl ly Md M
    exact Guard e V si sx xl Y Md F
  · intro lt' v j k sv vl lj jk
    obtain ⟨F,FL,FT⟩ := frame_inactive_stops hreg U dr P S N lt' (P.low.le.trans sv) vl lj jk
    exact ⟨F,FL,fun {_ _ _} I Q R => (FT I Q R).trans P.low.le⟩

theorem shell_inactive_at_top_path (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ)
    (dr : d < r) (A₀ : PlainAnchor d r t δ) (B : FrameBefore d r δ)
    (G : Shell r t t)
    (P : PocketBelow d r s t δ) (S : SourceGeometry (o) d r s t δ t)
    (N : ¬AnyMotion (o) d s) (Mr : AnyMotion (o) d r) : PathSuccess (o) q d t δ := by
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have ra := D.last.greatest _ G.top.1 Mr
  have ar : a ≤ r := le_of_not_gt fun RR => by
    rcases lt_or_ge a s with as | sa
    · exact (P.closed RR as D.last.reaches).not_ge P.bound
    have Rs := (show Reach s t from S.top.1).lower sa (reach_le D.last.reaches)
    exact N ((ChainActive.before hreg (.inr (D.last.moves (dr.trans RR))) Rs
      (dr.le.trans P.low.le)).resolve_left (dr.trans P.low).ne')
  have ar' := le_antisymm ar ra
  subst a
  have sw : s ≤ w := le_of_not_gt fun ws => (P.closed A.lt ws R).not_ge P.bound
  have ws : w ≤ s := le_of_not_gt fun sw' =>
    A.gap _ P.low sw' ((show Reach s t from S.top.1).lower sw'.le (reach_le R))
  have Eq := le_antisymm ws sw
  subst w
  have Row := (shell_cut_plain hreg U dr A₀ G P S.longer).row
  have Reg := Row.full hreg U J (dr.trans P.low) N S.longer S.top.1
  refine ⟨r,s,D,A.lt,A.gap,Reg,?_⟩
  intro n x y e Roof i si qx
  have ry := (e.shape.right _ _ si le_rfl).trans_eq Roof
  have V := Roof.trans_lt (S.longer.trans U.base.bound)
  rcases lt_or_ge (x i) d with xd | dx
  · exact U.quiet _ _ _ e (dr.le.trans (P.low.le.trans Roof.ge)) V _ si qx xd
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have T := QuietObstruction.exceptional hreg U e V si (dx.trans (e.shape.le _ si.le))
      (ry.le.trans S.longer.le) M
    exact S.nonstep ⟨_, Roof ▸ U.immediate hreg T.motion⟩
  have xs := (e.shape.le _ si.le).trans_lt ry
  rcases lt_or_ge (x i) r with xr | rx
  · exact B e V (P.low.trans_le Roof.ge) Md si dx xr
  exact P.fixed e V Roof.ge Md si rx xs

structure BadShell (q d t δ r h : Ω) : Prop where
  low : d < r
  plain : PlainAnchor d r t δ
  prior : PlainPrior d r t δ
  shell : Shell r h t
  moves : AnyMotion (o) d r
  outside : OutsideGuard d r h δ
  before : FrameBefore d r δ
  shield_bad : ¬FrameShield d r h t δ
  seed : ∃ v, PocketBelow d r v h δ

theorem bad_shell_next (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (No : ¬PathSuccess (o) q d t δ) (F : BadShell hreg q d t δ r h) :
    ∃ s l, r < s ∧ l ≤ h ∧ BadShell hreg q d t δ s l ∧
      PocketBelow d r s h δ ∧ ¬ReachCofinal s s := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have G := F.shell
  obtain ⟨s,P,Max⟩ := PocketBelow.exists_max F.seed
  have sh := P.bound.lt_of_ne fun E =>
    F.shield_bad (shell_shield_of_cover hreg U F.low G (E ▸ P) F.outside F.plain F.prior F.moves)
  have NS := shell_maximal_frame_cut_nonstep hreg U F.low F.plain F.prior G P sh F.moves F.outside Max
  obtain ⟨l,S,lh,L⟩ := shell_cut_exact_level hreg U F.low F.plain F.prior G P sh NS F.moves
  have Lev := L.1.2
  have A := shell_cut_plain hreg U F.low F.plain G P sh
  have Out := shell_child_outside_guard hreg U F.low F.plain G F.moves P.low S.longer.le lh Lev F.outside
  have Bad := shell_child_shield_impossible hreg U F.low G P S A.row F.moves Lev lh Max F.shield_bad
  have M : AnyMotion (o) d s := by
    by_contra N
    rcases S.bound.eq_or_lt with E | lt
    · have H : h = t := le_antisymm G.bound (E.symm.trans_le lh)
      exact No (shell_inactive_at_top_path hreg U J F.low F.plain F.before
        (H ▸ G) (H ▸ P) (E ▸ S) N F.moves)
    exact Bad (shell_inactive_shield hreg U J F.low F.plain F.prior G P S N lt F.moves Out)
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  exact ⟨s,l,P.low,lh,⟨F.low.trans P.low,A,F.prior.extend P S.parent.reach F.plain,
    Shell.of_geometry S,M,Out,F.before.next P,Bad,
    ⟨k,shell_nested_seed hreg U F.low F.plain F.prior G P S sh lh F.moves Lev F.outside K⟩⟩,P,S.parent.no_cofinal⟩

theorem BadShell.of_frame (F : BadFrame hreg q d t δ r h) : BadShell hreg q d t δ r h := by
  obtain ⟨p,G⟩ := F.geometry
  exact ⟨F.low,F.plain,F.prior,Shell.of_geometry G,F.moves,F.outside,F.before,F.shield_bad,F.seed⟩

#print axioms shell_cut_exact_level
#print axioms shell_shield_of_cover
#print axioms bad_shell_next
end LogicUnity.CrossRepo.DotJointPinsAccumulationShellTransition
