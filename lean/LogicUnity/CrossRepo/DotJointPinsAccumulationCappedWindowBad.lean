import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindow

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindowBad

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationFrameShield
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
variable {q d t δ r s h w l : Ω}
include hreg


theorem window_shield_of_cover (U : QuietObstruction q d t δ) (dr : d < r)
    (G : Shell r h t)
    (hw : h < w) (wt : w ≤ t)
    (P : CappedPocket d r h w δ) (Outer : CappedOutside d r h w δ)
    (A₀ : CappedAncestor d r w t δ) (Pr : CappedPrior d r w t δ) (Mr : AnyMotion (o) d r) :
    CappedShield d r h w t δ := by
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
  intro n i x y e V hy Md si rx xh yw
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
      have A' : CappedAncestor d (f d) w t δ := by
        rcases Fdr.eq_or_lt with E' | L
        · exact E'.symm ▸ A₀
        exact Pr _ df L (R.lower L.le rx)
      have Pin := D.map Q (by simp [F]) (by simp [F]) (by simp [F])
      have fr := Q.mono _ (by simp [F]) _ (by simp [F]) dr
      have fh := (Q.mono _ (by simp [F]) _ (by simp [F]) (G.longer.trans Y)).trans_eq (Fy.trans E)
      exact capped_ancestor_no_pin hreg U df A' (fh.trans hw) wt ⟨df,fr,_,Pin⟩
    exact Outer e V si rx xh Y yw Md Fix
  exact P.fixed e V hy.le Md si rx X yw

theorem window_inactive_has_shield (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r) (wt : w ≤ t)
    (A₀ : CappedAncestor d r w t δ) (Pr : CappedPrior d r w t δ) (P : CappedPocket d r s w δ)
    (S : SourceGeometry (o) d r s t δ l) (lw : l < w)
    (N : ¬AnyMotion (o) d s) (Mr : AnyMotion (o) d r)
    (Out : CappedOutside d s l w δ) :
    CappedShield d s l w t δ := by
  classical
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
      haveI : NoMaxOrder Ω := hreg.noMaxOrder
      obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder r
      have us := le_of_not_gt (K.2 P.low)
      have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (us.trans (S.longer.le.trans S.bound))
      let T := {d,r,u,y i} ∪ A
      obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
        (dr.trans (P.low.trans (S.longer.trans Y))) yt Md NF T (by
          intro z m
          simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with (rfl|rfl|rfl|rfl)|m
          exacts [dr.trans (P.low.trans (S.longer.trans (Y.trans yY))),
            P.low.trans (S.longer.trans (Y.trans yY)),us.trans_lt (S.longer.trans (Y.trans yY)),
            yY,AL _ m])
      have Fa := AT Finset.subset_union_right Q R
      have An : CappedAncestor d (f d) w t δ := by
        rcases Fa.eq_or_lt with Eq | L
        · exact Eq.symm ▸ A₀
        exact Pr _ df L (R.lower L.le (P.low.le.trans sx))
      have Pm := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fr := Q.mono _ (by simp [T]) _ (by simp [T]) dr
      have Fx := ((Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans (S.longer.trans Y))).trans_eq Fy).trans_le xl
      exact capped_ancestor_no_pin hreg U df An (Fx.trans lw) wt ⟨df,Fr,_,Pm⟩
    exact Out e V si sx xl Y yw Md F
  · intro lt' v j k sv vl lj jk
    obtain ⟨A,AL,AT⟩ := Stop lt' (P.low.le.trans sv) vl lj jk
    exact ⟨A,AL,fun {_ _ _} I Q R => (AT I Q R).trans P.low.le⟩


structure BadCappedWindow (q d t δ r h w : Ω) : Prop where
  low : d < r
  anchor : CappedAncestor d r w t δ
  prior : CappedPrior d r w t δ
  shell : Shell r h t
  cap : h < w
  ambient : w ≤ t
  moves : AnyMotion (o) d r
  outside : CappedOutside d r h w δ
  before : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → r < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → d ≤ x i → x i < r → y i < w → x i = y i
  shield_bad : ¬CappedShield d r h w t δ
  seed : ∃ u, CappedWindow d r u h w δ

/-- Uniform continuation for capped defects. The visible cap stays fixed;
the new horizon does not increase. No claim is made at outputs beyond
that cap, nor at an accumulation lacking a capped ordinary row. -/
theorem bad_capped_window_next (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (F : BadCappedWindow hreg q d t δ r h w) :
    ∃ s l, r < s ∧ l ≤ h ∧ BadCappedWindow hreg q d t δ s l w ∧
      CappedPocket d r s w δ ∧ ¬ReachCofinal s s := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s,⟨P,sh'⟩,Max⟩ := CappedWindow.exists_max hreg F.seed
  have G := F.shell
  have sh := sh'.lt_of_ne fun E => F.shield_bad (window_shield_of_cover hreg U F.low G
    F.cap F.ambient (E ▸ P) F.outside F.anchor F.prior F.moves)
  have NS := capped_window_max_nonstep hreg U F.low G F.cap F.ambient F.anchor F.prior P sh F.moves
    F.outside Max
  obtain ⟨l,S,lh,L⟩ := capped_inside_shell_exact_level hreg U F.low G F.cap F.ambient
    F.anchor F.prior P sh NS F.moves
  have lw := lh.trans_lt F.cap
  have A := capped_inside_shell_child hreg U F.low G F.cap F.ambient F.anchor P sh
  have Out := capped_child_outside_window hreg U F.low F.anchor G F.cap F.moves P.low S.longer.le
    lh L.1.2 F.outside
  have Bad : ¬CappedShield d s l w t δ := by
    intro H
    have Psh := capped_child_shield_glue hreg U F.low P S A.row F.moves H
    have Lh := lh.lt_of_ne fun E => F.shield_bad (E ▸ Psh)
    have W : CappedThrough d r l w δ := by
      refine ⟨P.low.trans S.longer,lw,L.1.2,?_,Psh.stops (lw.trans_le F.ambient),Psh.fixed⟩
      intro u z ru ul R
      rcases lt_or_ge u s with us | su
      · exact (P.closed ru us R).le.trans S.longer.le
      exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower su ul) R)
    obtain ⟨b,K⟩ := exists_covBy_of_noMaxOrder l
    exact (S.longer.trans K.lt).not_ge (Max _ ⟨CappedPocket.of_through W K,le_of_not_gt (K.2 Lh)⟩)
  have M : AnyMotion (o) d s := Classical.byContradiction fun N =>
    Bad (window_inactive_has_shield hreg U J F.low F.ambient F.anchor F.prior P S lw N F.moves Out)
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  have Seed := capped_window_seed hreg U F.low F.ambient F.anchor F.prior P S lw F.moves A Out K
  refine ⟨s,l,P.low,lh,⟨F.low.trans P.low,PlainAnchor.to_capped hreg A,
    CappedPrior.next hreg F.prior F.anchor P S.parent.reach,Shell.of_geometry S,
    lw,F.ambient,M,Out,?_,Bad,⟨k,Seed,le_of_not_gt (K.2 S.longer)⟩⟩,P,S.parent.no_cofinal⟩
  intro n i x y e V sy Md si dx xs yw
  rcases lt_or_ge (x i) r with xr | rx
  · exact F.before e V (P.low.trans sy) Md si dx xr yw
  exact P.fixed e V sy.le Md si rx xs yw

#print axioms bad_capped_window_next
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindowBad
