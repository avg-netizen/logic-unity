import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedAncestry

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindow

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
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


/-- Scope-aware half-open windows: the protected cut may not exceed h,
while tests can see outputs all the way to the higher visible cap w. -/
def CappedWindow (d r s h w δ : Ω) : Prop :=
  CappedPocket d r s w δ ∧ s ≤ h

theorem CappedWindow.exists_max
    (NE : ∃ u, CappedWindow d r u h w δ) :
    ∃ s, CappedWindow d r s h w δ ∧ ∀ u, CappedWindow d r u h w δ → u ≤ s := by
  classical
  let U : Set Ω := {s | ∀ u, CappedWindow d r u h w δ → u ≤ s}
  obtain ⟨s,H,Min⟩ := (@wellFounded_lt Ω _ _).has_min U ⟨h,fun _ P => P.2⟩
  by_cases Mem : CappedWindow d r s h w δ
  · exact ⟨s,Mem,H⟩
  have sh : s ≤ h := le_of_not_gt (Min h (fun _ P => P.2))
  have Lim : ∀ b < s, ∃ u, b < u ∧ u < s ∧ CappedPocket d r u w δ := by
    intro b bs
    have N : ¬∀ u, CappedWindow d r u h w δ → u ≤ b := fun Q => Min _ Q bs
    push Not at N
    obtain ⟨u,P,bu⟩ := N
    exact ⟨u,bu,(H _ P).lt_of_ne (fun E => Mem (E ▸ P)),P.1⟩
  obtain ⟨u,P⟩ := NE
  have us := (H _ P).lt_of_ne (fun E => Mem (E ▸ P))
  have sw : s ≤ w := le_of_not_gt (Min w (fun _ Q => Q.1.bound))
  exact ⟨s,⟨CappedPocket.of_limit ⟨u,us,P.1⟩ Lim sw,sh⟩,H⟩

theorem capped_child_outside_window (U : QuietObstruction q d t δ)
    (dr : d < r) (A : CappedAncestor d r w t δ) (G : Shell r h t) (hw : h < w)
    (M : AnyMotion (o) d r) (rs : r < s) (sl : s ≤ l) (lh : l ≤ h)
    (Lev : PrefixLevel r l) (Out : CappedOutside d r h w δ) :
    CappedOutside d s l w δ := by
  intro n i x y e V si sx xl ly yw Md Fix
  rcases le_or_gt (y i) h with yh | hy
  · exact capped_fixed_crossing_impossible hreg U dr A.row G.top.1 hw G.bound M
      (rs.trans_le sl) lh Lev e V si (rs.le.trans sx) xl ly yh Md Fix
  exact Out e V si (rs.le.trans sx) (xl.trans lh) hy yw Md Fix

theorem capped_window_extend_successor (U : QuietObstruction q d t δ)
    (dr : d < r) (G : Shell r h t) (hw : h < w) (wt : w ≤ t)
    (A₀ : CappedAncestor d r w t δ) (Pr : CappedPrior d r w t δ)
    (P : CappedPocket d r s w δ) (sh : s < h) (Ns : Step s)
    (Mr : AnyMotion (o) d r) (Out : CappedOutside d r h w δ) :
    CappedThrough d r s w δ := by
  have sw := sh.trans hw
  classical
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
      obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
      have r's := le_of_not_gt (K.2 P.low)
      have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim K)
        (r's.trans (sw.le.trans wt))
      let T := {d,r,r',y i} ∪ A
      have dy := dr.trans (P.low.trans Y)
      obtain ⟨f, _, Q, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
        intro z m
        simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
        rcases m with (rfl | rfl | rfl | rfl) | m
        exacts [dy.trans yY,(P.low.trans Y).trans yY,r's.trans_lt (Y.trans yY),yY,AL _ m])
      have Fr := AT Finset.subset_union_right Q R
      have A' : CappedAncestor d (f d) w t δ := by
        rcases Fr.eq_or_lt with Eq | L
        · exact Eq.symm ▸ A₀
        exact Pr _ db L (R.lower L.le rx)
      have Map := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fd := Q.mono _ (by simp [T]) _ (by simp [T]) dr
      have Fs := (Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans Y)).trans_eq (Fy.trans X)
      exact capped_ancestor_no_pin hreg U db A' (Fs.trans sw) wt ⟨db,Fd,_,Map⟩
    rcases le_or_gt (y i) h with yh | hy
    · exact capped_fixed_crossing_impossible hreg U dr A₀.row G.top.1 hw G.bound
        Mr P.low sh.le Lev e V si rx X.le Y yh Md Fix
    exact Out e V si rx (X.trans_le sh.le) hy yw Md Fix
  exact P.fixed e V sy.le Md si rx X yw


theorem capped_window_max_nonstep (U : QuietObstruction q d t δ)
    (dr : d < r) (G : Shell r h t) (hw : h < w) (wt : w ≤ t)
    (A : CappedAncestor d r w t δ) (Pr : CappedPrior d r w t δ)
    (P : CappedPocket d r s w δ) (sh : s < h) (Mr : AnyMotion (o) d r)
    (Out : CappedOutside d r h w δ)
    (Max : ∀ u, CappedWindow d r u h w δ → u ≤ s) : ¬Step s := by
  intro NS
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  have W := capped_window_extend_successor hreg U dr G hw wt A Pr P sh NS Mr Out
  exact K.lt.not_ge (Max _ ⟨CappedPocket.of_through W K,le_of_not_gt (K.2 sh)⟩)

theorem capped_window_seed (U : QuietObstruction q d t δ)
    (dr : d < r) (wt : w ≤ t) (A₀ : CappedAncestor d r w t δ) (Pr : CappedPrior d r w t δ)
    (P : CappedPocket d r s w δ) (S : SourceGeometry (o) d r s t δ l) (lw : l < w)
    (Mr : AnyMotion (o) d r) (PS : PlainAnchor d s t δ)
    (Out : CappedOutside d s l w δ)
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
      haveI : NoMaxOrder Ω := hreg.noMaxOrder
      obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder r
      have js := le_of_not_gt (J.2 P.low)
      have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim J)
        (js.trans (S.longer.le.trans S.bound))
      let T : Finset Ω := {d,r,j,y i}
      obtain ⟨f,_,Q,df,fx,R,Fy⟩ := rising_replies hreg U e V si
        (dr.trans (P.low.trans Y)) (yw.le.trans wt) Md NF T (by
          intro z m
          simp only [T,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with rfl|rfl|rfl|rfl
          exacts [dr.trans (P.low.trans (Y.trans yY)),P.low.trans (Y.trans yY),
            js.trans_lt (Y.trans yY),yY])
      have Rs : Reach (f d) s := X ▸ R
      have Fr : f d ≤ r := le_of_not_gt fun rr =>
        (lt_irrefl _) (P.closed rr (fx.trans_eq X) Rs)
      have An : CappedAncestor d (f d) w t δ := by
        rcases Fr.eq_or_lt with Eq | Lt
        · exact Eq.symm ▸ A₀
        exact Pr _ df Lt (Rs.lower Lt.le P.low.le)
      have Pm := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
      have Fa := Q.mono _ (by simp [T]) _ (by simp [T]) dr
      have Fs := (Q.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans Y)).trans_eq (Fy.trans X)
      exact capped_ancestor_no_pin hreg U df An (Fs.trans (S.longer.trans lw)) wt ⟨df,Fa,_,Pm⟩
    exact Out e V si sx (X.trans_le S.longer.le) yl yw Md F


#print axioms CappedWindow.exists_max
#print axioms capped_window_max_nonstep
#print axioms capped_window_seed
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedWindow
