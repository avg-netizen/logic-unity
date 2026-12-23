import LogicUnity.CrossRepo.DotJointPinsAccumulationFrameRestore
import LogicUnity.CrossRepo.DotJointPinsAccumulationNestedSeed

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFrameSeed
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationSafeRootRestore
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPlainFrameGeometry DotJointPinsAccumulationFrameRestore
/-- The cut itself is fixed on every later marked row. This is enough
to seed the nested open interval, with no new interior hypothesis. -/
theorem frame_cut_marked_fixed (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h)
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
    have A' := ((frame_cut_plain hreg U dr A G P sh).row) e V si sy.le (yl.trans S.bound) R Md
    exact M.ne (A'.2 _ si.le X.le)
  exact child_outside_guard hreg U dr A G Mr P.low S.longer.le lh Lev Outer e V si
    X.ge (X.trans_le S.longer.le) ly Md Fix

theorem frame_nested_seed (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h)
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
    frame_cut_marked_fixed hreg U dr A Pr G P S sh lh Mr Lev Outer e V si
      (le_antisymm (K.le_of_lt xk) sx) Md

#print axioms frame_cut_marked_fixed
#print axioms frame_nested_seed
end LogicUnity.CrossRepo.DotJointPinsAccumulationFrameSeed
