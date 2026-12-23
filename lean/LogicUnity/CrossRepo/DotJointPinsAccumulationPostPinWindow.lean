import LogicUnity.CrossRepo.DotJointPinsAccumulationGuardedCrossing
import LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinExactLevel

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinWindow

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsRoom (next_iff Age)
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitPlainRows
open DotJointPinsAccumulationCappedAncestry DotJointPinsAccumulationCappedWindow
open DotJointPinsAccumulationPostPinHistory DotJointPinsAccumulationPostPinGeometry
open DotJointPinsAccumulationGuardedCrossing DotJointPinsAccumulationCappedCross
open DotJointPinsAccumulationCappedDefect DotJointPinsAccumulationCappedSeedDescent
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationCappedSeedDescent DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationCappedMax DotJointPinsAccumulationRelativeBoundary

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ a w s h c k p x y : Ω}
include hreg



def RiseStop (d p x y : Ω) : Prop :=
  ∃ A : Finset Ω, (∀ z ∈ A, z < y) ∧ ∀ ⦃F b f⦄, A ⊆ F → PosCopy b d F f →
    f d < x → Reach (f d) x → f d ≤ p

theorem rise_stop_of_stop (T : ChainStop d p x y) : RiseStop d p x y := by
  obtain ⟨A,AL,AT⟩ := T
  exact ⟨A,AL,fun {_ _ _} I P _ R => AT I P R⟩

/-- Lifts at or below a pinned child are excluded by the historic
plateau test and the actual pin transported from the base, rather than
by falsely treating the child as an ordinary incoming-free root. -/
theorem reject_rise_below_pinned_child (U : QuietObstruction q d t δ)
    (H : PostPinHistory (o) d a w w c t δ) (M : AnyMotion (o) d w)
    (ct : c ≤ t) {n i : ℕ} {x y : ℕ → Ω} (at' : a < y n) (V : y n < δ)
    (e : E n x y) (si : i < n)
    (wx : w ≤ x i) (xc : x i < c) (Move : x i < y i) (yt : y i ≤ t)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Stop : RiseStop d w (x i) (y n)) : FixThrough d n x y := by
  classical
  by_contra N
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dw := M.choose_spec.1
  obtain ⟨A,AL,AT⟩ := Stop
  obtain ⟨L,LL,LT⟩ := H.block_exact _ at'
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder w
  have Ux := le_of_not_gt (K.2 (wx.trans_lt Move))
  have D := QuietObstruction.direct hreg U (M.choose_spec.trim K) (Ux.trans yt)
  let T := {d,w,u,y i} ∪ (A ∪ L)
  have Sub : A ∪ L ⊆ T := Finset.subset_union_right
  have Y := e.shape.right _ _ si le_rfl
  obtain ⟨f,_,Q,df,fx,R,Fy⟩ := rising_replies hreg U e V si
    (dw.trans (wx.trans_lt Move)) yt Md N T (by
      intro z m
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl)|m|m
      exacts [dw.trans (wx.trans_lt (Move.trans Y)),wx.trans_lt (Move.trans Y),
        Ux.trans_lt Y,Y,AL _ m,LL _ m])
  have W := AT (Finset.subset_union_left.trans Sub) Q fx R
  have Ne := LT (Finset.subset_union_right.trans Sub) Q
  have Pin := D.map Q (by simp [T]) (by simp [T]) (by simp [T])
  have Fw := Q.mono _ (by simp [T]) _ (by simp [T]) dw
  have Fx := ((Q.mono _ (by simp [T]) _ (by simp [T]) (wx.trans_lt Move)).trans_eq Fy).trans xc
  exact post_pin_reject_landing hreg U H ct (fun L => (lt_irrefl _ L).elim)
    Ne W wx R Fx ⟨df,Fw,_,Pin⟩


/-- Finite restoration at the guarded pinned child supplies the successor
transition above its literal roof. No ordinary row below the guard is used. -/
theorem post_pin_extend_successor (U : QuietObstruction q d t δ)
    (H : PostPinHistory (o) d a w w c t δ) (Ma : AnyMotion (o) d a) (ct : c ≤ t)
    (Pr : CappedPrior d a c t δ) (NP : ¬IncomingPin d a)
    (Unique : ∀ b, PinnedFrom d b w → b = a)
    (Pin : PinnedFrom d a w) (K : w ⋖ k)
    (S : SourceGeometry (o) d a w t δ h) (hc : h < c)
    (Guard : RootGuard (o) d w k h) (Out : CappedOutside d w h c δ)
    (P : CappedPocket d w s c δ) (ks : k < s) (sh : s < h) (Ns : Step s) :
    CappedThrough d w s c δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have M := Pin.active hreg Ma
  have dw := M.choose_spec.1
  obtain ⟨b,B⟩ := Ns
  obtain ⟨p,bp,ps,L⟩ := P.level (B.le_of_lt P.low) B.lt
  have Eq := le_antisymm (B.le_of_lt ps) bp
  have Lev : PrefixLevel w s := ((Eq ▸ L : PrefixLevel w b).next B)
  have Stop : ∀ ⦃v j l⦄, w ≤ v → v ≤ s → s < j → j < l → ChainStop d w v l := by
    intro v j l wv vs sj jl
    rcases vs.eq_or_lt with E | vs
    · subst v
      obtain ⟨u,K'⟩ := exists_covBy_of_noMaxOrder s
      have uh := le_of_not_gt (K'.2 sh)
      have ul := (le_of_not_gt (K'.2 sj)).trans_lt jl
      refine ⟨{d,u}, ?_, ?_⟩
      · intro z m
        simp only [Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl|rfl
        exacts [dw.trans (P.low.trans (K'.lt.trans ul)),ul]
      intro F a f I Q R
      by_contra! df
      have sf := le_of_not_gt fun fs => (lt_irrefl _) (P.closed df fs R)
      have Fd := le_antisymm (reach_le R) sf
      have Dj := (U.limit.reach hreg U.lt.le).2.lower (dw.trans (P.low.trans K'.lt)).le
        (uh.trans S.bound)
      have Rf : Reach s (f u) := Fd ▸ Q.keep _ _ _ Dj (fun _ _ => ⟨I (by simp),I (by simp)⟩)
      have H := (Q.mono _ (I (by simp)) _ (I (by simp)) (dw.trans (P.low.trans K'.lt)))
      exact no_step_of_reach Rf (Fd ▸ H) ⟨b,B⟩
    exact P.stop wv vs sj.le (.inl jl)
  refine ⟨P.low,sh.trans hc,Lev,?_,Stop,?_⟩
  · intro u z wu us R
    rcases us.eq_or_lt with E | E
    · subst u
      exact le_of_not_gt fun H => no_step_of_reach R H ⟨b,B⟩
    exact (P.closed wu E R).le
  intro n i x y e V sy Md si wx xs yc
  rcases xs.eq_or_lt with X | X
  · refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun Move => ?_
    have Y := X.symm.trans_lt Move
    have yt := yc.le.trans ct
    have yY := e.shape.right _ _ si le_rfl
    have F := reject_rise_below_pinned_child hreg U H M ct
      (H.parent.lt.trans (P.low.trans (Y.trans yY))) V e si wx
      (xs.trans_lt (sh.trans hc)) Move yt Md (rise_stop_of_stop hreg (Stop wx xs Y yY))
    rcases le_or_gt (y i) h with yh | hy
    · have R := (show Reach w h from S.top.1).lower (wx.trans Move.le) yh
      have Mark := (post_pin_row_above hreg U Ma.choose_spec.1
        (H.parent.lt.le.trans (S.longer.le.trans hc.le)) ct Pr NP H.parent K Pin Unique S
        e V si R yt Md (.inr (ks.trans sy))).1
      exact guarded_crossing_impossible hreg U Guard S.bound ks.le sh.le Lev e si xs Y Mark F
    exact Out e V si wx (xs.trans sh.le) hy yc Md F
  exact P.fixed e V sy.le Md si wx X yc

#print axioms reject_rise_below_pinned_child
#print axioms post_pin_extend_successor
end LogicUnity.CrossRepo.DotJointPinsAccumulationPostPinWindow
