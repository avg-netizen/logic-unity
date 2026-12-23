import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPocket
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark
import LogicUnity.CrossRepo.DotJointPinsAccumulationSafeRootRestore

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminalCover
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationNestedGlue
open DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationInactiveComponent
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l w : Ω}

open DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationPlateauTerminalSide DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationUltimatePin DotJointPinsAccumulationPlateauExactRoof
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationPlateauDoubleMark
open DotJointPinsAccumulationEndpointTest
theorem capped_marked_crossing_impossible (U : QuietObstruction q d t δ)
    (dr : d < r) (B : RowBelowCap d r w t δ)
    (R : Reach r l) (lw : l < w) (lt : l ≤ t)
    (Mr : AnyMotion (o) d r) (rl : r < l) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (si : i < n)
    (xl : x i ≤ l) (ly : l < y i)
    (Mark : Marked (Response n x y E E) (y n) r r) (Fix : FixThrough d n x y) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Row : RowGuard d r l δ := fun {_ _ _ _} e V si rx yh R Md =>
    B e V si (yh.trans_lt lw) (yh.trans lt) R Md
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder l
  have kl := le_of_not_gt (K.2 rl)
  have Safe := QuietObstruction.safe_succ hreg U Mr K (kl.trans lt)
  have Guard := Row.restrict dr.le R
    (lt.trans_lt U.base.bound) le_rfl (.inr K) Safe
  have Below := Guard.fix_below hreg U lt b (fun _ z => B.le_of_lt z)
  obtain ⟨A, AL, AT⟩ := Lev
  have ry := rl.trans ly
  have yY := e.shape.right _ _ si le_rfl
  obtain ⟨M, ML, MT⟩ := Mark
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
    have Fyh : f (y n) ≤ l := ((C.mono _ (Sub (On _ le_rfl).2) _ yT (Ay.trans_lt ly)).trans_eq Fy).le.trans
      xl
    exact Guard.keep hreg U lt e (fun _ j => ⟨Sub (On _ j).1,Sub (On _ j).2⟩)
      C (by simp [T]) dT rT kT Fr Fd Ay Fyh (Ay.trans_lt B.lt) Below
  have Gl := AT A (Finset.Subset.refl _) _ _ _ Q (fun _ _ z => if_pos (z.trans K.le))
  rcases kl.eq_or_lt with E | E
  · exact xl.not_gt ((E.symm.trans_le Fk).trans_lt (E.symm ▸ Fl))
  exact xl.not_gt (Gl.trans_lt ((show g l = f l from if_neg E.not_ge).trans_lt Fl))




/-- Once the pin roof is terminal, neither a missing side stop nor a high
row crossing out of the side is compatible with a complete capped pocket.
The high row may leave the cap: only the restored finite tests must stay
below it. -/
theorem terminal_full_side_cover_impossible (U : QuietObstruction q d t δ)
    (F : BadShell hreg q d t δ r h) (ra : r < s)
    (Top : IsGreatest {v | Reach s v} h) (C : ReachCofinal s s) (Ms : AnyMotion (o) d s)
    (Pr : PlainPrior d s t δ) (NP : ¬IncomingPin d s)
    (Good : ∀ z < s, ∃ b, z < b ∧ b < s ∧ Reach b s ∧ ¬ReachCofinal b b ∧ ¬IncomingPin d b)
    (Before : FrameBefore d s δ) (Outside : OutsideGuard d s h δ)
    (Segs : PlateauSegments d r s h δ)
    (sw : s < w) (K : w ⋖ h) (Pin : DirectPin s w h) :
    ¬CappedPocket d s w w δ := by
  classical
  intro P
  have ht := F.shell.bound
  have ds := F.low.trans ra
  have at' := (reach_le Top.1).trans ht
  have B := plateau_row_inside_cap hreg U Top ht C Ms Pr NP Good sw K Pin
  rcases terminal_badness_lives_in_side hreg U F ra Top C Ms Pr NP Good Before Outside Segs sw K Pin with Bad | Bad
  · obtain ⟨v,j,k,sv,vw,hj,jk,N⟩ := Bad
    exact N (P.stop sv.le vw (K.lt.le.trans hj.le) (.inl jk))
  obtain ⟨n,i,x,y,e,V,hy,si,Md,sx,xw,Move,yh⟩ := Bad
  rcases lt_or_ge (y i) w with Y | Y
  · exact Move.ne (P.fixed e V (K.lt.le.trans hy.le) Md si sx.le xw Y)
  obtain ⟨c,xc,cw,Lev⟩ := P.level sx.le xw
  have sc := sx.trans_le xc
  have cy := cw.trans_le Y
  have R : Reach s (y i) := (show Reach s h from Top.1).lower (sx.le.trans Move.le) yh
  have Ct := cw.le.trans (K.lt.le.trans ht)
  have Mark := ((plateau_row_or_literal_roof hreg U Top ht C Ms Pr NP Good sw K Pin
    e V si R (yh.trans ht) Md).resolve_right fun E => hy.ne E.1.symm).1
  have Fix : FixThrough d n x y := by
    by_contra N
    obtain ⟨A,AL,AT⟩ := P.stop sx.le xw le_rfl (.inl (K.lt.trans hy))
    obtain ⟨b,Sb,bs,Rb,_,_⟩ := Good r ra
    have db := F.low.trans Sb
    have M := (ChainActive.before hreg (.inr Ms) Rb db.le).resolve_left db.ne'
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨u,Uu⟩ := exists_covBy_of_noMaxOrder s
    have uw := le_of_not_gt (Uu.2 sw)
    have D := QuietObstruction.direct hreg U (Ms.choose_spec.trim Uu) (uw.trans (K.lt.le.trans ht))
    have NoExact := no_exact_plateau_lift_of_two_movers hreg U Sb bs
      (sw.trans (K.lt.trans hy)) at' Pr F.moves M
    obtain ⟨L,LL,LT⟩ := NoExact
    let T := {d,s,u,y i} ∪ (A ∪ L)
    have Sub : A ∪ L ⊆ T := Finset.subset_union_right
    have yY := e.shape.right _ _ si le_rfl
    obtain ⟨f,_,Q,df,_,R',Fy⟩ := rising_replies hreg U e V si
      (ds.trans (sx.trans Move)) (yh.trans ht) Md N T (by
        intro z m
        simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with (rfl|rfl|rfl|rfl)|m|m
        exacts [ds.trans (sx.trans (Move.trans yY)),sx.trans (Move.trans yY),
          uw.trans_lt (Y.trans_lt yY),yY,AL _ m,LL _ m])
    have Fd := (AT (Finset.subset_union_left.trans Sub) Q R').lt_of_ne
      (LT (Finset.subset_union_right.trans Sub) Q)
    have Df := Pr _ df Fd (R'.lower Fd.le sx.le)
    have Ps := D.map Q (by simp [T]) (by simp [T]) (by simp [T])
    have Fb := Q.mono _ (by simp [T]) _ (by simp [T]) ds
    have FS := ((Q.mono _ (by simp [T]) _ (by simp [T]) (sx.trans Move)).trans_eq Fy).trans xw
    exact plain_root_has_no_outpin hreg U df Df Fb FS (K.lt.le.trans ht) Ps.reach ⟨df,Fb,_,Ps⟩
  exact capped_marked_crossing_impossible hreg U ds B
    (Pin.reach.lower sc.le cw.le) cw Ct Ms sc Lev e si xc cy Mark Fix

#print axioms capped_marked_crossing_impossible
#print axioms terminal_full_side_cover_impossible
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedTerminalCover
