import LogicUnity.CrossRepo.DotJointPinsAccumulationFrameShield
import LogicUnity.CrossRepo.DotJointPinsAccumulationEqualHorizon

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFrameTransition

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le)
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
variable {q d t δ r s h l : Ω}

def FrameBefore (d r δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → r < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → d ≤ x i → x i < r → x i = y i

theorem FrameBefore.next (B : FrameBefore d r δ) (P : PocketBelow d r s h δ) :
    FrameBefore d s δ := by
  intro n i x y e V sy Md si dx xs
  rcases lt_or_ge (x i) r with xr | rx
  · exact B e V (P.low.trans sy) Md si dx xr
  exact P.fixed e V sy.le Md si rx xs

theorem frame_inactive_crossing_below_top (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r)
    (A₀ : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h) (P : PocketBelow d r s h δ)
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

theorem frame_inactive_shield (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r) (A : PlainAnchor d r t δ)
    (Pr : PlainPrior d r t δ) {p : Ω} (G : SourceGeometry (o) d p r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (N : ¬AnyMotion (o) d s) (lt : l < t) (Mr : AnyMotion (o) d r)
    (Guard : OutsideGuard d s l δ) : FrameShield d s l t δ := by
  refine ⟨?_,?_⟩
  · intro n i x y e V ly Md si sx xl
    refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    obtain ⟨Y,F⟩ := frame_inactive_crossing_below_top hreg U J dr A Pr G P S N lt Mr
      e V si sx xl ly Md M
    exact Guard e V si sx xl Y Md F
  · intro lt' v j k sv vl lj jk
    obtain ⟨F,FL,FT⟩ := frame_inactive_stops hreg U dr P S N lt' (P.low.le.trans sv) vl lj jk
    exact ⟨F,FL,fun {_ _ _} I Q R => (FT I Q R).trans P.low.le⟩

theorem frame_inactive_at_top_path (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ)
    (dr : d < r) (A₀ : PlainAnchor d r t δ) (B : FrameBefore d r δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ t)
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
  have Row := (frame_cut_plain hreg U dr A₀ G P S.longer).row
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

/-- Bad frames contain the full invariant propagated in a single step.
The obstruction moves to a strictly later root without increasing its horizon. -/
structure BadFrame (q d t δ r h : Ω) : Prop where
  low : d < r
  plain : PlainAnchor d r t δ
  prior : PlainPrior d r t δ
  geometry : ∃ p, SourceGeometry (o) d p r t δ h
  moves : AnyMotion (o) d r
  outside : OutsideGuard d r h δ
  before : FrameBefore d r δ
  shield_bad : ¬FrameShield d r h t δ
  seed : ∃ v, PocketBelow d r v h δ

theorem bad_frame_next (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (No : ¬PathSuccess (o) q d t δ) (F : BadFrame hreg q d t δ r h) :
    ∃ s l, r < s ∧ l ≤ h ∧ BadFrame hreg q d t δ s l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,G⟩ := F.geometry
  obtain ⟨s,P,Max⟩ := PocketBelow.exists_max F.seed
  have sh := P.bound.lt_of_ne fun E =>
    F.shield_bad (frame_shield_of_cover hreg U F.low G (E ▸ P) F.outside F.plain F.prior F.moves)
  have NS := maximal_frame_cut_nonstep hreg U F.low F.plain F.prior G P sh F.moves F.outside Max
  obtain ⟨l,S,lh,L⟩ := frame_cut_exact_level hreg U F.low F.plain F.prior G P sh NS F.moves
  have Lev := L.1.2
  have A := frame_cut_plain hreg U F.low F.plain G P sh
  have Out := child_outside_guard hreg U F.low F.plain G F.moves P.low S.longer.le lh Lev F.outside
  have Bad := child_shield_impossible hreg U F.low G P S A.row F.moves Lev lh Max F.shield_bad
  have M : AnyMotion (o) d s := by
    by_contra N
    rcases S.bound.eq_or_lt with E | lt
    · have H : h = t := le_antisymm G.bound (E.symm.trans_le lh)
      exact No (frame_inactive_at_top_path hreg U J F.low F.plain F.before
        (H ▸ G) (H ▸ P) (E ▸ S) N F.moves)
    exact Bad (frame_inactive_shield hreg U J F.low F.plain F.prior G P S N lt F.moves Out)
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  exact ⟨s,l,P.low,lh, F.low.trans P.low,A,F.prior.extend P S.parent.reach F.plain,⟨r,S⟩,M,Out,
    F.before.next P,Bad,⟨k,frame_nested_seed hreg U F.low F.plain F.prior G P S sh lh F.moves Lev F.outside K⟩⟩

#print axioms frame_inactive_shield
#print axioms frame_inactive_at_top_path
#print axioms bad_frame_next
end LogicUnity.CrossRepo.DotJointPinsAccumulationFrameTransition
