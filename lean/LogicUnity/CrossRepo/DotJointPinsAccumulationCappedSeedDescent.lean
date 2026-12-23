import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedDefect
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationCappedSeedDescent
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationCappedPocket DotJointPinsAccumulationCappedDefect
open DotJointPinsAccumulationCappedCross DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPlainFrameGeometry DotJointPinsAccumulationFrameRestore
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s l h w : Ω}

theorem capped_inactive_stops (U : QuietObstruction q d t δ)
    (dr : d < r) (P : CappedPocket d r s w δ)
    (S : SourceGeometry (o) d r s t δ l) (N : ¬AnyMotion (o) d s) (lt : l < t) :
    ∀ ⦃v j k⦄, r ≤ v → v ≤ l → l < j → j < k → ChainStop d r v k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v j k rv vl lj jk
  rcases lt_or_ge v s with vs | sv
  · exact P.stop rv vs (S.longer.le.trans lj.le) (.inl jk)
  obtain ⟨j', K⟩ := exists_covBy_of_noMaxOrder l
  have j't := le_of_not_gt (K.2 lt)
  have j'k := (le_of_not_gt (K.2 lj)).trans_lt jk
  obtain ⟨A, AL, AT⟩ := local_source_relative hreg U S (S.bound.trans_lt U.base.bound) dr.le N
  let T := {d,s,l,j'} ∪ A
  refine ⟨T, ?_, ?_⟩
  · intro z m
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    have dl := dr.trans (P.low.trans S.longer)
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [dl.trans (K.lt.trans j'k), S.longer.trans (K.lt.trans j'k), K.lt.trans j'k, j'k,
      (AL _ m).trans_lt (K.lt.trans j'k)]
  intro F a f I Q R
  by_contra! rf
  have sf := le_of_not_gt fun fs => sv.not_gt (P.closed rf fs R)
  have fr := sf.trans (Q.mono _ (I (by simp [T])) _ (I (by simp [T])) (dr.trans P.low)).le
  have Z := AT _ (Finset.subset_union_right.trans I) _ _ _ Q fr
  have Dj := (U.limit.reach hreg U.lt.le).2.lower
    (dr.trans (P.low.trans (S.longer.trans K.lt))).le j't
  have R' : Reach (f d) (f j') := Q.keep _ _ _ Dj (fun _ _ => ⟨I (by simp [T]), I (by simp [T])⟩)
  have Rf := (show Reach s l from S.top.1).lower sf ((reach_le R).trans vl)
  exact (Z.trans_lt (Q.mono _ (I (by simp [T])) _ (I (by simp [T])) K.lt)).not_ge
    (S.top.2 (reach_trans Rf R'))

/-- An inactive next component also forbids a motion whose output remains
inside its own greatest reach, regardless of the original-base mark. -/
theorem capped_inactive_quiet (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r)
    (P : CappedPocket d r s w δ) (S : SourceGeometry (o) d r s t δ l)
    (N : ¬AnyMotion (o) d s) (lt : l < t)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (yl : y i ≤ l) (ly : l < y n) : x i = y i :=
  (S.row.ordinary hreg N (dr.trans P.low)).quiet hreg U J
    (dr.trans P.low) N S.top lt e V si sx yl ly


def CappedOutside (d s l w δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → i < n →
    s ≤ x i → x i ≤ l → l < y i → y i < w →
    Marked (Response n x y E E) (y n) d d → FixThrough d n x y → False

structure CappedAncestor (d b w t δ : Ω) : Prop where
  row : RowBelowCap d b w t δ
  no_incoming : ¬IncomingPin d b

def CappedPrior (d s w t δ : Ω) : Prop :=
  ∀ b, d < b → b < s → Reach b s → CappedAncestor d b w t δ

theorem capped_outside_from_parent (U : QuietObstruction q d t δ)
    (dr : d < r) (wt : w ≤ t) (B : RowBelowCap d r w t δ) (Rw : Reach r w)
    (rs : r < s) (sl : s ≤ l) (lw : l < w)
    (Lev : PrefixLevel r l) (Mr : AnyMotion (o) d r) :
    CappedOutside d s l w δ := by
  intro n i x y e V si sx xl ly yw Md F
  exact capped_fixed_crossing_impossible hreg U dr B
    (Rw.lower (rs.trans (sl.trans_lt ly)).le yw.le) yw (yw.le.trans wt) Mr
    (rs.trans_le sl) ly.le Lev e V si (rs.le.trans sx) xl ly le_rfl Md F

theorem capped_inactive_has_shield (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r) (wt : w ≤ t)
    (Pr : PlainPrior d r t δ) (P : CappedPocket d r s w δ)
    (S : SourceGeometry (o) d r s t δ l) (lw : l < w)
    (N : ¬AnyMotion (o) d s) (Mr : AnyMotion (o) d r)
    (NoExact : ∀ k, r < k → NoLift d r k) (Out : CappedOutside d s l w δ) :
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
      exact plain_root_has_no_outpin hreg U df An Fr (Fx.trans lw) wt Pm.reach ⟨df,Fr,_,Pm⟩
    exact Out e V si sx xl Y yw Md F
  · intro lt' v j k sv vl lj jk
    obtain ⟨A,AL,AT⟩ := Stop lt' (P.low.le.trans sv) vl lj jk
    exact ⟨A,AL,fun {_ _ _} I Q R => (AT I Q R).trans P.low.le⟩

theorem capped_child_seed (U : QuietObstruction q d t δ)
    (dr : d < r) (wt : w ≤ t) (Pr : PlainPrior d r t δ)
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
        (dr.trans (P.low.trans Y)) (yw.le.trans wt) Md NF T (by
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
      exact plain_root_has_no_outpin hreg U df An Fa Fs (S.longer.le.trans S.bound) Pm.reach ⟨df,Fa,_,Pm⟩
    exact Out e V si sx (X.trans_le S.longer.le) yl yw Md F

/-- Genuine smaller-side restart data, not merely a smaller pin. The
distinguished older plateau is present only as a cap-sensitive anchor. -/
theorem capped_defect_has_active_seed (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r) (wt : w ≤ t)
    (B : RowBelowCap d r w t δ) (NP : ¬IncomingPin d r) (Rw : Reach r w)
    (Pr : PlainPrior d r t δ) (P : CappedPocket d r s w δ)
    (S : SourceGeometry (o) d r s t δ l) (lw : l < w)
    (Mr : AnyMotion (o) d r) (PS : PlainAnchor d s t δ) (Lev : PrefixLevel r l)
    (NoExact : ∀ k, r < k → NoLift d r k) (Bad : ¬CappedShield d s l w t δ) :
    AnyMotion (o) d s ∧ CappedPrior d s w t δ ∧ CappedOutside d s l w δ ∧
      ∃ u, u ≤ l ∧ CappedPocket d s u w δ := by
  have Out := capped_outside_from_parent hreg U dr wt B Rw P.low S.longer.le lw Lev Mr
  have M : AnyMotion (o) d s := Classical.byContradiction fun N =>
    Bad (capped_inactive_has_shield hreg U J dr wt Pr P S lw N Mr NoExact Out)
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder s
  refine ⟨M,?_,Out,u,le_of_not_gt (K.2 S.longer),
    capped_child_seed hreg U dr wt Pr P S lw Mr PS NoExact Out K⟩
  intro b db bs R
  rcases lt_trichotomy b r with br | E | rb
  · have A := Pr _ db br (R.lower br.le P.low.le)
    exact ⟨fun {_ _ _ _} e V si _ yt R Md => A.row e V si (reach_le R) yt R Md,A.no_incoming⟩
  · exact E.symm ▸ (show CappedAncestor d r w t δ from ⟨B,NP⟩)
  exact ((lt_irrefl s) (P.closed rb bs R)).elim

#print axioms capped_defect_has_active_seed
end LogicUnity.CrossRepo.DotJointPinsAccumulationCappedSeedDescent
