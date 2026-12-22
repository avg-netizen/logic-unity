import LogicUnity.CrossRepo.DotJointPinsReachLimitFirstActualRemote
import LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveCover
import LogicUnity.CrossRepo.DotJointPinsReachLimitMarkerWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
import LogicUnity.CrossRepo.DotJointPinsReachLimitClosure
import LogicUnity.CrossRepo.DotJointPinsReachLimitLocalCover

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitActualWindow
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitClosure DotJointPinsReachLimitHeight
open DotJointPinsReachLimitWindow DotJointPinsReachLimitNonstepStopRepair DotJointPinsReachLimitCoreReduction
open DotJointPinsReachLimitLocalCover
open DotJointPinsReachLimitMarkerWindow DotJointPinsReachLimitAdaptiveCover DotJointPinsReachLimitAdaptiveWindow
open DotJointPinsReachLimitSemanticWindow DotJointPinsReachLimitFirstActualRemote
open DotJointPinsReachLimitCeilingTest DotJointPinsReachLimitPlan DotJointPinsReachLimitAncestorTail
open DotJointPinsReachLimitStopFrontier DotJointPinsReachLimitLocalOriginCap
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {d q t δ j p v c r u a w : Ω}

/-- The remote consumer can use the same genuine escape as the
ordinary source-row consumer. A local marker is needed only
on rows with no such escape. -/
def LocalRemoteOrEscape (z d p j t δ : Ω) :=
  ∀ ⦃c r⦄, SourcePivot d p c r → c ≤ j →
    ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → i < n →
      r ≤ x i → x i < j → y i ≤ t → Reach p (y i) → ¬Reach r (y i) →
      j ≤ y n → (j < y n ∨ ¬Step j) →
      Marked (Response n x y E E) (y n) d d → SourceMark d p n x y →
      LocalMarker d r n x y ∨ SourceEscape z d j n x y i

structure ActualControls (z d p j t δ : Ω) : Prop where
  rows : ∀ u < j, ¬Step u → AnyMotion z d u → SourceRow z d u t δ
  stops : ActiveStops z d p j
  cover : SemanticCover z d p j t δ
  remote : LocalRemoteOrEscape z d p j t δ


/-- No hypothesis about the number of ancestral pins is needed for the
pivot or successor-family closure steps of this window. -/
structure ActualWindow (z d p j t δ : Ω) : Prop where
  active : ChainActive z d p
  parent : ReachParent p j
  bound : j ≤ t
  earlier : EarlierSourceTests z d j t δ
  controls : ActualControls z d p j t δ

variable (U : QuietObstruction q d t δ) (D : ActualWindow (botElem hreg) d p j t δ)
include hreg D

theorem ActualWindow.node (N : ¬Step v) (K : v < j)
    (L : ChainActive (o) d u) (A : ReachParent u v) (G : p ≤ u) :
    ∃ l, SourceChild (o) d u v t δ l ∧ l < j := by
  obtain ⟨l,T⟩ := D.earlier _ K N _ L A
  exact ⟨l,T,lt_of_not_ge fun h => D.parent.gap _ (G.trans_lt A.lt) K
    (Reach.lower T.top.1 K.le h)⟩

include U

theorem ActualWindow.split (G : p ≤ v) (K : v < j) :
    ChainActive (o) d v ∨ ∃ u b, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u b ∧
      Reach b v ∧ ¬AnyMotion (o) d b := by
  have R := D.parent.reach.lower G K.le
  rcases G.eq_or_lt with rfl|g
  · exact Or.inl D.active
  by_cases N : AnyMotion (o) d v
  · exact Or.inl (Or.inr N)
  have h := D.active.low
  have L := (U.limit.reach hreg U.lt.le).2.lower (h.trans G) (K.le.trans D.bound)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.active.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => N
    (e ▸ M.moves ((h.trans_lt g).trans_eq e.symm))
  obtain ⟨b,B,F,T⟩ := first_reaching X
  have V : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  exact Or.inr ⟨u,b,Y,V,⟨B,M.reaches.lower B.le (reach_le T),F⟩,T,
    fun Q => B.not_ge (M.greatest _ T Q)⟩

theorem ActualWindow.stop (G : p ≤ v) (K : v < j) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  rcases D.split hreg U G K with M|⟨u,b,g,L,A,R,N⟩
  · exact D.controls.stops G K M W Z
  have H := (reach_le R).trans_lt K
  have T := D.controls.stops g (A.lt.trans H) L W Z
  by_cases X : Step b
  · have E := (reach_le R).eq_or_lt.resolve_right fun h => no_step_of_reach R h X
    subst v
    exact T.step hreg U L.low A X K D.bound W Z
  obtain ⟨l,B,V⟩ := D.node hreg X H L A g
  have Y := B.relative hreg U L.low N
  exact T.branch hreg U L.low A R B.top V D.bound W Z
    (.of_relative (L.low.trans_lt A.lt) B.longer.le Y)

theorem ActualWindow.parent_row : SourceRow (o) d p t δ :=
  D.active.elim (fun e => e.symm ▸ SourceRow.base U)
    (D.controls.rows _ D.parent.lt (no_step_of_reach D.parent.reach D.parent.lt))

theorem ActualWindow.pivot_below (G : p ≤ v) (K : v < j) :
    ∃ c r, c ≤ j ∧ SourcePivot d p c r ∧ r ≤ v ∧ v < c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,L⟩ := exists_covBy_of_noMaxOrder v
  have b := le_of_not_gt (L.2 K)
  obtain ⟨r,T⟩ := pivot_from_least_source hreg
    (fun _ _ M => pin_family_last_succ hreg U D.earlier D.bound M L b)
    D.active (G.trans_lt L.lt)
  have W := L.le_of_lt T.high
  exact ⟨_,_,b,T,W,L.lt⟩

/-- At any pivot reaching the row's output, asking the earlier
pivot's row for its own marker either supplies it or yields an actual
terminal escape, which the new source row is allowed to return. -/
theorem ActualWindow.fixed_or_escape (J : LeastObstructionBound δ)
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < δ) (H : j ≤ y n) (N : j < y n ∨ ¬Step j) (s : i < n)
    (b : p ≤ x i) (k : x i < j) (R : Reach p (y i)) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) (L₀ : SourceMark d p n x y) :
    x i = y i ∨ SourceEscape (o) d j n x y i := by
  obtain ⟨c,r,Cj,P,L,LT⟩ := D.pivot_below hreg U b k
  have rY := L.trans (e.shape.le _ s.le)
  have Fixed (Mk : LocalMarker d r n x y) : x i = y i ∨ SourceEscape (o) d j n x y i :=
    D.controls.cover.agreement P Cj e V H N s L LT Y M Mk
  by_cases R' : Reach r (y i)
  · by_cases Rs : Step r
    · have E := (reach_le R').eq_or_lt.resolve_right (fun h => no_step_of_reach R' h Rs)
      exact .inl ((e.shape.le _ s.le).antisymm (E.symm.le.trans L))
    have Row := (P.active hreg D.active).elim
      (fun e => e.symm ▸ SourceRow.base U)
      (D.controls.rows _ (P.high.trans_le Cj) Rs)
    rcases Row e V s rY Y R' M with ⟨Mk,_⟩|Escape
    · exact Fixed (ordinary_mark_implies_local Mk.here)
    obtain ⟨z,LZ,Pin,Bare⟩ := Escape.unmarked
    exact .inr ⟨Escape.step,Escape.active,z,LZ.trans (P.high.trans_le Cj).le,Pin,Bare⟩
  exact (D.controls.remote P Cj e V s L k Y R R' H N M L₀).elim Fixed Or.inr

theorem ActualWindow.agree_or_escape (J : LeastObstructionBound δ)
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (L : SourceMark d p n x y) (F : ∀ m ≤ n, x m ≤ p → x m = y m) :
    (SourceMark d j n x y ∧ ∀ m ≤ n, x m ≤ j → x m = y m) ∨
    SourceEscape (o) d j n x y i := by
  classical
  by_cases N : SourceEscape (o) d j n x y i
  · exact .inr N
  have b := (reach_le R).trans_lt (e.shape.right _ _ s le_rfl)
  have K (m) (r : m ≤ i) (w : x m < j) : x m = y m := by
    have h := r.trans s.le
    rcases le_or_gt (x m) p with a|a
    · exact F _ h a
    have y' := r.eq_or_lt.elim (fun z => (congrArg y z).le)
      (fun z => (e.shape.right _ _ z s.le).le)
    have Row := D.fixed_or_escape hreg U J e V b.le (.inl b) (r.trans_lt s) a.le w
      ((reach_trans D.parent.reach R).lower (a.le.trans (e.shape.le _ h)) y') (y'.trans Y) M L
    refine Row.resolve_right fun X => ?_
    rcases r.eq_or_lt with rfl|rr
    · exact N X
    exact X.step.2 (e.shape.right _ _ rr s.le) (e.shape.right _ _ s le_rfl)
  have Ua := le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq (K _ le_rfl h).symm)
  have Mk := D.parent.mark e s Ua R L.here
  refine .inl ⟨L.extend hreg D.parent Mk,?_⟩
  intro m r a
  rcases a.eq_or_lt with e'|a
  · exact marked_finite e Mk r (e'.symm ▸ FiniteLayer.base _)
  exact K _ (le_of_not_gt fun h => a.not_ge (Ua.trans (e.shape.left _ _ h r).le)) a

theorem ActualWindow.row (J : LeastObstructionBound δ) : SourceRow (o) d j t δ := by
  intro n x y i e V s g v R M
  rcases D.parent_row hreg U e V s (D.parent.lt.le.trans g) v (reach_trans D.parent.reach R) M with ⟨L,Q⟩|X
  · exact D.agree_or_escape hreg U J e V s R v M L Q
  obtain ⟨a,h,T,N⟩ := X.unmarked
  exact Or.inr ⟨X.step,X.active,a,h.trans D.parent.lt.le,T,N⟩

theorem ActualWindow.flat (J : LeastObstructionBound δ) (N : ¬Step j) : FlatRoof p j := by
  intro n x y e X H i s g
  have V := H.trans_lt (D.bound.trans_lt U.base.bound)
  have h := ((e.shape.right _ _ s le_rfl).trans_eq H).le
  have v := h.trans D.bound
  have M : Marked (Response n x y E E) (y n) d d := by
    by_contra W
    have Y := QuietObstruction.exceptional hreg U e V s (D.active.low.trans g) v W
    exact N ⟨_,H ▸ U.immediate hreg Y.motion⟩
  obtain ⟨L,Q⟩ := (D.parent_row hreg U e V s g v (D.parent.reach.lower g h) M).resolve_right
    fun Y => N ⟨_,H ▸ Y.step⟩
  intro m r
  rcases r.eq_or_lt with rfl|r
  · exact X.trans H.symm
  rcases le_or_gt (x m) p with z|z
  · exact Q _ r.le z
  have w := (e.shape.right _ _ r le_rfl).trans_eq H
  exact (D.fixed_or_escape hreg U J e V H.ge (.inr N) r z.le ((e.shape.le _ r.le).trans_lt w)
    (D.parent.reach.lower (z.le.trans (e.shape.le _ r.le)) w.le) (w.le.trans D.bound) M L).resolve_right
    (fun Escape => N ⟨_,H ▸ Escape.step⟩)

theorem ActualWindow.finish (J : LeastObstructionBound δ) (N : ¬Step j) :
    ∃ l, SourceChild (o) d p j t δ l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have L := D.flat hreg U J N
  have W := L.recurrent_of_limit D.parent.lt D.parent.reach N
  have V := U.limit.1.trans_le (D.active.low.trans D.parent.lt.le)
  have Z (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 V.le D.bound) R)
  obtain ⟨l,R⟩ := bounded_reach_top Z
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder j
  have b := R.2 ((next_iff H).mpr W)
  have B' := Z _ R.1
  have Y := D.row hreg U J
  refine ⟨l,D.parent,N,Y,L,H.lt.trans_le b,R,B',?_⟩
  apply or_iff_not_imp_right.mpr
  intro In u Q
  have T := Y.plain hreg In D.parent.no_cofinal
  have Right : AnchorCeilings d u j := D.controls.cover.ceilings Q
  exact pivot_band_test_from_ceilings hreg
    (Q.band hreg (D.parent_row hreg U) D.parent D.bound) U T D.parent D.active.low Right
    (D.stop hreg U Q.low Q.high le_rfl (.inr N)) L R B'

theorem ActualWindow.high (J : LeastObstructionBound δ) (R : Reach p t)
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (m : x i < y i) (b : y i ≤ t) : j ≤ x i := by
  have X := D.active.quiet hreg U (reach_le R)
  have H := U.minimal.above_quiet hreg U.base e h v s g m b X R
  have Y := (U.minimal.local_lower hreg U.base e h v s g m b).1
  have W := h.trans_le (e.shape.le _ le_rfl)
  have A := D.active.low.trans H.le
  have L := ((U.limit.reach hreg U.lt.le).2.lower A (m.le.trans b))
  have M := (row_system hreg e s ((botElem_le hreg _).trans_lt U.limit.1) L).interior
    hreg (U.limit.rigid hreg U.lt U.base.bound) Y W
  obtain ⟨P,_⟩ := (D.parent_row hreg U e v s (H.trans m).le b
    (R.lower (H.trans m).le b) M).resolve_right (by
      intro X
      have E := b.eq_or_lt.resolve_right fun r => X.step.2 r W
      exact Y.ne E)
  have Z := D.bound.trans_lt W
  refine le_of_not_gt fun K => m.ne ((D.fixed_or_escape hreg U J e v Z.le (.inl Z)
    s H.le K (R.lower (H.trans m).le b) b M P).resolve_right ?_)
  intro Escape
  have E := b.eq_or_lt.resolve_right fun r => Escape.step.2 r W
  exact Y.ne E

omit D in
theorem pass_with_actual_cover (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (E : EarlierSourceTests (o) d w t δ) (K : ActualControls (o) d a w t δ) :
    PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B : ActualWindow (o) d a w t δ := ⟨M,A,reach_le R,E,K⟩
  obtain ⟨_,_,_,_,e,h,v,s,g,m,b⟩ := QuietObstruction.high_witness U
  have L := (B.high hreg U J D.last.reaches e h v s (U.limit.1.trans g) m b).trans_lt (m.trans_le b)
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨_,T⟩ := B.finish hreg U J (no_step_of_reach R L)
  have H := T.flat.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have Y := T.row.ordinary hreg F (M.low.trans_lt A.lt)
  exact ⟨D,A.lt,A.gap,Y.full hreg U J (M.low.trans_lt A.lt) F L R,H⟩

omit U D in
theorem first_missing_actual_controls (gap : S < C) :
    ∃ q d t δ a w p j, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧
      j ≤ w ∧ (j = w ∨ ¬Step j) ∧ ChainActive (o) d p ∧ ReachParent p j ∧
      EarlierSourceTests (o) d j t δ ∧ ¬ActualControls (o) d p j t δ := by
  classical
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  let bad := {j | j ≤ w ∧ (j = w ∨ ¬Step j) ∧
    ∃ p, ChainActive (o) d p ∧ ReachParent p j ∧ ¬ActualControls (o) d p j t δ}
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have NE : bad.Nonempty := by
    by_cases K : ActualControls (o) d a w t δ
    · by_contra F
      have E : EarlierSourceTests (o) d w t δ := by
        intro j H
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          intro Ns p Ch A
          have K' : ActualControls (o) d p j t δ := of_not_not fun V =>
            F ⟨j,H.le,.inr Ns,p,Ch,A,V⟩
          have E' : EarlierSourceTests (o) d j t δ := fun _ y => ih _ y (y.trans H)
          have Y : ActualWindow (o) d p j t δ := ⟨Ch,A,H.le.trans (reach_le R),E',K'⟩
          exact Y.finish hreg U J Ns
      exact X ⟨a,w,pass_with_actual_cover hreg U J D A R E K⟩
    exact ⟨w,le_rfl,.inl rfl,a,M,A,K⟩
  obtain ⟨j,⟨G,W,p,Z,Q,K⟩,T⟩ := (@wellFounded_lt Ω _ _).has_min bad NE
  have E : EarlierSourceTests (o) d j t δ := by
    intro v H
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro N p F A
      have K : ActualControls (o) d p v t δ := of_not_not fun V =>
        T v ⟨H.le.trans G,.inr N,p,F,A,V⟩ H
      have E' : EarlierSourceTests (o) d v t δ := fun _ L => ih _ L (L.trans H)
      have Y : ActualWindow (o) d p v t δ :=
        ⟨F,A,H.le.trans (G.trans (reach_le R)),E',K⟩
      exact Y.finish hreg U J N
  exact ⟨q,d,t,δ,a,w,p,j,h,J,U,D,A,R,G,W,Z,Q,E,K⟩

omit U D in
/-- A stage gap yields a first interior source row, a strong anchor
failure, or an actual row at a remote pivot for which the
local marker fails. No cardinal bound on origins is used. -/
theorem gap_interior_or_semantic_cover_or_remote_no_escape (Gap : S < C) :
    ∃ q d t δ p j,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧
      EarlierSourceTests (o) d j t δ ∧
      ((∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
        ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) ∨
        ¬SemanticCover (o) d p j t δ ∨ ¬LocalRemoteOrEscape (o) d p j t δ) := by
  classical
  obtain ⟨q,d,t,δ,a,w,p,j,L,J,U,Path,A,R,B,N,M,P,E,F⟩ := first_missing_actual_controls hreg Gap
  have B' := B.trans (reach_le R)
  refine ⟨q,d,t,δ,p,j,L,J,U,M,P,B',E,?_⟩
  by_cases X : ∃ a < j, ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ
  · exact .inl (missing_row_has_first_interior hreg U B' E X)
  have RS (a) (H : a < j) (N : ¬Step a) (Y : AnyMotion (o) d a) : SourceRow (o) d a t δ :=
    of_not_not fun F => X ⟨a,H,N,Y,F⟩
  right
  by_cases Anch : SemanticCover (o) d p j t δ
  · exact .inr (fun Rem => F ⟨RS,active_stops_of_nonstep_rows hreg U P M B' E RS,Anch,Rem⟩)
  exact .inl Anch

omit U D in
/-- Every hypothetical strict stage gap has an interior-source
failure, a semantic cover failure, or a first actual remote
failure with neither stamp assumptions nor a separating reach
horizon. A genuine terminal escape is accepted, not counted
as a failure. -/
theorem gap_has_first_actual_remote_frontier (Gap : S < C) :
    ∃ q d t δ p j,
      δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceTests (o) d j t δ ∧
      ((∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
        ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) ∨
        ¬SemanticCover (o) d p j t δ ∨
        ∃ r l n i x y, E n x y ∧ y n < δ ∧ i < n ∧ x i < j ∧ y i ≤ t ∧
          Reach p (y i) ∧ j ≤ y n ∧ (j < y n ∨ ¬Step j) ∧
          Marked (Response n x y E E) (y n) d d ∧ SourceMark d p n x y ∧
          ¬SourceEscape (o) d j n x y i ∧ FirstRemoteGeometry d p r l n i x y) := by
  classical
  obtain ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,F⟩ := gap_interior_or_semantic_cover_or_remote_no_escape hreg Gap
  refine ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,?_⟩
  by_cases H : ∃ a < j, ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ
  · exact .inl (missing_row_has_first_interior hreg U B E H)
  have Rows (a) (V : a < j) (N : ¬Step a) (M : AnyMotion (o) d a) : SourceRow (o) d a t δ :=
    of_not_not fun F => H ⟨a,V,N,M,F⟩
  rcases F with I|A|R
  · exact .inl I
  · exact .inr (.inl A)
  unfold LocalRemoteOrEscape at R
  push Not at R
  obtain ⟨c,r,Pivot,CJ,n,i,x,y,e,V,s,Rx,Xj,Y,R,Remote,H,N,Md,Mark,NoM,NoEsc⟩ := R
  have Pstrict := Pivot.low.lt_of_ne (fun E => Remote (E ▸ R))
  have In : PastInput d p r := Pivot.site.resolve_left Pstrict.ne'
  obtain ⟨v,l,T⟩ := first_actual_remote_geometry hreg U P M B E Rows e V s Xj R Y H N Md Mark
    NoEsc ⟨r,Pstrict,Rx,In,NoM⟩
  exact .inr (.inr ⟨v,l,n,i,x,y,e,V,s,Xj,Y,R,H,N,Md,Mark,NoEsc,T⟩)

#print axioms ActualWindow.fixed_or_escape
#print axioms ActualWindow.finish
#print axioms gap_has_first_actual_remote_frontier
end LogicUnity.CrossRepo.DotJointPinsReachLimitActualWindow
