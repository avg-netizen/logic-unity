import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInputGraphCover
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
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
open DotJointPinsReachLimitGeometryInputGraphCover DotJointPinsReachLimitInputGraphCover DotJointPinsReachLimitReachablePivot DotJointPinsReachLimitGeometryReachablePivot
open DotJointPinsReachLimitFirstReachableRemote DotJointPinsReachLimitHighTopRespond
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {d q t δ j p v c r u a w : Ω}

open DotJointPinsReachLimitActualWindow

open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitEarlyGeometry
open DotJointPinsReachLimitGeometryInterior DotJointPinsReachLimitGeometryOriginCap

/-- A genuine moving coordinate, not a failure of proof
bookkeeping. Source escape is excluded on this very row. -/
structure ActualMove (z d p j t δ : Ω) (n i : ℕ) (x y : ℕ → Ω) : Prop where
  row : E n x y
  bound : y n < δ
  roof : j ≤ y n
  openRoof : j < y n ∨ ¬Step j
  index : i < n
  parent : p ≤ x i
  left : x i < j
  move : x i < y i
  reach : Reach p (y i)
  inside : y i ≤ t
  baseMarked : Marked (Response n x y E E) (y n) d d
  parentMarked : SourceMark d p n x y
  noEscape : ¬SourceEscape z d j n x y i

structure MovingControls (z d p j t δ : Ω) : Prop where
  rows : ∀ u < j, ¬Step u → AnyMotion z d u → SourceRow z d u t δ
  noMove : ∀ ⦃n i x y⦄, ¬ActualMove z d p j t δ n i x y

structure MovingWindow (z d p j t δ : Ω) : Prop where
  active : ChainActive z d p
  parent : ReachParent p j
  bound : j ≤ t
  earlier : EarlierSourceGeometry z d j t δ
  controls : MovingControls z d p j t δ

variable (U : QuietObstruction q d t δ) (D : MovingWindow (botElem hreg) d p j t δ)
include hreg D

include U

theorem MovingWindow.parent_row : SourceRow (o) d p t δ :=
  D.active.elim (fun e => e.symm ▸ SourceRow.base U)
    (D.controls.rows _ D.parent.lt (no_step_of_reach D.parent.reach D.parent.lt))

theorem MovingWindow.fixed_or_escape (J : LeastObstructionBound δ)
    {n i : ℕ} {x y : ℕ → Ω}
    (e : E n x y) (V : y n < δ) (H : j ≤ y n) (N : j < y n ∨ ¬Step j) (s : i < n)
    (b : p ≤ x i) (k : x i < j) (R : Reach p (y i)) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) (L₀ : SourceMark d p n x y) :
    x i = y i ∨ SourceEscape (o) d j n x y i := by
  classical
  by_cases Eq : x i = y i
  · exact .inl Eq
  by_cases Escape : SourceEscape (o) d j n x y i
  · exact .inr Escape
  exact (D.controls.noMove ⟨e,V,H,N,s,b,k,(e.shape.le _ s.le).lt_of_ne Eq,R,Y,M,L₀,Escape⟩).elim

theorem MovingWindow.agree_or_escape (J : LeastObstructionBound δ)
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

theorem MovingWindow.row (J : LeastObstructionBound δ) : SourceRow (o) d j t δ := by
  intro n x y i e V s g v R M
  rcases D.parent_row hreg U e V s (D.parent.lt.le.trans g) v (reach_trans D.parent.reach R) M with ⟨L,Q⟩|X
  · exact D.agree_or_escape hreg U J e V s R v M L Q
  obtain ⟨a,h,T,N⟩ := X.unmarked
  exact Or.inr ⟨X.step,X.active,a,h.trans D.parent.lt.le,T,N⟩

theorem MovingWindow.flat (J : LeastObstructionBound δ) (N : ¬Step j) : FlatRoof p j := by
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

theorem MovingWindow.geometry (J : LeastObstructionBound δ) (N : ¬Step j) :
    ∃ l, SourceGeometry (o) d p j t δ l := by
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
  exact ⟨l,D.parent,N,Y,L,H.lt.trans_le b,R,B'⟩

theorem MovingWindow.high (J : LeastObstructionBound δ) (R : Reach p t)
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
theorem pass_without_actual_move (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (E : EarlierSourceGeometry (o) d w t δ) (K : MovingControls (o) d a w t δ) :
    PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B : MovingWindow (o) d a w t δ := ⟨M,A,reach_le R,E,K⟩
  obtain ⟨_,_,_,_,e,h,v,s,g,m,b⟩ := QuietObstruction.high_witness U
  have L := (B.high hreg U J D.last.reaches e h v s (U.limit.1.trans g) m b).trans_lt (m.trans_le b)
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨_,T⟩ := B.geometry hreg U J (no_step_of_reach R L)
  have H := T.flat.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have Y := T.row.ordinary hreg F (M.low.trans_lt A.lt)
  exact ⟨D,A.lt,A.gap,Y.full hreg U J (M.low.trans_lt A.lt) F L R,H⟩



omit U D in
/-- The entire earlier-source induction now consumes only
child geometry. No child anchor test or ceiling-supply
hypothesis remains at any stage of the passage. -/
theorem gap_requires_real_movement_or_row (Gap : S < C) :
    ∃ q d t δ p j, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceGeometry (o) d j t δ ∧
      ¬MovingControls (o) d p j t δ := by
  classical
  obtain ⟨q,d,t,δ,h,J,U,_,Prior,No⟩ := first_path_in_gap hreg Gap
  obtain ⟨a,w,Path,A,R⟩ := PathBlock.of_quiet hreg U
  let bad := {j | j ≤ w ∧ (j = w ∨ ¬Step j) ∧
    ∃ p, ChainActive (o) d p ∧ ReachParent p j ∧ ¬MovingControls (o) d p j t δ}
  have M : ChainActive (o) d a := Path.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (Path.last.moves g))
  have NE : bad.Nonempty := by
    by_cases K : MovingControls (o) d a w t δ
    · by_contra F
      have E : EarlierSourceGeometry (o) d w t δ := by
        intro j H
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          intro Ns p Ch A
          have K' : MovingControls (o) d p j t δ := of_not_not fun V =>
            F ⟨j,H.le,.inr Ns,p,Ch,A,V⟩
          have E' : EarlierSourceGeometry (o) d j t δ := fun _ y => ih _ y (y.trans H)
          have W : MovingWindow (o) d p j t δ := ⟨Ch,A,H.le.trans (reach_le R),E',K'⟩
          exact W.geometry hreg U J Ns
      exact No ⟨a,w,pass_without_actual_move hreg U J Path A R E K⟩
    exact ⟨w,le_rfl,.inl rfl,a,M,A,K⟩
  obtain ⟨j,⟨G,W,p,Z,Q,K⟩,T⟩ := (@wellFounded_lt Ω _ _).has_min bad NE
  have E : EarlierSourceGeometry (o) d j t δ := by
    intro v H
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro N p F A
      have K' : MovingControls (o) d p v t δ := of_not_not fun V =>
        T v ⟨H.le.trans G,.inr N,p,F,A,V⟩ H
      have E' : EarlierSourceGeometry (o) d v t δ := fun _ L => ih _ L (L.trans H)
      have Y : MovingWindow (o) d p v t δ :=
        ⟨F,A,H.le.trans (G.trans (reach_le R)),E',K'⟩
      exact Y.geometry hreg U J N
  exact ⟨q,d,t,δ,p,j,h,J,U,Z,Q,G.trans (reach_le R),E,K⟩

omit U D in
theorem gap_requires_interior_or_actual_move (Gap : S < C) :
    ∃ q d t δ p j, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceGeometry (o) d j t δ ∧
      ((∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
        ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) ∨
       ((∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ) ∧
        ∃ n i x y, ActualMove (o) d p j t δ n i x y)) := by
  classical
  obtain ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,F⟩ := gap_requires_real_movement_or_row hreg Gap
  refine ⟨q,d,t,δ,p,j,L,J,U,M,P,B,E,?_⟩
  by_cases X : ∃ a < j, ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ
  · exact .inl (missing_row_has_first_interior_geometry hreg U B E X)
  have RS (a) (H : a < j) (N : ¬Step a) (Y : AnyMotion (o) d a) : SourceRow (o) d a t δ :=
    of_not_not fun F => X ⟨a,H,N,Y,F⟩
  right
  refine ⟨RS,?_⟩
  by_contra No
  exact F ⟨RS,fun {_ _ _ _} H => No ⟨_,_,_,_,H⟩⟩

variable {n i : ℕ} {x y : ℕ → Ω}
omit U D in
theorem ActualMove.parent_strict (H : ActualMove (o) d p j t δ n i x y) :
    p < x i :=
  H.parent.lt_of_ne fun E => H.move.ne
    (marked_finite H.row H.parentMarked.here H.index.le (E ▸ FiniteLayer.base _))

omit U D in
theorem ActualMove.nonstep_obstruction
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y) (N : ¬Step (x i)) :
    (∃ r, ReachablePivot d p (x i) r ∧ ¬InputGraphAnchors (o) d p r (x i) j) ∨
      ∃ r l, NewRemoteInputClass d p r l n i x y := by
  classical
  by_cases Bad : ∃ r, ReachablePivot d p (x i) r ∧ ¬InputGraphAnchors (o) d p r (x i) j
  · exact .inl Bad
  have Anch (r) (R : ReachablePivot d p (x i) r) : InputGraphAnchors (o) d p r (x i) j :=
    of_not_not (fun X => Bad ⟨r,R,X⟩)
  rcases reachable_bare_input_compares_or_new_remote_class hreg U A D B J Earlier Rows H.row H.bound
    H.index H.parent H.left N H.reach H.inside H.roof H.openRoof H.baseMarked H.parentMarked Anch with
    T|T
  · exact (T.elim H.move.ne H.noEscape).elim
  · exact .inr T

omit U D in
theorem ActualMove.high_internal
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (Rt : Reach j t)
    (D : ChainActive (o) d p) (H : ActualMove (o) d p j t δ n i x y) (High : t < x n) :
    y i < j :=
  high_motion_below_next_reach_is_internal hreg U A Rt H.row High H.bound H.index
    (U.limit.1.trans_le (D.low.trans H.parent))
    H.move H.inside H.left H.parentMarked.here

#print axioms gap_requires_interior_or_actual_move
#print axioms ActualMove.nonstep_obstruction
#print axioms ActualMove.high_internal
end LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
