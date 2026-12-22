import LogicUnity.CrossRepo.DotJointPinsReachLimitFirstReachableRemote
import LogicUnity.CrossRepo.DotJointPinsReachLimitAdaptiveCover

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitInputGraphCover
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
open DotJointPinsReachLimitReachablePivot DotJointPinsReachLimitAdaptiveCover
open DotJointPinsReachLimitLocalOriginCap DotJointPinsReachLimitFirstReachableRemote
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b d p q r t δ j v x₀ : Ω} {n i : ℕ} {x y : ℕ → Ω}

structure InputGraphAnchors (z d p r x j : Ω) : Prop where
  active : ∀ ⦃v l⦄, r < v → Reach v x → AnyMotion z d v → ¬ReachCofinal v v →
      IsGreatest {z | Reach v z} l → AnchoredBefore d r l j
  inactive : ∀ ⦃u v l⦄, p ≤ u → ChainActive z d u → ReachParent u v →
      r ≤ v → Reach v x → ¬AnyMotion z d v → ¬Step v →
      IsGreatest {z | Reach v z} l → AnchoredBefore d r l j

include hreg in
theorem split_actual_input
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (P : p ≤ v) (V : v < j) :
    ChainActive (o) d v ∨ ∃ u b, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u b ∧
      Reach b v ∧ ¬AnyMotion (o) d b := by
  have R := A.reach.lower P V.le
  rcases P.eq_or_lt with rfl|g
  · exact Or.inl D
  by_cases N : AnyMotion (o) d v
  · exact Or.inl (Or.inr N)
  have h := D.low
  have L := (U.limit.reach hreg U.lt.le).2.lower (h.trans g.le) (V.le.trans B)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => N
    (e ▸ M.moves ((h.trans_lt g).trans_eq e.symm))
  obtain ⟨b,B,F,T⟩ := first_reaching X
  have V : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  exact Or.inr ⟨u,b,Y,V,⟨B,M.reaches.lower B.le (reach_le T),F⟩,T,
    fun Q => B.not_ge (M.greatest _ T Q)⟩

include hreg in
/-- A non-step actual input needs anchors only along the
portion of the earlier graph that reaches that very input. -/
theorem reachable_input_cover
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
    (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (X : x₀ < j) (N : ¬Step x₀) (P : ReachablePivot d p x₀ r)
    (Anch : InputGraphAnchors (o) d p r x₀ j) :
    AdaptiveCover (o) d r x₀ j t δ := by
  rcases P.high.eq_or_lt with Eq|Rx
  · subst r
    exact .inl (ChainCover.self ⟨_,X,AnchorTest.base _ _⟩ X)
  have PX := P.low.trans_lt Rx
  obtain ⟨cap,_,CJ,Room⟩ := A.room PX X
  rcases split_actual_input hreg U A D B PX.le X with M|⟨u,b,PU,Mu,A',Rb,Nb⟩
  · have Act : AnyMotion (o) d x₀ := M.resolve_left (fun E => (D.low.trans_lt PX).ne E.symm)
    obtain ⟨l,Top⟩ := bounded_reach_top (fun w R => ((Room _ PX le_rfl _ R).trans_lt CJ).le)
    have H : AnchoredBefore d r l j := by
      by_cases Q : ReachCofinal x₀ x₀
      · obtain ⟨cut,_,CX,Tail⟩ := final_top_class hreg Top (fun v dv A w R =>
          U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans dv).le
            (A.trans (X.le.trans B))) R)) Act.choose_spec.1
        obtain ⟨v,L,V,Rv,NC,I⟩ :=
          compatible_child_cofinal hreg U (X.le.trans B) Act Q _ (max_lt CX Rx)
        have RV := (le_max_right _ _).trans_lt L
        have DV := D.low.trans_lt (P.low.trans_lt RV)
        have Mv := (ChainActive.before hreg (.inr Act) Rv DV.le).resolve_left DV.ne'
        exact Anch.active RV Rv Mv NC (Tail _ ((le_max_left _ _).trans_lt L) Rv)
      exact Anch.active Rx (reach_refl _) Act Q Top
    exact .inr ⟨x₀,l,FiniteLayer.base _,reach_le Top.1,(Room _ PX le_rfl _ Top.1).trans_lt CJ,
      Top.1,H,Rows _ X N Act⟩
  have BR := reach_le Rb
  have Bj := BR.trans_lt X
  have S : ¬Step b := BR.eq_or_lt.elim (fun E => E.symm ▸ N) (no_step_of_reach Rb)
  obtain ⟨l,T⟩ := Earlier _ Bj S _ Mu A'
  have rB : r ≤ b := by
    apply le_of_not_gt
    intro H
    have Mr : ChainActive (o) d r := by
      rcases P.site with rfl|⟨c,PC,Q⟩
      · exact D
      exact .inr (Q.active hreg (Q.start hreg D PC P.low))
    have Db := Mu.low.trans_lt A'.lt
    exact Nb ((ChainActive.before hreg Mr (Rb.lower H.le Rx.le) Db.le).resolve_left Db.ne')
  have Lj : l < j := lt_of_not_ge fun L =>
    A.gap _ (PU.trans_lt A'.lt) Bj ((show Reach b l from T.top.1).lower Bj.le L)
  have H := Anch.inactive PU Mu A' rB Rb Nb S T.top
  refine .inl ⟨l,T.top.2 Rb,Lj,H,?_⟩
  intro n x y i e V s L Y R
  have Db := Mu.low.trans_lt A'.lt
  exact (T.row.ordinary hreg Nb Db).quiet hreg U J Db Nb T.top (Lj.trans_le B)
    e V s (BR.trans L) Y R

include hreg in
/-- For a non-step input, reachable-graph anchors leave only
the first new remote class as a genuine marker obstruction.
The exterior remote case disappears. -/
theorem reachable_input_compares_or_new_remote_class
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
    (Earlier : EarlierSourceTests (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (Px : p ≤ x i) (X : x i < j)
    (N : ¬Step (x i)) (R : Reach p (y i)) (Y : y i ≤ t)
    (H : j ≤ y n) (Open : j < y n ∨ ¬Step j)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Mark : SourceMark d p n x y)
    (Anch : ∀ r, ReachablePivot d p (x i) r → InputGraphAnchors (o) d p r (x i) j) :
    (x i = y i ∨ SourceEscape (o) d j n x y i) ∨
      ∃ r l, NewRemoteInputClass d p r l n i x y := by
  classical
  by_cases Escape : SourceEscape (o) d j n x y i
  · exact .inl (.inr Escape)
  have Rpx := R.lower Px (e.shape.le _ s.le)
  obtain ⟨r,P⟩ := exists_reachable_pivot hreg U Earlier B X D Rpx
  by_cases Mk : LocalMarker d r n x y
  · have Cover := reachable_input_cover hreg U A D B J Earlier Rows X N P (Anch _ P)
    have Stop := stops_at_every_earlier_output hreg U A D B Earlier Rows Px X H Open
    exact .inl (Cover.fixed_or_escape hreg U e V H s (Stop.raise_target P.low)
      (D.low.trans P.low) P.high X B Y Md Mk)
  have Strict := P.low.lt_of_ne (fun E => Mk (E ▸ ordinary_mark_implies_local Mark.here))
  have A' := P.site.resolve_left Strict.ne'
  exact .inr (first_remote_reaching_input_is_new_class hreg U A D B Earlier Rows e V s X R Y H Open
    Md Mark Escape ⟨r,Strict,P.reaches,A',Mk⟩)

#print axioms reachable_input_cover
#print axioms reachable_input_compares_or_new_remote_class
end LogicUnity.CrossRepo.DotJointPinsReachLimitInputGraphCover
