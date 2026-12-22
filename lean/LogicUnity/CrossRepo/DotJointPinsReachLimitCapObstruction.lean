import LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInputGraphCover

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCapObstruction
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitMovingWindow DotJointPinsReachLimitGeometryWindow
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitAdaptiveCover DotJointPinsReachLimitHorizonCover
open DotJointPinsReachLimitInputGraphCover DotJointPinsReachLimitPlan DotJointPinsReachLimitPivot
open DotJointPinsReachLimitNonstepStopRepair DotJointPinsReachLimitLocalOriginCap
open DotJointPinsReachLimitHeight DotJointPinsReachLimitCoreReduction
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {z a b d p q t δ j v x₀ l : Ω} {n i : ℕ} {x y : ℕ → Ω}

/-- One genuine geometric horizon, selected without presuming
either an anchor at that horizon or any remote marker. -/
structure ActualCap (z d p v j t δ l : Ω) : Prop where
  long : v ≤ l
  room : l < j
  geometry :
    (AnyMotion z d v ∧ IsGreatest {a | Reach v a} l ∧ SourceRow z d v t δ) ∨
    ∃ a b, p ≤ a ∧ ChainActive z d a ∧ Reach b v ∧ ¬AnyMotion z d b ∧
      SourceGeometry z d a b t δ l

include hreg in
theorem exists_actual_cap
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (P : p < v) (V : v < j) (N : ¬Step v) :
    ∃ l, ActualCap (o) d p v j t δ l := by
  obtain ⟨cap,_,CJ,Room⟩ := A.room P V
  rcases split_actual_input hreg U A D B P.le V with M|⟨a,b,PA,Ma,Ab,Rb,Nb⟩
  · have Mv := M.resolve_left (D.low.trans_lt P).ne'
    obtain ⟨l,Top⟩ := bounded_reach_top (fun w R => ((Room _ P le_rfl _ R).trans_lt CJ).le)
    exact ⟨l,reach_le Top.1,(Room _ P le_rfl _ Top.1).trans_lt CJ,.inl ⟨Mv,Top,Rows _ V N Mv⟩⟩
  have BV := reach_le Rb
  have Bj := BV.trans_lt V
  have BN : ¬Step b := BV.eq_or_lt.elim (fun E => E.symm ▸ N) (no_step_of_reach Rb)
  obtain ⟨l,T⟩ := Earlier _ Bj BN _ Ma Ab
  have Lj : l < j := lt_of_not_ge fun L => A.gap _ (PA.trans_lt Ab.lt) Bj ((show Reach b l from T.top.1).lower Bj.le L)
  exact ⟨l,T.top.2 Rb,Lj,.inr ⟨a,b,PA,Ma,Rb,Nb,T⟩⟩

include hreg in
theorem ActualCap.cover
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (B : j ≤ t)
    (T : ActualCap (o) d p v j t δ l) (Anc : AnchoredBefore d p l j) :
    AdaptiveCover (o) d p v j t δ := by
  rcases T.geometry with ⟨_,Top,Row⟩|⟨a,b,_,Ma,Rb,Nb,G⟩
  · exact .inr ⟨v,l,FiniteLayer.base _,T.long,T.room,Top.1,Anc,Row⟩
  refine .inl ⟨l,T.long,T.room,Anc,?_⟩
  intro n x y i e V s L Y R
  have Db := Ma.low.trans_lt G.parent.lt
  exact (G.row.ordinary hreg Nb Db).quiet hreg U J Db Nb G.top (T.room.trans_le B)
    e V s ((reach_le Rb).trans L) Y R

include hreg in
/-- A failing cover traces back through only the finite
successor layer containing the actual input. Its nonstep
base has a real geometric horizon, not an abstract test. -/
theorem unfixed_cover_has_unanchored_finite_base
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (P : p ≤ x₀) (X : x₀ < j) (No : ¬AdaptiveCover (o) d p x₀ j t δ) :
    ∃ v l, p < v ∧ ¬Step v ∧ FiniteLayer v x₀ ∧
      ActualCap (o) d p v j t δ l ∧ ¬AnchoredBefore d p l j := by
  classical
  revert P X No
  induction x₀ using WellFoundedLT.induction with
  | ind x₀ ih =>
    intro P X No
    have PX : p < x₀ := P.lt_of_ne fun E => by
      subst x₀
      exact No (.inl (ChainCover.self ⟨p,X,AnchorTest.base _ _⟩ X))
    by_cases N : Step x₀
    · obtain ⟨u,K⟩ := N
      have PU := K.le_of_lt PX
      obtain ⟨v,l,Pv,Nv,L,Cap,Fail⟩ := ih _ K.lt PU (K.lt.trans X)
        (fun Cov => No (Cov.next K X PU))
      exact ⟨v,l,Pv,Nv,L.next K,Cap,Fail⟩
    obtain ⟨l,T⟩ := exists_actual_cap hreg U A D B Earlier Rows PX X N
    exact ⟨x₀,l,PX,N,FiniteLayer.base _,T,fun Anc => No (T.cover hreg U J B Anc)⟩

include hreg in
/-- Genuine disagreement implies a specific unanchored horizon
in the finite layer of the moving input. It is unnecessary
to prove that any later remote pivot is marked. -/
theorem actual_move_has_unanchored_finite_base
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t) (J : LeastObstructionBound δ)
    (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y) :
    ∃ v l, p < v ∧ ¬Step v ∧ FiniteLayer v (x i) ∧
      ActualCap (o) d p v j t δ l ∧ ¬AnchoredBefore d p l j := by
  exact unfixed_cover_has_unanchored_finite_base hreg U A D B J Earlier Rows H.parent H.left fun Cov =>
    let Stop := geometry_stops_at_every_earlier_output hreg U A D B Earlier Rows H.parent H.left H.roof H.openRoof
    (Cov.fixed_or_escape hreg U H.row H.bound H.roof H.index Stop D.low H.parent H.left B H.inside
      H.baseMarked (ordinary_mark_implies_local H.parentMarked.here)).elim H.move.ne H.noEscape

#print axioms exists_actual_cap
#print axioms actual_move_has_unanchored_finite_base
end LogicUnity.CrossRepo.DotJointPinsReachLimitCapObstruction
