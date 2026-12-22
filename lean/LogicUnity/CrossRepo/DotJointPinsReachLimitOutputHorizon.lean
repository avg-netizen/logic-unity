import LogicUnity.CrossRepo.DotJointPinsReachLimitParentHorizonTest
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighParentCopy

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOutputHorizon
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitParentHorizonTest DotJointPinsReachLimitMovingWindow
open DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitHighLanding
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlainRows DotJointPinsReachLimitPivot
open DotJointPinsReachLimitLocalOriginCap
open DotJointPinsReachLimitStopFrontier DotJointPinsReachLimitAncestorTail
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j m r l : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
theorem actual_move_marks_every_active_source_reaching_output
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y) {v : Ω} (V : v ≤ x i)
    (M : AnyMotion (o) d v) (R : Reach v (y i)) : SourceMark d v n x y := by
  have VJ := V.trans_lt H.left
  have S := no_step_of_reach R (V.trans_lt H.move)
  rcases Rows _ VJ S M H.row H.bound H.index (reach_le R) H.inside R H.baseMarked with
    ⟨Mk,_⟩|Esc
  · exact Mk
  obtain ⟨a,L,P,N⟩ := Esc.unmarked
  exact (H.noEscape ⟨Esc.step,Esc.active,a,L.trans VJ.le,P,N⟩).elim

include hreg in
/-- Exactness at the original parent is enough to keep the
whole horizon of any active earlier source reaching the
actual output. The proof descends only through its real
proper origins, not through all intermediate pivots. -/
theorem exact_parent_protects_reached_horizons
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y) :
    ∀ v, p < v → v ≤ x i → Reach v (y i) → AnyMotion (o) d v →
      ∀ l, IsGreatest {z | Reach v z} l → ParentTest d p n x y (fun f => l ≤ f l) := by
  classical
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro PV VX R M l Top
    have Vj := VX.trans_lt H.left
    have Vl := (VX.trans_lt H.move).trans_le (Top.2 R)
    obtain ⟨roof,_,CJ,Room⟩ := A.room PV Vj
    have Lj := (Room _ PV le_rfl _ Top.1).trans_lt CJ
    by_cases Shared : ∃ z, p < z ∧ z < v ∧ Compatible d z v ∧ IsGreatest {w | Reach z w} l
    · obtain ⟨z,PZ,ZV,C,T⟩ := Shared
      have Dz := D.low.trans_lt PZ
      have Mz := (ChainActive.before hreg (.inr M) C.reach Dz.le).resolve_left Dz.ne'
      exact ih _ ZV PZ (ZV.le.trans VX) (reach_trans C.reach R) Mz _ T
    have NC : ¬ReachCofinal v v := by
      intro Q
      have Room' (z) (Dz : d < z) (ZV : z ≤ v) (w) (W : Reach z w) :=
        U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans Dz).le
          (ZV.trans (Vj.le.trans B))) W)
      obtain ⟨cut,_,CV,Tail⟩ := final_top_class hreg Top Room' M.choose_spec.1
      obtain ⟨z,L,ZV,Rz,_,Inh⟩ := compatible_child_cofinal hreg U (Vj.le.trans B) M Q _ (max_lt PV CV)
      exact Shared ⟨z,(le_max_left _ _).trans_lt L,ZV,⟨ZV.le,Rz,Inh⟩,
        Tail _ ((le_max_right _ _).trans_lt L) Rz⟩
    have Cap : ParentTest d p n x y (fun f => f d ≤ p ∧ f p ≤ p) := by
      let F : Finset Ω := {d,p}
      refine ⟨F,?_,?_⟩
      · intro z m
        simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with rfl|rfl
        exacts [(D.low.trans_lt PV).trans (Vj.trans_le H.roof),PV.trans (Vj.trans_le H.roof)]
      intro G f Resp Pos I Eq
      refine ⟨?_,Eq.le⟩
      rcases D.low.eq_or_lt with E|E
      · exact ((congrArg f E).trans Eq).le
      exact ((Pos.mono _ (I (by simp [F])) _ (I (by simp [F])) E).trans_eq Eq).le
    have Root (z) (C : Compatible d z v) (Z : AnyMotion (o) d z) : LocalMarker d z n x y :=
      ordinary_mark_implies_local (actual_move_marks_every_active_source_reaching_output hreg Rows H
        (C.le.trans VX) Z (reach_trans C.reach R)).here
    exact parent_exact_first_class_horizon hreg U H.row H.roof PV Vj PV M NC Top Vl Lj (Lj.le.trans B)
      (fun _ P L _ R => (Room _ P L _ R).trans_lt CJ)
      (fun a Pa P T => Shared ⟨a,Pa,P.lt,Compatible.origin hreg P,T⟩)
      Rows Root (fun _ L _ => L) Cap
      (fun a Pa P L T => ih _ P.lt Pa (P.lt.le.trans VX) (reach_trans P.reach R)
        (P.above hreg M) _ T)

include hreg in
theorem exact_parent_protects_landing_source
    (U : QuietObstruction q d t δ) (A : ReachParent p j)
    (D : ChainActive (o) d p) (B : j ≤ t)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y)
    (PM : p ≤ m) (M : ChainActive (o) d m) (MX : m ≤ x i)
    (XR : x i < r) (Mr : ReachParent m r) (RY : Reach r (y i)) :
    ParentTest d p n x y (fun f => f m = m) := by
  classical
  rcases PM.eq_or_lt with E|PM
  · subst m
    exact ⟨∅,by simp,fun {_ _} _ _ _ Eq => Eq⟩
  have Mm := M.resolve_left (D.low.trans_lt PM).ne'
  have Mj := MX.trans_lt H.left
  have YM := reach_trans Mr.reach RY
  obtain ⟨roof,_,CJ,Room⟩ := A.room PM Mj
  obtain ⟨l,Top⟩ := bounded_reach_top (fun w R => ((Room _ PM le_rfl _ R).trans_lt CJ).le)
  have Lj := (Room _ PM le_rfl _ Top.1).trans_lt CJ
  have Ly := Top.2 YM
  have Mark := (actual_move_marks_every_active_source_reaching_output hreg Rows H MX Mm YM).here
  obtain ⟨F,FL,FT⟩ := (exact_parent_protects_reached_horizons hreg U A D B Rows H
    _ PM MX YM Mm _ Top).and (ParentTest.of_local (p:=p) (ordinary_mark_implies_local Mark))
  let G := {m,l,y i} ∪ F
  refine ⟨G,?_,?_⟩
  · intro z a
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at a
    rcases a with (rfl|rfl|rfl)|a
    exacts [Mj.trans_le H.roof,Lj.trans_le H.roof,H.row.shape.right _ _ H.index le_rfl,FL _ a]
  intro S f Resp Pos I Eq
  have ⟨Hl,Hm⟩ := FT Resp Pos (Finset.subset_union_right.trans I) Eq
  have Xm := (Pos.mono _ (I (by simp [G])) _ (I (by simp [G]))
    (MX.trans_lt H.move)).trans_eq (Resp.pin _ H.index.le (I (by simp [G])))
  have Rl : Reach (f m) (f l) := Pos.keep _ _ _ (show Reach m l from Top.1)
    (fun _ _ => ⟨I (by simp [G]),I (by simp [G])⟩)
  have Rr := Rl.lower (Xm.trans XR).le ((reach_le RY).trans (Ly.trans Hl))
  exact (le_of_not_gt (fun L => Mr.gap _ L (Xm.trans XR) Rr)).antisymm Hm

#print axioms exact_parent_protects_reached_horizons
#print axioms exact_parent_protects_landing_source
end LogicUnity.CrossRepo.DotJointPinsReachLimitOutputHorizon
