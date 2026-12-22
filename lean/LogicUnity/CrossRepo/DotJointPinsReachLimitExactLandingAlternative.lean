import LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitExactLandingAlternative
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitMovingWindow DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitNormalizeStop
open DotJointPinsReachLimitLandingPrefixRepair
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j k : Ω} {n i : ℕ} {x y : ℕ → Ω}

include hreg in
/-- No high-roof assumption is needed for exactness at an
active parent unless the actual input is reached by a
strictly later active source. Every raised parent image is
itself such a source once the lower copy is normalized. -/
theorem actual_move_exact_parent_or_later_active_input
    (U : QuietObstruction q d t δ) (A : ReachParent p j) (B : j ≤ t)
    (M : AnyMotion (o) d p) (Earlier : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (H : ActualMove (o) d p j t δ n i x y) :
    ExactSupport d p n x y ∨ ∃ a, p < a ∧ Reach a (x i) ∧ AnyMotion (o) d a := by
  classical
  by_cases Exist : ∃ a, p < a ∧ Reach a (x i) ∧ AnyMotion (o) d a
  · exact Or.inr Exist
  left
  intro F FL
  obtain ⟨k,Move⟩ := M
  let M' : AnyMotion (o) d p := ⟨k,Move⟩
  let D : ChainActive (o) d p := .inr M'
  have K := U.immediate hreg Move
  have KX : k < x i := by
    apply lt_of_not_ge
    intro X
    have Layer := ((FiniteLayer.base p).next K).lower H.parent X
    exact H.move.ne (marked_finite H.row H.parentMarked.here H.index.le Layer)
  obtain ⟨W,WL,WT⟩ := H.parentMarked.here
  obtain ⟨T,TL,TT⟩ := geometry_stops_at_every_earlier_output hreg U A D B Earlier Rows
    H.parent H.left H.roof H.openRoof
  let F₀ : Finset Ω := {o,d,p,k,y i}
  let G : Finset Ω := F₀ ∪ (W ∪ (T ∪ F))
  have Roof := H.row.shape.right _ _ H.index le_rfl
  have F₀L (z) (m : z ∈ F₀) : z ≤ y i := by
    simp only [F₀,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [botElem_le hreg _,D.low.trans (H.parent.trans H.move.le),H.parent.trans H.move.le,
      KX.le.trans H.move.le,le_rfl]
  obtain ⟨f,R,Pos,FD⟩ := U.local_respond H.row H.bound H.index
    (D.low.trans (H.parent.trans H.move.le)) H.inside H.baseMarked G (by
      intro z m
      simp only [G,Finset.mem_union] at m
      rcases m with m|m|m|m
      exacts [(F₀L _ m).trans_lt Roof,WL _ m,TL _ m,FL _ m])
  have Sub : F₀ ⊆ G := Finset.subset_union_left
  have o0 : o ∈ F₀ := by simp [F₀]
  have d0 : d ∈ F₀ := by simp [F₀]
  have p0 : p ∈ F₀ := by simp [F₀]
  have k0 : k ∈ F₀ := by simp [F₀]
  have y0 : y i ∈ F₀ := by simp [F₀]
  have Fy := R.pin _ H.index.le (Sub y0)
  have Pos₀ := Pos.restrict Sub
  have FdX : Reach (f d) (x i) := Fy ▸ Pos.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (D.low.trans (H.parent.trans H.move.le)) H.inside)
    (fun _ _ => ⟨Sub d0,Sub y0⟩)
  have Stop := TT (fun _ m => by simp [G,m]) Pos FdX
  have RD := FdX.lower Stop H.parent
  have FpX : Reach (f p) (x i) := Fy ▸ Pos.keep _ _ _ H.reach (fun _ _ => ⟨Sub p0,Sub y0⟩)
  have Fp := WT _ _ R (fun _ m => by simp [G,m])
  have Eq : f p = p := by
    rcases Fp.eq_or_lt with E|E
    · exact E.symm
    have FL' (z) (m : z ∈ F₀) : f z ≤ y i := by
      rcases (F₀L _ m).eq_or_lt with L|L
      · exact L.symm ▸ (Fy.trans_le H.move.le)
      exact ((Pos₀.mono _ m _ y0 L).trans_eq Fy).le.trans H.move.le
    obtain ⟨g,Norm,Gd,Eq⟩ : ∃ g, PosCopy (x n) d F₀ g ∧ g d = d ∧
        (∀ z, d < z → g z = f z) := by
      rcases FD.eq_or_lt with T|T
      · exact ⟨f,Pos₀,T.symm,fun _ _ => rfl⟩
      have M'' := (ChainActive.before hreg D RD T.le).resolve_left T.ne'
      have Dj := Stop.trans_lt A.lt
      have DR := reach_trans RD A.reach
      have Row := Rows _ Dj (no_step_of_reach DR Dj) M''
      exact ⟨restoreThrough d f,normalize_stop_base hreg U
        ((U.limit.reach hreg U.lt.le).2.lower (D.low.trans (H.parent.trans H.move.le)) H.inside)
        H.inside Pos₀ o0 d0 F₀L FL' M'' Row,if_pos le_rfl,fun _ L => if_neg L.not_ge⟩
    have Go := Norm.fix _ o0 Move.lo
    have GP := Eq _ Move.1
    have DK := Move.1.trans K.lt
    have GK := Eq _ DK
    have Row := Norm.keep _ _ _ Move.2 (by
      intro a h
      interval_cases a
      exacts [⟨o0,o0⟩,⟨d0,p0⟩,⟨k0,k0⟩])
    have Row' : JointPins.E 2 (triple (o) d (f k)) (triple (o) (f p) (f k)) :=
      Row.congr (fun a h => by interval_cases a <;> first | exact Go | exact Gd | exact GK)
        (fun a h => by interval_cases a <;> first | exact Go | exact GP | exact GK)
    exact (Exist ⟨_,E,FpX,_,Move.1.trans E,Row'⟩).elim
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have P := Pos.restrict I
  exact ⟨f,⟨P.mono,fun _ m => R.fix _ (I m),fun _ L m => R.pin _ L (I m),P.bound,P.keep⟩,P,FD,Eq⟩

#print axioms actual_move_exact_parent_or_later_active_input
end LogicUnity.CrossRepo.DotJointPinsReachLimitExactLandingAlternative
