import LogicUnity.CrossRepo.JointPinsClosureClearPassage

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRows
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d j q t δ v : Ω} {n i : ℕ} {x y : ℕ → Ω}

structure OriginalEscape (d b : Ω) (n : ℕ) (x y : ℕ → Ω) (i : ℕ) : Prop where
  step : y i ⋖ y n
  pin : PinnedFrom d b (y i)
  bare : ¬Marked (Response n x y E E) (y n) b b

theorem earlier_child_on_spine (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) (G : b < v) (V : v < j) (R : Reach v j) :
    ∃ p l, b ≤ p ∧ SourceChild (o) d p v t δ l := by
  obtain ⟨P,M,N⟩ := D.between hreg G V R
  obtain ⟨p,H,A⟩ := reach_parent_of_gap hreg P.reach G N
  have L := ChainActive.before hreg (.inr M) A.reach (P.low.le.trans H)
  obtain ⟨l,C⟩ := D.earlier.nodes hreg U J B _ V (no_step_of_reach R V) _ L A
  exact ⟨p,l,H,C⟩

theorem exact_escape_origin (D : PinnedLimit (o) d b j)
    (V : v < j) (R : Reach j (y i)) (X : SourceEscape (o) d v n x y i) :
    OriginalEscape d b n x y i := by
  obtain ⟨a,g,P,H⟩ := X.unmarked
  have L := P.trim hreg (g.trans_lt V) R
  obtain rfl := D.earlier.unique hreg le_rfl D.active D.pin L
  exact ⟨X.step,P,H⟩

theorem pinned_limit_lower_agreement (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) :
    (∀ m ≤ n, x m < j → x m = y m) ∨ OriginalEscape d b n x y i := by
  by_cases H : OriginalEscape d b n x y i
  · exact .inr H
  refine .inl (fun m h L => ?_)
  obtain ⟨v,G,W,T⟩ := D.cofinal _ (max_lt D.pin.lt L)
  obtain ⟨_,_,_,C⟩ := earlier_child_on_spine hreg D U J ((reach_le R).trans B)
    ((le_max_left _ _).trans_lt G) W T
  obtain ⟨_,A⟩ := (C.row e V s (W.le.trans (reach_le R)) B (reach_trans T R) M).resolve_right
    (fun X => H (exact_escape_origin hreg D W R X))
  exact A m h ((le_max_right _ _).trans G.le)

theorem pinned_limit_marked_floor (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (N : Marked (Response n x y E E) (y n) b b ∨ ¬y i ⋖ y n) :
    j ≤ x i ∧ ∀ m ≤ n, x m < j → x m = y m := by
  have A := (pinned_limit_lower_agreement hreg D U J e V s R B M).resolve_right
    (fun H => N.elim H.bare (fun B => B H.step))
  exact ⟨le_of_not_gt fun h => h.not_ge ((reach_le R).trans_eq (A _ s.le h).symm),A⟩

/-- Only the original origin can generate a short escape. In particular
any roof strictly above the successor of its input fixes every coordinate
strictly below the full limit, at arbitrary width. -/
theorem pinned_limit_long_roof (D : PinnedLimit (o) d b j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (e : E n x y) (V : y n < δ) (s : i < n) (R : Reach j (y i)) (B : y i ≤ t)
    (K : ∃ k, y i < k ∧ k < y n) :
    j ≤ x i ∧ ∀ m ≤ n, x m < j → x m = y m := by
  have M : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have X := QuietObstruction.exceptional hreg U e V s
      (D.pin.low.le.trans (D.pin.lt.le.trans (reach_le R))) B M
    obtain ⟨_,p,l⟩ := K
    exact (U.immediate hreg X.motion).2 p l
  exact pinned_limit_marked_floor hreg D U J e V s R B M
    (.inr (fun H => K.elim (fun _ h => H.2 h.1 h.2)))

#print axioms earlier_child_on_spine
#print axioms exact_escape_origin
#print axioms pinned_limit_lower_agreement
#print axioms pinned_limit_long_roof

end LogicUnity.CrossRepo.DotJointPinsReachLimitRows

