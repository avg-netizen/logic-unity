import LogicUnity.TrackA.RawRank5
import LogicUnity.TrackA.MarkerValues

/-!
# LogicUnity.TrackA.BridgeArc

The application-side half of the translation of single-arc additive patterns of
resemblance (notes A-R36).

A single-arc pattern is `0 < a < e₁ < … < e_r ≤ top` with `e_j` additively indecomposable,
`top` a sum of them and of `a`, and one arc `a ≤₁ top`.  Its *shape* is the list of
exponents of `top` (`a ↦ 0`, `e_j ↦ j`).  The translation sends a list of exponents `es`
to the rows of a unit at an empty node whose limit forest consists of one marker per
exponent, the marker for `e` carrying `e` leaf children — followed by one leaf limit row
when the ordinal of the list is not a limit.

* `op_markersOf` — the operator of these markers is `DD (shapeOrd es)`.
* `bridge_limit` — if `shapeOrd es` is a limit, the literal rows have Qi's rank
  `φ(shapeOrd es, 0)`.
* `bridge_succ` — otherwise the rows with the extra limit row have rank
  `φ(1 + shapeOrd es, 0)`.
* `bridge_append_pos`, `bridge_append_zero`, `bridge_nil` — the three cases by the last
  exponent.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal Order U4

/-- `n` leaf children. -/
def leavesK : ℕ → U4
  | 0 => .nil
  | n + 1 => .child (leavesK n) .nil

theorem t4_leavesK : ∀ n : ℕ, t4 (leavesK n) = (n : Ordinal.{0})
  | 0 => by simp [leavesK, t4, val4]
  | n + 1 => by
    show t4 (leavesK n) + ω ^ (0 : Ordinal.{0}) = _
    rw [t4_leavesK n, opow_zero, Nat.cast_succ]

theorem kids_leavesK : ∀ n : ℕ, Kids (leavesK n)
  | 0 => .nil
  | n + 1 => .child (kids_leavesK n) .nil

/-- Markers with the exponents `es`, in order, after the limit forest `l`. -/
def markersOf : List ℕ → U4 → U4
  | [], l => l
  | e :: es, l => markersOf es (.tr l (leavesK e))

/-- The ordinal `ω^e₁ + ω^e₂ + …` of a list of exponents. -/
noncomputable def shapeOrd : List ℕ → Ordinal.{0}
  | [] => 0
  | e :: es => ω ^ (e : Ordinal.{0}) + shapeOrd es

theorem op_markersOf : ∀ (es : List ℕ) (l : U4),
    op4 (markersOf es l) = MH (op4 l) (shapeOrd es)
  | [], l => by rw [markersOf, shapeOrd, MH_zero]
  | e :: es, l => by
    rw [markersOf, op_markersOf es, shapeOrd, ← MH_add (lt_op4 l)]
    show MH (MH (op4 l) (ω ^ t4 (leavesK e))) _ = _
    rw [t4_leavesK]

theorem wfF_markersOf : ∀ (es : List ℕ) {l : U4}, WfF l → WfF (markersOf es l)
  | [], _, h => h
  | e :: es, _, h => wfF_markersOf es (.tr h (kids_leavesK e))

theorem shapeOrd_append (es : List ℕ) (e : ℕ) :
    shapeOrd (es ++ [e]) = shapeOrd es + ω ^ (e : Ordinal.{0}) := by
  induction es with
  | nil => simp [shapeOrd]
  | cons x xs ih => rw [List.cons_append, shapeOrd, ih, shapeOrd, add_assoc]

/-- The unit whose limit forest is the markers of `es`. -/
def arcTerm (es : List ℕ) : U4 := .unit .nil (markersOf es .nil)

/-- The same followed by one leaf limit row. -/
def arcTermSucc (es : List ℕ) : U4 := .unit .nil (.child (markersOf es .nil) .nil)

theorem top_place4 {x : U4} (h : Wf x) : Top4 (place4 x) :=
  .child .nil (.child .nil h)

theorem t4_arcTerm (es : List ℕ) : t4 (arcTerm es) = DD (shapeOrd es) 0 := by
  show op4 (markersOf es .nil) (t4 nil) = _
  rw [op_markersOf]
  show MH (fun t : Ordinal.{0} => t + ω ^ t) (shapeOrd es) 0 = _
  rw [MH_start]

theorem t4_arcTermSucc (es : List ℕ) : t4 (arcTermSucc es) = Hier (DD (shapeOrd es)) 1 0 := by
  show Hier (op4 (markersOf es .nil)) (ω ^ (0 : Ordinal.{0})) 0 = _
  rw [op_markersOf, opow_zero]
  show Hier (MH (fun t : Ordinal.{0} => t + ω ^ t) (shapeOrd es)) 1 0 = _
  rw [MH_start]

/-- **Limit shapes.**  The literal rows of the unit with markers `es` have rank
`φ(shapeOrd es, 0)`. -/
theorem bridge_limit (es : List ℕ) (h : IsSuccLimit (shapeOrd es)) :
    HasRankRaw (pat4 (place4 (arcTerm es))) (veblen (shapeOrd es) 0) := by
  rw [raw_rank4 (top_place4 (x := arcTerm es) (.unit .nil (wfF_markersOf es .nil))), t4_place4,
    t4_arcTerm,
    DD_limit_zero h, eps_of_veblen (pos_iff_ne_zero.2 h.ne_bot),
    eps_of_veblen (pos_iff_ne_zero.2 h.ne_bot)]

/-- **Other shapes.**  With one more leaf limit row the rank is `φ(1 + shapeOrd es, 0)`. -/
theorem bridge_succ (es : List ℕ) (h : ¬ IsSuccLimit (shapeOrd es)) :
    HasRankRaw (pat4 (place4 (arcTermSucc es))) (veblen (1 + shapeOrd es) 0) := by
  have hpos : (0 : Ordinal.{0}) < 1 + shapeOrd es :=
    lt_of_lt_of_le zero_lt_one le_self_add
  rw [raw_rank4 (top_place4 (x := arcTermSucc es) (.unit .nil (.root (wfF_markersOf es .nil) .nil))),
    t4_place4,
    t4_arcTermSucc, Hier_DD_one_zero h, eps_of_veblen hpos, eps_of_veblen hpos]

/-- Last exponent positive: rank `φ(ξ, 0)`, `ξ` the ordinal of the list. -/
theorem bridge_append_pos (es : List ℕ) (e : ℕ) :
    HasRankRaw (pat4 (place4 (arcTerm (es ++ [e + 1]))))
      (veblen (shapeOrd (es ++ [e + 1])) 0) := by
  apply bridge_limit
  rw [shapeOrd_append]
  apply isSuccLimit_add
  apply isSuccLimit_opow_left isSuccLimit_omega0
  exact_mod_cast Nat.succ_ne_zero e

/-- Last exponent zero: rank `φ(1 + ξ, 0)`. -/
theorem bridge_append_zero (es : List ℕ) :
    HasRankRaw (pat4 (place4 (arcTermSucc (es ++ [0]))))
      (veblen (1 + shapeOrd (es ++ [0])) 0) := by
  apply bridge_succ
  rw [shapeOrd_append, Nat.cast_zero, opow_zero]
  exact fun h => absurd (h.add_one_lt (lt_add_one _)) (lt_irrefl _)

/-- No marker: rank `φ(1, 0) = ε₀`. -/
theorem bridge_nil : HasRankRaw (pat4 (place4 (arcTermSucc []))) (veblen 1 0) := by
  have := bridge_succ [] (fun h => h.ne_bot rfl)
  rwa [shapeOrd, add_zero] at this

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.bridge_limit
#print axioms LogicUnity.TrackA.Raw.bridge_succ
#print axioms LogicUnity.TrackA.Raw.bridge_append_pos
#print axioms LogicUnity.TrackA.Raw.bridge_append_zero
#print axioms LogicUnity.TrackA.Raw.bridge_nil
