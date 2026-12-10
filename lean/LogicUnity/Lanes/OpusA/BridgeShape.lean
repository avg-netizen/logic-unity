import LogicUnity.Lanes.OpusA.ReachShape
import LogicUnity.Lanes.OpusA.BridgeReflect

/-!
# LogicUnity.Lanes.OpusA.BridgeShape

The single-arc translation of notes A-R36 with **both** sides as theorems, for every shape
with finite exponents — the reflection side as a lower bound.

A single-arc pattern of shape `τ = shapeOrd es` is `a ≤₁ top` with `top ≥ a·τ` (for the
patterns of A-R36, `top` is a sum of `a` and of indecomposables `e_j`, and `e_j ≥ a·ω^j`
because `e_j` is additively principal above `e_{j-1}`; so `top ≥ a·τ` by left
distributivity).  Its level is `ξ = −1 + τ`.

* `bridge_shape_limit es e` — shape `es ++ [e+1]` (top ends in an indecomposable): the
  rows `arcTerm (es ++ [e+1])` have Qi's rank `φ(τ, 0)` and every realization has
  `φ(τ, 0) ≤ a`;
* `bridge_shape_zero es` — shape `es ++ [0]` with `τ ≥ ω` (top ends in `a`, infinite
  shape): the rows `arcTermSucc (es ++ [0])` have rank `φ(1 + τ, 0) = φ(τ, 0)` and every
  realization has `φ(τ, 0) ≤ a`;
* the finite shapes `a·k` are `bridge_arc_mul` (BridgeReflect).
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order LogicUnity.TrackA.Raw

theorem shapeOrd_lt : ∀ es : List ℕ, shapeOrd es < ω ^ ω
  | [] => by simpa [shapeOrd] using opow_pos ω omega0_pos
  | e :: es => by
      rw [shapeOrd]
      exact isPrincipal_add_omega0_opow ω
        ((opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 e)) (shapeOrd_lt es)

theorem omega0_le_shapeOrd_succ (es : List ℕ) (e : ℕ) :
    ω ≤ shapeOrd (es ++ [e + 1]) := by
  have h := opow_le_shapeOrd (es ++ [e + 1]) (e + 1) (by simp)
  refine le_trans ?_ h
  conv_lhs => rw [← opow_one ω]
  exact opow_le_opow_right omega0_pos (by exact_mod_cast Nat.succ_pos e)

/-- **Two-sided, shapes ending in an indecomposable.** -/
theorem bridge_shape_limit (es : List ℕ) (e : ℕ) :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTerm (es ++ [e + 1]))))
        (veblen (shapeOrd (es ++ [e + 1])) 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      ∀ a top : Ord, 0 < a → a * shapeOrd (es ++ [e + 1]) ≤ top → R 1 a top →
        veblen (shapeOrd (es ++ [e + 1])) 0 ≤ a := by
  refine ⟨bridge_append_pos es e, fun allowed R hR h1 a top ha htop h => ?_⟩
  have hω := omega0_le_shapeOrd_succ es e
  refine veblen_le_of_reach_shape hR h1 (ne_of_gt (lt_of_lt_of_le omega0_pos hω))
    (shapeOrd_lt _) ha ?_ h
  rwa [one_add_of_omega0_le hω]

/-- **Two-sided, infinite shapes ending in `a`.** -/
theorem bridge_shape_zero (es : List ℕ) (hω : ω ≤ shapeOrd (es ++ [0])) :
    HasRankRaw (pat4 (LogicUnity.TrackA.place4 (arcTermSucc (es ++ [0]))))
        (veblen (shapeOrd (es ++ [0])) 0) ∧
    ∀ (allowed : ℕ → Prop) (R : Rows), presents allowed true R → allowed 1 →
      ∀ a top : Ord, 0 < a → a * shapeOrd (es ++ [0]) ≤ top → R 1 a top →
        veblen (shapeOrd (es ++ [0])) 0 ≤ a := by
  refine ⟨?_, fun allowed R hR h1 a top ha htop h => ?_⟩
  · have := bridge_append_zero es
    rwa [one_add_of_omega0_le hω] at this
  · refine veblen_le_of_reach_shape hR h1 (ne_of_gt (lt_of_lt_of_le omega0_pos hω))
      (shapeOrd_lt _) ha ?_ h
    rwa [one_add_of_omega0_le hω]

/-! ### From the pattern's nodes to `top ≥ a·τ` -/

/-- Nodes `e 0 = a < e 1 < e 2 < …`, each `e (j+1)` additively principal: `a·ω^j ≤ e j`. -/
theorem mul_opow_le_node (e : ℕ → Ord)
    (he : ∀ j, e j < e (j + 1) ∧ IsPrincipal (· + ·) (e (j + 1))) :
    ∀ j : ℕ, e 0 * ω ^ (j : Ord) ≤ e j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [natCast_opow_succ, ← mul_assoc]
    exact (mul_le_mul_right' ih ω).trans
      (add_eq_right_iff_mul_omega0_le.1 ((he j).2.add_eq_right (he j).1))

/-- `top = e_{es₁} + e_{es₂} + …` is at least `a·τ`. -/
theorem mul_shapeOrd_le_top (e : ℕ → Ord) (h : ∀ j : ℕ, e 0 * ω ^ (j : Ord) ≤ e j) :
    ∀ es : List ℕ, e 0 * shapeOrd es ≤ (es.map e).sum
  | [] => by simp [shapeOrd]
  | j :: es => by
      rw [shapeOrd, mul_add, List.map_cons, List.sum_cons]
      exact add_le_add (h j) (mul_shapeOrd_le_top e h es)

/-- **The reflection side for a literal single-arc pattern.** Nodes `a = e 0 < e 1 < …`
with each `e (j+1)` additively principal, top `= Σ e_{es_i}`, the arc `a ≤₁ top`: then
`φ(ξ, 0) ≤ a` whenever `1 + ξ = τ` (`1 ≤ ξ < ω^ω`). -/
theorem veblen_le_of_single_arc {allowed : ℕ → Prop} {R : Rows}
    (hR : presents allowed true R) (h1 : allowed 1) (e : ℕ → Ord)
    (he : ∀ j, e j < e (j + 1) ∧ IsPrincipal (· + ·) (e (j + 1))) (ha : 0 < e 0)
    (es : List ℕ) {ξ : Ord} (hξ0 : ξ ≠ 0) (hξ : 1 + ξ = shapeOrd es)
    (h : R 1 (e 0) (es.map e).sum) : veblen ξ 0 ≤ e 0 :=
  veblen_le_of_reach_shape hR h1 hξ0
    (lt_of_le_of_lt (le_add_self : ξ ≤ 1 + ξ) (hξ ▸ shapeOrd_lt es)) ha
    (hξ ▸ mul_shapeOrd_le_top e (mul_opow_le_node e he) es) h

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.bridge_shape_limit
#print axioms LogicUnity.Lanes.OpusA.bridge_shape_zero
#print axioms LogicUnity.Lanes.OpusA.veblen_le_of_single_arc
