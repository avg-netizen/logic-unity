import LogicUnity.Lanes.OpusA5.ReachPrincipalExact

/-!
# LogicUnity.Lanes.OpusA9.BlockTransfer

The block move of lane OpusA3 (`a + δ ↦ Q + δ`, fixing `[0, Q)`) with the one place where
`a < φ(ω,0)` was used isolated as an explicit hypothesis: **small points do not reach the two
principal points of the move**, `∀ x < Q, ¬ x ≤₁ Q ∧ ¬ x ≤₁ a`.

Below `φ(ω,0)` this hypothesis is `not_row_principal`.  Above `φ(ω,0)` it is exactly what
fails in general (`not_row_principal_sharp`: `φ(ω,0) ≤₁ φ(ω,0)·ω`, a principal point), and it
is the atom condition the move must carry toward the gadget/`Γ₀`.

* `bmap_row_iff_gen` — row 1 along the block map, under the small-point hypothesis.
* `reach_block_transfer` — the general one-block reflection step at `a = ω^β` (any height):
  if `a ≤₁ a + d` for every `d < γ`, and for cofinally many `β' < β` the point `Q = ω^β'`
  reaches `Q + d` and is "clean" (no `x < Q` reaches `Q` or `a`), then `a ≤₁ a + γ`.
* `not_row_principal_sharp`, `row_principal_lower` — the bound `x < φ(ω,0)` of
  `not_row_principal` is optimal: the least `x > 0` reaching a principal point above it is
  `φ(ω,0)` (any `allowed` for the lower bound).
-/

namespace LogicUnity.Lanes.OpusA9

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3
  LogicUnity.Lanes.OpusA5

variable {allowed : ℕ → Prop} {R : Rows}

/-- Row 1 along the block map, with the small-point hypothesis in place of `a < φ(ω,0)`. -/
theorem bmap_row_iff_gen (hR : presents allowed true R) (h1 : allowed 1) {a Q D : Ord}
    (hQa : Q < a) (hDQ : D ≤ Q) (hP : IsPrincipal (· + ·) a) (hQ : IsPrincipal (· + ·) Q)
    (hsm : ∀ x < Q, ¬ R 1 x Q ∧ ¬ R 1 x a)
    (hA : ∀ δ < D, R 1 a (a + δ)) (hB : ∀ δ < D, R 1 Q (Q + δ))
    {x y : Ord} (hx : BDom a Q D x) (hy : BDom a Q D y) :
    R 1 x y ↔ R 1 (bmap a Q x) (bmap a Q y) := by
  rcases bdom_cases hQa hx with ⟨hx, ex⟩ | ⟨δ, hδ, rfl, ex⟩ <;>
    rcases bdom_cases hQa hy with ⟨hy, ey⟩ | ⟨ε, hε, rfl, ey⟩ <;> rewrite [ex, ey]
  · exact Iff.rfl
  · constructor
    · intro h
      exact absurd (row1_mono hR h1 h (hx.trans hQa).le le_self_add) (hsm x hx).2
    · intro h
      exact absurd (row1_mono hR h1 h hx.le le_self_add) (hsm x hx).1
  · constructor
    · intro h; exact absurd ((row_le hR one_pos h1 h).trans_lt (hy.trans hQa)) (not_lt.2 le_self_add)
    · intro h; exact absurd ((row_le hR one_pos h1 h).trans_lt hy) (not_lt.2 le_self_add)
  · have hδQ : δ < Q := hδ.trans_le hDQ
    rcases eq_or_ne δ 0 with rfl | hδ0
    · simp only [add_zero]
      exact ⟨fun _ => hB ε hε, fun _ => hA ε hε⟩
    · have hδ0' : 0 < δ := pos_iff_ne_zero.2 hδ0
      rcases lt_trichotomy δ ε with hlt | rfl | hgt
      · constructor
        · intro h
          exact (not_reach_block hR h1 hP hδ0' (hδQ.trans hQa)
            ((add_lt_add_iff_left a).2 hlt) h).elim
        · intro h
          exact (not_reach_block hR h1 hQ hδ0' hδQ ((add_lt_add_iff_left Q).2 hlt) h).elim
      · exact ⟨fun _ => row_refl hR one_pos h1 _, fun _ => row_refl hR one_pos h1 _⟩
      · constructor
        · intro h
          exact absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left a).2 hgt))
        · intro h
          exact absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left Q).2 hgt))

/-- **General one-block reflection step** at `a = ω^β`, any height (rows `0, 1`).
If `a ≤₁ a + d` for all `d < γ`, and below `β` there are cofinally many `β'` such that
`Q = ω^β'` exceeds `d`, reaches `Q + d`, and is clean (no `x < Q` reaches `Q` or `a`),
then `a ≤₁ a + γ`. -/
theorem reach_block_transfer (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {β γ : Ord} (hβ : IsSuccLimit β) (hγ : 0 < γ)
    (hA : ∀ d < γ, R 1 (ω ^ β) (ω ^ β + d))
    (hQ : ∀ η < β, ∀ d < γ, ∃ β', η < β' ∧ β' < β ∧ d < ω ^ β' ∧
      (∀ δ ≤ d, R 1 (ω ^ β') (ω ^ β' + δ)) ∧
      ∀ x < ω ^ β', ¬ R 1 x (ω ^ β') ∧ ¬ R 1 x (ω ^ β)) :
    R 1 (ω ^ β) (ω ^ β + γ) := by
  have hP := isPrincipal_add_omega0_opow β
  rw [hR.2 1 one_pos h1]
  refine ⟨le_self_add, fun blocks hlen n p hs v hv => ?_⟩
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [k], _ =>
    rw [sigma_single, sigma_single]
    constructor
    · rintro ⟨t, ht, hn⟩; exact ⟨t, fun i => (ht i).trans_le le_self_add, hn⟩
    · rintro ⟨t, ht, hn⟩
      have hs' : p.inScope (k + n) := by simpa using hs
      have hwlt : ∀ i < k + n, env k t v i < ω ^ β + γ := by
        intro i hi
        unfold env
        split_ifs with h
        · exact ht _
        · exact (hv _ (by omega)).trans_le le_self_add
      obtain ⟨η, hη, d, hd, hM⟩ := exists_data hβ hγ (env k t v) (k + n)
      obtain ⟨β', hβ'1, hβ'2, hdQ', hB', hsm⟩ := hQ η hη d hd
      have hQa : ω ^ β' < ω ^ β := (opow_lt_opow_iff_right one_lt_omega0).2 hβ'2
      have hQ := isPrincipal_add_omega0_opow β'
      have hQ0 : (0 : Ord) < ω ^ β' := opow_pos _ omega0_pos
      have hDQ : d + 1 ≤ ω ^ β' := Order.add_one_le_of_lt hdQ'
      have hA' : ∀ δ < d + 1, R 1 (ω ^ β) (ω ^ β + δ) := fun δ hδ =>
        hA δ ((Order.lt_add_one_iff.1 hδ).trans_lt hd)
      have hB : ∀ δ < d + 1, R 1 (ω ^ β') (ω ^ β' + δ) := fun δ hδ =>
        hB' δ (Order.lt_add_one_iff.1 hδ)
      have hdom : ∀ i < k + n, BDom (ω ^ β) (ω ^ β') (d + 1) (env k t v i) := by
        intro i hi
        obtain ⟨h1', h2'⟩ := hM i hi (hwlt i hi)
        by_cases hw : env k t v i < ω ^ β
        · exact Or.inl ((h1' hw).trans_le (opow_le_opow_right omega0_pos hβ'1.le))
        · have hle := not_lt.1 hw
          exact Or.inr ⟨env k t v i - ω ^ β, Order.lt_add_one_iff.2 (h2' hle),
            (Ordinal.add_sub_cancel_of_le hle).symm⟩
      set w' := env k (fun j => bmap (ω ^ β) (ω ^ β') (t j)) v with hw'def
      have hw' : ∀ i < k + n, w' i = bmap (ω ^ β) (ω ^ β') (env k t v i) := by
        intro i hi
        rw [hw'def]
        unfold env
        split_ifs with h
        · rfl
        · have hvi := hv (i - k) (by omega)
          simp only [bmap, if_neg (not_le.2 hvi)]
      refine ⟨fun j => bmap (ω ^ β) (ω ^ β') (t j), fun j => ?_, fun hp => hn ?_⟩
      · have := bmap_lt hQa hDQ hP (hdom j (by omega))
        simpa [env] using this
      · refine (eval_transfer (w := env k t v) (w' := w') (fun k' i j hi hj => ?_)
          (fun i j hi hj => ?_) (fun i j hi hj => ?_) (fun i j l hi hj hl => ?_) p hs').2 hp
        · rw [hw' i hi, hw' j hj]
          refine and_congr_right fun hk' => ?_
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hal k' hk') with rfl | rfl
          · rw [hR.1, hR.1]; exact bmap_le_iff hQa hDQ (hdom i hi) (hdom j hj)
          · exact bmap_row_iff_gen hR h1 hQa hDQ hP hQ hsm hA' hB (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact bmap_eq_iff hQa hDQ (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact bmap_le_iff hQa hDQ (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj, hw' l hl]
          exact bmap_add_iff hQa hDQ hP hQ hQ0 (hdom i hi) (hdom j hj) (hdom l hl)
  | _ :: _ :: _, h => simp at h

/-- Lower bound, any `allowed`: a point `0 < x` reaching a principal `c > x` is `≥ φ(ω,0)`. -/
theorem row_principal_lower (hR : presents allowed true R) (h1 : allowed 1) {x c : Ord}
    (hx : 0 < x) (hxc : x < c) (hc : IsPrincipal (· + ·) c) (h : R 1 x c) :
    veblen ω 0 ≤ x :=
  veblen_omega_le_of_reach_absorb hR h1 hx hxc (hc.add_eq_right hxc) h

/-- **Sharpness of `not_row_principal`** (rows `0, 1`): at `x = φ(ω,0)` a small point does reach
a principal point above it, `φ(ω,0)·ω = ω^(φ(ω,0)+1)`. -/
theorem not_row_principal_sharp (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) :
    ∃ c, veblen ω 0 < c ∧ IsPrincipal (· + ·) c ∧ R 1 (veblen ω 0) c :=
  ⟨_, principal_top.1, principal_top.2, reach_veblen_omega_top hR h1 hal⟩

end LogicUnity.Lanes.OpusA9

#print axioms LogicUnity.Lanes.OpusA9.bmap_row_iff_gen
#print axioms LogicUnity.Lanes.OpusA9.reach_block_transfer
#print axioms LogicUnity.Lanes.OpusA9.row_principal_lower
#print axioms LogicUnity.Lanes.OpusA9.not_row_principal_sharp
