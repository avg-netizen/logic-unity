import LogicUnity.Lanes.OpusA9.CleanInstances

/-!
# LogicUnity.Lanes.OpusA9.Carry

The block move with the small-point atoms **carried** instead of killed: the hypothesis is
`x ≤₁ a + ε ↔ x ≤₁ Q + ε` for `x < Q`.  This is forced at the gadget: `gadget_kills_clean`
shows that if `a ≤₁ b + a` then no `Q` in `(a, b]` is clean, so the `b`-side move (whose `Q`
must exceed the parameters, which may include `a`) cannot use `reach_block_of_clean`.
-/

namespace LogicUnity.Lanes.OpusA9

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3
  LogicUnity.Lanes.OpusA5

variable {allowed : ℕ → Prop} {R : Rows}

/-- Row 1 along the block map, carrying the atoms `x ≤₁ a + ε ↔ x ≤₁ Q + ε` for small `x`. -/
theorem bmap_row_iff_carry (hR : presents allowed true R) (h1 : allowed 1) {a Q D : Ord}
    (hQa : Q < a) (hDQ : D ≤ Q) (hP : IsPrincipal (· + ·) a) (hQ : IsPrincipal (· + ·) Q)
    (hsm : ∀ x < Q, ∀ ε < D, (R 1 x (a + ε) ↔ R 1 x (Q + ε)))
    (hA : ∀ δ < D, R 1 a (a + δ)) (hB : ∀ δ < D, R 1 Q (Q + δ))
    {x y : Ord} (hx : BDom a Q D x) (hy : BDom a Q D y) :
    R 1 x y ↔ R 1 (bmap a Q x) (bmap a Q y) := by
  rcases bdom_cases hQa hx with ⟨hx, ex⟩ | ⟨δ, hδ, rfl, ex⟩ <;>
    rcases bdom_cases hQa hy with ⟨hy, ey⟩ | ⟨ε, hε, rfl, ey⟩ <;> rewrite [ex, ey]
  · exact Iff.rfl
  · exact hsm x hx ε hε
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

/-- **One-block reflection step carrying small-point atoms** at `a = ω^β`, any height:
if `a ≤₁ a + d` for all `d < γ`, and cofinally below `β` there are `β'` with `Q = ω^β' > d`,
`Q ≤₁ Q + d`, and every `x < Q` reaching `a + δ` exactly when it reaches `Q + δ` (`δ ≤ d`),
then `a ≤₁ a + γ`. -/
theorem reach_block_carry (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {β γ : Ord} (hβ : IsSuccLimit β) (hγ : 0 < γ)
    (hA : ∀ d < γ, R 1 (ω ^ β) (ω ^ β + d))
    (hQ : ∀ η < β, ∀ d < γ, ∃ β', η < β' ∧ β' < β ∧ d < ω ^ β' ∧
      (∀ δ ≤ d, R 1 (ω ^ β') (ω ^ β' + δ)) ∧
      ∀ x < ω ^ β', ∀ δ ≤ d, (R 1 x (ω ^ β + δ) ↔ R 1 x (ω ^ β' + δ))) :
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
          · exact bmap_row_iff_carry hR h1 hQa hDQ hP hQ
              (fun x hx δ hδ => hsm x hx δ (Order.lt_add_one_iff.1 hδ)) hA' hB (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact bmap_eq_iff hQa hDQ (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact bmap_le_iff hQa hDQ (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj, hw' l hl]
          exact bmap_add_iff hQa hDQ hP hQ hQ0 (hdom i hi) (hdom j hj) (hdom l hl)
  | _ :: _ :: _, h => simp at h

/-- In a gadget (`a ≤₁ b + a`), every principal `Q = ω^β'` with `a < Q ≤ b` is not clean. -/
theorem gadget_kills_clean (hR : presents allowed true R) (h1 : allowed 1) {a b β' : Ord}
    (hA : R 1 a (b + a)) (haQ : a < ω ^ β') (hQb : ω ^ β' ≤ b) : ¬ Clean R β' :=
  fun h => h a haQ (row1_mono hR h1 hA haQ.le (hQb.trans le_self_add))

/-- **Gadget `b`-side reduced to atom-carrying**: `b = ω^β ≤₁ b + a` follows from
`b ≤₁ b + d` for `d < a` plus cofinal `Q = ω^β' > d` with `Q ≤₁ Q + d` and matching small
reaches `x ≤₁ b + δ ↔ x ≤₁ Q + δ` (`x < Q`, `δ ≤ d`). -/
theorem gadget_b_side_of_carry (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {a β : Ord} (hβ : IsSuccLimit β) (ha : 0 < a)
    (hA : ∀ d < a, R 1 (ω ^ β) (ω ^ β + d))
    (hQ : ∀ η < β, ∀ d < a, ∃ β', η < β' ∧ β' < β ∧ d < ω ^ β' ∧
      (∀ δ ≤ d, R 1 (ω ^ β') (ω ^ β' + δ)) ∧
      ∀ x < ω ^ β', ∀ δ ≤ d, (R 1 x (ω ^ β + δ) ↔ R 1 x (ω ^ β' + δ))) :
    R 1 (ω ^ β) (ω ^ β + a) :=
  reach_block_carry hR h1 hal hβ ha hA hQ

end LogicUnity.Lanes.OpusA9

#print axioms LogicUnity.Lanes.OpusA9.bmap_row_iff_carry
#print axioms LogicUnity.Lanes.OpusA9.reach_block_carry
#print axioms LogicUnity.Lanes.OpusA9.gadget_kills_clean
#print axioms LogicUnity.Lanes.OpusA9.gadget_b_side_of_carry
