import LogicUnity.Lanes.OpusA.ReachGadget

/-!
# LogicUnity.Lanes.OpusA.ReachGamma

One rung above the gadget: `G` with a further node `d = b + a + a` and `a ≤₁ d`
(notes A-R35 §1: oracle value `ϑ(Ω² + Ω)`, read `φ(1,1,0)`, the least fixed point of `Γ`).

The gadget theorem says that a point `u` with a partner `v > u`, `u ≤₁ v + u`,
`v ≤₁ v + u` is a `Γ`-number.  A Σ₁ formula can assert such a partner, so the closure
argument runs once more with `Γ` (`gamma`) in place of `φ(θ, ·)`:

* `gamma_closure` — if `x` has a partner `v` with `v + x ≤ W` and `x ≤₁ W + ν`, `ν ≤ x`,
  then `x` is closed under `Γ_η ↦ Γ_(η + ω^ν')` for `ν' < ν`;
* `gamma_eq_self_of_gadget_two` — **`a ≤₁ b + a + a`, `b ≤₁ b + a`, `0 < a < b` give
  `Γ_a = a`**, hence `a` is at least the least fixed point of `Γ`.
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order

variable {allowed : ℕ → Prop} {R : Rows}

/-- The closure lemma for an arbitrary normal function. -/
theorem normal_closure_le {f : Ord → Ord} (hf : IsNormal f) {y η ξ : Ord} (hξ : ξ ≠ 0)
    (hcl : ∀ ζ < ξ, ∀ η', f η' < y → f (η' + ω ^ ζ) < y)
    (hη : f η < y) : f (η + ω ^ ξ) ≤ y := by
  have hlim : IsSuccLimit (η + ω ^ ξ) :=
    isSuccLimit_add η (isSuccLimit_opow_left isSuccLimit_omega0 hξ)
  rw [hf.le_iff_forall_le hlim]
  intro θ hθ
  have hit : ∀ ζ < ξ, ∀ n : ℕ, f (η + ω ^ ζ * n) < y := by
    intro ζ hζ n
    induction n with
    | zero => simpa using hη
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one, ← add_assoc]; exact hcl ζ hζ _ ih
  rcases le_or_gt θ η with h | h
  · exact (hf.strictMono.monotone h).trans hη.le
  · have hd : θ - η < ω ^ ξ := by
      rw [← add_lt_add_iff_left η, Ordinal.add_sub_cancel_of_le h.le]; exact hθ
    obtain ⟨ζ, hζ, n, hn⟩ := (lt_omega0_opow hξ).1 hd
    have : θ < η + ω ^ ζ * n := by
      calc θ = η + (θ - η) := (Ordinal.add_sub_cancel_of_le h.le).symm
        _ < η + ω ^ ζ * n := (add_lt_add_iff_left η).2 hn
    exact (hf.strictMono this).le.trans (hit ζ hζ n).le

/-- The reflection step with a partner whose reach is the point itself. -/
theorem pull_gamma (hR : presents allowed true R) (h1 : allowed 1) {x c v W L ν : Ord}
    (hxc : R 1 x c) (hxv : x < v) (hv : R 1 v (v + x)) (hvW : v + x ≤ W) (hc : W + ν < c)
    (hL : L < x) (hν : ν < x) :
    ∃ u v' w', u < x ∧ L < u ∧ ν ≤ u ∧ u < v' ∧ R 1 v' (v' + u) ∧
      v' + u ≤ w' ∧ R 1 u (w' + ν) := by
  have hww : W ≤ W + ν := le_self_add
  have hxW : x ≤ W + ν := hxv.le.trans (le_self_add.trans (hvW.trans hww))
  have hxx : R 1 x (W + ν) := row1_mono hR h1 hxc hxW hc.le
  -- witnesses u, v', s, w', t at 0..4; parameters L, ν at 5, 6
  let p : Matrix := .conj (.neg (.le 0 5)) (.conj (.le 6 0) (.conj (.neg (.le 1 0))
    (.conj (.add 1 0 2) (.conj (.row 1 1 2) (.conj (.le 2 3)
      (.conj (.add 3 6 4) (.row 1 0 4)))))))
  have hs : p.inScope (5 + 2) := by simp [p, Matrix.inScope]
  let pv : ℕ → Ord := fun i => if i = 0 then L else ν
  let t : Fin 5 → Ord := fun i =>
    if i.val = 0 then x else if i.val = 1 then v else if i.val = 2 then v + x else
    if i.val = 3 then W else W + ν
  have ht : ∀ i, t i < c := by
    intro i
    simp only [t]
    split_ifs
    · exact lt_of_le_of_lt hxW hc
    · exact lt_of_le_of_lt (le_self_add.trans (hvW.trans hww)) hc
    · exact lt_of_le_of_lt (hvW.trans hww) hc
    · exact lt_of_le_of_lt hww hc
    · exact hc
  have hp : p.eval R allowed true (env 5 t pv) := by
    simp [p, Matrix.eval, env, t, pv, hL, hν.le, hxv, h1, hv, hvW, hxx]
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc 5 2 p hs pv
    (by intro i hi; rcases i with _ | _ | i <;> simp_all [pv]) t ht hp
  simp [p, Matrix.eval, env, pv] at he
  obtain ⟨hg, hl, huv, hs', ⟨-, hrv⟩, hsw, ht4, -, hr⟩ := he
  refine ⟨t' 0, t' 1, t' 3, ht' 0, hg, hl, huv, ?_, ?_, ?_⟩
  · rw [hs']; exact hrv
  · rw [hs']; exact hsw
  · rw [ht4]; exact hr

/-- A point with such a partner is a `Γ`-number. -/
theorem mem_range_gamma_of_partner (hR : presents allowed true R) (h1 : allowed 1)
    {u v w : Ord} (hu : 0 < u) (huv : u < v) (hv : R 1 v (v + u)) (hvw : v + u ≤ w)
    (h : R 1 u w) : ∃ ζ, gamma ζ = u := by
  have hA : R 1 u (v + u) := row1_mono hR h1 h (huv.le.trans le_self_add) hvw
  exact mem_range_gamma.2 (gamma_zero_le_of_gadget hR h1 hu huv hA hv).1

theorem gamma_closure (hR : presents allowed true R) (h1 : allowed 1) :
    ∀ ν x W : Ord, (∃ v, x < v ∧ R 1 v (v + x) ∧ v + x ≤ W) →
      R 1 x (W + ν) → ν ≤ x →
      ∀ ν' < ν, ∀ η, gamma η < x → gamma (η + ω ^ ν') < x := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro x W ⟨v, hxv, hv, hvW⟩ hx hνx ν' hν' η hη
  obtain ⟨u, v', w', hux, hLu, hνu, huv', hv', hv'w', hu⟩ := pull_gamma hR h1 hx hxv hv hvW
    ((add_lt_add_iff_left _).2 hν') hη (lt_of_lt_of_le hν' hνx)
  have hu0 : 0 < u := lt_of_le_of_lt (by simp) hLu
  obtain ⟨ζ, rfl⟩ := mem_range_gamma_of_partner hR h1 hu0 huv' hv' hv'w'
    (row1_mono hR h1 hu (huv'.le.trans (le_self_add.trans hv'w')) le_self_add)
  by_cases h0 : ν' = 0
  · subst h0
    rw [opow_zero]
    have : η < ζ := gamma_lt_gamma.1 hLu
    exact lt_of_le_of_lt (monotone_gamma (Order.add_one_le_of_lt this)) hux
  · exact lt_of_le_of_lt (normal_closure_le isNormal_gamma h0
      (ih ν' hν' _ w' ⟨v', huv', hv', hv'w'⟩ hu hνu) hLu) hux

/-- **`G` plus `a ≤₁ b + a + a`: `Γ_a = a`.** -/
theorem gamma_eq_self_of_gadget_two (hR : presents allowed true R) (h1 : allowed 1)
    {a b : Ord} (ha : 0 < a) (hab : a < b) (hA : R 1 a (b + a + a)) (hB : R 1 b (b + a)) :
    gamma a = a := by
  set W := b + a with hW
  have haW : a < W := lt_of_lt_of_le hab le_self_add
  have hlim := isSuccLimit_of_reach hR h1 hA (lt_of_lt_of_le haW le_self_add) ha
  have hQ : ∃ v, a < v ∧ R 1 v (v + a) ∧ v + a ≤ W := ⟨b, hab, hB, le_rfl⟩
  have hstart : gamma 0 < a := by
    obtain ⟨u, v', w', hua, hu0, -, huv', hv', hv'w', hu⟩ :=
      pull_gamma hR h1 (ν := 0) (L := 0) hA hab hB le_rfl
        (by rw [add_zero]; exact lt_add_of_pos_right _ ha) ha ha
    rw [add_zero] at hu
    obtain ⟨ζ, rfl⟩ := mem_range_gamma_of_partner hR h1 hu0 huv' hv' hv'w' hu
    exact lt_of_le_of_lt (monotone_gamma (by simp)) hua
  refine le_antisymm ?_ (isNormal_gamma.strictMono.le_apply)
  rw [isNormal_gamma.le_iff_forall_le hlim]
  intro ξ hξ
  have hξ1 : ξ + 1 < a := hlim.add_one_lt hξ
  have hr : R 1 a (W + (ξ + 1)) :=
    row1_mono hR h1 hA (haW.le.trans le_self_add) ((add_le_add_iff_left _).2 hξ1.le)
  have := gamma_closure hR h1 (ξ + 1) a W hQ hr hξ1.le ξ (lt_add_one ξ) 0 hstart
  rw [zero_add] at this
  exact (monotone_gamma (right_le_opow ξ one_lt_omega0)).trans this.le

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.pull_gamma
#print axioms LogicUnity.Lanes.OpusA.gamma_closure
#print axioms LogicUnity.Lanes.OpusA.gamma_eq_self_of_gadget_two
