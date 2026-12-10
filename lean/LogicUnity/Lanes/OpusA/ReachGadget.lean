import LogicUnity.Lanes.OpusA.ReachVeblen

/-!
# LogicUnity.Lanes.OpusA.ReachGadget

The second arc: the four-node gadget `a ≤₁ c`, `b ≤₁ c`, `c = b + a` of notes A-R35/A-R36,
whose oracle value is `Γ₀`.

The `+`-language alone can only say `w ≥ u·τ` for `τ < ω^ω` (that is why `ReachShape`
stops there).  Beyond, a **partner** does it: if `u < v` and `v ≤₁ v + (θ+1)` then
`reach_closure` gives `u·ω^(ω^θ) < v`, so a Σ₁ formula asserting a partner with that reach
asserts a huge multiple of `u`.  With partners in the formula the closure argument runs at
every level `θ`:

* `HG R θ` — if `0 < y`, `θ < y`, `y < v`, `v ≤₁ v + (θ+1)`, `v + (θ+1) ≤ w` and `y ≤₁ w`,
  then `y ∈ range φ(θ, ·)`; `hg_all` proves it for every `θ ≠ 0`.
* `veblen_eq_self_of_gadget` — for the gadget, `φ(ζ, a) = a` for every `ζ < a`;
* `gamma_zero_le_of_gadget` — hence `φ(a, 0) = a` and `Γ₀ ≤ a`.
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order

variable {allowed : ℕ → Prop} {R : Rows}

/-- The reflection step with a partner. -/
theorem pull_gadget (hR : presents allowed true R) (h1 : allowed 1) {x c v w L ν θ₁ : Ord}
    (hxc : R 1 x c) (hxv : x < v) (hv : R 1 v (v + θ₁)) (hvw : v + θ₁ ≤ w) (hc : w + ν < c)
    (hL : L < x) (hν : ν < x) (hθ : θ₁ < x) :
    ∃ u v' w', u < x ∧ L < u ∧ ν ≤ u ∧ θ₁ < u ∧ u < v' ∧ R 1 v' (v' + θ₁) ∧
      v' + θ₁ ≤ w' ∧ R 1 u (w' + ν) := by
  have hww : w ≤ w + ν := le_self_add
  have hxw : x ≤ w + ν := hxv.le.trans (le_self_add.trans (hvw.trans hww))
  have hxx : R 1 x (w + ν) := row1_mono hR h1 hxc hxw hc.le
  -- witnesses u, v', s, w', t at 0..4; parameters L, ν, θ₁ at 5, 6, 7
  let p : Matrix := .conj (.neg (.le 0 5)) (.conj (.le 6 0) (.conj (.neg (.le 0 7))
    (.conj (.neg (.le 1 0)) (.conj (.add 1 7 2) (.conj (.row 1 1 2) (.conj (.le 2 3)
      (.conj (.add 3 6 4) (.row 1 0 4))))))))
  have hs : p.inScope (5 + 3) := by simp [p, Matrix.inScope]
  let pv : ℕ → Ord := fun i => if i = 0 then L else if i = 1 then ν else θ₁
  let t : Fin 5 → Ord := fun i =>
    if i.val = 0 then x else if i.val = 1 then v else if i.val = 2 then v + θ₁ else
    if i.val = 3 then w else w + ν
  have ht : ∀ i, t i < c := by
    intro i
    simp only [t]
    split_ifs
    · exact lt_of_le_of_lt hxw hc
    · exact lt_of_le_of_lt (le_self_add.trans (hvw.trans hww)) hc
    · exact lt_of_le_of_lt (hvw.trans hww) hc
    · exact lt_of_le_of_lt hww hc
    · exact hc
  have hp : p.eval R allowed true (env 5 t pv) := by
    simp [p, Matrix.eval, env, t, pv, hL, hν.le, hθ, hxv, h1, hv, hvw, hxx]
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc 5 3 p hs pv
    (by intro i hi; rcases i with _ | _ | _ | i <;> simp_all [pv]) t ht hp
  simp [p, Matrix.eval, env, pv] at he
  obtain ⟨hg, hl, hθu, huv, hs', ⟨-, hrv⟩, hsw, ht4, -, hr⟩ := he
  refine ⟨t' 0, t' 1, t' 3, ht' 0, hg, hl, hθu, huv, ?_, ?_, ?_⟩
  · rw [hs']; exact hrv
  · rw [hs']; exact hsw
  · rw [ht4]; exact hr

/-- The statement at level `θ`. -/
def HG (R : Rows) (θ : Ord) : Prop :=
  ∀ y v w : Ord, 0 < y → θ < y → y < v → R 1 v (v + (θ + 1)) → v + (θ + 1) ≤ w → R 1 y w →
    ∃ ζ, veblen θ ζ = y

theorem gadget_closure (hR : presents allowed true R) (h1 : allowed 1) (θ₀ : Ord)
    (hIH : HG R θ₀) :
    ∀ ν x w : Ord, (∃ v, x < v ∧ R 1 v (v + (θ₀ + 1)) ∧ v + (θ₀ + 1) ≤ w) →
      R 1 x (w + ν) → ν ≤ x → θ₀ + 1 < x →
      ∀ ν' < ν, ∀ η, veblen θ₀ η < x → veblen θ₀ (η + ω ^ ν') < x := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro x w ⟨v, hxv, hv, hvw⟩ hx hνx hθx ν' hν' η hη
  obtain ⟨u, v', w', hux, hLu, hνu, hθu, huv', hv', hv'w', hu⟩ := pull_gadget hR h1 hx hxv hv hvw
    ((add_lt_add_iff_left _).2 hν') hη (lt_of_lt_of_le hν' hνx) hθx
  have hu0 : 0 < u := lt_of_le_of_lt (by simp) hLu
  have huw' : R 1 u w' := row1_mono hR h1 hu
    (huv'.le.trans (le_self_add.trans hv'w')) le_self_add
  obtain ⟨ζ, rfl⟩ := hIH _ v' w' hu0 (lt_of_le_of_lt le_self_add hθu) huv' hv' hv'w' huw'
  by_cases h0 : ν' = 0
  · subst h0
    rw [opow_zero]
    have : η < ζ := veblen_lt_veblen_iff_right.1 hLu
    exact lt_of_le_of_lt (veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt this)) hux
  · exact lt_of_le_of_lt (veblen_closure_le h0
      (ih ν' hν' _ w' ⟨v', huv', hv', hv'w'⟩ hu hνu hθu) hLu) hux

theorem hg_one (hR : presents allowed true R) (h1 : allowed 1) : HG R 1 := by
  intro y v w hy hθy hyv hv hvw h
  have h2v : (1 : Ord) + 1 ≤ v := Order.add_one_le_of_lt (hθy.trans hyv)
  have hB := reach_closure hR h1 (1 + 1) v hv h2v 1 (lt_add_one 1) y hyv
  have h2B : (1 : Ord) + 1 ≤ B 1 :=
    (Order.add_one_le_of_lt one_lt_omega0).trans (left_le_opow ω (opow_pos _ omega0_pos))
  have hyy : y + y ≤ w := by
    have e : y * (1 + 1) = y + y := by rw [mul_add_one, mul_one]
    rw [← e]
    exact ((mul_le_mul_left' h2B y).trans hB.le).trans (le_self_add.trans hvw)
  have hfix := omega0_opow_eq_of_reach_double hR h1 hy (row1_mono hR h1 h le_self_add hyy)
  have : y ∈ Set.range (veblen 1) := by
    rw [mem_range_veblen one_ne_zero]
    intro b hb
    rw [Order.lt_one_iff] at hb
    rw [hb, veblen_zero_apply]; exact hfix
  exact this

theorem hg_succ (hR : presents allowed true R) (h1 : allowed 1) (θ₀ : Ord) (hIH : HG R θ₀) :
    HG R (θ₀ + 1) := by
  intro y v w hy hθy hyv hv hvw h
  have hvP : IsPrincipal (· + ·) v :=
    principal_of_reach hR h1 hv (lt_add_of_pos_right v (lt_of_le_of_lt (by simp) (lt_add_one _)))
  obtain ⟨v', hv'v, hyv', -, hv'⟩ := pull_reach hR h1 hv
    ((add_lt_add_iff_left v).2 (lt_add_one (θ₀ + 1))) hyv (hθy.trans hyv)
  set w0 := v' + (θ₀ + 1) with hw0
  have hw0v : w0 < v := hvP hv'v (hθy.trans hyv)
  have hw0y : w0 + y < v := hvP hw0v hyv
  have hw0yw : w0 + y ≤ w := hw0y.le.trans (le_self_add.trans hvw)
  have hyw0 : y < w0 := lt_of_lt_of_le hyv' le_self_add
  have hr : R 1 y (w0 + y) := row1_mono hR h1 h (hyw0.le.trans le_self_add) hw0yw
  have hlim := isSuccLimit_of_reach hR h1 hr (lt_of_lt_of_le hyw0 le_self_add) hy
  have hQ : ∃ v, y < v ∧ R 1 v (v + (θ₀ + 1)) ∧ v + (θ₀ + 1) ≤ w0 := ⟨v', hyv', hv', le_rfl⟩
  have hstart : veblen θ₀ 0 < y := by
    obtain ⟨u, v₂, w₂, huy, hu0, -, hθu, huv₂, hv₂, hv₂w₂, hu⟩ :=
      pull_gadget hR h1 (ν := 0) (L := 0) hr hyv' hv' le_rfl
        (by rw [add_zero]; exact lt_add_of_pos_right _ hy) hy hy hθy
    rw [add_zero] at hu
    obtain ⟨ζ, rfl⟩ := hIH _ v₂ w₂ hu0 (lt_of_le_of_lt le_self_add hθu) huv₂ hv₂ hv₂w₂ hu
    exact lt_of_le_of_lt (veblen_le_veblen_iff_right.2 (by simp)) huy
  have hfix : veblen θ₀ y = y := by
    refine le_antisymm ?_ (right_le_veblen _ _)
    rw [(isNormal_veblen _).le_iff_forall_le hlim]
    intro ξ hξ
    have hξ1 : ξ + 1 < y := hlim.add_one_lt hξ
    have hr' : R 1 y (w0 + (ξ + 1)) :=
      row1_mono hR h1 hr (hyw0.le.trans le_self_add) ((add_le_add_iff_left _).2 hξ1.le)
    have := gadget_closure hR h1 θ₀ hIH (ξ + 1) y w0 hQ hr' hξ1.le hθy ξ (lt_add_one ξ) 0
      hstart
    rw [zero_add] at this
    exact (veblen_le_veblen_iff_right.2 (right_le_opow ξ one_lt_omega0)).trans this.le
  have : y ∈ Set.range (veblen (θ₀ + 1)) := by
    rw [mem_range_veblen (Order.lt_add_one_iff.2 (by simp : (0 : Ord) ≤ θ₀)).ne']
    intro b hb
    rw [Order.lt_add_one_iff] at hb
    exact veblen_eq_self_of_le hb hfix
  exact this

theorem hg_all (hR : presents allowed true R) (h1 : allowed 1) :
    ∀ θ : Ord, θ ≠ 0 → HG R θ := by
  intro θ
  induction θ using WellFoundedLT.induction with
  | ind θ ih =>
  intro hθ0
  rcases zero_or_succ_or_isSuccLimit θ with h0 | ⟨θ₀, rfl⟩ | hlim
  · exact absurd h0 hθ0
  · rw [Order.succ_eq_add_one]
    rcases eq_or_ne θ₀ 0 with rfl | h0
    · rw [zero_add]; exact hg_one hR h1
    · exact hg_succ hR h1 θ₀ (ih θ₀ (Order.lt_succ θ₀) h0)
  · intro y v w hy hθy hyv hv hvw h
    have : y ∈ Set.range (veblen θ) := by
      rw [mem_range_veblen hθ0]
      intro b hb
      have hb1 : b + 1 < θ := hlim.add_one_lt hb
      have hb10 : b + 1 ≠ 0 := (Order.lt_add_one_iff.2 (by simp : (0 : Ord) ≤ b)).ne'
      have hle : v + (b + 1 + 1) ≤ v + (θ + 1) :=
        (add_le_add_iff_left v).2 (Order.add_one_le_of_lt (hb1.trans (lt_add_one θ)))
      obtain ⟨ζ, hζ⟩ := ih (b + 1) hb1 hb10 y v w hy (hb1.trans hθy) hyv
        (row1_mono hR h1 hv le_self_add hle) (hle.trans hvw) h
      have hmem : y ∈ Set.range (veblen (b + 1)) := ⟨ζ, hζ⟩
      rw [mem_range_veblen hb10] at hmem
      exact hmem b (lt_add_one b)
    exact this

/-- **The gadget `a ≤₁ c`, `b ≤₁ c`, `c = b + a`: `φ(ζ, a) = a` for every `ζ < a`.** -/
theorem veblen_eq_self_of_gadget (hR : presents allowed true R) (h1 : allowed 1) {a b : Ord}
    (ha : 0 < a) (hab : a < b) (hA : R 1 a (b + a)) (hB : R 1 b (b + a)) :
    ∀ ζ < a, veblen ζ a = a := by
  have hlim := isSuccLimit_of_reach hR h1 hA (lt_of_lt_of_le hab le_self_add) ha
  intro ζ hζ
  have hζ1 : ζ + 1 < a := hlim.add_one_lt hζ
  have hζ10 : ζ + 1 ≠ 0 := (Order.lt_add_one_iff.2 (by simp : (0 : Ord) ≤ ζ)).ne'
  have hle : b + (ζ + 1 + 1) ≤ b + a := (add_le_add_iff_left b).2 (Order.add_one_le_of_lt hζ1)
  obtain ⟨ξ, hξ⟩ := hg_all hR h1 (ζ + 1) hζ10 a b (b + a) ha hζ1 hab
    (row1_mono hR h1 hB le_self_add hle) hle hA
  have hmem : a ∈ Set.range (veblen (ζ + 1)) := ⟨ξ, hξ⟩
  rw [mem_range_veblen hζ10] at hmem
  exact hmem ζ (lt_add_one ζ)

/-- **Lower bound for the gadget**: `φ(a, 0) = a`, hence `Γ₀ ≤ a`. -/
theorem gamma_zero_le_of_gadget (hR : presents allowed true R) (h1 : allowed 1) {a b : Ord}
    (ha : 0 < a) (hab : a < b) (hA : R 1 a (b + a)) (hB : R 1 b (b + a)) :
    veblen a 0 = a ∧ gamma 0 ≤ a := by
  have hlim := isSuccLimit_of_reach hR h1 hA (lt_of_lt_of_le hab le_self_add) ha
  have hfix := veblen_eq_self_of_gadget hR h1 ha hab hA hB
  have e : veblen a 0 = a := by
    refine le_antisymm ?_ (isNormal_veblen_zero.strictMono.le_apply)
    rw [isNormal_veblen_zero.le_iff_forall_le hlim]
    intro ζ hζ
    exact (veblen_le_veblen_iff_right.2 (by simp)).trans (hfix ζ hζ).le
  refine ⟨e, ?_⟩
  obtain ⟨ξ, rfl⟩ := mem_range_gamma.2 e
  exact monotone_gamma (by simp)

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.pull_gadget
#print axioms LogicUnity.Lanes.OpusA.hg_all
#print axioms LogicUnity.Lanes.OpusA.veblen_eq_self_of_gadget
#print axioms LogicUnity.Lanes.OpusA.gamma_zero_le_of_gadget
