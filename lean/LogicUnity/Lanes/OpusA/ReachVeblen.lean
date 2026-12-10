import LogicUnity.Lanes.OpusA.ReachEps

/-!
# LogicUnity.Lanes.OpusA.ReachVeblen

The finite rungs of the single-arc ladder on the reflection side, from `presents` alone:

* `veblen_eq_self_of_reach_mul` — if `a > 0` and `a ≤₁ a·(m+2)` then `φ(m, a) = a`;
* `veblen_zero_le_of_reach_mul` — hence `φ(m+1, 0) ≤ a`: every realization of the pattern
  `a ≤₁ a·k` has `φ(k−1, 0) ≤ a`;
* `veblen_omega_le_of_reach_principal` — if `a ≤₁ b` with `a < b` and `b` additively
  principal, then `φ(ω, 0) ≤ a`.

The induction on `m` uses `ReachEps` for `m = 0`.  The step is the argument of `ReachEps`
one level up: `x ≤₁ x·(m+2) + ξ` (with `ξ ≤ x`) makes `x` closed under
`φ(m+1, η) ↦ φ(m+1, η + ω^ξ')` for every `ξ' < ξ`.  The multiple `u·(m+2)` is expressed in
the Σ₁ language by a chain of `m + 1` addition atoms (`chain`).
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order

variable {allowed : ℕ → Prop} {R : Rows}

/-- `w i + w 0 = w (i+1)` for all `i ≤ j`. -/
def chain : ℕ → Matrix
  | 0 => .add 0 0 1
  | j + 1 => .conj (chain j) (.add (j + 1) 0 (j + 2))

theorem chain_inScope : ∀ j N, j + 2 ≤ N → (chain j).inScope N
  | 0, N, h => by simp only [chain, Matrix.inScope]; omega
  | j + 1, N, h => by
      simp only [chain, Matrix.inScope]
      exact ⟨chain_inScope j N (by omega), by omega⟩

theorem chain_eval (w : ℕ → Ord) : ∀ j,
    (chain j).eval R allowed true w ↔ ∀ i ≤ j, w i + w 0 = w (i + 1)
  | 0 => by simp [chain, Matrix.eval]
  | j + 1 => by
      simp only [chain, Matrix.eval, chain_eval w j, true_and]
      constructor
      · rintro ⟨h, h'⟩ i hi
        rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
        · exact h i (by omega)
        · obtain rfl : i = j + 1 := by omega
          exact h'
      · intro h; exact ⟨fun i hi => h i (by omega), h (j + 1) le_rfl⟩

theorem chain_mul (w : ℕ → Ord) (j : ℕ) (h : ∀ i ≤ j, w i + w 0 = w (i + 1)) :
    ∀ i ≤ j + 1, w i = w 0 * ((i + 1 : ℕ) : Ord) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [← h i (by omega), ih (by omega)]
    push_cast
    rw [mul_add_one (w 0) ((i : Ord) + 1)]

theorem env_lt {k : ℕ} {t : Fin k → Ord} {v : ℕ → Ord} {i : ℕ} (h : i < k) :
    env k t v i = t ⟨i, h⟩ := by simp [env, h]

theorem env_add (k : ℕ) (t : Fin k → Ord) (v : ℕ → Ord) (j : ℕ) :
    env k t v (k + j) = v j := by simp [env]

/-- The reflection step at level `m`: from `x ≤₁ c` with `x·(m+2) + ξ' < c` (parameters
`L, ξ' < x`) there is `y` with `L < y < x`, `ξ' ≤ y` and `y ≤₁ y·(m+2) + ξ'`. -/
theorem pull_multi (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ) {x c L ξ' : Ord}
    (hxc : R 1 x c) (hc : x * ((m + 2 : ℕ) : Ord) + ξ' < c) (hL : L < x) (hξ : ξ' < x) :
    ∃ y, y < x ∧ L < y ∧ ξ' ≤ y ∧ R 1 y (y * ((m + 2 : ℕ) : Ord) + ξ') := by
  have hm : ∀ i : ℕ, i ≤ m + 1 → x * ((i + 1 : ℕ) : Ord) ≤ x * ((m + 2 : ℕ) : Ord) :=
    fun i hi => mul_le_mul_left' (by exact_mod_cast (by omega : i + 1 ≤ m + 2)) x
  have hxle : x ≤ x * ((m + 2 : ℕ) : Ord) + ξ' :=
    (le_mul_left x (by exact_mod_cast (by omega : 0 < m + 2))).trans le_self_add
  have hxx : R 1 x (x * ((m + 2 : ℕ) : Ord) + ξ') := row1_mono hR h1 hxc hxle hc.le
  set K := m + 3 with hK
  let p : Matrix := .conj (.neg (.le 0 K)) (.conj (.le (K + 1) 0)
    (.conj (chain m) (.conj (.add (m + 1) (K + 1) (m + 2)) (.row 1 0 (m + 2)))))
  have hs : p.inScope (K + 2) := by
    simp only [p, Matrix.inScope]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, chain_inScope m _ (by omega),
      ⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  let v : ℕ → Ord := fun i => if i = 0 then L else ξ'
  let t : Fin K → Ord := fun i =>
    if i.val = m + 2 then x * ((m + 2 : ℕ) : Ord) + ξ' else x * ((i.val + 1 : ℕ) : Ord)
  have hv0 : env K t v K = L := by
    have := env_add K t v 0; simpa [v] using this
  have hv1 : env K t v (K + 1) = ξ' := by
    have := env_add K t v 1; simpa [v] using this
  have ht_lt : ∀ i, t i < c := by
    intro i
    simp only [t]
    split_ifs with h
    · exact hc
    · exact lt_of_le_of_lt ((hm i.val (by omega)).trans le_self_add) hc
  have hw : ∀ i, i ≤ m + 1 → env K t v i = x * ((i + 1 : ℕ) : Ord) := by
    intro i hi
    rw [env_lt (by omega)]
    simp only [t]
    rw [if_neg (by omega)]
  have hwtop : env K t v (m + 2) = x * ((m + 2 : ℕ) : Ord) + ξ' := by
    rw [env_lt (by omega)]; exact if_pos rfl
  have hp : p.eval R allowed true (env K t v) := by
    simp only [p, Matrix.eval]
    have h0 : env K t v 0 = x := by rw [hw 0 (by omega)]; simp
    refine ⟨?_, ?_, ?_, ⟨trivial, ?_⟩, h1, ?_⟩
    · rw [h0, hv0]; exact not_le.2 hL
    · rw [h0, hv1]; exact hξ.le
    · rw [chain_eval]
      intro i hi
      rw [hw i (by omega), hw (i + 1) (by omega), h0]
      push_cast
      rw [mul_add_one x ((i : Ord) + 1)]
    · rw [hw (m + 1) (by omega), hv1, hwtop]
    · rw [h0, hwtop]; exact hxx
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc K 2 p hs v
    (by intro i hi; rcases i with _ | _ | i <;> simp_all [v]) t ht_lt hp
  have hv0' : env K t' v K = L := by
    have := env_add K t' v 0; simpa [v] using this
  have hv1' : env K t' v (K + 1) = ξ' := by
    have := env_add K t' v 1; simpa [v] using this
  simp only [p, Matrix.eval] at he
  obtain ⟨hg, hl, hch, ⟨-, ha⟩, -, hr⟩ := he
  rw [chain_eval] at hch
  have hmul := chain_mul _ m hch (m + 1) le_rfl
  rw [hv0'] at hg
  rw [hv1'] at hl ha
  refine ⟨env K t' v 0, ?_, not_le.1 hg, hl, ?_⟩
  · rw [env_lt (by omega)]; exact ht' _
  · rw [show ((m + 2 : ℕ) : Ord) = ((m + 1 + 1 : ℕ) : Ord) from rfl, ← hmul, ha]; exact hr

/-- A point with a proper `≤₁`-successor is a limit ordinal (if positive). -/
theorem isSuccLimit_of_reach (hR : presents allowed true R) (h1 : allowed 1) {x c : Ord}
    (hxc : R 1 x c) (hlt : x < c) (hx : 0 < x) : IsSuccLimit x := by
  have hP := principal_of_reach hR h1 hxc hlt
  have h1x : 1 < x := by
    rcases lt_trichotomy x 1 with h' | h' | h'
    · exact absurd (Ordinal.lt_one_iff_zero.1 h') hx.ne'
    · exact absurd (by rw [h']; simp) (not_succ_of_reach hR h1 hxc hlt 0)
    · exact h'
  exact isSuccLimit_of_isPrincipal_add h1x hP

/-- The statement of level `m`: `y ≤₁ y·(m+2)` (with `y > 0`) forces `φ(m, y) = y`. -/
def Level (R : Rows) (m : ℕ) : Prop :=
  ∀ y : Ord, 0 < y → R 1 y (y * ((m + 2 : ℕ) : Ord)) → veblen (m : Ord) y = y

theorem level_zero (hR : presents allowed true R) (h1 : allowed 1) : Level R 0 := by
  intro y hy h
  have e : y * ((0 + 2 : ℕ) : Ord) = y + y := by
    rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, Nat.cast_succ, Nat.cast_one, mul_add_one, mul_one]
  simp only [Nat.cast_zero, veblen_zero_apply]
  exact omega0_opow_eq_of_reach_double hR h1 hy (e ▸ h)

theorem mem_range_of_level {m : ℕ} (hm : Level R m) {y : Ord} (hy : 0 < y)
    (h : R 1 y (y * ((m + 2 : ℕ) : Ord))) :
    ∃ ζ, veblen ((m + 1 : ℕ) : Ord) ζ = y := by
  have hfix := hm y hy h
  have : y ∈ Set.range (veblen ((m + 1 : ℕ) : Ord)) := by
    rw [mem_range_veblen (by exact_mod_cast Nat.succ_ne_zero m)]
    intro b hb
    rw [Nat.cast_succ, Order.lt_add_one_iff] at hb
    exact veblen_eq_self_of_le hb hfix
  exact this

/-- `φ(o, ·)` at a limit `η + ω^ξ` from closure under `φ(o, η') ↦ φ(o, η' + ω^ζ)`. -/
theorem veblen_closure_le {o y η ξ : Ord} (hξ : ξ ≠ 0)
    (hcl : ∀ ζ < ξ, ∀ η', veblen o η' < y → veblen o (η' + ω ^ ζ) < y)
    (hη : veblen o η < y) : veblen o (η + ω ^ ξ) ≤ y := by
  have hlim : IsSuccLimit (η + ω ^ ξ) :=
    isSuccLimit_add η (isSuccLimit_opow_left isSuccLimit_omega0 hξ)
  rw [(isNormal_veblen o).le_iff_forall_le hlim]
  intro θ hθ
  have hit : ∀ ζ < ξ, ∀ n : ℕ, veblen o (η + ω ^ ζ * n) < y := by
    intro ζ hζ n
    induction n with
    | zero => simpa using hη
    | succ n ih =>
      rw [Nat.cast_succ, mul_add_one, ← add_assoc]; exact hcl ζ hζ _ ih
  rcases le_or_gt θ η with h | h
  · exact (veblen_le_veblen_iff_right.2 h).trans hη.le
  · have hd : θ - η < ω ^ ξ := by
      rw [← add_lt_add_iff_left η, Ordinal.add_sub_cancel_of_le h.le]; exact hθ
    obtain ⟨ζ, hζ, n, hn⟩ := (lt_omega0_opow hξ).1 hd
    have : θ < η + ω ^ ζ * n := by
      calc θ = η + (θ - η) := (Ordinal.add_sub_cancel_of_le h.le).symm
        _ < η + ω ^ ζ * n := (add_lt_add_iff_left η).2 hn
    exact (veblen_lt_veblen_iff_right.2 this).le.trans (hit ζ hζ n).le

/-- **The invariant at level `m + 1`.** If `x ≤₁ x·(m+2) + ξ` and `ξ ≤ x`, then for every
`ξ' < ξ`, `x` is closed under `φ(m+1, η) ↦ φ(m+1, η + ω^ξ')`. -/
theorem level_closure (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ)
    (hm : Level R m) :
    ∀ ξ x : Ord, R 1 x (x * ((m + 2 : ℕ) : Ord) + ξ) → ξ ≤ x →
      ∀ ξ' < ξ, ∀ η, veblen ((m + 1 : ℕ) : Ord) η < x →
        veblen ((m + 1 : ℕ) : Ord) (η + ω ^ ξ') < x := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
  intro x hx hξx ξ' hξ' η hη
  obtain ⟨y, hyx, hLy, hξy, hy⟩ := pull_multi hR h1 m hx ((add_lt_add_iff_left _).2 hξ') hη
    (lt_of_lt_of_le hξ' hξx)
  have hy0 : 0 < y := lt_of_le_of_lt (by simp) hLy
  have hyy : R 1 y (y * ((m + 2 : ℕ) : Ord)) :=
    row1_mono hR h1 hy (le_mul_left y (by exact_mod_cast (by omega : 0 < m + 2))) le_self_add
  obtain ⟨ζ, rfl⟩ := mem_range_of_level hm hy0 hyy
  by_cases h0 : ξ' = 0
  · subst h0
    rw [opow_zero]
    have : η < ζ := veblen_lt_veblen_iff_right.1 hLy
    exact lt_of_le_of_lt (veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt this)) hyx
  · exact lt_of_le_of_lt (veblen_closure_le h0 (ih ξ' hξ' _ hy hξy) hLy) hyx

theorem level_succ (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ) (hm : Level R m) :
    Level R (m + 1) := by
  intro a ha h
  have hmul : a * ((m + 1 + 2 : ℕ) : Ord) = a * ((m + 2 : ℕ) : Ord) + a := by
    rw [show (m + 1 + 2 : ℕ) = (m + 2) + 1 by omega, Nat.cast_succ, mul_add_one]
  have hale : a ≤ a * ((m + 2 : ℕ) : Ord) :=
    le_mul_left a (by exact_mod_cast (by omega : 0 < m + 2))
  have hlt : a < a * ((m + 1 + 2 : ℕ) : Ord) := by
    rw [hmul]; exact lt_of_le_of_lt hale (lt_add_of_pos_right _ ha)
  have hlim := isSuccLimit_of_reach hR h1 h hlt ha
  -- a fixed point of `φ(m+1, ·)` below `a`
  have h0 : veblen ((m + 1 : ℕ) : Ord) 0 < a := by
    obtain ⟨y, hya, hy0, -, hy⟩ := pull_multi hR h1 m (ξ' := 0) (L := 0) h
      (by rw [hmul, add_zero]; exact lt_add_of_pos_right _ ha) ha ha
    rw [add_zero] at hy
    obtain ⟨ζ, rfl⟩ := mem_range_of_level hm hy0 hy
    exact lt_of_le_of_lt (veblen_le_veblen_iff_right.2 (by simp)) hya
  refine le_antisymm ?_ (right_le_veblen _ _)
  rw [(isNormal_veblen _).le_iff_forall_le hlim]
  intro ξ hξ
  have hξ1 : ξ + 1 < a := hlim.add_one_lt hξ
  have hr : R 1 a (a * ((m + 2 : ℕ) : Ord) + (ξ + 1)) :=
    row1_mono hR h1 h (hale.trans le_self_add)
      (by rw [hmul]; exact (add_le_add_iff_left _).2 hξ1.le)
  have := level_closure hR h1 m hm (ξ + 1) a hr hξ1.le ξ (lt_add_one ξ) 0 h0
  rw [zero_add] at this
  exact (veblen_le_veblen_iff_right.2 (right_le_opow ξ one_lt_omega0)).trans this.le

theorem level_all (hR : presents allowed true R) (h1 : allowed 1) : ∀ m, Level R m
  | 0 => level_zero hR h1
  | m + 1 => level_succ hR h1 m (level_all hR h1 m)

/-- **`a ≤₁ a·(m+2)` forces `φ(m, a) = a`.** -/
theorem veblen_eq_self_of_reach_mul (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ)
    {a : Ord} (ha : 0 < a) (h : R 1 a (a * ((m + 2 : ℕ) : Ord))) : veblen (m : Ord) a = a :=
  level_all hR h1 m a ha h

/-- **Lower bound for the pattern `a ≤₁ a·k` (`k = m + 2`)**: `φ(k−1, 0) ≤ a`. -/
theorem veblen_zero_le_of_reach_mul (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ)
    {a : Ord} (ha : 0 < a) (h : R 1 a (a * ((m + 2 : ℕ) : Ord))) :
    veblen ((m + 1 : ℕ) : Ord) 0 ≤ a := by
  obtain ⟨ζ, rfl⟩ := mem_range_of_level (level_all hR h1 m) ha h
  exact veblen_le_veblen_iff_right.2 (by simp)

/-- **Lower bound for the pattern `a ≤₁ b`, `b` additively principal**: `φ(ω, 0) ≤ a`. -/
theorem veblen_omega_le_of_reach_principal (hR : presents allowed true R) (h1 : allowed 1)
    {a b : Ord} (ha : 0 < a) (hab : a < b) (hb : IsPrincipal (· + ·) b) (h : R 1 a b) :
    veblen ω 0 ≤ a := by
  have hmul : ∀ k : ℕ, a * (k : Ord) < b := by
    intro k
    induction k with
    | zero => simpa using lt_of_le_of_lt (by simp) hab
    | succ k ih => rw [Nat.cast_succ, mul_add_one]; exact hb ih hab
  have key : ∀ n : ℕ, veblen ((n + 1 : ℕ) : Ord) 0 ≤ a := fun n =>
    veblen_zero_le_of_reach_mul hR h1 n ha
      (row1_mono hR h1 h (le_mul_left a (by exact_mod_cast (by omega : 0 < n + 2))) (hmul _).le)
  have := (isNormal_veblen_zero.le_iff_forall_le isSuccLimit_omega0 (b := a)).2 (by
    intro o ho
    obtain ⟨n, rfl⟩ := lt_omega0.1 ho
    exact (veblen_zero_lt_veblen_zero.2 (by exact_mod_cast Nat.lt_succ_self n)).le.trans (key n))
  exact this

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.pull_multi
#print axioms LogicUnity.Lanes.OpusA.level_closure
#print axioms LogicUnity.Lanes.OpusA.veblen_eq_self_of_reach_mul
#print axioms LogicUnity.Lanes.OpusA.veblen_zero_le_of_reach_mul
#print axioms LogicUnity.Lanes.OpusA.veblen_omega_le_of_reach_principal
