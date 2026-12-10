import LogicUnity.Lanes.OpusA3.UpperBlock

/-!
# LogicUnity.Lanes.OpusA5.MultiBlock

The multi-block move: a point `x = a·p + r` (`p` natural, `r < Q`) is sent to `Q·p + r`.
For `a`, `Q` additively principal, `0 < Q < a < φ(ω,0)`, this preserves `=`, `≤`, `+` and
row 1 on every finite set whose points `y ≥ a` are all reached (`≤₁`) from `a`, and whose
images are all reached from `Q`.  (Rows `0, 1` only.)
-/

namespace LogicUnity.Lanes.OpusA5

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

/-! ## Lexicographic arithmetic of `c·p + r` -/

theorem lex_lt {c p q r s : Ord} (hr : r < c) (hpq : p < q) : c * p + r < c * q + s := calc
  c * p + r < c * p + c := (add_lt_add_iff_left _).2 hr
  _ = c * succ p := (mul_succ c p).symm
  _ ≤ c * q := mul_le_mul_left' (Order.succ_le_of_lt hpq) c
  _ ≤ c * q + s := le_self_add

theorem lex_le_iff {c p q r s : Ord} (hr : r < c) (hs : s < c) :
    c * p + r ≤ c * q + s ↔ p < q ∨ (p = q ∧ r ≤ s) := by
  constructor
  · intro h
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · exact Or.inl hpq
    · exact Or.inr ⟨rfl, (add_le_add_iff_left _).1 h⟩
    · exact absurd h (not_le.2 (lex_lt hs hpq))
  · rintro (hpq | ⟨rfl, hrs⟩)
    · exact (lex_lt hr hpq).le
    · exact (add_le_add_iff_left _).2 hrs

theorem lex_eq_iff {c p q r s : Ord} (hr : r < c) (hs : s < c) :
    c * p + r = c * q + s ↔ p = q ∧ r = s := by
  constructor
  · intro h
    have h1 := (lex_le_iff hr hs).1 h.le
    have h2 := (lex_le_iff hs hr).1 h.ge
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨h2, _⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd h1 (h2 ▸ lt_irrefl _)
    · rcases h2 with h2 | ⟨_, h2⟩
      · exact absurd h2 (lt_irrefl _)
      · exact ⟨rfl, le_antisymm h1 h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem absorb {c r : Ord} {q : ℕ} (hP : IsPrincipal (· + ·) c) (hr : r < c) (hq : 1 ≤ q) :
    r + c * q = c * q := by
  have hle : c ≤ c * q := by
    simpa using mul_le_mul_left' (show (1 : Ord) ≤ q by exact_mod_cast hq) c
  rw [← Ordinal.add_sub_cancel_of_le hle, ← add_assoc, hP.add_eq_right hr]

/-- Sum of two block points, second one a proper block. -/
theorem block_add_pos {c p r s : Ord} {q : ℕ} (hP : IsPrincipal (· + ·) c) (hr : r < c)
    (hq : 1 ≤ q) : (c * p + r) + (c * q + s) = c * (p + q) + s := by
  rw [add_assoc, ← add_assoc r, absorb hP hr hq, ← add_assoc, ← mul_add]

/-- Sum of two block points, second one small. -/
theorem block_add_zero {c p r s : Ord} : (c * p + r) + (c * ((0 : ℕ) : Ord) + s) =
    c * p + (r + s) := by
  simp [add_assoc]

/-- `c·p + r` with `p ≥ 1` is principal only if it is `c`. -/
theorem not_principal_block {c r : Ord} {p : ℕ} (hc : 0 < c) (hr : r < c) (hp : 1 ≤ p)
    (hne : ¬ (p = 1 ∧ r = 0)) : ¬ IsPrincipal (· + ·) (c * p + r) := by
  intro hP
  have hcx : c < c * p + r := by
    have h0 : (0 : Ord) < c := hc
    have := (lex_le_iff (p := 1) (q := p) (r := 0) (s := r) h0 hr).2
    rcases Nat.lt_or_ge 1 p with h | h
    · simpa using lex_lt (c := c) (p := 1) (q := p) (r := 0) (s := r) h0 (by exact_mod_cast h)
    · have hp1 : p = 1 := le_antisymm h hp
      subst hp1
      have hr0 : r ≠ 0 := fun h => hne ⟨rfl, h⟩
      simpa using lt_add_of_pos_right c (pos_iff_ne_zero.2 hr0)
  have h1 := hP.add_eq_right hcx
  have h2 : c + (c * p + r) = c * ((p + 1 : ℕ) : Ord) + r := by
    rw [← add_assoc]
    congr 1
    have : c + c * (p : Ord) = c * ((1 : Ord) + p) := by rw [mul_add, mul_one]
    rw [this, show ((1 : Ord) + p) = ((p + 1 : ℕ) : Ord) by
      rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm]]
  rw [h2] at h1
  exact absurd h1 (lex_lt hr (by exact_mod_cast Nat.lt_succ_self p)).ne'

/-! ## The map -/

/-- `x ↦ Q·(x / a) + x % a`. -/
noncomputable def mmap (a Q x : Ord) : Ord := Q * (x / a) + x % a

theorem mmap_eq {a Q r : Ord} (ha : a ≠ 0) (hr : r < a) (p : Ord) :
    mmap a Q (a * p + r) = Q * p + r := by
  unfold mmap
  rw [Ordinal.mul_add_div _ ha, Ordinal.div_eq_zero_of_lt hr, add_zero,
    Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hr]

theorem mmap_small {a Q x : Ord} (hx : x < a) : mmap a Q x = x := by
  simp [mmap, Ordinal.div_eq_zero_of_lt hx, Ordinal.mod_eq_of_lt hx]

theorem nat_mul_lt {Q a : Ord} (hP : IsPrincipal (· + ·) a) (hQa : Q < a) (ha : 0 < a) :
    ∀ n : ℕ, Q * (n : Ord) < a
  | 0 => by simpa using ha
  | n + 1 => by
    rw [Nat.cast_succ, mul_add_one]; exact hP (nat_mul_lt hP hQa ha n) hQa

/-- Domain of the move. -/
def MDom (a Q d : Ord) (m : ℕ) (x : Ord) : Prop :=
  ∃ p : ℕ, ∃ r, x = a * p + r ∧ r < Q ∧ p ≤ m ∧ (p = m → r ≤ d)

section Move

variable {a Q d : Ord} {m : ℕ} (hQa : Q < a) (hQ0 : 0 < Q)
include hQa hQ0

theorem mdom_cases {x : Ord} (hx : MDom a Q d m x) :
    ∃ p : ℕ, ∃ r, x = a * p + r ∧ r < Q ∧ r < a ∧ p ≤ m ∧ (p = m → r ≤ d) ∧
      mmap a Q x = Q * p + r := by
  obtain ⟨p, r, rfl, hr, hpm, hd⟩ := hx
  exact ⟨p, r, rfl, hr, hr.trans hQa, hpm, hd, mmap_eq (hQ0.trans hQa).ne' (hr.trans hQa) _⟩

theorem mmap_le_iff {x y : Ord} (hx : MDom a Q d m x) (hy : MDom a Q d m y) :
    x ≤ y ↔ mmap a Q x ≤ mmap a Q y := by
  obtain ⟨p, r, rfl, hr, hra, -, -, ex⟩ := mdom_cases hQa hQ0 hx
  obtain ⟨q, s, rfl, hs, hsa, -, -, ey⟩ := mdom_cases hQa hQ0 hy
  rw [ex, ey, lex_le_iff hra hsa, lex_le_iff hr hs]

theorem mmap_eq_iff {x y : Ord} (hx : MDom a Q d m x) (hy : MDom a Q d m y) :
    x = y ↔ mmap a Q x = mmap a Q y := by
  rw [le_antisymm_iff, le_antisymm_iff, mmap_le_iff hQa hQ0 hx hy, mmap_le_iff hQa hQ0 hy hx]

theorem mmap_lt_iff {x y : Ord} (hx : MDom a Q d m x) (hy : MDom a Q d m y) :
    x < y ↔ mmap a Q x < mmap a Q y := by
  rw [← not_le, ← not_le, mmap_le_iff hQa hQ0 hy hx]

theorem mmap_add_iff (hP : IsPrincipal (· + ·) a) (hPQ : IsPrincipal (· + ·) Q)
    {x y z : Ord} (hx : MDom a Q d m x) (hy : MDom a Q d m y) (hz : MDom a Q d m z) :
    x + y = z ↔ mmap a Q x + mmap a Q y = mmap a Q z := by
  obtain ⟨p, r, rfl, hr, hra, -, -, ex⟩ := mdom_cases hQa hQ0 hx
  obtain ⟨q, s, rfl, hs, hsa, -, -, ey⟩ := mdom_cases hQa hQ0 hy
  obtain ⟨u, t, rfl, ht, hta, -, -, ez⟩ := mdom_cases hQa hQ0 hz
  rw [ex, ey, ez]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hrs : r + s < Q := hPQ hr hs
    rw [block_add_zero, block_add_zero, lex_eq_iff (hrs.trans hQa) hta, lex_eq_iff hrs ht]
  · rw [block_add_pos hP hra hq, block_add_pos hPQ hr hq, lex_eq_iff hsa hta, lex_eq_iff hs ht]

theorem mmap_row_iff (hR : presents allowed true R) (h1 : allowed 1)
    (hP : IsPrincipal (· + ·) a) (hPQ : IsPrincipal (· + ·) Q) (ha : a ≤ veblen ω 0)
    (hdQ : d < Q) (hA : R 1 a (a * m + d)) (hB : R 1 Q (Q * m + d))
    {x y : Ord} (hx : MDom a Q d m x) (hy : MDom a Q d m y) :
    R 1 x y ↔ R 1 (mmap a Q x) (mmap a Q y) := by
  have hlt := mmap_lt_iff hQa hQ0 hx hy
  have hgt := mmap_lt_iff hQa hQ0 hy hx
  have heq := mmap_eq_iff hQa hQ0 hx hy
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have hxy' := hlt.1 hxy
    obtain ⟨p, r, rfl, hr, hra, hpm, hpd, ex⟩ := mdom_cases hQa hQ0 hx
    obtain ⟨q, s, rfl, hs, hsa, hqm, hqd, ey⟩ := mdom_cases hQa hQ0 hy
    rw [ex, ey] at hxy' ⊢
    have ha0 : 0 < a := hQ0.trans hQa
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp only [Nat.cast_zero, mul_zero, zero_add] at hxy hxy' ⊢
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp
      · have hay : a ≤ a * q + s := by
          refine le_trans ?_ le_self_add
          simpa using mul_le_mul_left' (show (1 : Ord) ≤ q by exact_mod_cast hq) a
        have hQy : Q ≤ Q * q + s := by
          refine le_trans ?_ le_self_add
          simpa using mul_le_mul_left' (show (1 : Ord) ≤ q by exact_mod_cast hq) Q
        constructor
        · intro h
          exact absurd (row1_mono hR h1 h hra.le hay)
            (not_row_principal hR h1 one_pos h1 hra hP (hra.trans_le ha))
        · intro h
          exact absurd (row1_mono hR h1 h hr.le hQy)
            (not_row_principal hR h1 one_pos h1 hr hPQ ((hr.trans hQa).trans_le ha))
    · by_cases hx1 : p = 1 ∧ r = 0
      · obtain ⟨rfl, rfl⟩ := hx1
        simp only [Nat.cast_one, mul_one, add_zero] at hxy hxy' ⊢
        -- `y ≤ a·m + d`
        have hyle : ∀ c : Ord, s < c → d < c → c * q + s ≤ c * m + d := by
          intro c hsc hdc
          rcases Nat.lt_or_ge q m with hqm' | hqm'
          · exact (lex_lt hsc (by exact_mod_cast hqm')).le
          · have : q = m := le_antisymm hqm hqm'
            subst this
            exact (add_le_add_iff_left _).2 (hqd rfl)
        exact ⟨fun _ => row1_mono hR h1 hB hxy'.le (hyle Q hs hdQ),
          fun _ => row1_mono hR h1 hA hxy.le (hyle a hsa (hdQ.trans hQa))⟩
      · constructor
        · intro h
          exact absurd (principal_of_reach hR h1 h hxy) (not_principal_block ha0 hra hp hx1)
        · intro h
          exact absurd (principal_of_reach hR h1 h hxy') (not_principal_block hQ0 hr hp hx1)
  · exact ⟨fun _ => row_refl hR one_pos h1 _, fun _ => row_refl hR one_pos h1 _⟩
  · have hxy' := hgt.1 hxy
    exact ⟨fun h => absurd (row_le hR one_pos h1 h) (not_le.2 hxy),
      fun h => absurd (row_le hR one_pos h1 h) (not_le.2 hxy')⟩

theorem mmap_lt (hP : IsPrincipal (· + ·) a) {x : Ord} (hx : MDom a Q d m x) :
    mmap a Q x < a := by
  obtain ⟨p, r, rfl, hr, hra, -, -, ex⟩ := mdom_cases hQa hQ0 hx
  rw [ex]; exact hP (nat_mul_lt hP hQa (hQ0.trans hQa) p) hra

end Move

/-- Decomposition of a point below `a·m + γ` (`γ ≤ a`). -/
theorem decomp {a γ x : Ord} {m : ℕ} (ha : a ≠ 0) (hγa : γ ≤ a) (hx : x < a * m + γ) :
    ∃ p : ℕ, ∃ r, x = a * p + r ∧ r < a ∧ p ≤ m ∧ (p = m → r < γ) := by
  have hdiv : x / a < ((m + 1 : ℕ) : Ord) := by
    rw [Ordinal.div_lt ha, Nat.cast_succ, mul_add_one]
    exact hx.trans_le ((add_le_add_iff_left _).2 hγa)
  obtain ⟨p, hp⟩ := Ordinal.lt_omega0.1 (hdiv.trans (nat_lt_omega0 _))
  have hpm : p ≤ m := by
    have : (p : Ord) < ((m + 1 : ℕ) : Ord) := hp ▸ hdiv
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  refine ⟨p, x % a, by rw [← hp, Ordinal.div_add_mod], Ordinal.mod_lt x ha, hpm, ?_⟩
  rintro rfl
  have := Ordinal.div_add_mod x a
  rw [hp] at this
  rw [← this] at hx
  exact (add_lt_add_iff_left _).1 hx

theorem exists_mdata {a γ : Ord} {m : ℕ} (ha : a ≠ 0) (hγa : γ ≤ a) (hγ : 0 < γ)
    (hlim : ∀ η < a, η + 1 < a) (w : ℕ → Ord) :
    ∀ N : ℕ, ∃ η < a, ∃ d < γ, ∀ i < N, w i < a * m + γ →
      ∃ p : ℕ, ∃ r, w i = a * p + r ∧ r ≤ η ∧ p ≤ m ∧ (p = m → r ≤ d)
  | 0 => ⟨0, pos_iff_ne_zero.2 ha, 0, hγ, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | N + 1 => by
    obtain ⟨η, hη, d, hd, hM⟩ := exists_mdata ha hγa hγ hlim w N
    by_cases hw : w N < a * m + γ
    · obtain ⟨p, r, he, hra, hpm, hpd⟩ := decomp ha hγa hw
      by_cases hpm' : p = m
      · refine ⟨max η r, max_lt hη hra, max d r, max_lt hd (hpd hpm'), fun i hi hwi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · obtain ⟨p', r', h1, h2, h3, h4⟩ := hM i hi hwi
          exact ⟨p', r', h1, h2.trans (le_max_left _ _), h3,
            fun h => (h4 h).trans (le_max_left _ _)⟩
        · exact ⟨p, r, he, le_max_right _ _, hpm, fun _ => le_max_right _ _⟩
      · refine ⟨max η r, max_lt hη hra, d, hd, fun i hi hwi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · obtain ⟨p', r', h1, h2, h3, h4⟩ := hM i hi hwi
          exact ⟨p', r', h1, h2.trans (le_max_left _ _), h3, h4⟩
        · exact ⟨p, r, he, le_max_right _ _, hpm, fun h => absurd h hpm'⟩
    · exact ⟨η, hη, d, hd, fun i hi hwi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hM i hi hwi
        · exact absurd hwi hw⟩

/-- **The multi-block reflection step.**  If `a` reaches `a·m + d` for every `d < γ` and,
cofinally below `a`, principal points `Q` reach `Q·m + d`, then `a ≤₁ a·m + γ`
(rows `0, 1`; `γ ≤ a < φ(ω,0)`). -/
theorem reach_multi (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) {a γ : Ord} {m : ℕ} (hm : 1 ≤ m)
    (hP : IsPrincipal (· + ·) a) (ha : a ≤ veblen ω 0) (hγ : 0 < γ) (hγa : γ ≤ a)
    (hA : ∀ d < γ, R 1 a (a * m + d))
    (hQ : ∀ η < a, ∀ d < γ, ∃ Q, η < Q ∧ Q < a ∧ IsPrincipal (· + ·) Q ∧ R 1 Q (Q * m + d)) :
    R 1 a (a * m + γ) := by
  have ha0 : a ≠ 0 := (hγ.trans_le hγa).ne'
  have hlim : ∀ η < a, η + 1 < a := fun η hη => by
    obtain ⟨Q, hQ1, hQ2, -, -⟩ := hQ η hη 0 hγ
    exact (Order.add_one_le_of_lt hQ1).trans_lt hQ2
  have ham : a ≤ a * m + γ := le_self_add.trans' (by
    simpa using mul_le_mul_left' (show (1 : Ord) ≤ m by exact_mod_cast hm) a)
  rw [hR.2 1 one_pos h1]
  refine ⟨ham, fun blocks hlen n p hs v hv => ?_⟩
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [k], _ =>
    rw [sigma_single, sigma_single]
    constructor
    · rintro ⟨t, ht, hn⟩; exact ⟨t, fun i => (ht i).trans_le ham, hn⟩
    · rintro ⟨t, ht, hn⟩
      have hs' : p.inScope (k + n) := by simpa using hs
      have hwlt : ∀ i < k + n, env k t v i < a * m + γ := by
        intro i hi
        unfold env
        split_ifs with h
        · exact ht _
        · exact (hv _ (by omega)).trans_le ham
      obtain ⟨η, hη, d, hd, hM⟩ := exists_mdata ha0 hγa hγ hlim (env k t v) (k + n)
      obtain ⟨Q, hQ1, hQa, hPQ, hB⟩ := hQ (max η d) (max_lt hη (hd.trans_le hγa)) d hd
      have hQ0 : 0 < Q := (bot_le (a := max η d)).trans_lt hQ1
      have hdQ : d < Q := (le_max_right _ _).trans_lt hQ1
      have hdom : ∀ i < k + n, MDom a Q d m (env k t v i) := by
        intro i hi
        obtain ⟨p', r', h1', h2', h3', h4'⟩ := hM i hi (hwlt i hi)
        exact ⟨p', r', h1', h2'.trans_lt ((le_max_left _ _).trans_lt hQ1), h3', h4'⟩
      set w' := env k (fun j => mmap a Q (t j)) v with hw'def
      have hw' : ∀ i < k + n, w' i = mmap a Q (env k t v i) := by
        intro i hi
        rw [hw'def]
        unfold env
        split_ifs with h
        · rfl
        · exact (mmap_small (hv (i - k) (by omega))).symm
      refine ⟨fun j => mmap a Q (t j), fun j => ?_, fun hp => hn ?_⟩
      · have := mmap_lt hQa hQ0 hP (hdom j (by omega))
        simpa [env] using this
      · refine (eval_transfer (w := env k t v) (w' := w') (fun k' i j hi hj => ?_)
          (fun i j hi hj => ?_) (fun i j hi hj => ?_) (fun i j l hi hj hl => ?_) p hs').2 hp
        · rw [hw' i hi, hw' j hj]
          refine and_congr_right fun hk' => ?_
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hal k' hk') with rfl | rfl
          · rw [hR.1, hR.1]; exact mmap_le_iff hQa hQ0 (hdom i hi) (hdom j hj)
          · exact mmap_row_iff hQa hQ0 hR h1 hP hPQ ha hdQ (hA d hd) hB (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact mmap_eq_iff hQa hQ0 (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj]; exact mmap_le_iff hQa hQ0 (hdom i hi) (hdom j hj)
        · rw [hw' i hi, hw' j hj, hw' l hl]
          exact mmap_add_iff hQa hQ0 hP hPQ (hdom i hi) (hdom j hj) (hdom l hl)
  | _ :: _ :: _, h => simp at h

end LogicUnity.Lanes.OpusA5

#print axioms LogicUnity.Lanes.OpusA5.mmap_row_iff
#print axioms LogicUnity.Lanes.OpusA5.mmap_add_iff
#print axioms LogicUnity.Lanes.OpusA5.reach_multi
