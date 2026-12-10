import LogicUnity.Lanes.OpusA.ReachEps
import Proofs.N27.Presents

/-!
# LogicUnity.Lanes.OpusA3.UpperOmegaOmega

The first upper-half theorem on the reflection side: `ω^ω ≤₁ ω^ω + 1` for every row system
`R` with `presents allowed true R` and `allowed 1` (any `allowed`; row atoms of every allowed
row may occur in the formulas).  Together with the lower bound
(`omega_pow_omega_le_of_reach_lt`, the argument of `TrackA.ReflectSucc`) this makes `ω^ω` the
least positive point reaching its successor.

Method.  (1) Below `ω^ω` the relation `≤₁` is trivial: `a < ω^ω`, `R 1 a c` force `a = c`
(a point with a proper `≤₁`-successor is `0`-free, a limit, closed under `γ ↦ γ·ω`).  Hence
on ordinals `≤ ω^ω` every allowed row `k ≥ 1` is equality.  (2) Given witnesses `≤ ω^ω`
and parameters `< ω^ω`, choose `M` with all small values `< ω^M`, and send `ω^ω ↦ ω^M`,
fixing everything else.  This map preserves `=`, `≤`, `+` on the relevant finite set, hence
every quantifier-free matrix (`eval_transfer`), so a witness below `ω^ω + 1` yields one
below `ω^ω`.
-/

namespace LogicUnity.Lanes.OpusA3

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA

variable {allowed : ℕ → Prop} {R : Rows}

/-! ## Transfer of quantifier-free matrices -/

/-- A matrix in scope `m` depends only on the atomic diagram of the first `m` values. -/
theorem eval_transfer {m : ℕ} {w w' : ℕ → Ord}
    (hrow : ∀ k i j, i < m → j < m →
      (allowed k ∧ R k (w i) (w j) ↔ allowed k ∧ R k (w' i) (w' j)))
    (heq : ∀ i j, i < m → j < m → (w i = w j ↔ w' i = w' j))
    (hle : ∀ i j, i < m → j < m → (w i ≤ w j ↔ w' i ≤ w' j))
    (hadd : ∀ i j l, i < m → j < m → l < m → (w i + w j = w l ↔ w' i + w' j = w' l)) :
    ∀ p : Matrix, p.inScope m → (p.eval R allowed true w ↔ p.eval R allowed true w')
  | .eqn i j, hs => heq i j hs.1 hs.2
  | .le i j, hs => hle i j hs.1 hs.2
  | .row k i j, hs => hrow k i j hs.1 hs.2
  | .add i j l, hs => by
      simp only [Matrix.eval, true_and]
      exact hadd i j l hs.1 hs.2.1 hs.2.2
  | .neg p, hs => by
      simp only [Matrix.eval]
      exact not_congr (eval_transfer hrow heq hle hadd p hs)
  | .conj p q, hs => by
      simp only [Matrix.eval]
      exact and_congr (eval_transfer hrow heq hle hadd p hs.1)
        (eval_transfer hrow heq hle hadd q hs.2)

/-! ## `≤₁` below `ω^ω` is trivial -/

/-- Lower bound (the argument of `TrackA.ReflectSucc`, for any proper `≤₁`-successor). -/
theorem omega_pow_omega_le_of_reach_lt (hR : presents allowed true R) (h1 : allowed 1)
    {a c : Ord} (ha : 0 < a) (hlt : a < c) (hr : R 1 a c) : ω ^ ω ≤ a := by
  have hone : 1 < a := by
    rcases lt_or_eq_of_le (Order.one_le_iff_pos.2 ha) with h | h
    · exact h
    · exact absurd (by rw [← h, zero_add]) (not_succ_of_reach hR h1 hr hlt 0)
  have hpow : ∀ n : ℕ, ω ^ (n : Ordinal.{0}) < a := by
    intro n
    induction n with
    | zero => simpa using hone
    | succ n ih =>
      rw [Nat.cast_succ, opow_add, opow_one]
      exact mul_omega0_lt_of_reach hR h1 hr hlt ih
  by_contra hc
  obtain ⟨c, hc', hac⟩ :=
    (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).1 (not_le.1 hc)
  obtain ⟨n, rfl⟩ := lt_omega0.1 hc'
  exact absurd (hpow n) (not_lt.2 hac.le)

/-- `0` has no proper `≤₁`-successor (`∃ u. u = u` holds below every `c > 0`). -/
theorem not_reach_zero (hR : presents allowed true R) (h1 : allowed 1) {c : Ord}
    (hc : 0 < c) : ¬ R 1 0 c := by
  intro hr
  obtain ⟨t', ht', _⟩ := pull hR h1 hr 1 0 (.eqn 0 0) (by simp [Matrix.inScope])
    (fun _ => 0) (by intro i hi; omega) (fun _ => 0) (fun _ => hc) (by simp [Matrix.eval])
  exact not_lt_zero (ht' 0)

theorem row_le (hR : presents allowed true R) {k : ℕ} (hk : 0 < k) (hal : allowed k)
    {a b : Ord} (h : R k a b) : a ≤ b :=
  ((hR.2 k hk hal a b).1 h).1

theorem row_refl (hR : presents allowed true R) {k : ℕ} (hk : 0 < k) (hal : allowed k)
    (a : Ord) : R k a a :=
  (hR.2 k hk hal a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem row_one_of_row (hR : presents allowed true R) (h1 : allowed 1) {k : ℕ} (hk : 0 < k)
    (hal : allowed k) {a b : Ord} (h : R k a b) : R 1 a b := by
  have h' := (hR.2 k hk hal a b).1 h
  exact (hR.2 1 one_pos h1 a b).2
    ⟨h'.1, fun blocks hlen => h'.2 blocks (hlen.trans (by omega))⟩

/-- Below `ω^ω`, `≤₁` is equality. -/
theorem eq_of_reach_small (hR : presents allowed true R) (h1 : allowed 1) {a c : Ord}
    (ha : a < ω ^ ω) (hr : R 1 a c) : a = c := by
  rcases lt_or_eq_of_le (row_le hR one_pos h1 hr) with hlt | heq
  · rcases eq_or_ne a 0 with h0 | h0
    · subst h0; exact absurd hr (not_reach_zero hR h1 hlt)
    · exact absurd ha (not_lt.2
        (omega_pow_omega_le_of_reach_lt hR h1 (pos_iff_ne_zero.2 h0) hlt hr))
  · exact heq

/-- On ordinals `≤ ω^ω` every allowed row `k ≥ 1` is equality. -/
theorem row_iff_eq (hR : presents allowed true R) (h1 : allowed 1) {k : ℕ} (hk : 0 < k)
    (hal : allowed k) {a b : Ord} (ha : a ≤ ω ^ ω) (hb : b ≤ ω ^ ω) : R k a b ↔ a = b := by
  constructor
  · intro h
    have hab := row_le hR hk hal h
    rcases lt_or_eq_of_le ha with ha' | ha'
    · exact eq_of_reach_small hR h1 ha' (row_one_of_row hR h1 hk hal h)
    · exact le_antisymm hab (ha' ▸ hb)
  · rintro rfl; exact row_refl hR hk hal a

/-! ## The shift `ω^ω ↦ ω^M` -/

/-- Send `ω^ω` to `ω^M`, fix everything else. -/
noncomputable def shift (M : ℕ) (a : Ord) : Ord := if a = ω ^ ω then ω ^ (M : Ord) else a

/-- The domain of the shift: `ω^ω` itself or below `ω^M`. -/
def Dom (M : ℕ) (a : Ord) : Prop := a = ω ^ ω ∨ a < ω ^ (M : Ord)

theorem omega_pow_nat_lt (M : ℕ) : ω ^ (M : Ord) < ω ^ ω :=
  (opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_omega0 M)

theorem shift_lt {M : ℕ} {a : Ord} (h : Dom M a) : shift M a < ω ^ ω := by
  unfold shift
  rcases h with h | h
  · simp only [h, if_true]; exact omega_pow_nat_lt M
  · have : a ≠ ω ^ ω := (h.trans (omega_pow_nat_lt M)).ne
    simp [this, h.trans (omega_pow_nat_lt M)]

theorem dom_le {M : ℕ} {a : Ord} (h : Dom M a) : a ≤ ω ^ ω := by
  rcases h with h | h
  · exact h.le
  · exact (h.trans (omega_pow_nat_lt M)).le

theorem shift_small {M : ℕ} {a : Ord} (h : a < ω ^ ω) : shift M a = a := by
  simp [shift, h.ne]

theorem shift_le_iff {M : ℕ} {a b : Ord} (ha : Dom M a) (hb : Dom M b) :
    a ≤ b ↔ shift M a ≤ shift M b := by
  have hQP := omega_pow_nat_lt M
  unfold shift
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · simp [ha, hb]
  · have hb' : b ≠ ω ^ ω := (hb.trans hQP).ne
    simp only [ha, hb', if_true, if_false]
    exact ⟨fun h => absurd (h.trans_lt (hb.trans hQP)) (lt_irrefl _),
      fun h => absurd (h.trans_lt hb) (lt_irrefl _)⟩
  · have ha' : a ≠ ω ^ ω := (ha.trans hQP).ne
    simp only [hb, ha', if_true, if_false]
    exact ⟨fun _ => ha.le, fun _ => (ha.trans hQP).le⟩
  · have ha' : a ≠ ω ^ ω := (ha.trans hQP).ne
    have hb' : b ≠ ω ^ ω := (hb.trans hQP).ne
    simp only [ha', hb', if_false]

theorem shift_eq_iff {M : ℕ} {a b : Ord} (ha : Dom M a) (hb : Dom M b) :
    a = b ↔ shift M a = shift M b := by
  rw [le_antisymm_iff, le_antisymm_iff, shift_le_iff ha hb, shift_le_iff hb ha]

/-- The additive case: `P = ω^ω`, `Q = ω^M` both principal, `Q < P`, small values `< Q`. -/
theorem shift_add_iff {M : ℕ} {a b c : Ord} (ha : Dom M a) (hb : Dom M b) (hc : Dom M c) :
    a + b = c ↔ shift M a + shift M b = shift M c := by
  have hQP := omega_pow_nat_lt M
  have hP := isPrincipal_add_omega0_opow ω
  have hQ := isPrincipal_add_omega0_opow (M : Ord)
  have hPpos : (0 : Ord) < ω ^ ω := opow_pos _ omega0_pos
  have hQpos : (0 : Ord) < ω ^ (M : Ord) := opow_pos _ omega0_pos
  unfold shift
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  -- a = P, b = P
  · simp only [ha, hb, hc, if_true]
    constructor
    · intro h; exact absurd h (lt_add_of_pos_right _ hPpos).ne'
    · intro h; exact absurd h (lt_add_of_pos_right _ hQpos).ne'
  · have hc' : c ≠ ω ^ ω := (hc.trans hQP).ne
    simp only [ha, hb, hc', if_true, if_false]
    constructor
    · intro h; rw [← h] at hc
      exact absurd (hc.trans hQP) (not_lt.2 (le_self_add))
    · intro h; rw [← h] at hc
      exact absurd hc (not_lt.2 (le_self_add))
  -- a = P, b small
  · have hb' : b ≠ ω ^ ω := (hb.trans hQP).ne
    simp only [ha, hb', hc, if_true, if_false]
    constructor
    · intro h
      have : b = 0 := by
        have h' : ω ^ ω + b = ω ^ ω + 0 := by rw [h, add_zero]
        exact (add_left_cancel_iff).1 h'
      simp [this]
    · intro h
      have : b = 0 := by
        have h' : ω ^ (M : Ord) + b = ω ^ (M : Ord) + 0 := by rw [h, add_zero]
        exact (add_left_cancel_iff).1 h'
      simp [this]
  · have hb' : b ≠ ω ^ ω := (hb.trans hQP).ne
    have hc' : c ≠ ω ^ ω := (hc.trans hQP).ne
    simp only [ha, hb', hc', if_true, if_false]
    constructor
    · intro h; rw [← h] at hc
      exact absurd (hc.trans hQP) (not_lt.2 (le_self_add))
    · intro h; rw [← h] at hc
      exact absurd hc (not_lt.2 (le_self_add))
  -- a small, b = P
  · have ha' : a ≠ ω ^ ω := (ha.trans hQP).ne
    simp only [ha', hb, hc, if_true, if_false]
    exact ⟨fun _ => hQ.add_eq_right ha, fun _ => hP.add_eq_right (ha.trans hQP)⟩
  · have ha' : a ≠ ω ^ ω := (ha.trans hQP).ne
    have hc' : c ≠ ω ^ ω := (hc.trans hQP).ne
    simp only [ha', hb, hc', if_true, if_false]
    rw [hP.add_eq_right (ha.trans hQP), hQ.add_eq_right ha]
    exact ⟨fun h => absurd h.symm hc', fun h => absurd (h ▸ hc) (lt_irrefl _)⟩
  -- a, b small
  · have ha' : a ≠ ω ^ ω := (ha.trans hQP).ne
    have hb' : b ≠ ω ^ ω := (hb.trans hQP).ne
    simp only [ha', hb', hc, if_true, if_false]
    have hab : a + b < ω ^ (M : Ord) := hQ ha hb
    exact ⟨fun h => absurd (h ▸ hab.trans hQP) (lt_irrefl _),
      fun h => absurd (h ▸ hab) (lt_irrefl _)⟩
  · have ha' : a ≠ ω ^ ω := (ha.trans hQP).ne
    have hb' : b ≠ ω ^ ω := (hb.trans hQP).ne
    have hc' : c ≠ ω ^ ω := (hc.trans hQP).ne
    simp only [ha', hb', hc', if_false]

/-- Finitely many values below `ω^ω` lie below some `ω^M`. -/
theorem exists_bound (w : ℕ → Ord) :
    ∀ m : ℕ, ∃ M : ℕ, ∀ i < m, w i < ω ^ ω → w i < ω ^ (M : Ord)
  | 0 => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | m + 1 => by
    obtain ⟨M, hM⟩ := exists_bound w m
    by_cases hw : w m < ω ^ ω
    · obtain ⟨c, hc', hwc⟩ :=
        (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).1 hw
      obtain ⟨N, rfl⟩ := lt_omega0.1 hc'
      refine ⟨max M N, fun i hi hwi => ?_⟩
      have hmono : ∀ K, K ≤ max M N → ω ^ (K : Ord) ≤ ω ^ ((max M N : ℕ) : Ord) :=
        fun K hK => opow_le_opow_right omega0_pos (by exact_mod_cast hK)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact (hM i hi hwi).trans_le (hmono M (le_max_left _ _))
      · exact hwc.trans_le (hmono N (le_max_right _ _))
    · exact ⟨M, fun i hi hwi => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hM i hi hwi
        · exact absurd hwi hw⟩

/-- Atom transfer along the shift, for values `≤ ω^ω`. -/
theorem eval_shift (hR : presents allowed true R) (h1 : allowed 1) {M m : ℕ} {w w' : ℕ → Ord}
    (hd : ∀ i < m, Dom M (w i)) (hw' : ∀ i < m, w' i = shift M (w i)) (p : Matrix)
    (hs : p.inScope m) : p.eval R allowed true w ↔ p.eval R allowed true w' := by
  have hE : ∀ i j, i < m → j < m → (w i = w j ↔ w' i = w' j) := fun i j hi hj => by
    rw [hw' i hi, hw' j hj]; exact shift_eq_iff (hd i hi) (hd j hj)
  have hL : ∀ i j, i < m → j < m → (w i ≤ w j ↔ w' i ≤ w' j) := fun i j hi hj => by
    rw [hw' i hi, hw' j hj]; exact shift_le_iff (hd i hi) (hd j hj)
  refine eval_transfer (fun k i j hi hj => ?_) hE hL (fun i j l hi hj hl => ?_) p hs
  · refine and_congr_right fun hal => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hR.1, hR.1]; exact hL i j hi hj
    · rw [row_iff_eq hR h1 hk hal (dom_le (hd i hi)) (dom_le (hd j hj)),
        row_iff_eq hR h1 hk hal (hw' i hi ▸ (shift_lt (hd i hi)).le)
          (hw' j hj ▸ (shift_lt (hd j hj)).le)]
      exact hE i j hi hj
  · rw [hw' i hi, hw' j hj, hw' l hl]
    exact shift_add_iff (hd i hi) (hd j hj) (hd l hl)

/-! ## The theorem -/

/-- **Upper half, first point**: `ω^ω ≤₁ ω^ω + 1`, for every presenting row system. -/
theorem reach_omega_pow_omega_succ (hR : presents allowed true R) (h1 : allowed 1) :
    R 1 (ω ^ ω) (ω ^ ω + 1) := by
  rw [hR.2 1 one_pos h1]
  refine ⟨le_self_add, fun blocks hlen n p hs v hv => ?_⟩
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [k], _ =>
    rw [sigma_single, sigma_single]
    constructor
    · rintro ⟨t, ht, hn⟩; exact ⟨t, fun i => (ht i).trans (lt_add_one _), hn⟩
    · rintro ⟨t, ht, hn⟩
      have hs' : p.inScope (k + n) := by simpa using hs
      obtain ⟨M, hM⟩ := exists_bound (env k t v) (k + n)
      have hle : ∀ i < k + n, env k t v i ≤ ω ^ ω := by
        intro i hi
        unfold env
        split_ifs with h
        · exact Order.lt_add_one_iff.1 (ht _)
        · exact (hv _ (by omega)).le
      have hd : ∀ i < k + n, Dom M (env k t v i) := by
        intro i hi
        rcases lt_or_eq_of_le (hle i hi) with h | h
        · exact Or.inr (hM i hi h)
        · exact Or.inl h
      have hw' : ∀ i < k + n, env k (fun j => shift M (t j)) v i = shift M (env k t v i) := by
        intro i hi
        unfold env
        split_ifs with h
        · rfl
        · exact (shift_small (hv _ (by omega))).symm
      refine ⟨fun j => shift M (t j), fun j => ?_, fun hp => hn ?_⟩
      · have := shift_lt (hd j (by omega))
        simpa [env] using this
      · exact (eval_shift hR h1 hd hw' p hs').2 hp
  | _ :: _ :: _, h => simp at h

/-- `ω^ω` is the least positive point reaching its successor. -/
theorem isLeast_reach_succ (hR : presents allowed true R) (h1 : allowed 1) :
    IsLeast {a : Ord | 0 < a ∧ R 1 a (a + 1)} (ω ^ ω) :=
  ⟨⟨opow_pos _ omega0_pos, reach_omega_pow_omega_succ hR h1⟩,
    fun _ ⟨ha, hr⟩ => omega_pow_omega_le_of_reach_lt hR h1 ha (lt_add_one _) hr⟩

/-- The canonical relation of N27, unconditionally. -/
theorem canon_reach_omega_pow_omega_succ :
    Proofs.N27.canon (· ≤ 1) true 1 (ω ^ ω) (ω ^ ω + 1) :=
  reach_omega_pow_omega_succ (Proofs.N27.presents_canon _ _) (by decide)

end LogicUnity.Lanes.OpusA3

#print axioms LogicUnity.Lanes.OpusA3.eval_transfer
#print axioms LogicUnity.Lanes.OpusA3.eq_of_reach_small
#print axioms LogicUnity.Lanes.OpusA3.row_iff_eq
#print axioms LogicUnity.Lanes.OpusA3.reach_omega_pow_omega_succ
#print axioms LogicUnity.Lanes.OpusA3.isLeast_reach_succ
#print axioms LogicUnity.Lanes.OpusA3.canon_reach_omega_pow_omega_succ
