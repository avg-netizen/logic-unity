import LogicUnity.CrossRepo.RoadFoothillBaseFree

/-!
# Rule M over the ordinals: moving blocks and labels keeps all relations except those of the powers

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

Every ordinal `> 0` is `pt b k r = ω ^ b * k + r` with `r < ω ^ b` and `1 ≤ k < ω`: the power for `k = 1`, `r = 0`, a value for `k = 1`,
`r > 0`, the code of `r` for `k = 2`, a free point without a label for `3 ≤ k`. `Good B L β σ` says that `β` moves the blocks and `σ` the
remainders, in order, into the blocks again, with `≤₁` over the order alone kept by `σ`, "next block" kept by `β`, and nothing moved below `ε₀`.

* `move_lt`, `move_P`: the map `pt b k r ↦ pt (β b) k (σ r)` keeps the order and the relation of rule M.
* `move_R`: it keeps `≤₁` from each point that is not a power, in both directions; a value has to have a code in the set, and a point
  `y * 2` a limit `y` on both sides.
* `move`: **so it is an exact copy as soon as it keeps `≤₁` from the powers.**
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Move

open Ordinal
open Jump (Cp ResP Gr)
open Region (refl le trans)
open Label (LimP labM labM_le labM_code)
open Free
open RoadFoothillsPlaceMod (All eps_ne)
open RoadFoothillsRule (O add_pow pow_mono pow_lt)

noncomputable def pt (b : O) (k : ℕ) (r : O) : O := ω ^ b * k + r

variable {b b' r r' : O} {k k' : ℕ}

theorem pt_ge (hk : 1 ≤ k) : ω ^ b ≤ pt b k r := by
  have : (1 : O) ≤ k := by exact_mod_cast hk
  calc ω ^ b = ω ^ b * 1 := (mul_one _).symm
    _ ≤ ω ^ b * k := mul_le_mul_right this _
    _ ≤ _ := le_self_add

theorem pt_next (hr : r < ω ^ b) : pt b k r < ω ^ (b + 1) := mul_lt k (hr.trans (pow_lt (lt_add_one b)))

theorem pt_lt (hk : 1 ≤ k) (hk' : 1 ≤ k') (hr : r < ω ^ b) (hr' : r' < ω ^ b') :
    pt b k r < pt b' k' r' ↔ b < b' ∨ b = b' ∧ (k < k' ∨ k = k' ∧ r < r') := by
  have A : ∀ {b b' r r' : O} {k k' : ℕ}, 1 ≤ k' → r < ω ^ b → b < b' → pt b k r < pt b' k' r' := fun hk' hr l =>
    ((pt_next hr).trans_le (pow_mono (Order.add_one_le_of_lt l))).trans_le (pt_ge hk')
  have B : ∀ {b r r' : O} {k k' : ℕ}, r < ω ^ b → k < k' → pt b k r < pt b k' r' := fun {b r r' k k'} hr l => by
    have h1 : ((k + 1 : ℕ) : O) ≤ k' := by exact_mod_cast l
    calc pt b k r < ω ^ b * k + ω ^ b := (add_lt_add_iff_left _).2 hr
      _ = ω ^ b * ((k + 1 : ℕ) : O) := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      _ ≤ ω ^ b * k' := mul_le_mul_right h1 _
      _ ≤ _ := le_self_add
  rcases lt_trichotomy b b' with l | rfl | l
  · exact iff_of_true (A hk' hr l) (.inl l)
  · rcases lt_trichotomy k k' with m | rfl | m
    · exact iff_of_true (B hr m) (.inr ⟨rfl, .inl m⟩)
    · simp [pt]
    · refine iff_of_false (B hr' m).not_gt ?_
      rintro (q | ⟨-, q | ⟨q, -⟩⟩)
      exacts [lt_irrefl _ q, q.not_gt m, m.ne' q]
  · refine iff_of_false (A hk hr' l).not_gt ?_
    rintro (q | ⟨q, -⟩)
    exacts [q.not_gt l, l.ne' q]

theorem pt_eq (hk : 1 ≤ k) (hk' : 1 ≤ k') (hr : r < ω ^ b) (hr' : r' < ω ^ b') : pt b k r = pt b' k' r' ↔ b = b' ∧ k = k' ∧ r = r' := by
  constructor
  · intro e
    have h1 : ¬ pt b k r < pt b' k' r' := e.not_lt
    have h2 : ¬ pt b' k' r' < pt b k r := e.not_gt
    rw [pt_lt hk hk' hr hr'] at h1
    rw [pt_lt hk' hk hr' hr] at h2
    simp only [not_or, not_and, not_lt] at h1 h2
    have e1 : b = b' := le_antisymm h2.1 h1.1
    have e2 : k = k' := le_antisymm (h2.2 e1.symm).1 (h1.2 e1).1
    exact ⟨e1, e2, le_antisymm ((h2.2 e1.symm).2 e2.symm) ((h1.2 e1).2 e2)⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem pt_pow : pt b 1 0 = ω ^ b := by simp [pt]

theorem lab_pt (hk : 1 ≤ k) (hr : r < ω ^ b) : labM (pt b k r) = if k = 2 then r else 0 := by
  by_cases k2 : k = 2
  · subst k2; rw [if_pos rfl]; simpa [pt] using labM_code hr
  · rw [if_neg k2]
    have e : log ω (pt b k r) = b := by
      have : (k : O) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk)
      rw [pt, log_opow_mul_add one_lt_omega0 this hr, log_eq_zero (by exact_mod_cast natCast_lt_omega0 k), add_zero]
    rw [labM, e]
    split_ifs with q
    · have l : pt b k r < pt b 3 0 := by simpa [pt] using q
      rw [pt_lt hk (by norm_num) hr (opow_pos _ omega0_pos)] at l
      have : k = 1 := by
        rcases l with l | ⟨-, l | ⟨-, l⟩⟩
        · exact absurd l (lt_irrefl _)
        · omega
        · exact absurd l not_lt_zero
      subst this
      refine Ordinal.sub_eq_zero_iff_le.2 ?_
      have : pt b 1 r < pt b 2 0 := (pt_lt le_rfl (by norm_num) hr (opow_pos _ omega0_pos)).2 (.inr ⟨rfl, .inl (by norm_num)⟩)
      simpa [pt] using this.le
    · rfl

/-- A power among the points. -/
theorem pt_mem (hk : 1 ≤ k) (hr : r < ω ^ b) (hb : 1 ≤ b) : pt b k r ∈ Label.Pow ↔ k = 1 ∧ r = 0 := by
  constructor
  · rintro ⟨c, -, e⟩
    rw [← pt_pow, pt_eq hk le_rfl hr (opow_pos _ omega0_pos)] at e
    exact e.2
  · rintro ⟨rfl, rfl⟩; rw [pt_pow]; exact ⟨b, hb, rfl⟩

/-! ### Maps of blocks and labels -/

structure Good (B L : Set O) (β σ : O → O) : Prop where
  bm : ∀ a ∈ B, ∀ b ∈ B, a < b → β a < β b
  b1 : ∀ b ∈ B, 1 ≤ b → 1 ≤ β b
  bn : ∀ a ∈ B, ∀ b ∈ B, b = a + 1 ↔ β b = β a + 1
  bl : ∀ b ∈ B, b < ε₀ → β b = b
  bh : ∀ b ∈ B, ε₀ ≤ b → ε₀ ≤ β b
  sm : ∀ r ∈ L, ∀ s ∈ L, r < s → σ r < σ s
  sb : ∀ r ∈ L, ∀ b ∈ B, r < ω ^ b → σ r < ω ^ β b
  sl : ∀ r ∈ L, r < ε₀ → σ r = r
  sh : ∀ r ∈ L, ε₀ ≤ r → ε₀ ≤ σ r
  sa : ∀ r ∈ L, ∀ s ∈ L, r ≠ 0 → (All 0 r s ↔ All 0 (σ r) (σ s))
  se : ∀ r ∈ L, r % ε₀ = 0 ↔ σ r % ε₀ = 0

/-- A name of a point: block, factor and remainder. -/
structure Nm (B L : Set O) (b : O) (k : ℕ) (r : O) : Prop where
  bB : b ∈ B
  b1 : 1 ≤ b
  k1 : 1 ≤ k
  rL : r ∈ L
  rb : r < ω ^ b

variable {B L : Set O} {β σ : O → O}

theorem mono_iff {S : Set O} {f : O → O} (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {a b : O} (ha : a ∈ S) (hb : b ∈ S) : (a < b ↔ f a < f b) ∧ (a = b ↔ f a = f b) := by
  rcases lt_trichotomy a b with l | rfl | l
  · have := hf a ha b hb l
    exact ⟨iff_of_true l this, iff_of_false l.ne this.ne⟩
  · simp
  · have := hf b hb a ha l
    exact ⟨iff_of_false l.not_gt this.not_gt, iff_of_false l.ne' this.ne'⟩

theorem Good.nm (g : Good B L β σ) (x : Nm B L b k r) : Nm (β '' B) (σ '' L) (β b) k (σ r) :=
  ⟨⟨b, x.bB, rfl⟩, g.b1 b x.bB x.b1, x.k1, ⟨r, x.rL, rfl⟩, g.sb r x.rL b x.bB x.rb⟩

theorem Good.zero (g : Good B L β σ) (hr : r ∈ L) : r = 0 ↔ σ r = 0 := by
  constructor
  · rintro rfl; exact g.sl 0 hr (epsilon_pos 0)
  · intro e
    rcases lt_or_ge r ε₀ with l | l
    · rw [← g.sl r hr l, e]
    · have := g.sh r hr l; rw [e] at this; exact absurd this (epsilon_pos 0).not_ge

theorem Good.one (g : Good B L β σ) (hr : r ∈ L) : r = 1 ↔ σ r = 1 := by
  have e1 : (1 : O) < ε₀ := by exact_mod_cast natCast_lt_epsilon 1 0
  constructor
  · rintro rfl; exact g.sl 1 hr e1
  · intro e
    rcases lt_or_ge r ε₀ with l | l
    · rw [← g.sl r hr l, e]
    · have := g.sh r hr l; rw [e] at this; exact absurd this e1.not_ge

/-- **The order is kept.** -/
theorem move_lt (g : Good B L β σ) (x : Nm B L b k r) (y : Nm B L b' k' r') : pt b k r < pt b' k' r' ↔ pt (β b) k (σ r) < pt (β b') k' (σ r') := by
  rw [pt_lt x.k1 y.k1 x.rb y.rb, pt_lt x.k1 y.k1 (g.nm x).rb (g.nm y).rb, (mono_iff g.bm x.bB y.bB).1, (mono_iff g.bm x.bB y.bB).2,
    (mono_iff g.sm x.rL y.rL).1]

theorem P_iff {c s : O} {l : ℕ} (x : Nm B L b k r) (y : Nm B L b' k' r') (z : Nm B L c l s) :
    Gr Label.Pow (fun x y => y + labM x) (pt b k r) (pt b' k' r') (pt c l s) ↔
      pt b k r < pt b' k' r' ∧ (k' = 1 ∧ r' = 0) ∧ c = b' ∧ l = 1 ∧ s = if k = 2 then r else 0 := by
  refine and_congr_right fun q => ?_
  rw [pt_mem y.k1 y.rb y.b1]
  refine and_congr_right ?_
  rintro ⟨rfl, rfl⟩
  have lr : (if k = 2 then r else 0) < ω ^ b' := by
    split_ifs
    · refine x.rb.trans_le (pow_mono ?_)
      rcases (pt_lt x.k1 y.k1 x.rb y.rb).1 q with q | ⟨q, -⟩
      exacts [q.le, q.le]
    · exact opow_pos _ omega0_pos
  show pt c l s = pt b' 1 0 + labM (pt b k r) ↔ _
  rw [lab_pt x.k1 x.rb, ← pt_eq z.k1 le_rfl z.rb lr]
  simp [pt]

/-- **The relation of rule M is kept.** -/
theorem move_P (g : Good B L β σ) {c s : O} {l : ℕ} (x : Nm B L b k r) (y : Nm B L b' k' r') (z : Nm B L c l s) :
    Gr Label.Pow (fun x y => y + labM x) (pt b k r) (pt b' k' r') (pt c l s) ↔
      Gr Label.Pow (fun x y => y + labM x) (pt (β b) k (σ r)) (pt (β b') k' (σ r')) (pt (β c) l (σ s)) := by
  rw [P_iff x y z, P_iff (g.nm x) (g.nm y) (g.nm z), move_lt g x y, g.zero y.rL, (mono_iff g.bm z.bB y.bB).2]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  split_ifs
  · exact (mono_iff g.sm z.rL x.rL).2
  · exact g.zero z.rL

/-! ### `≤₁` from the points that are not powers -/

theorem eps_pow (hb : ε₀ ≤ b) : ∃ ν, (ω : O) ^ b = ε₀ * ν ∧ ν ≠ 0 := by
  obtain ⟨c, rfl⟩ := exists_add_of_le hb
  exact ⟨ω ^ c, by rw [opow_add, omega0_opow_epsilon], (opow_pos _ omega0_pos).ne'⟩

/-- The relation of the order alone, for two positions in a block `b ≥ ε₀`. -/
theorem all_pos (hb : ε₀ ≤ b) {j j' : ℕ} (hr : r < ω ^ b) (hr' : r' < ω ^ b) (h0 : j ≠ 0 ∨ r ≠ 0) :
    All 0 (ω ^ b * j + r) (ω ^ b * j' + r') ↔ (j < j' ∧ r % ε₀ = 0) ∨ j = j' ∧ ((r = 0) ∨ (r ≠ 0 ∧ All 0 r r')) := by
  obtain ⟨ν, hν, ν0⟩ := eps_pow hb
  have em : ∀ (j : ℕ) (r : O), (ω ^ b * j + r) % ε₀ = r % ε₀ := fun j r => by rw [hν, mul_assoc, mul_add_mod_self]
  have ed : ∀ (j : ℕ) (r : O), (ω ^ b * j + r) / ε₀ = ν * j + r / ε₀ := fun j r => by rw [hν, mul_assoc, mul_add_div _ eps_ne]
  have n0 : ω ^ b * (j : O) + r ≠ 0 := by
    intro e
    have h1 : ω ^ b * (j : O) = 0 := le_antisymm (le_self_add.trans e.le) zero_le
    have h2 : r = 0 := le_antisymm (le_add_self.trans e.le) zero_le
    rcases mul_eq_zero.1 h1 with h | h
    · exact (opow_pos _ omega0_pos).ne' h
    · exact h0.elim (fun q => q (by exact_mod_cast h)) fun q => q h2
  have B : ∀ {r r' : O} {j j' : ℕ}, r < ω ^ b → j < j' → ω ^ b * j + r < ω ^ b * j' := fun {r r' j j'} hr l => by
    have h1 : ((j + 1 : ℕ) : O) ≤ j' := by exact_mod_cast l
    calc ω ^ b * j + r < ω ^ b * j + ω ^ b := (add_lt_add_iff_left _).2 hr
      _ = ω ^ b * ((j + 1 : ℕ) : O) := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      _ ≤ ω ^ b * j' := mul_le_mul_right h1 _
  rcases lt_trichotomy j j' with l | rfl | l
  · have l1 := B (r' := 0) hr l
    have l2 : ω ^ b * j + r < ω ^ b * j' + r' := l1.trans_le le_self_add
    simp only [l, true_and, l.ne, false_and, or_false]
    constructor
    · rintro ⟨-, h | h | h⟩
      · exact absurd h l2.ne
      · rw [em] at h; exact h.2
      · exfalso
        have h2 := h.2.1
        have l3 : (ω ^ b * j + r) / ε₀ < ν * j' := by
          rw [← lt_mul_iff_div_lt eps_ne, ← mul_assoc, ← hν]; exact l1
        rw [h2, ed] at l3
        exact absurd l3 (not_lt.2 le_self_add)
    · exact fun h => ⟨l2.le, .inr (.inl ⟨n0, by rw [em]; exact h⟩)⟩
  · simp only [lt_irrefl, false_and, true_and, false_or]
    by_cases r0 : r = 0
    · subst r0
      simp only [true_or, iff_true]
      exact ⟨by simp, .inr (.inl ⟨n0, by rw [em]; simp⟩)⟩
    · simp only [r0, false_or, ne_eq, not_false_iff, true_and]
      simp only [All, em, ed, add_le_add_iff_left, add_right_inj, ne_eq, n0, r0, not_false_iff, true_and]
  · refine iff_of_false (fun h => ?_) ?_
    · exact absurd h.1 (not_le.2 ((B (r' := 0) hr' l).trans_le le_self_add))
    · rintro (h | h)
      exacts [h.1.not_gt l, l.ne' h.1]

theorem pos_keep (g : Good B L β σ) (hb : b ∈ B) (hrL : r ∈ L) (hrL' : r' ∈ L) (hr : r < ω ^ b) (hr' : r' < ω ^ b) {j j' : ℕ} (h0 : j ≠ 0 ∨ r ≠ 0) :
    All 0 (ω ^ b * j + r) (ω ^ b * j' + r') ↔ All 0 (ω ^ β b * j + σ r) (ω ^ β b * j' + σ r') := by
  rcases lt_or_ge b ε₀ with l | l
  · have e : (ω : O) ^ b < ε₀ := RoadFoothillsRule.pow_eps l
    rw [g.bl b hb l, g.sl r hrL (hr.trans e), g.sl r' hrL' (hr'.trans e)]
  · rw [all_pos l hr hr' h0, all_pos (g.bh b hb l) (g.sb r hrL b hb hr) (g.sb r' hrL' b hb hr') (h0.imp id fun q e => q ((g.zero hrL).2 e))]
    rw [← g.zero hrL, ← g.se r hrL]
    refine or_congr Iff.rfl (and_congr_right fun _ => or_congr Iff.rfl ?_)
    rw [Ne, Ne, ← g.zero hrL]
    exact and_congr_right fun q => g.sa r hrL r' hrL' q

/-- The points whose relations are kept: no power; a value has a code in the set; for `y * 2` the power `y` is a limit on both sides. -/
def Fine (B : Set O) (β : O → O) (b : O) (k : ℕ) (r : O) : Prop :=
  (k = 1 ∧ r ≠ 0 ∧ ∃ c ∈ B, c < b ∧ 1 ≤ c ∧ r < ω ^ c) ∨ (k = 2 ∧ r = 0 ∧ LimP (ω ^ b) ∧ LimP (ω ^ β b)) ∨ (k = 2 ∧ r ≠ 0) ∨ 3 ≤ k

variable {R : O → O → Prop}

theorem value_iff (h : ResP (Gr Label.Pow fun x y => y + labM x) R) {c y : O} (b1 : 1 ≤ b) (r0 : r ≠ 0) (cb : c < b) (hc : r < ω ^ c) :
    R (pt b 1 r) y ↔ pt b 1 r = y := by
  refine ⟨fun q => ?_, fun e => e ▸ refl h _⟩
  have x1 : ω ^ c * 2 + r < ω ^ b := (by simpa [pt] using pt_next (b := c) (k := 2) hc : ω ^ c * 2 + r < ω ^ (c + 1)).trans_le (pow_mono (Order.add_one_le_of_lt cb))
  have e : pt b 1 r = ω ^ b + labM (ω ^ c * 2 + r) := by rw [labM_code hc]; simp [pt]
  rw [e] at q ⊢
  exact (value_tied h (pow_mem b1) x1 (by rw [labM_code hc]; exact pos_iff_ne_zero.2 r0) q).symm

/-- From a position `> 0` behind `y * 2`, all cases. -/
theorem free_iff (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (x : Nm B L b (2 + k) r) (y : Nm B L b' k' r') (h0 : k ≠ 0 ∨ r ≠ 0) :
    R (pt b (2 + k) r) (pt b' k' r') ↔ (b' = b ∧ ∃ j, k' = 2 + j ∧ All 0 (ω ^ b * k + r) (ω ^ b * j + r')) ∨
      (b' = b + 1 ∧ (k' = 1 ∧ r' = 0) ∧ (ω ^ b * k + r) % ε₀ = 0) := by
  have e : ∀ (j : ℕ) (s : O), pt b (2 + j) s = ω ^ b * (2 : ℕ) + (ω ^ b * j + s) := fun j s => by
    rw [pt, Nat.cast_add, mul_add, add_assoc]
  have α0 : 0 < ω ^ b * (k : O) + r := by
    rcases h0 with q | q
    · exact (mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.pos_of_ne_zero q)).trans_le le_self_add
    · exact (pos_iff_ne_zero.2 q).trans_le le_add_self
  have hα : ω ^ b * (k : O) + r < ω ^ (b + 1) := pt_next x.rb
  rcases lt_trichotomy b' b with l | rfl | l
  · refine iff_of_false (fun q => ?_) ?_
    · exact (le h q).not_gt ((pt_lt y.k1 x.k1 y.rb x.rb).2 (.inl l))
    · rintro (⟨q, -⟩ | ⟨q, -⟩)
      · exact l.ne q
      · exact (l.trans (lt_add_one b)).ne q
  · simp only [true_and, (lt_add_one b').ne, false_and, or_false]
    by_cases k2 : 2 ≤ k'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le k2
      rw [e, e, free_two h labM_le x.b1 (n := 2) le_rfl α0 hα (show ω ^ b' * (j : O) + r' < _ from pt_next y.rb)]
      exact ⟨fun q => ⟨j, rfl, q⟩, fun ⟨i, hi, q⟩ => by rwa [Nat.add_left_cancel hi]⟩
    · refine iff_of_false (fun q => ?_) fun ⟨j, hj, _⟩ => by omega
      exact (le h q).not_gt ((pt_lt y.k1 x.k1 y.rb x.rb).2 (.inr ⟨rfl, .inl (by omega)⟩))
  · simp only [l.ne', false_and, false_or]
    have l1 := Order.add_one_le_of_lt l
    have ge : ω ^ (b + 1) ≤ pt b' k' r' := (pow_mono l1).trans (pt_ge y.k1)
    rw [e]
    have E := end_two h labM_le x.b1 (n := 2) le_rfl α0 hα
    rcases ge.eq_or_lt with q | q
    · rw [← q, E]
      rw [← pt_pow, pt_eq le_rfl y.k1 (opow_pos _ omega0_pos) y.rb] at q
      exact ⟨fun q' => ⟨q.1.symm, ⟨q.2.1.symm, q.2.2.symm⟩, q'⟩, fun q' => q'.2.2⟩
    · refine iff_of_false (not_past h labM_le ?_ (mul_lt 2 hα) q) ?_
      · exact (start_ok labM_le (a := b) (n := 2) le_rfl).1.trans_le le_self_add
      · rintro ⟨rfl, ⟨rfl, rfl⟩, -⟩
        rw [pt_pow] at q; exact lt_irrefl _ q

theorem start_iff (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (lb : LimP (ω ^ b)) (x : Nm B L b 2 0) (y : Nm B L b' k' r') :
    R (pt b 2 0) (pt b' k' r') ↔ b' = b ∧ k' = 2 ∧ (r' = 0 ∨ r' = 1) := by
  have e : pt b 2 0 = ω ^ b * 2 := by simp [pt]
  have l1 : (1 : O) < ω ^ b := by simpa using pow_lt (zero_lt_one.trans_le x.b1)
  have e' : pt b 2 1 = ω ^ b * 2 + 1 := by simp [pt]
  rw [e, start_rule h lb]
  constructor
  · rintro ⟨h1, h2⟩
    have : pt b' k' r' = pt b 2 0 ∨ pt b' k' r' = pt b 2 1 := by
      rcases h1.eq_or_lt with q | q
      · exact .inl (by rw [e, q])
      · exact .inr (by rw [e']; exact le_antisymm h2 (Order.add_one_le_of_lt q))
    rcases this with q | q
    · rw [pt_eq y.k1 (by norm_num) y.rb x.rb] at q; exact ⟨q.1, q.2.1, .inl q.2.2⟩
    · rw [pt_eq y.k1 (by norm_num) y.rb l1] at q; exact ⟨q.1, q.2.1, .inr q.2.2⟩
  · rintro ⟨rfl, rfl, rfl | rfl⟩
    · rw [e]; exact ⟨le_rfl, le_self_add⟩
    · rw [e']; exact ⟨le_self_add, le_rfl⟩

/-- **`≤₁` from points that are not powers is kept.** -/
theorem move_R (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (g : Good B L β σ) (x : Nm B L b k r) (y : Nm B L b' k' r') (f : Fine B β b k r) :
    R (pt b k r) (pt b' k' r') ↔ R (pt (β b) k (σ r)) (pt (β b') k' (σ r')) := by
  have x' := g.nm x
  have y' := g.nm y
  have K : ∀ j, k = 2 + j → (j ≠ 0 ∨ r ≠ 0) → (R (pt b k r) (pt b' k' r') ↔ R (pt (β b) k (σ r)) (pt (β b') k' (σ r'))) := by
    rintro j rfl h0
    have h0' : j ≠ 0 ∨ σ r ≠ 0 := h0.imp id fun q e => q ((g.zero x.rL).2 e)
    rw [free_iff h x y h0, free_iff h x' y' h0']
    refine or_congr ?_ ?_
    · rw [(mono_iff g.bm y.bB x.bB).2]
      refine and_congr_right fun eb => exists_congr fun i => and_congr_right fun _ => ?_
      have eb := (mono_iff g.bm y.bB x.bB).2.2 eb
      exact pos_keep g x.bB x.rL y.rL x.rb (eb ▸ y.rb) h0
    · rw [g.bn b x.bB b' y.bB, g.zero y.rL]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      rcases lt_or_ge b ε₀ with l | l
      · rw [g.bl b x.bB l, g.sl r x.rL (x.rb.trans (RoadFoothillsRule.pow_eps l))]
      · obtain ⟨ν, hν, -⟩ := eps_pow l
        obtain ⟨μ, hμ, -⟩ := eps_pow (g.bh b x.bB l)
        rw [hν, hμ, mul_assoc, mul_assoc, mul_add_mod_self, mul_add_mod_self]
        exact g.se r x.rL
  rcases f with ⟨rfl, r0, c, cB, cb, c1, rc⟩ | ⟨rfl, rfl, l1, l2⟩ | ⟨rfl, r0⟩ | k3
  · rw [value_iff h x.b1 r0 cb rc, value_iff h x'.b1 (fun e => r0 ((g.zero x.rL).2 e)) (g.bm c cB b x.bB cb) (g.sb r x.rL c cB rc),
      pt_eq x.k1 y.k1 x.rb y.rb, pt_eq x.k1 y.k1 x'.rb y'.rb, (mono_iff g.bm x.bB y.bB).2, (mono_iff g.sm x.rL y.rL).2]
  · have s0 : σ 0 = 0 := (g.zero x.rL).1 rfl
    rw [s0] at x' ⊢
    rw [start_iff h l1 x y, start_iff h l2 x' y', (mono_iff g.bm y.bB x.bB).2, g.zero y.rL, g.one y.rL]
  · exact K 0 rfl (.inr r0)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    exact K j rfl (.inl (by omega))

/-- **An exact copy, if the powers keep their relations.** -/
theorem move (h : ResP (Gr Label.Pow fun x y => y + labM x) R) (g : Good B L β σ) {A : Type} (bl : A → O) (fc : A → ℕ) (rm : A → O)
    (nm : ∀ a, Nm B L (bl a) (fc a) (rm a)) (fine : ∀ a, (fc a = 1 ∧ rm a = 0) ∨ Fine B β (bl a) (fc a) (rm a))
    (pw : ∀ a, fc a = 1 → rm a = 0 → ∀ d, R (ω ^ bl a) (pt (bl d) (fc d) (rm d)) ↔ R (ω ^ β (bl a)) (pt (β (bl d)) (fc d) (σ (rm d)))) :
    Cp (Gr Label.Pow fun x y => y + labM x) R (fun a => pt (bl a) (fc a) (rm a)) fun a => pt (β (bl a)) (fc a) (σ (rm a)) := by
  refine ⟨fun a d => move_lt g (nm a) (nm d), fun a d e => move_P g (nm a) (nm d) (nm e), fun a d => ?_⟩
  rcases fine a with ⟨h1, h2⟩ | f
  · have s0 : σ 0 = 0 := (g.zero (h2 ▸ (nm a).rL)).1 rfl
    simp only [h1, h2, s0, pt_pow]
    exact pw a h1 h2 d
  · exact move_R h g (nm a) (nm d) f

/-- Each ordinal `> 0` has a name. -/
theorem exists_name {x : O} (h0 : x ≠ 0) : ∃ (b : O) (k : ℕ) (r : O), 1 ≤ k ∧ r < ω ^ b ∧ x = pt b k r := by
  have l : x / ω ^ log ω x < ω := div_opow_log_lt x one_lt_omega0
  obtain ⟨k, hk⟩ := lt_omega0.1 l
  refine ⟨log ω x, k, x % ω ^ log ω x, ?_, mod_lt _ (opow_pos _ omega0_pos).ne', ?_⟩
  · have : 0 < x / ω ^ log ω x := div_opow_log_pos ω h0
    rw [hk] at this
    exact_mod_cast Order.one_le_iff_pos.2 this
  · rw [pt, ← hk, div_add_mod]

end LogicUnity.CrossRepo.RoadFoothillBase.Move
