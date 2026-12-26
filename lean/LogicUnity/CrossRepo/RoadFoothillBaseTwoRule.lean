import LogicUnity.CrossRepo.RoadFoothillBaseTwo

/-!
# A rule `y + label` with two sorts of labels, over any class `D` of powers of `ω`

A foothill (region T, lane E, 26 December 2026), companion of `RoadFoothillBaseTwo`; nothing on the systems E and I,
nothing on orders 2 and 3.

`p (x, y) = y + lab D x y` for powers `y` of `ω` and `x < y`. Let `c` be a power of `ω` and `r < c`.
* `x = c·2 + r`, with a point of `D` in `(r, c]`: the label is `r`, at every `y`.
* `x = c·3 + r`, with no point of `D` in `(r, c]`: the label is `r`, if no point of `D` lies strictly between `x` and `y`.
* `x` a power: the label is `x`, if `y ∈ D` and no point of `D` lies strictly between `x` and `y`.
* `x = 1`: the label is `1` for `y ∈ D`.
In all other cases the label is `0`. `base2`: this rule satisfies `Base`; `rule_two`: so `two` applies to it.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Label

open Jump (Cp ResP)
open Ordinal

/-- No point of `D` strictly between `x` and `y`. -/
def Gap (D : Set Ordinal.{0}) (x y : Ordinal.{0}) : Prop := ∀ g ∈ D, x < g → y ≤ g

noncomputable def lp (x : Ordinal.{0}) : Ordinal.{0} := ω ^ log ω x

def S0 (D : Set Ordinal.{0}) (x : Ordinal.{0}) : Prop :=
  lp x * 2 < x ∧ x < lp x * 3 ∧ ∃ g ∈ D, x - lp x * 2 < g ∧ g ≤ lp x
def S1 (D : Set Ordinal.{0}) (x : Ordinal.{0}) : Prop :=
  lp x * 3 ≤ x ∧ x < lp x * 4 ∧ ∀ g ∈ D, g ≤ lp x → g ≤ x - lp x * 3

open Classical in
noncomputable def lab (D : Set Ordinal.{0}) (x y : Ordinal.{0}) : Ordinal.{0} :=
  if x = 1 then (if y ∈ D then 1 else 0)
  else if x ∈ Pow then (if y ∈ D ∧ Gap D x y then x else 0)
  else if S0 D x then x - lp x * 2
  else if S1 D x ∧ Gap D x y then x - lp x * 3
  else 0

def P2 (D : Set Ordinal.{0}) (x y z : Ordinal.{0}) : Prop := x < y ∧ y ∈ Pow ∧ z = y + lab D x y
def B2 (D : Set Ordinal.{0}) (a p : Ordinal.{0}) : Prop := S0 D a ∧ a - lp a * 2 = p

variable {D : Set Ordinal.{0}}

theorem sub_pos' {a b : Ordinal.{0}} (h : a < b) : 0 < b - a := by
  refine pos_iff_ne_zero.2 fun e => ?_
  have := Ordinal.add_sub_cancel_of_le h.le
  rw [e, add_zero] at this
  exact h.ne this

theorem lp_pos (x : Ordinal.{0}) : 0 < lp x := opow_pos _ omega0_pos
theorem lp_le {x : Ordinal.{0}} (h : x ≠ 0) : lp x ≤ x := opow_log_le_self ω h

theorem lp_code {a r : Ordinal.{0}} (n : ℕ) (hn : n ≠ 0) (hr : r < ω ^ a) : lp (ω ^ a * n + r) = ω ^ a := by
  rw [lp, log_opow_mul_add one_lt_omega0 (by exact_mod_cast hn) hr, log_eq_zero (natCast_lt_omega0 n), add_zero]

theorem lp_pow {x : Ordinal.{0}} (h : x ∈ Pow) : lp x = x := by
  obtain ⟨a, -, rfl⟩ := h
  have := lp_code (a := a) (r := 0) 1 one_ne_zero (opow_pos _ omega0_pos)
  simpa using this

theorem lp_one : lp 1 = 1 := by simp [lp]

theorem le_mul_nat (x : Ordinal.{0}) (n : ℕ) (hn : 1 ≤ n) : x ≤ x * n := by
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * n := by gcongr; exact_mod_cast hn

theorem not_sort {x : Ordinal.{0}} (h : lp x = x) : ¬ S0 D x ∧ ¬ S1 D x := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := k.1
    rw [h] at this
    exact absurd (le_mul_nat x 2 (by norm_num)) (not_le.2 (by exact_mod_cast this))
  · have h1 := k.1
    rw [h] at h1
    have h0 : 0 < x := h ▸ lp_pos x
    have : x * 1 < x * 3 := (mul_lt_mul_iff_right₀ h0).2 (by exact_mod_cast (by norm_num : (1 : ℕ) < 3))
    rw [mul_one] at this
    exact absurd h1 this.not_ge

theorem s_disj {x : Ordinal.{0}} (h : S1 D x) : ¬ S0 D x := fun k => absurd h.1 k.2.1.not_ge

theorem one_nmem : (1 : Ordinal.{0}) ∉ Pow := by
  rintro ⟨a, h1, h2⟩
  have : (1 : Ordinal) < ω ^ a := one_lt_omega0.trans_le (by
    calc ω = ω ^ (1 : Ordinal) := (opow_one _).symm
      _ ≤ ω ^ a := (opow_le_opow_iff_right one_lt_omega0).2 h1)
  exact this.ne h2

theorem lab_one (y : Ordinal.{0}) (h : y ∈ D) : lab D 1 y = 1 := by simp [lab, h]
theorem lab_one' (y : Ordinal.{0}) (h : y ∉ D) : lab D 1 y = 0 := by simp [lab, h]
theorem lab_pow {x y : Ordinal.{0}} (hx : x ∈ Pow) (h1 : y ∈ D) (h2 : Gap D x y) : lab D x y = x := by
  rw [lab, if_neg (fun e : x = 1 => one_nmem (e ▸ hx)), if_pos hx, if_pos ⟨h1, h2⟩]
theorem lab_s0 {x : Ordinal.{0}} (y : Ordinal.{0}) (h : S0 D x) : lab D x y = x - lp x * 2 := by
  rw [lab, if_neg, if_neg, if_pos h]
  · exact fun e => (not_sort (lp_pow e)).1 h
  · rintro rfl; exact (not_sort lp_one).1 h
theorem lab_s1 {x y : Ordinal.{0}} (h : S1 D x) (h2 : Gap D x y) : lab D x y = x - lp x * 3 := by
  rw [lab, if_neg, if_neg, if_neg (s_disj h), if_pos ⟨h, h2⟩]
  · exact fun e => (not_sort (lp_pow e)).2 h
  · rintro rfl; exact (not_sort lp_one).2 h

theorem lab_zero (y : Ordinal.{0}) : lab D 0 y = 0 := by
  have a : (0 : Ordinal.{0}) ∉ Pow := by rintro ⟨a, -, h⟩; exact (opow_pos a omega0_pos).ne h
  have b : ¬ S0 D 0 := fun k => absurd k.1 not_lt_zero
  have c : ¬ S1 D 0 := fun k => absurd k.1 (not_le.2 (mul_pos (lp_pos 0) (by exact_mod_cast (by norm_num : 0 < 3))))
  rw [lab, if_neg zero_ne_one, if_neg a, if_neg b, if_neg fun k => c k.1]

theorem lab_le (x y : Ordinal.{0}) : lab D x y ≤ x := by
  unfold lab
  split_ifs with h1 h2 h3
  · exact h1.ge
  · exact zero_le
  · exact le_rfl
  · exact zero_le
  · exact Ordinal.sub_le_self _ _
  · exact Ordinal.sub_le_self _ _
  · exact zero_le

/-- A positive label of a point that is no power and not `1` comes from a code. -/
theorem lab_code {x y : Ordinal.{0}} (h1 : x ≠ 1) (h2 : x ∉ Pow) (h : 0 < lab D x y) : S0 D x ∨ (S1 D x ∧ Gap D x y) := by
  by_contra hn
  push Not at hn
  rw [lab, if_neg h1, if_neg h2, if_neg hn.1, if_neg fun k => hn.2 k.1 k.2] at h
  exact lt_irrefl _ h

theorem s_lt {x : Ordinal.{0}} (h : S0 D x ∨ S1 D x) : ∀ y, lab D x y < x := by
  intro y
  have h0 : x ≠ 0 := by
    rintro rfl
    rcases h with h | h
    · exact absurd h.1 not_lt_zero
    · exact absurd h.1 (not_le.2 (mul_pos (lp_pos 0) (by exact_mod_cast (by norm_num : 0 < 3))))
  have key : ∀ n : ℕ, 1 ≤ n → x < lp x * (n + 1 : ℕ) → lp x * n ≤ x → x - lp x * n < x := by
    intro n hn a b
    have c : x - lp x * n < lp x := by
      rw [Ordinal.sub_lt_of_le b]
      calc x < lp x * (n + 1 : ℕ) := a
        _ = lp x * n + lp x := by push_cast; rw [mul_add, mul_one]
    exact c.trans_le (lp_le h0)
  rcases h with h | h
  · rw [lab_s0 y h]
    exact key 2 (by norm_num) (by exact_mod_cast h.2.1) (by exact_mod_cast h.1.le)
  · by_cases g : Gap D x y
    · rw [lab_s1 h g]
      exact key 3 (by norm_num) (by exact_mod_cast h.2.1) (by exact_mod_cast h.1)
    · have h1 : x ≠ 1 := by rintro rfl; exact (not_sort lp_one).2 h
      have h2 : x ∉ Pow := fun e => (not_sort (lp_pow e)).2 h
      rw [lab, if_neg h1, if_neg h2, if_neg (s_disj h), if_neg fun k => g k.2]
      exact pos_iff_ne_zero.2 h0

theorem pow_pos' {y : Ordinal.{0}} (h : y ∈ Pow) : 0 < y := by obtain ⟨a, -, rfl⟩ := h; exact opow_pos _ omega0_pos
theorem pow_gt_one {y : Ordinal.{0}} (h : y ∈ Pow) : 1 < y := by
  rcases lt_trichotomy 1 y with k | k | k
  · exact k
  · exact absurd (k ▸ h) one_nmem
  · exact absurd (Order.lt_one_iff.1 k) (pow_pos' h).ne'

theorem pw_iff {y : Ordinal.{0}} : Pw (P2 D) 0 y ↔ y ∈ Pow :=
  ⟨fun h => h.2.1, fun h => ⟨pow_pos' h, h, by rw [lab_zero, add_zero]⟩⟩

theorem shown_iff {x y z : Ordinal.{0}} (h : P2 D x y z) : y < z ↔ 0 < lab D x y := by
  rw [h.2.2]; exact lt_add_iff_pos_right y

theorem dm_iff (hD : D ⊆ Pow) {c : Ordinal.{0}} : Dm (P2 D) 1 c ↔ c ∈ D := by
  constructor
  · rintro ⟨v, h1, h2⟩
    by_contra hn
    rw [shown_iff h1, lab_one' c hn] at h2
    exact lt_irrefl _ h2
  · intro h
    have k : P2 D 1 c (c + lab D 1 c) := ⟨pow_gt_one (hD h), hD h, rfl⟩
    exact ⟨_, k, (shown_iff k).2 (by rw [lab_one c h]; exact zero_lt_one)⟩

theorem nx_gap (hD : D ⊆ Pow) {c e : Ordinal.{0}} (n : Nx (P2 D) 1 c e) : c ∈ D ∧ e ∈ D ∧ c < e ∧ Gap D c e := by
  obtain ⟨h1, h2, v, h3, h4⟩ := n
  have hc := (dm_iff hD).1 h1
  refine ⟨hc, (dm_iff hD).1 h2, h3.1, ?_⟩
  by_contra g
  rw [shown_iff h3, lab, if_neg (fun e : c = 1 => one_nmem (e ▸ hD hc)), if_pos (hD hc), if_neg fun k => g k.2] at h4
  exact lt_irrefl _ h4

theorem gap_mono {x x' y y' : Ordinal.{0}} (g : Gap D x y) (h1 : x ≤ x') (h2 : y' ≤ y) : Gap D x' y' :=
  fun k hk l => h2.trans (g k hk (h1.trans_lt l))

theorem kd_code {e a : Ordinal.{0}} (k : Kd (P2 D) 0 1 e a) : a < e ∧ (S0 D a ∨ (S1 D a ∧ Gap D a e)) := by
  obtain ⟨h1, h2, v, h3, h4⟩ := k
  exact ⟨h3.1, lab_code h2 (fun k => h1 (pw_iff.2 k)) ((shown_iff h3).1 h4)⟩

theorem kd_mk {e a : Ordinal.{0}} (he : e ∈ Pow) (ae : a < e) (h : S0 D a ∨ (S1 D a ∧ Gap D a e)) (h0 : 0 < lab D a e) :
    Kd (P2 D) 0 1 e a := by
  have k : P2 D a e (e + lab D a e) := ⟨ae, he, rfl⟩
  have h' : S0 D a ∨ S1 D a := h.imp_right And.left
  refine ⟨fun hn => ?_, ?_, _, k, (shown_iff k).2 h0⟩
  · have := not_sort (D := D) (lp_pow (pw_iff.1 hn))
    exact h'.elim this.1 this.2
  · rintro rfl
    have := not_sort (D := D) lp_one
    exact h'.elim this.1 this.2

/-- The label of a code seen at `e` is the same inside the block. -/
theorem ks_same {e y a : Ordinal.{0}} (k : Ks (P2 D) 0 1 e a) (h : y ≤ e) : lab D a y = lab D a e := by
  rcases k with rfl | k
  · rw [lab_zero, lab_zero]
  · obtain ⟨-, k | ⟨k, g⟩⟩ := kd_code k
    · rw [lab_s0 _ k, lab_s0 _ k]
    · rw [lab_s1 k g, lab_s1 k (gap_mono g le_rfl h)]

theorem ks_lt {e a b : Ordinal.{0}} (h : a < b) : lab D a e < b := (lab_le a e).trans_lt h

theorem s0_mk {g p : Ordinal.{0}} (hD : D ⊆ Pow) (hg : g ∈ D) (hp : 0 < p) (h : p < g) : S0 D (g * 2 + p) ∧ g * 2 + p - lp (g * 2 + p) * 2 = p := by
  obtain ⟨a, -, rfl⟩ := hD hg
  have e : lp (ω ^ a * 2 + p) = ω ^ a := by exact_mod_cast lp_code (a := a) (r := p) 2 two_ne_zero h
  have e3 : (3 : Ordinal.{0}) = 2 + 1 := by norm_num
  unfold S0
  rw [e, Ordinal.add_sub_cancel]
  exact ⟨⟨lt_add_of_pos_right _ hp, by rw [e3, mul_add, mul_one]; exact (add_lt_add_iff_left _).2 h, _, hg, h, le_rfl⟩, rfl⟩

theorem s1_mk {c g p : Ordinal.{0}} (hg : g ∈ Pow) (h : p < g) (hc : c ≤ p) (k : ∀ d ∈ D, d ≤ g → d ≤ c) :
    S1 D (g * 3 + p) ∧ g * 3 + p - lp (g * 3 + p) * 3 = p := by
  obtain ⟨a, -, rfl⟩ := hg
  have e : lp (ω ^ a * 3 + p) = ω ^ a := by exact_mod_cast lp_code (a := a) (r := p) 3 three_ne_zero h
  have e3 : (4 : Ordinal.{0}) = 3 + 1 := by norm_num
  unfold S1
  rw [e, Ordinal.add_sub_cancel]
  exact ⟨⟨le_self_add, by rw [e3, mul_add, mul_one]; exact (add_lt_add_iff_left _).2 h, fun d hd hl => (k d hd hl).trans hc⟩, rfl⟩

theorem pow_mul_nat {y x : Ordinal.{0}} (hy : y ∈ Pow) (hx : x < y) : ∀ n : ℕ, x * n < y
  | 0 => by simpa using pow_pos' hy
  | n + 1 => by
    have := pow_add hy (pow_mul_nat hy hx n) hx
    push_cast; rwa [mul_add, mul_one]

/-- **The rule satisfies what `two` asks.** -/
theorem base2 (hD : D ⊆ Pow) : Base (P2 D) 0 1 (B2 D) where
  low _ _ _ h := h.1
  up _ _ _ h := h.2.2 ▸ le_self_add
  fn _ _ _ _ h1 h2 := h1.2.2.trans h2.2.2.symm
  total _ _ _ _ h1 h2 := ⟨_, h2, h1.2.1, rfl⟩
  next x y z x' y' z' h1 h2 l := by
    rw [h1.2.2]; exact pow_add h2.2.1 l ((lab_le x y).trans_lt (h1.1.trans l))
  bot _ := zero_le
  pw _ _ _ h := pw_iff.2 h.2.1
  shows c e y a b z z' _ _ ye l h1 h2 := by
    obtain ⟨ka, kb, v, v', h3, h4, h5⟩ := l
    rw [h3.2.2, h4.2.2, add_lt_add_iff_left] at h5
    rw [h1.2.2, h2.2.2, ks_same ka ye.le, ks_same kb ye.le, add_lt_add_iff_left]
    exact h5
  gt c e p v n hp cp _ h := by
    obtain ⟨-, he, -, g⟩ := nx_gap hD n
    rw [shown_iff h, lab_pow (pw_iff.1 hp) he (gap_mono g cp le_rfl)]
    exact pow_pos' (pw_iff.1 hp)
  mark c e p v e₁ n hp cp _ h h1 := by
    obtain ⟨-, he, -, g⟩ := nx_gap hD n
    rw [h1.2.2, h.2.2, lab_one e he, lab_pow (pw_iff.1 hp) he (gap_mono g cp le_rfl)]
    exact (add_le_add_iff_left e).2 (pow_gt_one (pw_iff.1 hp)).le
  lt c e p p' v v' n hp hp' cp pp _ h h' := by
    obtain ⟨-, he, -, g⟩ := nx_gap hD n
    rw [h.2.2, h'.2.2, lab_pow (pw_iff.1 hp) he (gap_mono g cp le_rfl),
      lab_pow (pw_iff.1 hp') he (gap_mono g (cp.trans pp.le) le_rfl)]
    exact (add_lt_add_iff_left e).2 pp
  small c e b p v v' n _ hp cp _ bp h h' := by
    obtain ⟨-, he, -, g⟩ := nx_gap hD n
    rw [h.2.2, h'.2.2, lab_pow (pw_iff.1 hp) he (gap_mono g cp.le le_rfl)]
    exact (add_lt_add_iff_left e).2 (ks_lt bp)
  le c e a p n k h hp cp _ := by
    obtain ⟨-, he, -, g⟩ := nx_gap hD n
    obtain ⟨v, h1, h2, -⟩ := h
    have := h1.2.2.symm.trans h2.2.2
    rw [add_right_inj, lab_pow (pw_iff.1 hp) he (gap_mono g cp.le le_rfl)] at this
    exact this ▸ lab_le a e
  code1 c e p κ n hp cp pκ bk := by
    obtain ⟨hc, he, ce, g⟩ := nx_gap hD n
    obtain ⟨-, κe, hκ, hl⟩ := bk
    obtain ⟨d, d1, d2, d3⟩ := hl p pκ
    have d1 := pw_iff.1 d1
    have hκ := pw_iff.1 hκ
    have hp := pw_iff.1 hp
    obtain ⟨s1, s2⟩ := s1_mk (D := D) d1 d2 cp.le fun x hx hl => by
      by_contra hn
      exact absurd (g x hx (not_le.1 hn)) (not_le.2 (hl.trans_lt (d3.trans κe)))
    have aκ : d * 3 + p < κ := pow_add hκ (by exact_mod_cast pow_mul_nat hκ d3 3) pκ
    have ca : c ≤ d * 3 + p := cp.le.trans le_add_self
    have g' : Gap D (d * 3 + p) e := gap_mono g ca le_rfl
    have el : lab D (d * 3 + p) e = p := by rw [lab_s1 s1 g', s2]
    have ep : lab D p e = p := lab_pow hp he (gap_mono g cp.le le_rfl)
    have p0 := pow_pos' hp
    refine ⟨d * 3 + p, aκ, kd_mk (hD he) (aκ.trans κe) (.inr ⟨s1, g'⟩) (by rw [el]; exact p0), e + p,
      ⟨aκ.trans κe, hD he, by rw [el]⟩, ⟨pκ.trans κe, hD he, by rw [ep]⟩, lt_add_of_pos_right _ p0⟩
  code0 p p' p'' h h' h'' l l' := by
    have h := (dm_iff hD).1 h
    have h' := (dm_iff hD).1 h'
    have h'' := hD ((dm_iff hD).1 h'')
    exact ⟨p' * 2 + p, pow_add h'' (by exact_mod_cast pow_mul_nat h'' l' 2) (l.trans l'), s0_mk hD h' (pow_pos' (hD h)) l⟩
  B1 a p h := h.2 ▸ Ordinal.sub_le_self _ _
  B2 c e a p n h ac := by
    obtain ⟨-, he, ce, -⟩ := nx_gap hD n
    refine kd_mk (hD he) (ac.trans ce) (.inl h.1) ?_
    rw [lab_s0 _ h.1]
    exact sub_pos' h.1.1
  B3 c e a p a' p' n h h' ac ac' pp := by
    obtain ⟨-, he, ce, -⟩ := nx_gap hD n
    have k : ∀ a p, B2 D a p → a < c → Ks (P2 D) 0 1 e a ∧ P2 D a e (e + p) := fun a p h ac => by
      refine ⟨.inr (kd_mk (hD he) (ac.trans ce) (.inl h.1) ?_), ac.trans ce, hD he, ?_⟩
      · rw [lab_s0 _ h.1]; exact sub_pos' h.1.1
      · rw [lab_s0 _ h.1, h.2]
    exact ⟨(k a p h ac).1, (k a' p' h' ac').1, _, _, (k a p h ac).2, (k a' p' h' ac').2, (add_lt_add_iff_left e).2 pp⟩
  B4 c e a p b q n h ac kb hs hq cq _ := by
    obtain ⟨-, he, ce, g⟩ := nx_gap hD n
    obtain ⟨v, v1, v2, -⟩ := hs
    refine ⟨.inr (kd_mk (hD he) (ac.trans ce) (.inl h.1) ?_), .inr kb, e + p, v, ⟨ac.trans ce, hD he, ?_⟩, v1, ?_⟩
    · rw [lab_s0 _ h.1]; exact sub_pos' h.1.1
    · rw [lab_s0 _ h.1, h.2]
    · rw [v2.2.2, lab_pow (pw_iff.1 hq) he (gap_mono g cq.le le_rfl)]
      exact (add_lt_add_iff_left e).2 ((h.2 ▸ Ordinal.sub_le_self _ _ : p ≤ a).trans_lt (ac.trans cq))

/-- **Two nested collapses for this rule**, if `D` is unbounded and its blocks are long. -/
theorem rule_two (hD : D ⊆ Pow) {R : Ordinal.{0} → Ordinal.{0} → Prop} (h : ResP (P2 D) R)
    (ub : ∀ m, ∃ d ∈ D, m < d)
    (long : ∀ c ∈ D, ∀ e ∈ D, c < e → Gap D c e → ∀ m < e, ∃ κ > m, κ < e ∧ κ ∈ Pow ∧ (∀ u < κ, ∃ g ∈ Pow, u < g ∧ g < κ) ∧
      ∀ β, κ ≤ β → β < e → R κ β)
    {α : Ordinal.{0}} (hα : ∀ β, α ≤ β → R α β) (hαD : α ∈ D) :
    ∃ v : T false → T true → Ordinal.{0}, (∀ E s, v E s < α ∧ v E s ∈ D) ∧
      ∀ E s E' s', TLt (.th0 E s) (.th0 E' s') → v E s < v E' s' := by
  have nxt : ∀ c, Dm (P2 D) 1 c → ∃ e, Nx (P2 D) 1 c e := by
    intro c hc
    have hc' := (dm_iff hD).1 hc
    obtain ⟨d, hd, l⟩ := ub c
    obtain ⟨e, ⟨e1, e2⟩, e3⟩ := (wellFounded_lt (α := Ordinal.{0})).has_min {d | d ∈ D ∧ c < d} ⟨d, hd, l⟩
    have g : Gap D c e := fun x hx k => not_lt.1 (e3 x ⟨hx, k⟩)
    have k : P2 D c e (e + lab D c e) := ⟨e2, hD e1, rfl⟩
    exact ⟨e, hc, (dm_iff hD).2 e1, _, k, (shown_iff k).2 (by rw [lab_pow (hD hc') e1 g]; exact pow_pos' (hD hc'))⟩
  obtain ⟨v, v1, v2⟩ := two (base2 hD) h nxt (by
    intro c e n m hm
    obtain ⟨h1, h2, h3, h4⟩ := nx_gap hD n
    obtain ⟨κ, k1, k2, k3, k4, k5⟩ := long c h1 e h2 h3 h4 (max m c) (max_lt hm h3)
    refine ⟨κ, (le_max_left _ _).trans_lt k1, ⟨(le_max_right _ _).trans_lt k1, k2, pw_iff.2 k3, fun u hu => ?_⟩, k5⟩
    obtain ⟨g, g1, g2⟩ := k4 u hu
    exact ⟨g, pw_iff.2 g1, g2⟩) hα ((dm_iff hD).2 hαD)
  exact ⟨v, fun E s => ⟨(v1 E s).1, (dm_iff hD).1 (v1 E s).2⟩, v2⟩

end LogicUnity.CrossRepo.RoadFoothillBase.Label
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Label.base2
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Label.rule_two
