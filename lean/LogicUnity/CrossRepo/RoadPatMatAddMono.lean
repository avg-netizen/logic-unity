import LogicUnity.CrossRepo.RoadPatMatAddGen
import LogicUnity.CrossRepo.RoadPatOrdTrans

/-!
# The least last value with addition does not follow the pure value

For every `n ≥ 1` there are patterns `S`, `P'` of order `n+1` with `e(S) < e(P')`, but `av S ≥ av P'`
(`av_not_monotone`). `P` is `p₀ ≤₂ p₁ ≤₁ p₂`, `p₀ ≤₂ p₂`; `P'` is `P` with an isolated point on top. `S` is `P` with
copies `a ≤₂ b` of `p₀, p₁` below `p₀`, all with `≤₁` to `p₀` and beyond. In pure order `S` has a covering with the last
value of `P`, by reflection below `p₀`. With addition each realization of `S` contains one of `P` with a smaller last value
(`split_top`): if `c = b + r` is the last value and `s` the last term of `b`, then `a, b, b+s` is one for `r > s`, and for
`r ≤ s` the part `b` can be left out of the points above `b`.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push

variable {R : Rows} {A : ℕ → Prop} {N n m : ℕ}

/-! ### Patterns from a table -/

/-- The greatest row between `i` and `j`. -/
def tb (N m : ℕ) (t : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := if i = j then N else if i < j ∧ j < m then t i j else 0

/-- The code of the pattern with `m` points and rows `t i j ≤ 2`. -/
def cod (N m : ℕ) (t : ℕ → ℕ → ℕ) : ℕ := encodeMatrix N m fun k i j => decide (k ≤ tb N m t i j)

/-- The laws of patterns for a table. -/
def Law (m : ℕ) (t : ℕ → ℕ → ℕ) : Prop := ∀ k < m, ∀ j < k, ∀ i < j,
  t i j ≤ 2 ∧ t i k ≤ 2 ∧ min (t i j) (t j k) ≤ t i k ∧ min (t i k) (t j k + 1) ≤ t i j

instance (m : ℕ) (t : ℕ → ℕ → ℕ) : Decidable (Law m t) := by unfold Law; infer_instance

theorem size_cod (N m : ℕ) (t : ℕ → ℕ → ℕ) : size (cod N m t) = m := size_encodeMatrix _ _ _

theorem rel_cod {t : ℕ → ℕ → ℕ} {k i j : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ N) (hi : i < m) (hj : j < m) :
    rel (cod N m t) k i j ↔ k ≤ tb N m t i j := by
  unfold cod; rw [rel_encodeMatrix _ _ _ h1 h2 hi hj, decide_eq_true_iff]

theorem tb_lt {t : ℕ → ℕ → ℕ} {i j : ℕ} (h : i < j) (hj : j < m) : tb N m t i j = t i j := by
  unfold tb; rw [if_neg h.ne, if_pos ⟨h, hj⟩]

theorem pattern_cod {t : ℕ → ℕ → ℕ} (hm : 0 < m) (hN : 2 ≤ N) (L : Law m t) (h2 : ∀ j < m, ∀ i < j, t i j ≤ 2) :
    pattern N (cod N m t) := by
  refine ⟨by rw [size_cod]; exact hm, fun k hk x hx y hy z hz => ?_⟩
  rw [size_cod] at hx hy hz
  have r0 : ∀ i j, rel (cod N m t) 0 i j ↔ i ≤ j := fun i j => by simp [rel]
  have refl : ∀ i, tb N m t i i = N := fun i => by simp [tb]
  have back : ∀ i j, j < i → tb N m t i j = 0 := fun i j h => by unfold tb; rw [if_neg h.ne', if_neg (by omega)]
  have tr : ∀ i j l, i ≤ j → j ≤ l → l < m → min (tb N m t i j) (tb N m t j l) ≤ tb N m t i l ∧
      min (tb N m t i l) (tb N m t j l + 1) ≤ tb N m t i j := fun i j l h1 h3 hl => by
    rcases h1.eq_or_lt with rfl | h1
    · refine ⟨min_le_right _ _, (min_le_left _ _).trans ?_⟩
      rw [refl]
      rcases h3.eq_or_lt with rfl | h3
      · rw [refl]
      · rw [tb_lt h3 hl]; exact (h2 l hl i h3).trans hN
    rcases h3.eq_or_lt with rfl | h3
    · exact ⟨min_le_left _ _, min_le_left _ _⟩
    rw [tb_lt h1 (h3.trans hl), tb_lt h3 hl, tb_lt (h1.trans h3) hl]
    exact (L l hl j h3 i h1).2.2
  have ord : ∀ i j r, 1 ≤ r → r ≤ tb N m t i j → i ≤ j := fun i j r h1 h => by
    by_contra hc; rw [back i j (not_le.1 hc)] at h; omega
  rw [rel_cod (by omega) (by omega) hx hx, rel_cod (by omega) (by omega) hx hy, rel_cod (by omega) (by omega) hy hz,
    rel_cod (by omega) (by omega) hx hz]
  refine ⟨by rw [refl]; omega, fun h => ?_, fun h h' => ?_, fun h h' h3 => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (r0 _ _).2 (ord _ _ _ le_rfl h)
    · rw [rel_cod hk0 (by omega) hx hy]; omega
  · have := (tr x y z (ord _ _ _ (by omega) h) (ord _ _ _ (by omega) h') hz).1; omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have := (tr x y z ((r0 _ _).1 h) ((r0 _ _).1 h') hz).2; omega
    · rw [rel_cod hk0 (by omega) hx hy] at h
      rw [rel_cod hk0 (by omega) hy hz] at h'
      have := (tr x y z (ord _ _ _ hk0 h) (ord _ _ _ hk0 h') hz).2; omega

/-- Maps of the points `0, …, m-1` with relations `X k` for the rows of the table. -/
def Ok (X : ℕ → Ord → Ord → Prop) (N m : ℕ) (t : ℕ → ℕ → ℕ) (g : ℕ → Ord) : Prop :=
  ∀ j < m, ∀ i < j, g i < g j ∧ ∀ k, 1 ≤ k → k ≤ N → k ≤ t i j → X k (g i) (g j)

theorem greatest_iff {f : Fin m → Ord} (hf : StrictMono f) (h : 0 < m) {γ : Ord} :
    IsGreatest (Set.range f) γ ↔ γ = f ⟨m - 1, by omega⟩ :=
  ⟨fun hg => hg.unique (top_isGreatest hf h), fun e => e ▸ top_isGreatest hf h⟩

theorem covers_cod {t : ℕ → ℕ → ℕ} (hm : 0 < m) (hR : presents (fun _ => True) false R) {γ : Ord} :
    (∃ f, covers R N (cod N m t) f ∧ IsGreatest (Set.range f) γ) ↔ ∃ g, Ok R N m t g ∧ g (m - 1) = γ := by
  have hs := size_cod N m t
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, h3⟩
    refine ⟨fun i => if h : i < size (cod N m t) then f ⟨i, h⟩ else 0, fun j hj i hi => ?_, ?_⟩
    · simp only
      rw [dif_pos (by omega), dif_pos (by omega)]
      refine ⟨h1 (Fin.mk_lt_mk.2 hi), fun k k1 k2 k3 => h2 k k2 _ _ ?_⟩
      rw [rel_cod k1 k2 (by omega) hj, tb_lt hi hj]; exact k3
    · simp only
      rw [dif_pos (by omega), (greatest_iff h1 (by omega)).1 h3]
      congr 2; omega
  · rintro ⟨g, h1, h2⟩
    have mo : StrictMono fun i : Fin (size (cod N m t)) => g i := fun i j h =>
      (h1 j (by have := j.2; omega) i h).1
    refine ⟨fun i => g i, ⟨mo, fun k hk i j h => ?_⟩, ?_⟩
    · have hi := i.2; have hj := j.2
      rcases Nat.eq_zero_or_pos k with rfl | k1
      · rw [hR.1]; exact mo.monotone (Fin.le_def.2 (by simpa [rel] using h))
      · rw [rel_cod k1 hk (by omega) (by omega)] at h
        rcases lt_trichotomy i.val j.val with c | c | c
        · rw [tb_lt c (by omega)] at h; exact (h1 j (by omega) i c).2 k k1 hk h
        · rw [Fin.ext c]; exact row_reflexive hR k1 trivial _
        · unfold tb at h; rw [if_neg c.ne', if_neg (by omega)] at h; omega
    · rw [greatest_iff mo (by omega), ← h2]; simp only; congr 1; omega

theorem tops_cod {t : ℕ → ℕ → ℕ} (hm : 0 < m) {γ : Ord} :
    γ ∈ Tops R N (cod N m t) ↔ ∃ g, (∀ i < m, g i ≠ 0) ∧ Ok (T R) N m t g ∧ g (m - 1) = γ := by
  have hs := size_cod N m t
  constructor
  · rintro ⟨f, ⟨h0, h1, h2⟩, h3⟩
    refine ⟨fun i => if h : i < size (cod N m t) then f ⟨i, h⟩ else 0, fun i hi => ?_, fun j hj i hi => ?_, ?_⟩
    · simp only; rw [dif_pos (by omega)]; exact h0 _
    · simp only
      rw [dif_pos (by omega), dif_pos (by omega)]
      refine ⟨h1 (Fin.mk_lt_mk.2 hi), fun k k1 k2 k3 => h2 k k1 k2 _ _ (Fin.mk_lt_mk.2 hi) ?_⟩
      rw [rel_cod k1 k2 (by omega) hj, tb_lt hi hj]; exact k3
    · simp only
      rw [dif_pos (by omega), (greatest_iff h1 (by omega)).1 h3]
      congr 2; omega
  · rintro ⟨g, h0, h1, h2⟩
    have mo : StrictMono fun i : Fin (size (cod N m t)) => g i := fun i j h =>
      (h1 j (by have := j.2; omega) i h).1
    refine ⟨fun i => g i, ⟨fun i => h0 i (by have := i.2; omega), mo, fun k k1 k2 i j hij h => ?_⟩, ?_⟩
    · have hi := i.2; have hj := j.2
      rw [rel_cod k1 k2 (by omega) (by omega), tb_lt hij (by omega)] at h
      exact (h1 j (by omega) i hij).2 k k1 k2 h
    · rw [greatest_iff mo (by omega), ← h2]; simp only; congr 1; omega

/-! ### The patterns -/

/-- `p₀ ≤₂ p₁ ≤₁ p₂`, `p₀ ≤₂ p₂`. -/
def tP (i _ : ℕ) : ℕ := if i = 0 then 2 else 1
/-- The same with an isolated point on top. -/
def tP' (i j : ℕ) : ℕ := if j = 3 then 0 else tP i j
/-- `a ≤₂ b ≤₁ p₀ ≤₂ p₁ ≤₁ p₂`, `p₀ ≤₂ p₂`, `a ≤₁ p₀`. -/
def tS (i j : ℕ) : ℕ := if i = 2 ∨ (i = 0 ∧ j = 1) then 2 else 1

def cP (N : ℕ) : ℕ := cod N 3 tP
def cP' (N : ℕ) : ℕ := cod N 4 tP'
def cS (N : ℕ) : ℕ := cod N 5 tS

theorem pat_P (hN : 2 ≤ N) : pattern N (cP N) := pattern_cod (by omega) hN (by decide) (by decide)
theorem pat_P' (hN : 2 ≤ N) : pattern N (cP' N) := pattern_cod (by omega) hN (by decide) (by decide)
theorem pat_S (hN : 2 ≤ N) : pattern N (cS N) := pattern_cod (by omega) hN (by decide) (by decide)

/-- **In pure order `S` has the value of `P`** (here: at most), by reflection below `p₀`. -/
theorem val_S_le (hN : 2 ≤ N) : canonicalValue N (cS N) ≤ canonicalValue N (cP N) := by
  have hR := hRw
  obtain ⟨g, hg, e⟩ := (covers_cod (by omega) hR).1 (canonicalValue_spec (pat_P hN)).1
  refine (canonicalValue_spec (pat_S hN)).2 ((covers_cod (by omega) hR).2 ?_)
  have h01 := hg 1 (by omega) 0 (by omega)
  have h02 := hg 2 (by omega) 0 (by omega)
  have h12 := hg 2 (by omega) 1 (by omega)
  have r01 := h01.2; have r02 := h02.2; have r12 := h12.2 1 le_rfl (by omega) (by decide)
  obtain ⟨y, y1, -, y2, -, y3, y4⟩ := reflect hR (n := 2) (by omega) (fun _ _ _ => trivial) h02.1
    (r02 2 (by omega) hN (by decide)) (K := 2) (fun _ _ _ => trivial) (Fin.elim0 : Fin 0 → Ord)
    (fun j : Fin 2 => g j) (fun i => i.elim0) (fun j => by
      rcases j with ⟨_ | _ | j, hj⟩
      · exact le_rfl
      · exact h01.1.le
      · omega) (fun j => by
      rcases j with ⟨_ | _ | j, hj⟩
      · exact h02.1
      · exact h12.1
      · omega)
  have tr : ∀ {k : ℕ}, 1 ≤ k → ∀ {x y z : Ord}, Rw k x y → Rw k y z → Rw k x z := by
    intro k hk x y z h h'; exact row_trans' hR hk trivial h h'
  have a0 : Rw 1 (y 0) (g 0) := y4 1 le_rfl (by omega) 0 (r02 1 le_rfl (by omega) (by decide))
  have b0 : Rw 1 (y 1) (g 0) := y4 1 le_rfl (by omega) 1 r12
  have ab : y 0 < y 1 := y2 0 1 h01.1
  have rab : ∀ k, 1 ≤ k → k ≤ 2 → Rw k (y 0) (y 1) := fun k k1 k2 => y3 k k1 k2 0 1 (r01 k k1 (by omega) (by simpa [tP] using k2))
  let f : ℕ → Ord := fun i => match i with
    | 0 => y 0 | 1 => y 1 | 2 => g 0 | 3 => g 1 | _ => g 2
  have g01 := r01 1 le_rfl (by omega) (by decide)
  have g02 := r02 1 le_rfl (by omega) (by decide)
  refine ⟨f, fun j hj i hi => ?_, e⟩
  have k1' : ∀ {k : ℕ} {P : ℕ → Prop}, P 1 → 1 ≤ k → k ≤ 1 → P k := fun h h1 h2 => by obtain rfl := le_antisymm h2 h1; exact h
  interval_cases j <;> interval_cases i <;> simp only [f, tS]
  · exact ⟨ab, fun k h1 _ h2 => rab k h1 (by simpa using h2)⟩
  · exact ⟨y1 0, fun k h1 _ h2 => k1' (P := fun k => Rw k (y 0) (g 0)) a0 h1 (by simpa using h2)⟩
  · exact ⟨y1 1, fun k h1 _ h2 => k1' (P := fun k => Rw k (y 1) (g 0)) b0 h1 (by simpa using h2)⟩
  · exact ⟨(y1 0).trans h01.1, fun k h1 _ h2 => k1' (P := fun k => Rw k (y 0) (g 1)) (tr le_rfl a0 g01) h1 (by simpa using h2)⟩
  · exact ⟨(y1 1).trans h01.1, fun k h1 _ h2 => k1' (P := fun k => Rw k (y 1) (g 1)) (tr le_rfl b0 g01) h1 (by simpa using h2)⟩
  · exact ⟨h01.1, fun k h1 h3 h2 => r01 k h1 h3 (by simpa [tP] using h2)⟩
  · exact ⟨(y1 0).trans h02.1, fun k h1 _ h2 => k1' (P := fun k => Rw k (y 0) (g 2)) (tr le_rfl a0 g02) h1 (by simpa using h2)⟩
  · exact ⟨(y1 1).trans h02.1, fun k h1 _ h2 => k1' (P := fun k => Rw k (y 1) (g 2)) (tr le_rfl b0 g02) h1 (by simpa using h2)⟩
  · exact ⟨h02.1, fun k h1 h3 h2 => r02 k h1 h3 (by simpa [tP] using h2)⟩
  · exact ⟨h12.1, fun k h1 h3 h2 => h12.2 k h1 h3 (by simpa [tP] using h2)⟩

theorem val_P_lt (hN : 2 ≤ N) : canonicalValue N (cP N) < canonicalValue N (cP' N) := by
  obtain ⟨g, hg, e⟩ := (covers_cod (by omega) hRw).1 (canonicalValue_spec (pat_P' hN)).1
  rw [← e]
  refine lt_of_le_of_lt ((canonicalValue_spec (pat_P hN)).2 ((covers_cod (by omega) hRw).2
    ⟨g, fun j hj i hi => ⟨(hg j (by omega) i hi).1, fun k h1 h2 h3 => (hg j (by omega) i hi).2 k h1 h2 ?_⟩, rfl⟩))
    (hg 3 (by omega) 2 (by omega)).1
  rw [tP', if_neg (by omega)]; exact h3

/-- Three values. -/
def tri (x y z : Ord) : ℕ → Ord
  | 0 => x | 1 => y | _ => z

/-- **With addition each realization of `S` contains one of `P` with a smaller last value.** -/
theorem split_top (hR : presents A true R) (h1 : A 1) (hN : 2 ≤ N) {g : ℕ → Ord} (h0 : ∀ i < 5, g i ≠ 0)
    (hg : Ok (T R) N 5 tS g) : ∃ u : ℕ → Ord, (∀ i < 3, u i ≠ 0) ∧ Ok (T R) N 3 tP u ∧ u 2 < g 4 := by
  have ab := (hg 1 (by omega) 0 (by omega)).2 2 (by omega) hN (by decide)
  have ac := (hg 4 (by omega) 0 (by omega)).2 1 le_rfl (by omega) (by decide)
  have bc := (hg 4 (by omega) 1 (by omega)).2 1 le_rfl (by omega) (by decide)
  have b2 := (hg 2 (by omega) 1 (by omega)).1
  have l0 := last_ne (h0 1 (by omega))
  obtain ⟨d, hd⟩ := last_split (h0 1 (by omega))
  have build : ∀ x y z : Ord, x ≠ 0 → T R 2 x y → T R 2 x z → T R 1 y z →
      (∀ i < 3, tri x y z i ≠ 0) ∧
        Ok (T R) N 3 tP (tri x y z) := fun x y z hx h01 h02 h12 => by
    have lo : ∀ {k : ℕ} {x y : Ord}, T R 2 x y → 1 ≤ k → k ≤ 2 → T R k x y := fun {k x y} h k1 k2 => by
      rcases Nat.lt_or_ge k 2 with c | c
      · obtain rfl : k = 1 := by omega
        exact h.1
      · obtain rfl : k = 2 := by omega
        exact h
    refine ⟨fun i hi => ?_, fun j hj i hi => ?_⟩
    · interval_cases i
      · exact hx
      · exact (bot_le.trans_lt (T_lt h01)).ne'
      · exact (bot_le.trans_lt (T_lt h02)).ne'
    · interval_cases j <;> interval_cases i <;> simp only [tP, tri]
      · exact ⟨T_lt h01, fun k k1 _ k3 => lo h01 k1 (by simpa using k3)⟩
      · exact ⟨T_lt h02, fun k k1 _ k3 => lo h02 k1 (by simpa using k3)⟩
      · exact ⟨T_lt h12, fun k k1 _ k3 => by obtain rfl : k = 1 := le_antisymm (by simpa using k3) k1; exact h12⟩
  rcases lt_or_ge (g 1 + last (g 1)) (g 4) with c | c
  · -- the points a, b, b + s
    have hz : g 1 < g 1 + last (g 1) := lt_add_of_pos_right _ (pos_iff_ne_zero.2 l0)
    have lz : last (g 1 + last (g 1)) = last (g 1) := last_sum _ l0 (last_principal (h0 1 (by omega)))
    have az : T R 1 (g 0) (g 1 + last (g 1)) := T_between hR h1 ac ((T_lt ab).trans hz) c.le
    obtain ⟨q1, q2⟩ := build (g 0) (g 1) (g 1 + last (g 1)) (h0 0 (by omega)) ab
      ⟨az, by rw [lz]; exact T_last le_rfl ab⟩ (T_between hR h1 bc hz c.le)
    exact ⟨_, q1, q2, c⟩
  · -- the points above b, without b
    have e : ∀ i < 5, 1 ≤ i → g 1 + (g i - g 1) = g i := fun i hi h => Ordinal.add_sub_cancel_of_le (by
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (hg i hi 1 h).1.le)
    have ne : ∀ i < 5, 1 < i → g i - g 1 ≠ 0 := fun i hi h h' => by
      have := e i hi h.le; rw [h', add_zero] at this; exact (hg i hi 1 h).1.ne this
    have sh : ∀ {k i j : ℕ}, 1 < i → i < j → j < 5 → T R k (g i) (g j) → T R k (g i - g 1) (g j - g 1) :=
      fun {k i j} h1' h2 h3 h => by
        rw [← e i (by omega) (by omega), ← e j h3 (by omega)] at h
        exact (T_shift (ne i (by omega) h1')).1 h
    obtain ⟨q1, q2⟩ := build (g 2 - g 1) (g 3 - g 1) (g 4 - g 1) (ne 2 (by omega) (by omega))
      (sh (by omega) (by omega) (by omega) ((hg 3 (by omega) 2 (by omega)).2 2 (by omega) hN (by decide)))
      (sh (by omega) (by omega) (by omega) ((hg 4 (by omega) 2 (by omega)).2 2 (by omega) hN (by decide)))
      (sh (by omega) (by omega) (by omega) ((hg 4 (by omega) 3 (by omega)).2 1 le_rfl (by omega) (by decide)))
    refine ⟨_, q1, q2, ?_⟩
    have : g 4 - g 1 ≤ last (g 1) := Ordinal.sub_le.2 c
    exact (this.trans (last_le (h0 1 (by omega)))).trans_lt (b2.trans (hg 4 (by omega) 2 (by omega)).1)

/-- `av P' ≤ av S`. -/
theorem av_le (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) : av R (n + 1) (cP' (n + 1)) ≤ av R (n + 1) (cS (n + 1)) := by
  have hne := tops_nonempty (N := n + 1) hR h1 le_rfl (pat_S (N := n + 1) (by omega)).1
  obtain ⟨g, h0, hg, e⟩ := (tops_cod (by omega)).1 (csInf_mem hne)
  obtain ⟨u, u0, hu, ul⟩ := split_top hR h1 (by omega) h0 hg
  refine csInf_le' ((tops_cod (by omega)).2 ⟨fun i => if i = 3 then g 4 else u i, fun i hi => ?_, fun j hj i hi => ?_, ?_⟩)
  · by_cases c : i = 3
    · simp only [c, if_true]; exact h0 4 (by omega)
    · simp only [c, if_false]; exact u0 i (by omega)
  · have ci : i ≠ 3 := by omega
    by_cases c : j = 3
    · subst c
      simp only [ci, if_false, if_true, tP']
      refine ⟨lt_of_le_of_lt ?_ ul, fun k k1 _ k3 => by omega⟩
      rcases (show i ≤ 2 by omega).eq_or_lt with rfl | h
      · exact le_rfl
      · exact (hu 2 (by omega) i h).1.le
    · simp only [ci, c, if_false, tP']
      exact hu j (by omega) i hi
  · exact e

/-- **For every `n ≥ 1` the least last value in the structure with addition does not follow the pure value.** -/
theorem av_not_monotone (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) :
    ∃ Q Q', pattern (n + 1) Q ∧ pattern (n + 1) Q' ∧ canonicalValue (n + 1) Q < canonicalValue (n + 1) Q' ∧
      av R (n + 1) Q' ≤ av R (n + 1) Q :=
  ⟨cS (n + 1), cP' (n + 1), pat_S (by omega), pat_P' (by omega),
    (val_S_le (by omega)).trans_lt (val_P_lt (by omega)), av_le hR h1⟩

#print axioms av_not_monotone

end LogicUnity.CrossRepo.PatMat.Add
