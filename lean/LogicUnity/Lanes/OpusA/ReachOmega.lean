import LogicUnity.Lanes.OpusA.ReachVeblen

/-!
# LogicUnity.Lanes.OpusA.ReachOmega

The shapes `b + a·m` (`b` additively principal above `a`) on the reflection side:

* `LevelW R m`: if `y > 0`, `y·(ω + m) ≤ w` and `y ≤₁ w`, then `y` is in the range of
  `φ(ω + m, ·)`;
* `levelW_all` proves it for every `m` (base: all finite levels of `ReachVeblen`; step: the
  closure argument once more, with `u·(ω+m)` expressed in the Σ₁ language as
  `u + v = v` followed by `m` additions of `u`);
* `veblen_omega_add_le_of_reach` — every realization of `a ≤₁ b + a·m` with `b`
  additively principal above `a` has `φ(ω + m, 0) ≤ a`.
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order

variable {allowed : ℕ → Prop} {R : Rows}

/-- `w (s+i) + w d = w (s+i+1)` for all `i < j`. -/
def chainN (s d : ℕ) : ℕ → Matrix
  | 0 => .eqn 0 0
  | j + 1 => .conj (chainN s d j) (.add (s + j) d (s + j + 1))

theorem chainN_inScope (s d : ℕ) : ∀ j N, s + j < N → d < N → 0 < N → (chainN s d j).inScope N
  | 0, N, _, _, h0 => by simp only [chainN, Matrix.inScope]; omega
  | j + 1, N, h, hd, h0 => by
      simp only [chainN, Matrix.inScope]
      exact ⟨chainN_inScope s d j N (by omega) hd h0, by omega, hd, by omega⟩

theorem chainN_eval (s d : ℕ) (w : ℕ → Ord) : ∀ j,
    (chainN s d j).eval R allowed true w ↔ ∀ i < j, w (s + i) + w d = w (s + i + 1)
  | 0 => by simp [chainN, Matrix.eval]
  | j + 1 => by
      simp only [chainN, Matrix.eval, chainN_eval s d w j, true_and]
      constructor
      · rintro ⟨h, h'⟩ i hi
        rcases Nat.lt_or_ge i j with hi' | hi'
        · exact h i hi'
        · obtain rfl : i = j := by omega
          exact h'
      · intro h; exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

theorem chainN_mul (s d : ℕ) (w : ℕ → Ord) (j : ℕ)
    (h : ∀ i < j, w (s + i) + w d = w (s + i + 1)) :
    ∀ i ≤ j, w (s + i) = w s + w d * (i : Ord) := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [← add_assoc s i 1, ← h i (by omega), ih (by omega), Nat.cast_succ, mul_add_one, add_assoc]

/-- The reflection step for the shapes `b + a·m`. -/
theorem pull_omega (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ) {x c L ν : Ord}
    (hxc : R 1 x c) (hc : x * (ω + (m : Ord)) + ν < c) (hL : L < x) (hν : ν < x) :
    ∃ y w, y < x ∧ L < y ∧ ν ≤ y ∧ y * (ω + (m : Ord)) ≤ w ∧ R 1 y (w + ν) := by
  have hx0 : 0 < x := lt_of_le_of_lt (by simp) hL
  have hxle : x ≤ x * (ω + (m : Ord)) + ν :=
    (le_mul_left x (lt_of_lt_of_le omega0_pos le_self_add)).trans le_self_add
  have hxx : R 1 x (x * (ω + (m : Ord)) + ν) := row1_mono hR h1 hxc hxle hc.le
  have hdist : x * (ω + (m : Ord)) = x * ω + x * (m : Ord) := mul_add _ _ _
  set K := m + 3 with hK
  let p : Matrix := .conj (.neg (.le 0 K)) (.conj (.le (K + 1) 0)
    (.conj (.add 0 1 1) (.conj (chainN 1 0 m) (.conj (.add (m + 1) (K + 1) (m + 2))
      (.row 1 0 (m + 2))))))
  have hs : p.inScope (K + 2) := by
    simp only [p, Matrix.inScope]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
      chainN_inScope 1 0 m _ (by omega) (by omega) (by omega),
      ⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  let v : ℕ → Ord := fun i => if i = 0 then L else ν
  let t : Fin K → Ord := fun i =>
    if i.val = 0 then x else
    if i.val = m + 2 then x * (ω + (m : Ord)) + ν else x * ω + x * ((i.val - 1 : ℕ) : Ord)
  have hv0 : ∀ t : Fin K → Ord, env K t v K = L := fun t => by
    have := env_add K t v 0; simpa [v] using this
  have hv1 : ∀ t : Fin K → Ord, env K t v (K + 1) = ν := fun t => by
    have := env_add K t v 1; simpa [v] using this
  have ht_lt : ∀ i, t i < c := by
    intro i
    simp only [t]
    split_ifs with h h'
    · exact lt_of_le_of_lt hxle hc
    · exact hc
    · refine lt_of_le_of_lt ?_ hc
      rw [hdist]
      refine le_trans ?_ le_self_add
      exact add_le_add_right (mul_le_mul_left' (by exact_mod_cast (by omega : i.val - 1 ≤ m)) x) _
  have h0 : env K t v 0 = x := by rw [env_lt (by omega)]; exact if_pos rfl
  have hw : ∀ i, i ≤ m → env K t v (1 + i) = x * ω + x * (i : Ord) := by
    intro i hi
    rw [env_lt (by omega)]
    simp only [t]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 3; omega
  have hwtop : env K t v (m + 2) = x * (ω + (m : Ord)) + ν := by
    rw [env_lt (by omega)]; simp only [t]; rw [if_neg (by omega)]; simp
  have hp : p.eval R allowed true (env K t v) := by
    simp only [p, Matrix.eval]
    refine ⟨?_, ?_, ⟨trivial, ?_⟩, ?_, ⟨trivial, ?_⟩, h1, ?_⟩
    · rw [h0, hv0]; exact not_le.2 hL
    · rw [h0, hv1]; exact hν.le
    · have := hw 0 (by omega)
      simp only [add_zero, Nat.cast_zero, mul_zero] at this
      rw [h0, this, add_eq_right_iff_mul_omega0_le]
    · rw [chainN_eval]
      intro i hi
      rw [hw i hi.le, h0, show 1 + i + 1 = 1 + (i + 1) by omega, hw (i + 1) hi, add_assoc,
        Nat.cast_succ, mul_add_one]
    · rw [show m + 1 = 1 + m by omega, hw m le_rfl, hv1, hwtop, hdist]
    · rw [h0, hwtop]; exact hxx
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc K 2 p hs v
    (by intro i hi; rcases i with _ | _ | i <;> simp_all [v]) t ht_lt hp
  simp only [p, Matrix.eval] at he
  obtain ⟨hg, hl, ⟨-, hv⟩, hch, ⟨-, ha⟩, -, hr⟩ := he
  rw [chainN_eval] at hch
  have hmul := chainN_mul 1 0 _ m hch m le_rfl
  rw [hv0] at hg
  rw [hv1] at hl ha
  set y := env K t' v 0
  have hyv : y * ω ≤ env K t' v 1 := add_eq_right_iff_mul_omega0_le.1 hv
  refine ⟨y, env K t' v (1 + m), ?_, not_le.1 hg, hl, ?_, ?_⟩
  · simp only [y]; rw [env_lt (by omega)]; exact ht' _
  · rw [hmul, mul_add]; exact add_le_add_left hyv _
  · rw [show 1 + m = m + 1 by omega, ha]; exact hr

/-- The statement for the shape `b + a·m`. -/
def LevelW (R : Rows) (m : ℕ) : Prop :=
  ∀ y w : Ord, 0 < y → y * (ω + (m : Ord)) ≤ w → R 1 y w →
    ∃ ζ, veblen (ω + (m : Ord)) ζ = y

theorem levelW_zero (hR : presents allowed true R) (h1 : allowed 1) : LevelW R 0 := by
  intro y w hy hw h
  rw [Nat.cast_zero, add_zero] at hw ⊢
  have : y ∈ Set.range (veblen ω) := by
    rw [mem_range_veblen omega0_ne_zero]
    intro b hb
    obtain ⟨n, rfl⟩ := lt_omega0.1 hb
    refine veblen_eq_self_of_reach_mul hR h1 n hy (row1_mono hR h1 h
      (le_mul_left y (by exact_mod_cast (by omega : 0 < n + 2))) ?_)
    exact (mul_le_mul_left' (natCast_lt_omega0 _).le y).trans hw
  exact this

theorem levelW_closure (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ)
    (hm : LevelW R m) :
    ∀ ν x w : Ord, x * (ω + (m : Ord)) ≤ w → R 1 x (w + ν) → ν ≤ x →
      ∀ ν' < ν, ∀ η, veblen (ω + (m : Ord)) η < x →
        veblen (ω + (m : Ord)) (η + ω ^ ν') < x := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro x w hxw hx hνx ν' hν' η hη
  obtain ⟨y, w', hyx, hLy, hνy, hyw, hy⟩ := pull_omega hR h1 m hx
    (lt_of_le_of_lt (add_le_add_left hxw _) ((add_lt_add_iff_left _).2 hν')) hη
    (lt_of_lt_of_le hν' hνx)
  have hy0 : 0 < y := lt_of_le_of_lt (by simp) hLy
  obtain ⟨ζ, rfl⟩ := hm _ w' hy0 hyw (row1_mono hR h1 hy
    ((le_mul_left _ (lt_of_lt_of_le omega0_pos le_self_add)).trans hyw) le_self_add)
  by_cases h0 : ν' = 0
  · subst h0
    rw [opow_zero]
    have : η < ζ := veblen_lt_veblen_iff_right.1 hLy
    exact lt_of_le_of_lt (veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt this)) hyx
  · exact lt_of_le_of_lt (veblen_closure_le h0 (ih ν' hν' _ w' hyw hy hνy) hLy) hyx

theorem levelW_succ (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ)
    (hm : LevelW R m) : LevelW R (m + 1) := by
  intro y w hy hw h
  have hcast : ω + ((m + 1 : ℕ) : Ord) = (ω + (m : Ord)) + 1 := by
    rw [Nat.cast_succ, add_assoc]
  set w0 := y * (ω + (m : Ord)) with hw0
  have hw' : w0 + y ≤ w := by rw [hw0, ← mul_add_one, ← hcast]; exact hw
  have hyw0 : y ≤ w0 := le_mul_left y (lt_of_lt_of_le omega0_pos le_self_add)
  have hr : R 1 y (w0 + y) := row1_mono hR h1 h (hyw0.trans le_self_add) hw'
  have hlt : y < w0 + y := lt_of_le_of_lt hyw0 (lt_add_of_pos_right _ hy)
  have hlim := isSuccLimit_of_reach hR h1 hr hlt hy
  have hstart : veblen (ω + (m : Ord)) 0 < y := by
    obtain ⟨y', w', hy'y, hy'0, -, hy'w, hy'⟩ := pull_omega hR h1 m (ν := 0) (L := 0) hr
      (by rw [add_zero]; exact lt_add_of_pos_right _ hy) hy hy
    rw [add_zero] at hy'
    obtain ⟨ζ, rfl⟩ := hm _ w' hy'0 hy'w hy'
    exact lt_of_le_of_lt (veblen_le_veblen_iff_right.2 (by simp)) hy'y
  have hfix : veblen (ω + (m : Ord)) y = y := by
    refine le_antisymm ?_ (right_le_veblen _ _)
    rw [(isNormal_veblen _).le_iff_forall_le hlim]
    intro ξ hξ
    have hξ1 : ξ + 1 < y := hlim.add_one_lt hξ
    have hr' : R 1 y (w0 + (ξ + 1)) :=
      row1_mono hR h1 hr (hyw0.trans le_self_add) ((add_le_add_iff_left _).2 hξ1.le)
    have := levelW_closure hR h1 m hm (ξ + 1) y w0 le_rfl hr' hξ1.le ξ (lt_add_one ξ) 0 hstart
    rw [zero_add] at this
    exact (veblen_le_veblen_iff_right.2 (right_le_opow ξ one_lt_omega0)).trans this.le
  have : y ∈ Set.range (veblen (ω + ((m + 1 : ℕ) : Ord))) := by
    rw [mem_range_veblen (by rw [hcast]; exact (Order.lt_add_one_iff.2 (by simp : (0 : Ord) ≤ ω + (m : Ord))).ne')]
    intro b hb
    rw [hcast, Order.lt_add_one_iff] at hb
    exact veblen_eq_self_of_le hb hfix
  exact this

theorem levelW_all (hR : presents allowed true R) (h1 : allowed 1) : ∀ m, LevelW R m
  | 0 => levelW_zero hR h1
  | m + 1 => levelW_succ hR h1 m (levelW_all hR h1 m)

/-- **Lower bound for the pattern `a ≤₁ b + a·m`, `b` additively principal above `a`**:
`φ(ω + m, 0) ≤ a`. -/
theorem veblen_omega_add_le_of_reach (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ)
    {a b : Ord} (ha : 0 < a) (hab : a < b) (hb : IsPrincipal (· + ·) b)
    (h : R 1 a (b + a * (m : Ord))) : veblen (ω + (m : Ord)) 0 ≤ a := by
  have hbω : a * ω ≤ b := add_eq_right_iff_mul_omega0_le.1 (hb.add_eq_right hab)
  obtain ⟨ζ, rfl⟩ := levelW_all hR h1 m a (b + a * (m : Ord)) ha
    (by rw [mul_add]; exact add_le_add_left hbω _) h
  exact veblen_le_veblen_iff_right.2 (by simp)

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.pull_omega
#print axioms LogicUnity.Lanes.OpusA.levelW_all
#print axioms LogicUnity.Lanes.OpusA.veblen_omega_add_le_of_reach
