import LogicUnity.CrossRepo.RnDepthTwoPatterns

/-!
# A depth-`(k+1)` nest has source and top `≥ ε_k`; hence `ε_ω < B(1)` and `ε_ω < σ`

Lane: claudep F7 (`lanes/claudep/F7-depth-two`).  Setting: `presents (· ≤ 2) false rows` alone.

Terms get ordinal values `val (wrap a r) = ω ^ val a + val r`, `val (nest j r) = ε_ j + val r`.

* `exists_term`: every ordinal `< ε_ k` is the value of a term with nest generators `< k`.
* **`dom`**: if `t` is covered in `(u, y]` and `β < val t`, some term of value `β` is covered
  in `(u, z]` for some `z < y`.
* **`rank`**: if `x ≤₁ y` and `t` is covered in `(x, y]`, then `ω ^ val t ∣ x`.
* **`epsilon_le_source`**: `Pr rows k c b → ε_ k ≤ c`.
* **`depthBound_epsilon`**, `epsilon_le_nestTop`, **`epsilon_omega_lt_sibling_one`**,
  **`epsilon_omega_lt_sigma`**: no hypothesis beyond `presents`.

No shift theorem, calculator, or first-pair value is used.
-/

namespace LogicUnity.CrossRepo.RnDepthTwo

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnWilkenLandmarksSibling
open LogicUnity.CrossRepo.RnNest
open Proofs.N61

variable {rows : Rows}

local notation "B" => RnLimitRowCode.value

/-! ### 1. Values of terms -/

noncomputable def val : Tm → Ord
  | .nil => 0
  | .wrap a r => ω ^ val a + val r
  | .nest j r => ε_ (j : Ord) + val r

/-- Every ordinal below `ε_ k` is the value of a term with nest generators of index `< k`. -/
theorem exists_term (k : ℕ) : ∀ β : Ord, β < ε_ (k : Ord) → ∃ t : Tm, t.ok k ∧ val t = β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hβ
    rcases eq_or_ne β 0 with rfl | h0
    · exact ⟨.nil, trivial, rfl⟩
    rcases (right_le_opow β one_lt_omega0).eq_or_lt with he | hlt
    · -- `β = ω ^ β` is an epsilon number `ε_ i` with `i < k`
      have hr : β ∈ Set.range (veblen 1) := by
        rw [mem_range_veblen one_ne_zero]
        intro b hb
        obtain rfl : b = 0 := Order.lt_one_iff.1 hb
        rw [veblen_zero_apply]; exact he.symm
      obtain ⟨i, hi⟩ := hr
      have hik : i < (k : Ord) := by
        rw [← hi] at hβ
        exact veblen_lt_veblen_iff_right.1 hβ
      obtain ⟨j, rfl⟩ := lt_omega0.1 (hik.trans (natCast_lt_omega0 k))
      refine ⟨.nest j .nil, ⟨by exact_mod_cast hik, trivial⟩, ?_⟩
      simp only [val, add_zero]; exact hi
    · have hlog : log ω β < β := (lt_opow_iff_log_lt one_lt_omega0 h0).1 hlt
      have hmod : β % ω ^ log ω β < β := mod_opow_log_lt_self ω h0
      -- peel one copy of `ω ^ log ω β`
      have hle : ω ^ log ω β ≤ β := opow_log_le_self ω h0
      obtain ⟨n, hn0, hn⟩ : ∃ n : ℕ, n ≠ 0 ∧ β / ω ^ log ω β = n := by
        have hd : β / ω ^ log ω β < ω := by
          rw [← lt_mul_iff_div_lt (opow_ne_zero _ omega0_ne_zero)]
          have := lt_opow_succ_log_self one_lt_omega0 β
          rwa [opow_succ] at this
        obtain ⟨n, hn⟩ := lt_omega0.1 hd
        refine ⟨n, ?_, hn⟩
        rintro rfl
        have h1 := div_add_mod β (ω ^ log ω β)
        rw [hn, Nat.cast_zero, mul_zero, zero_add] at h1
        exact hmod.ne h1
      obtain ⟨a, hao, hav⟩ := ih _ hlog (hlog.trans hβ)
      obtain ⟨r, hro, hrv⟩ := ih _ hmod (hmod.trans hβ)
      have hrep : ∀ m : ℕ, ∃ t : Tm, t.ok k ∧
          val t = ω ^ log ω β * (m : Ord) + β % ω ^ log ω β := by
        intro m
        induction m with
        | zero => exact ⟨r, hro, by simp [hrv]⟩
        | succ m ihm =>
          obtain ⟨t, hto, htv⟩ := ihm
          refine ⟨.wrap a t, ⟨hao, hto⟩, ?_⟩
          have e : ((m + 1 : ℕ) : Ord) = 1 + (m : Ord) := by
            rw [Nat.add_comm]; push_cast; rfl
          rw [val, hav, htv, e, mul_add, mul_one, add_assoc]
      obtain ⟨t, hto, htv⟩ := hrep n
      exact ⟨t, hto, by rw [htv, ← hn, div_add_mod]⟩

/-! ### 2. Domination -/

/-- `n` consecutive copies of `wrap c nil`. -/
def rep (c : Tm) : ℕ → Tm
  | 0 => .nil
  | n + 1 => .wrap c (rep c n)

theorem val_rep (c : Tm) : ∀ n : ℕ, val (rep c n) = ω ^ val c * (n : Ord)
  | 0 => by simp [rep, val]
  | n + 1 => by
    have e : ((n + 1 : ℕ) : Ord) = 1 + (n : Ord) := by
      rw [Nat.add_comm]; push_cast; rfl
    rw [rep, val, val_rep c n, e, mul_add, mul_one]

/-- If `x ≤₁ y` and `c` is covered in `(x, z]` with `z < y`, then copies of `wrap c` are
cofinal below `x`. -/
theorem wrap_reflect (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : Tm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows c x z) {u : Ord} (hu : u < x) :
    ∃ z' < x, ∃ x', u < x' ∧ (Cov rows c x' z' ∧ rows 1 x' z') := by
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (Cov rows c x z ∧ rows 1 x z)) :=
    Ex.lt.comp ((Cov.ex c).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hxy hu
    ⟨z, hz, x, hu, hC, rowOne_between hR (by decide) hC.le hz.le hxy⟩

theorem rep_cofinal (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : Tm}
    (hxy : rows 1 x y) (hz : z < y) (hC : Cov rows c x z) :
    ∀ n : ℕ, ∀ u < x, ∃ y' < x, Cov rows (rep c n) u y'
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | n + 1, u, hu => by
    obtain ⟨z', hz', hx'⟩ := wrap_reflect hR hxy hz hC hu
    obtain ⟨y', hy', h⟩ := rep_cofinal hR hxy hz hC n z' hz'
    exact ⟨y', hy', z', hx', h⟩

/-- Splitting an ordinal below a sum. -/
theorem lt_add_cases {a b β : Ord} (h : β < a + b) : β < a ∨ ∃ β' < b, β = a + β' := by
  rcases lt_or_ge β a with h1 | h1
  · exact .inl h1
  · refine .inr ⟨β - a, ?_, (Ordinal.add_sub_cancel_of_le h1).symm⟩
    rw [← Ordinal.add_sub_cancel_of_le h1] at h
    exact (add_lt_add_iff_left a).1 h

/-- **Domination.**  If `t` is covered in `(u, y]`, then for every `β < val t` some term of
value `β` is covered in `(u, z]` for some `z < y`. -/
theorem dom (hR : presents (· ≤ 2) false rows) : ∀ v : Ord, ∀ t : Tm, val t ≤ v →
    ∀ u y, Cov rows t u y → ∀ β < val t, ∃ s z, val s = β ∧ z < y ∧ Cov rows s u z := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t
    induction t with
    | nil => intro _ u y _ β hβ; exact absurd hβ (not_lt.2 zero_le)
    | wrap a r iha ihr =>
      rintro hv u y ⟨z₁, ⟨x, hux, hCa, hx⟩, hCr⟩ β hβ
      rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
      · have hwa : ω ^ val a ≤ val (.wrap a r) := le_self_add
        rcases eq_or_ne (val a) 0 with h0 | h0
        · rw [h0, opow_zero] at h
          obtain rfl : β = 0 := Order.lt_one_iff.1 h
          exact ⟨.nil, u, rfl, hux.trans_le (hCa.le.trans hCr.le), le_rfl⟩
        · obtain ⟨γ, hγ, n, hn⟩ := (lt_omega0_opow h0).1 h
          obtain ⟨c, z, hcv, hz, hCc⟩ := iha
            ((right_le_opow _ one_lt_omega0).trans (hwa.trans hv)) x z₁ hCa γ hγ
          obtain ⟨y', hy', hrep⟩ := rep_cofinal hR hx hz hCc n u hux
          have hval : val (rep c n) < v := by
            rw [val_rep, hcv]
            exact (opow_mul_lt_opow (natCast_lt_omega0 n) hγ).trans_le (hwa.trans hv)
          obtain ⟨s, z', hs, hz', hCs⟩ := IH _ hval (rep c n) le_rfl u y' hrep β
            (by rw [val_rep, hcv]; exact hn)
          exact ⟨s, z', hs, hz'.trans (hy'.trans_le (hCa.le.trans hCr.le)), hCs⟩
      · obtain ⟨s, z, hs, hz, hCs⟩ := ihr ((le_add_self).trans hv) z₁ y hCr β' hβ'
        exact ⟨.wrap a s, z, by rw [val, hs], hz, z₁, ⟨x, hux, hCa, hx⟩, hCs⟩
    | nest j r ihr =>
      rintro hv u y ⟨b, ⟨c, huc, hP⟩, hCr⟩ β hβ
      rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
      · obtain ⟨s, hso, hs⟩ := exists_term j β h
        obtain ⟨z, hz, hCs⟩ := (pattern_nest_lemma hR hP s hso).1 u huc
        exact ⟨s, z, hs, hz.trans (hP.lt.trans_le hCr.le), hCs⟩
      · obtain ⟨s, z, hs, hz, hCs⟩ := ihr ((le_add_self).trans hv) b y hCr β' hβ'
        exact ⟨.nest j s, z, by rw [val, hs], hz, b, ⟨c, huc, hP⟩, hCs⟩

/-! ### 3. Divisibility by powers of `ω` -/

/-- A limit of multiples of `ω ^ β` is a multiple of `ω ^ (β + 1)`. -/
theorem opow_succ_dvd_of_cofinal {x β : Ord}
    (h : ∀ u < x, ∃ x', u < x' ∧ x' < x ∧ ω ^ β ∣ x') : ω ^ (β + 1) ∣ x := by
  have hpos : (0 : Ord) < ω ^ β := opow_pos _ omega0_pos
  set d : Ord := ω ^ β with hd
  have hdm := div_add_mod x d
  have hr : x % d < d := mod_lt x hpos.ne'
  have hr0 : x % d = 0 := by
    by_contra hne
    have hlt : d * (x / d) < x := by
      conv_rhs => rw [← hdm]
      exact lt_add_of_pos_right _ (pos_of_ne_zero hne)
    obtain ⟨x', h1, h2, q, rfl⟩ := h _ hlt
    have hq : x / d < q := (mul_lt_mul_iff_of_pos_left hpos).1 h1
    have h3 : d * (x / d) + d ≤ d * q := by
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt hq) d
    have h4 : x < d * (x / d) + d := by
      conv_lhs => rw [← hdm]
      exact (add_lt_add_iff_left _).2 hr
    exact absurd (h2.trans h4) (not_lt.2 h3)
  rw [hr0, add_zero] at hdm
  have hlim : Order.IsSuccPrelimit (x / d) := by
    refine Order.isSuccPrelimit_of_succ_lt fun a ha => ?_
    have h1 : d * a < x := by
      conv_rhs => rw [← hdm]
      exact (mul_lt_mul_iff_of_pos_left hpos).2 ha
    obtain ⟨x', h2, h3, q, rfl⟩ := h _ h1
    have haq : a < q := (mul_lt_mul_iff_of_pos_left hpos).1 h2
    have hqx : q < x / d := by
      rw [← hdm] at h3
      exact (mul_lt_mul_iff_of_pos_left hpos).1 h3
    exact (Order.succ_le_of_lt haq).trans_lt hqx
  rw [opow_add, opow_one, ← hd, ← hdm]
  exact mul_dvd_mul_left d (isSuccPrelimit_iff_omega0_dvd.1 hlim)

/-- Multiples of `ω ^ (β + 1)` for all `β < v` are multiples of `ω ^ v`. -/
theorem opow_dvd_of_forall_lt {x v : Ord} (h : ∀ β < v, ω ^ (β + 1) ∣ x) : ω ^ v ∣ x := by
  rcases zero_or_succ_or_isSuccLimit v with rfl | ⟨β, rfl⟩ | hv
  · rw [opow_zero]; exact one_dvd x
  · exact h β (Order.lt_succ β)
  · rw [dvd_iff_mod_eq_zero]
    by_contra hne
    have hlt : x % ω ^ v < ω ^ v := mod_lt x (opow_ne_zero v omega0_ne_zero)
    obtain ⟨β, hβ, hr⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hv).1 hlt
    have h1 : ω ^ β ∣ x := (opow_dvd_opow ω (Order.le_succ β)).trans (h β hβ)
    rw [← div_add_mod x (ω ^ v),
      dvd_add_iff ((opow_dvd_opow ω hβ.le).trans (dvd_mul_right _ _))] at h1
    exact hr.not_ge (le_of_dvd hne h1)

/-! ### 4. The rank lemma and the depth bound -/

/-- **Rank lemma.**  If `x ≤₁ y` and `t` is covered in `(x, y]`, then `ω ^ val t ∣ x`. -/
theorem rank (hR : presents (· ≤ 2) false rows) : ∀ v : Ord, ∀ t : Tm, val t = v →
    ∀ x y, rows 1 x y → Cov rows t x y → ω ^ v ∣ x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
    obtain ⟨s, z, hs, hz, hCs⟩ := dom hR v t ht.le x y hC β (by rw [ht]; exact hβ)
    obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect hR hxy hz hCs hu
    exact ⟨x', hux, hCx.le.trans_lt hz', IH β hβ s hs x' z' hx hCx⟩

/-- The source of a pair containing a depth-`k` nest is a multiple of `ε_ k`. -/
theorem epsilon_dvd_source (hR : presents (· ≤ 2) false rows) {k : ℕ} {c b : Ord}
    (h : Pr rows k c b) : ε_ (k : Ord) ∣ c := by
  rw [← omega0_opow_epsilon]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨t, hto, ht⟩ := exists_term k β hβ
  obtain ⟨y, hy, z, ⟨x, hux, hCx, hx⟩, hzy⟩ :=
    (pattern_nest_lemma hR h (.wrap t .nil) ⟨hto, trivial⟩).1 u hu
  exact ⟨x, hux, (hCx.le.trans hzy).trans_lt hy, rank hR β t ht x z hx hCx⟩

/-- **Source bound.**  If `c <₂ b` is a proper pair with a depth-`k` nest strictly inside,
then `ε_ k ≤ c`. -/
theorem epsilon_le_source (hR : presents (· ≤ 2) false rows) {k : ℕ} {c b : Ord}
    (h : Pr rows k c b) : ε_ (k : Ord) ≤ c := by
  have h0 : (0 : Ord) < c := (Proofs.N61.strict_row_source_isLimit hR
    (by decide : 0 < 2) (by decide) h.lt h.two).bot_lt
  exact le_of_dvd h0.ne' (epsilon_dvd_source hR h)

/-- **Depth bound.**  Every depth-`(k+1)` nest has outer source `≥ ε_ k` … -/
theorem nest_source_ge (hR : presents (· ≤ 2) false rows) {k : ℕ} {u : Ord} {x : ℕ → Ord}
    (h : NestOn rows (k + 1) u x) : ε_ (k : Ord) ≤ x 0 :=
  epsilon_le_source hR (Pr.of_nestOn h)

/-- … and top `≥ ε_ k`: the hypothesis left open in F6. -/
theorem depthBound_epsilon (hR : presents (· ≤ 2) false rows) :
    DepthBound rows (fun k => ε_ (k : Ord)) := fun _ _ _ h =>
  (nest_source_ge hR h).trans (Pr.of_nestOn h).lt.le

/-- `ε_ k ≤ T(k)` for every `k`. -/
theorem epsilon_le_nestTop (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    ε_ (k : Ord) ≤ nestTop rows k :=
  (depthBound_iff hR _).1 (depthBound_epsilon hR) k

/-- **`ε₁ ≤ T(1)`**: a depth-2 nest has top at least `ε₁`. -/
theorem epsilon_one_le_nestTop_one (hR : presents (· ≤ 2) false rows) :
    ε_ 1 ≤ nestTop rows 1 := by
  simpa using epsilon_le_nestTop hR 1

/-- **`ε_ω < B(1)`.** -/
theorem epsilon_omega_lt_sibling_one (hR : presents (· ≤ 2) false rows) : ε_ ω < B 1 :=
  epsilon_omega_lt_sibling_one_of_depthBound hR (depthBound_epsilon hR)

/-- **`ε_ω < σ`.** -/
theorem epsilon_omega_lt_sigma (hR : presents (· ≤ 2) false rows) :
    ε_ ω < RnLimitIterationCode.iterationSup :=
  epsilon_omega_lt_sigma_of_depthBound hR (depthBound_epsilon hR)

end LogicUnity.CrossRepo.RnDepthTwo

#print axioms LogicUnity.CrossRepo.RnDepthTwo.exists_term
#print axioms LogicUnity.CrossRepo.RnDepthTwo.dom
#print axioms LogicUnity.CrossRepo.RnDepthTwo.rank
#print axioms LogicUnity.CrossRepo.RnDepthTwo.epsilon_dvd_source
#print axioms LogicUnity.CrossRepo.RnDepthTwo.epsilon_le_source
#print axioms LogicUnity.CrossRepo.RnDepthTwo.depthBound_epsilon
#print axioms LogicUnity.CrossRepo.RnDepthTwo.epsilon_le_nestTop
#print axioms LogicUnity.CrossRepo.RnDepthTwo.epsilon_one_le_nestTop_one
#print axioms LogicUnity.CrossRepo.RnDepthTwo.epsilon_omega_lt_sibling_one
#print axioms LogicUnity.CrossRepo.RnDepthTwo.epsilon_omega_lt_sigma
