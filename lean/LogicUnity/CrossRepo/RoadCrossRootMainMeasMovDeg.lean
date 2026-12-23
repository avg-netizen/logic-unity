import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovOrd

/-!
# Which patterns with movers occur along ω^r

Give each gap between neighbouring seeds a number e < r, the exponent of its leading power of ω. `pow_iff`: a
pattern occurs along ω^r iff no mover moves a seed down or changes the order of seeds, and there are such numbers with a finite
condition `Fits`. So the question is a finite search. `omega_iff`: for r = 1 it is: no mover
fixes a seed and moves an earlier one.
-/

namespace LogicUnity.CrossRepo.MainMeasMov
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainMeasCalc

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u w

variable {ι : Type w} {m : ℕ}

/-- The condition on the exponents of the gaps, for a mover with i ↦ j and i' ↦ j': either the gaps from j to i' reach
a higher exponent than those from i to j, or a gap that ends at or before j' and starts at or after j and i' has
at least the exponent of every gap from i to i'. -/
def FitAt (e : ℕ → ℕ) (i j i' j' : ℕ) : Prop :=
  (∃ s < i', j ≤ s ∧ ∀ t < j, i ≤ t → e t < e s) ∨ ∃ s < j', j ≤ s ∧ i' ≤ s ∧ ∀ t < i', i ≤ t → e t ≤ e s

/-- The condition for all movers. -/
def Fits (G : ι → Fin m → Fin m → Prop) (e : ℕ → ℕ) : Prop :=
  ∀ a i j i' j', G a i j → G a i' j' → i < i' → i < j → FitAt e i j i' j'

/-! ### Sums of gaps -/

theorem W_add {k : ℕ} {a b : Ordinal.{u}} (ha : a < W k) (hb : b < W k) : a + b < W k := W_principal k ha hb

theorem sub_add_sub {a b c : Ordinal.{u}} (h : a ≤ b) (h' : b ≤ c) : (b - a) + (c - b) = c - a := by
  refine add_left_cancel (a := a) ?_
  rw [← add_assoc, Ordinal.add_sub_cancel_of_le h, Ordinal.add_sub_cancel_of_le h',
    Ordinal.add_sub_cancel_of_le (h.trans h')]

/-- A sum of gaps below ω^k is below ω^k. -/
theorem gaps_lt {a : ℕ → Ordinal.{u}} {k p : ℕ} : ∀ {q : ℕ}, p ≤ q →
    (∀ t < q, p ≤ t → a t ≤ a (t+1) ∧ a (t+1) - a t < W k) → a p ≤ a q ∧ a q - a p < W k := by
  intro q h
  induction q, h using Nat.le_induction with
  | base => intro _; rw [Ordinal.sub_self]; exact ⟨le_rfl, W_pos k⟩
  | succ q h ih =>
    intro H
    obtain ⟨h1, h2⟩ := ih fun t l => H t (l.trans (Nat.lt_succ_self q))
    obtain ⟨h3, h4⟩ := H q (Nat.lt_succ_self q) h
    exact ⟨h1.trans h3, by rw [← sub_add_sub h1 h3]; exact W_add h2 h4⟩

/-- If A has a term ω^k, B lies below ω^(k+1) and C below ω^k, then B + C < A + B. -/
theorem no_swap {k : ℕ} {A B C : Ordinal.{u}} (hA : W k ≤ A) (hB : B < W (k+1)) (hC : C < W k) :
    B + C < A + B := by
  have p : W.{u} k ≠ 0 := (W_pos k).ne'
  have q : B / W k < ω := (Ordinal.lt_mul_iff_div_lt p).mp (by rwa [W, pow_succ] at hB)
  obtain ⟨b, hb⟩ := lt_omega0.mp q
  have e := Ordinal.div_add_mod B (W k)
  rw [hb] at e
  have lt : B % W k < W k := Ordinal.mod_lt _ p
  calc B + C = W k * b + (B % W k + C) := by rw [← add_assoc, e]
    _ < W k * b + W k := (add_lt_add_iff_left _).mpr (W_add lt hC)
    _ = W k * ((1 + b : ℕ) : Ordinal.{u}) := by rw [Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    _ = W k + W k * b := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    _ ≤ A + B := add_le_add hA (e ▸ le_self_add)

/-! ### From the exponents to a copy -/

/-- Seeds with gaps ω^(e i)·2^i. -/
noncomputable def place (e : ℕ → ℕ) : ℕ → Ordinal.{u}
  | 0 => 0
  | i+1 => place e i + W (e i) * ((2 ^ i : ℕ) : Ordinal.{u})

theorem gap_pos (e : ℕ → ℕ) (i : ℕ) : W.{u} (e i) ≤ W (e i) * ((2 ^ i : ℕ) : Ordinal.{u}) :=
  Ordinal.le_mul_left _ (by exact_mod_cast Nat.two_pow_pos i)

theorem place_strict (e : ℕ → ℕ) : StrictMono (place.{u} e) :=
  strictMono_nat_of_lt_succ fun i => lt_add_of_pos_right _ ((W_pos _).trans_le (gap_pos e i))

theorem place_gap (e : ℕ → ℕ) (i : ℕ) :
    place.{u} e (i+1) - place e i = W (e i) * ((2 ^ i : ℕ) : Ordinal.{u}) := Ordinal.add_sub_cancel _ _

theorem W_mul_lt {k l : ℕ} (h : k < l) (n : ℕ) : W.{u} k * n < W l := by
  refine lt_of_lt_of_le ?_ (W_le h)
  rw [W, W, pow_succ]
  exact (mul_lt_mul_iff_right₀ (W_pos k)).mpr (natCast_lt_omega0 n)

/-- The sum of the gaps from p to q, if their exponents are at most E. -/
theorem place_le (e : ℕ → ℕ) {E p : ℕ} : ∀ {q : ℕ}, p ≤ q → (∀ t < q, p ≤ t → e t ≤ E) →
    place.{u} e q ≤ place e p + W E * ((2 ^ q - 2 ^ p : ℕ) : Ordinal.{u}) := by
  intro q h
  induction q, h using Nat.le_induction with
  | base => intro _; simp
  | succ q h ih =>
    intro H
    have k : 2 ^ (q+1) - 2 ^ p = (2 ^ q - 2 ^ p) + 2 ^ q := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) h
      rw [pow_succ]; omega
    rw [k, Nat.cast_add, mul_add, ← add_assoc]
    refine add_le_add (ih fun t l => H t (l.trans (Nat.lt_succ_self q))) ?_
    exact mul_le_mul_left (W_le (H q (Nat.lt_succ_self q) h)) _

theorem along_of_fits {r : ℕ} {G : ι → Fin m → Fin m → Prop} {e : ℕ → ℕ} (g : Good G)
    (b : ∀ i, i + 1 < m → e i < r) (H : Fits G e) : Along (W.{u} r) G := by
  have mono := (place_strict.{u} e).monotone
  have lt (i : Fin m) : place.{u} e i < W r := by
    have := (gaps_lt (a := place.{u} e) (k := r) (p := 0) (q := i) (Nat.zero_le _) fun t ht _ =>
      ⟨mono (Nat.le_succ t), by rw [place_gap]; exact W_mul_lt (b t (by omega)) _⟩).2
    simpa [place] using this
  refine along_iff.mpr ⟨fun i => place e i, fun _ _ l => place_strict e l, lt, fun a i j h =>
    ⟨(g a i j h).1, ?_, fun i' j' h' l => ?_⟩⟩
  · exact ((add_le_add_right (Ordinal.sub_le_self _ _) _).trans (absorb (lt j) le_rfl).le)
  rcases l.lt_or_eq with l | rfl
  swap
  · rw [Ordinal.sub_self, add_zero]
    exact mono (not_lt.mp fun c => lt_irrefl i (((g a i j' h').2 i j h).mpr c))
  have jj : j < j' := ((g a i j h).2 i' j' h').mp l
  have ij := (g a i j h).1
  have ij' : (i' : ℕ) ≤ j' := (g a i' j' h').1
  rcases ij.lt_or_eq with ij | rfl
  swap
  · dsimp only
    rw [Ordinal.add_sub_cancel_of_le (mono l.le)]
    exact mono ij'
  have ij0 : (i : ℕ) < j := ij
  have l0 : (i : ℕ) < i' := l
  rcases H a i j i' j' h h' l ij with ⟨s, h1, h2, h3⟩ | ⟨s, h1, h2, h3, h4⟩
  · -- the gaps from i to j are absorbed
    have A : place.{u} e j - place e i < W (e s) :=
      (gaps_lt ij0.le fun t ht ht' => ⟨mono (Nat.le_succ t), by
        rw [place_gap]; exact W_mul_lt (h3 t ht ht') _⟩).2
    have B : W (e s) ≤ place.{u} e i' - place e j := by
      refine (gap_pos e s).trans ?_
      rw [← place_gap, ← add_le_add_iff_left (place e j), Ordinal.add_sub_cancel_of_le (mono (h2.trans h1.le))]
      refine le_trans (add_le_add_left (mono h2) _) ?_
      rw [Ordinal.add_sub_cancel_of_le (mono (Nat.le_succ s))]
      exact mono h1
    dsimp only
    rw [← sub_add_sub (mono ij0.le) (mono (h2.trans h1.le)), absorb A B,
      Ordinal.add_sub_cancel_of_le (mono (h2.trans h1.le))]
    exact mono ij'
  · -- one gap from j to j' is larger than all from i to i'
    have A : place.{u} e i' - place e i ≤ W (e s) * ((2 ^ s : ℕ) : Ordinal.{u}) := by
      rw [← add_le_add_iff_left (place e i), Ordinal.add_sub_cancel_of_le (mono l0.le)]
      refine (place_le e l0.le h4).trans (add_le_add_right (mul_le_mul_right (Nat.cast_le.mpr ?_) _) _)
      exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) h3)
    refine le_trans (add_le_add (mono h2) A) ?_
    exact mono (show s + 1 ≤ (j' : ℕ) from h1)

/-! ### From a copy to the exponents -/

theorem exists_exp {x : Ordinal.{u}} {r : ℕ} (p : 0 < x) (h : x < W r) : ∃ k < r, W k ≤ x ∧ x < W (k+1) := by
  classical
  have ex : ∃ k, x < W k := ⟨r, h⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find ex = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun z => ?_
    have := Nat.find_spec ex
    rw [z, W, pow_zero] at this
    exact absurd (Order.one_le_iff_pos.mpr p) (not_le.mpr this)
  refine ⟨k, ?_, not_lt.mp (Nat.find_min ex (by omega)), hk ▸ Nat.find_spec ex⟩
  have := Nat.find_min' ex h
  omega

theorem fits_of_along {r : ℕ} {G : ι → Fin m → Fin m → Prop} (h : Along (W.{u} r) G) :
    ∃ e : ℕ → ℕ, (∀ i, i + 1 < m → e i < r) ∧ Fits G e := by
  classical
  have g := h.good
  obtain ⟨ρ, hρ, b, E⟩ := along_iff.mp h
  let a (n : ℕ) : Ordinal.{u} := if h : n < m then ρ ⟨n, h⟩ else 0
  have ha (i : Fin m) : a i = ρ i := by simp only [a, dif_pos i.2]
  have lt {p q : ℕ} (h : p < q) (hq : q < m) : a p < a q := by
    rw [ha ⟨p, h.trans hq⟩, ha ⟨q, hq⟩]; exact hρ h
  have mono {p q : ℕ} (h : p ≤ q) (hq : q < m) : a p ≤ a q := by
    rcases h.lt_or_eq with h | rfl
    exacts [(lt h hq).le, le_rfl]
  have ex (i : ℕ) : ∃ k, i + 1 < m → k < r ∧ W k ≤ a (i+1) - a i ∧ a (i+1) - a i < W (k+1) := by
    by_cases hi : i + 1 < m
    · obtain ⟨k, h1, h2, h3⟩ := exists_exp (x := a (i+1) - a i) (r := r)
        (pos_iff_ne_zero.mpr fun z => absurd (lt (Nat.lt_succ_self i) hi)
          (not_lt.mpr (Ordinal.sub_eq_zero_iff_le.mp z)))
        ((Ordinal.sub_le_self _ _).trans_lt (by rw [ha ⟨i+1, hi⟩]; exact b _))
      exact ⟨k, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using ex
  refine ⟨e, fun i hi => (he i hi).1, fun c i j i' j' h h' l ij => ?_⟩
  have jj : j < j' := ((g c i j h).2 i' j' h').mp l
  have ij' : (i' : ℕ) ≤ j' := (g c i' j' h').1
  have key := (E c i j h).2.2 i' j' h' l.le
  rw [← ha, ← ha, ← ha, ← ha] at key
  have mi := i'.2
  have mj := j'.2
  have l0 : (i : ℕ) < i' := l
  have ij0 : (i : ℕ) < j := ij
  have jj0 : (j : ℕ) < j' := jj
  by_contra no
  simp only [FitAt, not_or, not_exists, not_and, not_forall, not_lt, not_le] at no
  obtain ⟨n1, n2⟩ := no
  -- the largest exponent of a gap from i to the smaller of j and i'
  obtain ⟨t0, ht0, mx⟩ := (Finset.Ico (i : ℕ) (min j i')).exists_max_image e
    ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  rw [Finset.mem_Ico] at ht0
  have up (t : ℕ) (h1 : (i : ℕ) ≤ t) (h2 : t < i') : e t ≤ e t0 := by
    by_cases hj : t < j
    · exact mx t (Finset.mem_Ico.mpr ⟨h1, by omega⟩)
    · obtain ⟨t', h3, h4, h5⟩ := n1 t h2 (by omega)
      exact h5.trans (mx t' (Finset.mem_Ico.mpr ⟨h4, by omega⟩))
  have low (s : ℕ) (h1 : s < j') (h2 : (j : ℕ) ≤ s) (h3 : (i' : ℕ) ≤ s) : e s < e t0 := by
    obtain ⟨t', h4, h5, h6⟩ := n2 s h1 h2 h3
    exact h6.trans_le (up t' h5 h4)
  have big {q : ℕ} (h1 : t0 < q) (h2 : q < m) (h3 : (i : ℕ) ≤ t0) : W (e t0) ≤ a q - a i := by
    rw [← sub_add_sub (mono h3 (by omega)) (mono h1.le h2)]
    refine le_trans ?_ le_add_self
    rw [← sub_add_sub (mono (Nat.le_succ t0) (by omega)) (mono h1 h2)]
    exact (he t0 (by omega)).2.1.trans le_self_add
  by_cases hj : (j : ℕ) < i'
  · have A := big (q := j) (by omega) (by omega) ht0.1
    have B : a i' - a j < W (e t0 + 1) := (gaps_lt hj.le fun t h1 h2 =>
      ⟨mono (Nat.le_succ t) (by omega), (he t (by omega)).2.2.trans_le
        (W_le (Nat.succ_le_succ (up t (by omega) h1)))⟩).2
    have C : a j' - a i' < W (e t0) := (gaps_lt ij' fun t h1 h2 =>
      ⟨mono (Nat.le_succ t) (by omega), (he t (by omega)).2.2.trans_le (W_le (low t h1 (by omega) h2))⟩).2
    have := no_swap A B C
    rw [sub_add_sub (mono ij0.le (by omega)) (mono hj.le mi), sub_add_sub (mono hj.le mi) (mono ij' mj)] at this
    refine absurd ((add_lt_add_iff_left (a j)).mpr this) (not_lt.mpr ?_)
    rw [Ordinal.add_sub_cancel_of_le (mono jj0.le mj)]
    exact key
  · have A := big (q := i') (by omega) mi ht0.1
    have C : a j' - a j < W (e t0) := (gaps_lt jj0.le fun t h1 h2 =>
      ⟨mono (Nat.le_succ t) (by omega), (he t (by omega)).2.2.trans_le (W_le (low t h1 h2 (by omega)))⟩).2
    refine absurd ((add_lt_add_iff_left (a j)).mpr (C.trans_le A)) (not_lt.mpr ?_)
    rw [Ordinal.add_sub_cancel_of_le (mono jj0.le mj)]
    exact key

/-- **Which patterns occur along ω^r.** -/
theorem pow_iff {r : ℕ} {G : ι → Fin m → Fin m → Prop} :
    Along (W.{u} r) G ↔ Good G ∧ ∃ e : ℕ → ℕ, (∀ i, i + 1 < m → e i < r) ∧ Fits G e :=
  ⟨fun h => ⟨h.good, fits_of_along h⟩, fun ⟨g, _, b, H⟩ => along_of_fits g b H⟩

/-- **Which patterns occur along ω**: those where no mover fixes a seed and moves an earlier one. -/
theorem omega_iff {G : ι → Fin m → Fin m → Prop} :
    Along (W.{u} 1) G ↔ Good G ∧ ∀ a i j i', G a i j → G a i' i' → i < i' → i = j := by
  rw [pow_iff]
  refine and_congr_right fun g => ⟨?_, fun H => ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, ?_⟩⟩
  · rintro ⟨e, b, H⟩ a i j i' h h' l
    by_contra ne
    have ij := lt_of_le_of_ne (g a i j h).1 ne
    have m1 := i'.2
    have l0 : (i : ℕ) < i' := l
    have ij0 : (i : ℕ) < j := ij
    rcases H a i j i' i' h h' l ij with ⟨s, h1, h2, h3⟩ | ⟨s, h1, h2, h3, h4⟩
    · have := h3 i ij0 le_rfl
      have := b s (by omega)
      omega
    · omega
  · intro a i j i' j' h h' l ij
    have jj : j < j' := ((g a i j h).2 i' j' h').mp l
    have ne : i' ≠ j' := by rintro rfl; exact ij.ne (H a i j i' h h' l)
    have ij' := lt_of_le_of_ne (g a i' j' h').1 ne
    have jj : (j : ℕ) < j' := jj
    have ij' : (i' : ℕ) < j' := ij'
    exact .inr ⟨j' - 1, by omega, by omega, by omega, fun _ _ _ => le_rfl⟩

end LogicUnity.CrossRepo.MainMeasMov
