import LogicUnity.TrackC.ProofsNatural3

/-!
# LogicUnity.Lanes.FableC1.Pumping

LU-C-L5 (*Pumping for natural matrices*, notes C-R07 §2), in general: for a
`(d+1)×(d+1)` matrix `A` of natural numbers with `A 0 0 ≥ 1` and last row `e_d`,
`A ^ (n + c) ≥ A ^ n` entrywise for all `n ≥ d − 1`, where `c = lcm(1..d−1)`
(any `c` divisible by `1, …, d − 1` will do).

The hand proof is an injection on walks. Here the walks are replaced by a renewal
identity, `(X + E)^(n+1) = X^(n+1) + ∑_{r ≤ n} X^r E (X + E)^(n−r)` (`add_pow_succ_renewal`),
which is the decomposition of a walk at its first use of an `E`-edge.

* `pump_colRestrict` — the middle states. `colRestrict A T` is `A` with the columns
  outside `T` zeroed, so its powers count the walks that stay in `T` after the first
  vertex. For a start `i ∈ T` and `n ≥ |T|`, `(colRestrict A T)^(n+c) ≥ (colRestrict A T)^n`
  in row `i`, whenever `1, …, |T|` divide `c`. Induction on `|T|`: split at the first
  return to `i`; a walk that never returns lives in `T \ {i}`; a first return of length
  `r ≤ |T|` is repeated `c / r` times; a first return longer than `|T|` is pumped inside
  `T \ {i}`.
* `pow_add_ge_of_monotone_rows` — states whose rows are already monotone in `n` (here
  state `0` and the last state) can be discounted: split at the first visit to them.
* `pumping_nat` — LU-C-L5 over `ℕ`; `pumping_nat_lcm` with `c = lcm(1..d−1)`.
* `pumping_real`, `pumping_real_lcm` — the same in the form used by Track C (real
  matrices with natural entries, `MatGE`).
* `sq_sq_ge_sq_dim3'` — the instance `d = 3` (`A⁴ ≥ A²`) recovered from the general lemma.
-/

namespace LogicUnity.Lanes.FableC1

open LogicUnity.TrackC Matrix Finset

/-- Renewal identity: split a word in `X, E` of length `n + 1` at its first `E`. -/
theorem add_pow_succ_renewal {R : Type*} [Semiring R] (X E : R) (n : ℕ) :
    (X + E) ^ (n + 1) =
      X ^ (n + 1) + ∑ r ∈ range (n + 1), X ^ r * E * (X + E) ^ (n - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have h : ∀ r ∈ range (n + 1), X ^ (r + 1) * E * (X + E) ^ (n + 1 - (r + 1)) =
        X * (X ^ r * E * (X + E) ^ (n - r)) := by
      intro r _
      rw [Nat.add_sub_add_right, pow_succ', mul_assoc, mul_assoc, mul_assoc]
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, pow_zero, one_mul, Nat.sub_zero,
      ← add_assoc, pow_succ' X (n + 1), ← mul_add, ← ih, ← add_mul, ← pow_succ']

section General

variable {ι : Type*} [DecidableEq ι]

/-- `A` with the columns outside `T` set to zero. -/
def colRestrict (A : Matrix ι ι ℕ) (T : Finset ι) : Matrix ι ι ℕ :=
  fun i k => if k ∈ T then A i k else 0

theorem colRestrict_split (A : Matrix ι ι ℕ) {T P : Finset ι} (hP : P ⊆ T) :
    colRestrict A T = colRestrict A (T \ P) + colRestrict A P := by
  ext i k
  simp only [colRestrict, Matrix.add_apply, Finset.mem_sdiff]
  by_cases hk : k ∈ P
  · simp [hk, hP hk]
  · simp [hk]

variable [Fintype ι]

theorem mul_colRestrict_apply (N A : Matrix ι ι ℕ) (P : Finset ι) (i l : ι) :
    (N * colRestrict A P) i l = if l ∈ P then (N * A) i l else 0 := by
  simp only [Matrix.mul_apply, colRestrict]
  split_ifs <;> simp

theorem mul_colRestrict_singleton_mul_apply (N A M : Matrix ι ι ℕ) (i j : ι) :
    (N * colRestrict A {i} * M) i j = (N * A) i i * M i j := by
  rw [Matrix.mul_apply]
  simp only [mul_colRestrict_apply, Finset.mem_singleton, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp

theorem mul_colRestrict_mul_le (N A M₁ M₂ : Matrix ι ι ℕ) (P : Finset ι)
    (h : ∀ p ∈ P, ∀ j, M₁ p j ≤ M₂ p j) (i j : ι) :
    (N * colRestrict A P * M₁) i j ≤ (N * colRestrict A P * M₂) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_colRestrict_apply]
  split_ifs with hl
  · exact Nat.mul_le_mul_left _ (h l hl j)
  · simp

theorem pow_entry_mul_le (M : Matrix ι ι ℕ) (a b : ℕ) (i k j : ι) :
    (M ^ a) i k * (M ^ b) k j ≤ (M ^ (a + b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun k => (M ^ a) i k * (M ^ b) k j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

theorem pow_diag_pow_le (M : Matrix ι ι ℕ) (a q : ℕ) (i : ι) :
    ((M ^ a) i i) ^ q ≤ (M ^ (a * q)) i i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul_right _ ih).trans (pow_entry_mul_le M (a * q) a i i i)

/-- Renewal at the start state `i ∈ T`: a walk either never returns to `i`, or returns
for the first time after `r + 1` steps. -/
theorem renewal_entry (A : Matrix ι ι ℕ) {T : Finset ι} {i : ι} (hi : i ∈ T) (N : ℕ)
    (j : ι) :
    (colRestrict A T ^ (N + 1)) i j =
      (colRestrict A (T.erase i) ^ (N + 1)) i j +
        ∑ r ∈ range (N + 1),
          (colRestrict A (T.erase i) ^ r * A) i i * (colRestrict A T ^ (N - r)) i j := by
  have hR : colRestrict A T = colRestrict A (T.erase i) + colRestrict A {i} := by
    have := colRestrict_split A (T := T) (P := {i}) (by simpa using hi)
    rwa [Finset.sdiff_singleton_eq_erase] at this
  have key := add_pow_succ_renewal (colRestrict A (T.erase i)) (colRestrict A {i}) N
  rw [← hR] at key
  rw [key, Matrix.add_apply, Matrix.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun r _ => mul_colRestrict_singleton_mul_apply _ _ _ _ _

/-- From starts inside `T` to arbitrary starts, at the cost of one step. -/
theorem pump_out (A : Matrix ι ι ℕ) (T : Finset ι) (m c : ℕ)
    (H : ∀ i ∈ T, ∀ n, m ≤ n → ∀ j,
      (colRestrict A T ^ n) i j ≤ (colRestrict A T ^ (n + c)) i j)
    (i : ι) (n : ℕ) (hn : m + 1 ≤ n) (j : ι) :
    (colRestrict A T ^ n) i j ≤ (colRestrict A T ^ (n + c)) i j := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_right_comm, pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : k ∈ T
  · exact Nat.mul_le_mul_left _ (H k hk n (by omega) j)
  · simp [colRestrict, hk]

/-- **Pumping inside a set of states.** Walks that start in `T` and stay in `T`:
`n ≥ |T|` steps can be extended by `c` steps, if `1, …, |T|` all divide `c`. -/
theorem pump_colRestrict (A : Matrix ι ι ℕ) :
    ∀ (m : ℕ) (T : Finset ι), T.card = m → ∀ c : ℕ, (∀ ℓ, 1 ≤ ℓ → ℓ ≤ m → ℓ ∣ c) →
      ∀ i ∈ T, ∀ n, m ≤ n → ∀ j,
        (colRestrict A T ^ n) i j ≤ (colRestrict A T ^ (n + c)) i j := by
  intro m
  induction m with
  | zero =>
    intro T hT c _ i hi
    rw [Finset.card_eq_zero] at hT
    simp [hT] at hi
  | succ m ih =>
    intro T hT c hc i hi n hn j
    have hT' : (T.erase i).card = m := by rw [Finset.card_erase_of_mem hi, hT]; rfl
    -- pumping in `T \ {i}`, from any start, for at least `m + 1` steps
    have H' := pump_out A (T.erase i) m c
      (ih (T.erase i) hT' c fun ℓ h1 h2 => hc ℓ h1 (by omega))
    set R := colRestrict A T with hRdef
    set R' := colRestrict A (T.erase i) with hR'def
    -- weight of the first returns to `i` of length `r + 1`
    set G : ℕ → ℕ := fun r => (R' ^ r * A) i i with hG
    have ren : ∀ N j, (R ^ (N + 1)) i j =
        (R' ^ (N + 1)) i j + ∑ r ∈ range (N + 1), G r * (R ^ (N - r)) i j :=
      fun N j => renewal_entry A hi N j
    -- (a) a first return is a closed walk
    have hGle : ∀ r, G r ≤ (R ^ (r + 1)) i i := by
      intro r
      rw [ren r i]
      refine le_add_left ?_
      have := Finset.single_le_sum (f := fun s => G s * (R ^ (r - s)) i i)
        (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ r)
      simpa using this
    -- (b) a short first return can be repeated `c / (r + 1)` times
    have hshort : ∀ r, r < m + 1 → ∀ s j, G r * (R ^ s) i j ≤ G r * (R ^ (s + c)) i j := by
      intro r hr s j
      rcases Nat.eq_zero_or_pos (G r) with h0 | hpos
      · simp [h0]
      · refine Nat.mul_le_mul_left _ ?_
        obtain ⟨q, hq⟩ := hc (r + 1) (by omega) (by omega)
        have h1 : 1 ≤ (R ^ (r + 1)) i i := Nat.le_trans hpos (hGle r)
        have h2 : 1 ≤ (R ^ c) i i := by
          rw [hq]
          exact (Nat.one_le_pow _ _ h1).trans (pow_diag_pow_le R (r + 1) q i)
        calc (R ^ s) i j = 1 * (R ^ s) i j := (one_mul _).symm
          _ ≤ (R ^ c) i i * (R ^ s) i j := Nat.mul_le_mul_right _ h2
          _ ≤ (R ^ (c + s)) i j := pow_entry_mul_le R c s i i j
          _ = (R ^ (s + c)) i j := by rw [Nat.add_comm]
    -- (c) a long first return can be pumped inside `T \ {i}`
    have hlong : ∀ r, m + 1 ≤ r → G r ≤ G (r + c) := by
      intro r hr
      simp only [hG, Matrix.mul_apply]
      exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (H' i r hr k)
    -- assemble
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hn' : m ≤ n := by omega
    rw [Nat.add_right_comm, ren n j, ren (n + c) j]
    refine Nat.add_le_add ?_ ?_
    · have := H' i (n + 1) (by omega) j
      rwa [Nat.add_right_comm] at this
    · set φ : ℕ → ℕ := fun r => if r < m + 1 then r else r + c with hφ
      set h : ℕ → ℕ := fun s => G s * (R ^ (n + c - s)) i j with hh
      have step1 : ∀ r ∈ range (n + 1), G r * (R ^ (n - r)) i j ≤ h (φ r) := by
        intro r hr
        have hrn : r ≤ n := by simpa [Nat.lt_succ_iff] using hr
        simp only [hφ, hh]
        split_ifs with hlt
        · have e : n + c - r = n - r + c := by omega
          rw [e]
          exact hshort r hlt _ j
        · have e : n + c - (r + c) = n - r := by omega
          rw [e]
          exact Nat.mul_le_mul_right _ (hlong r (by omega))
      have hinj : ∀ x ∈ range (n + 1), ∀ y ∈ range (n + 1), φ x = φ y → x = y := by
        intro x _ y _ hxy
        simp only [hφ] at hxy
        split_ifs at hxy <;> omega
      have hsub : (range (n + 1)).image φ ⊆ range (n + c + 1) := by
        intro s hs
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
        have hrn : r < n + 1 := Finset.mem_range.1 hr
        simp only [hφ, Finset.mem_range]
        split_ifs <;> omega
      calc ∑ r ∈ range (n + 1), G r * (R ^ (n - r)) i j
          ≤ ∑ r ∈ range (n + 1), h (φ r) := Finset.sum_le_sum step1
        _ = ∑ s ∈ (range (n + 1)).image φ, h s := (Finset.sum_image hinj).symm
        _ ≤ ∑ s ∈ range (n + c + 1), h s :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

/-- **Discounting monotone states.** If the rows of the powers of `A` at the states of `P`
are nondecreasing in the exponent, then only the remaining `|Pᶜ|` states count for the
pumping threshold and period. -/
theorem pow_add_ge_of_monotone_rows (A : Matrix ι ι ℕ) (P : Finset ι)
    (hP : ∀ p ∈ P, ∀ n j, (A ^ n) p j ≤ (A ^ (n + 1)) p j)
    (c : ℕ) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ Pᶜ.card → ℓ ∣ c) (n : ℕ) (hn : Pᶜ.card ≤ n)
    (i j : ι) : (A ^ n) i j ≤ (A ^ (n + c)) i j := by
  have hP' : ∀ c, ∀ p ∈ P, ∀ n j, (A ^ n) p j ≤ (A ^ (n + c)) p j := by
    intro c
    induction c with
    | zero => intro p _ n j; exact le_refl _
    | succ c ih => intro p hp n j; exact (ih p hp n j).trans (hP p hp (n + c) j)
  by_cases hi : i ∈ P
  · exact hP' c i hi n j
  have hiT : i ∈ Pᶜ := Finset.mem_compl.2 hi
  have hpos : 0 < Pᶜ.card := Finset.card_pos.2 ⟨i, hiT⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  set R' := colRestrict A Pᶜ with hR'def
  set E := colRestrict A P with hEdef
  have hA : A = R' + E := by
    ext a b
    simp only [hR'def, hEdef, colRestrict, Matrix.add_apply, Finset.mem_compl]
    by_cases hb : b ∈ P <;> simp [hb]
  have key : ∀ N, A ^ (N + 1) =
      R' ^ (N + 1) + ∑ r ∈ range (N + 1), R' ^ r * E * A ^ (N - r) := by
    intro N
    have := add_pow_succ_renewal R' E N
    rwa [← hA] at this
  rw [Nat.add_right_comm, key n, key (n + c), Matrix.add_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.sum_apply]
  refine Nat.add_le_add ?_ ?_
  · have := pump_colRestrict A Pᶜ.card Pᶜ rfl c hc i hiT (n + 1) hn j
    rwa [Nat.add_right_comm] at this
  · calc ∑ r ∈ range (n + 1), (R' ^ r * E * A ^ (n - r)) i j
        ≤ ∑ r ∈ range (n + 1), (R' ^ r * E * A ^ (n + c - r)) i j := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrn : r < n + 1 := Finset.mem_range.1 hr
          have e : n + c - r = n - r + c := by omega
          rw [e]
          exact mul_colRestrict_mul_le _ _ _ _ _ (fun p hp j => hP' c p hp (n - r) j) i j
      _ ≤ ∑ r ∈ range (n + c + 1), (R' ^ r * E * A ^ (n + c - r)) i j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) fun _ _ _ => Nat.zero_le _

end General

/-! ### LU-C-L5 -/

/-- **LU-C-L5, natural entries.** `A` is `(d+1)×(d+1)` over `ℕ`, `A 0 0 ≥ 1`, last row
`e_d`; `c` is divisible by `1, …, d − 1`. Then `A ^ (n + c) ≥ A ^ n` entrywise for
`n ≥ d − 1`. -/
theorem pumping_nat {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last d) j = if j = Fin.last d then 1 else 0)
    {c : ℕ} (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) {n : ℕ} (hn : d - 1 ≤ n)
    (i j : Fin (d + 1)) : (A ^ n) i j ≤ (A ^ (n + c)) i j := by
  have hcard : ({0, Fin.last d} : Finset (Fin (d + 1)))ᶜ.card ≤ d - 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · have : 0 < ({0, Fin.last d} : Finset (Fin (d + 1))).card :=
        Finset.card_pos.2 ⟨0, by simp⟩
      omega
    · have hne : (0 : Fin (d + 1)) ≠ Fin.last d := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [Finset.card_pair hne]
      omega
  refine pow_add_ge_of_monotone_rows A {0, Fin.last d} ?_ c
    (fun ℓ h1 h2 => hc ℓ h1 (h2.trans hcard)) n (hcard.trans hn) i j
  intro p hp n j
  rcases Finset.mem_insert.1 hp with rfl | hp
  · rw [pow_succ', Matrix.mul_apply]
    calc (A ^ n) 0 j = 1 * (A ^ n) 0 j := (one_mul _).symm
      _ ≤ A 0 0 * (A ^ n) 0 j := Nat.mul_le_mul_right _ h00
      _ ≤ ∑ k, A 0 k * (A ^ n) k j :=
          Finset.single_le_sum (f := fun k => A 0 k * (A ^ n) k j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  · rw [Finset.mem_singleton.1 hp, pow_succ', Matrix.mul_apply]
    simp [hbot]

/-- **LU-C-L5** as stated in `CONJECTURES.md`: `c = lcm(1..d−1)`. -/
theorem pumping_nat_lcm {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)
    (h00 : 1 ≤ A 0 0) (hbot : ∀ j, A (Fin.last d) j = if j = Fin.last d then 1 else 0)
    {n : ℕ} (hn : d - 1 ≤ n) (i j : Fin (d + 1)) :
    (A ^ n) i j ≤ (A ^ (n + (Finset.Icc 1 (d - 1)).lcm id)) i j :=
  pumping_nat A h00 hbot
    (fun _ h1 h2 => Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨h1, h2⟩)) hn i j

/-- **LU-C-L5 in the form used by Track C**: a real matrix with natural entries. -/
theorem pumping_real {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hnat : ∀ i j, ∃ k : ℕ, A i j = (k : ℝ)) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last d) j = if j = Fin.last d then 1 else 0)
    {c : ℕ} (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) {n : ℕ} (hn : d - 1 ≤ n) :
    MatGE (A ^ (n + c)) (A ^ n) := by
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ, ∀ i j, A i j = (B i j : ℝ) := by
    choose B hB using hnat
    exact ⟨B, hB⟩
  have hA : A = (Nat.castRingHom ℝ).mapMatrix B := by
    ext i j
    simp [hB]
  have h00' : 1 ≤ B 0 0 := by
    have := h00
    rw [hB] at this
    exact_mod_cast this
  have hbot' : ∀ j, B (Fin.last d) j = if j = Fin.last d then 1 else 0 := by
    intro j
    have := hbot j
    rw [hB] at this
    split_ifs at this ⊢ <;> exact_mod_cast this
  intro i j
  rw [hA, ← map_pow, ← map_pow]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_natCast]
  exact_mod_cast pumping_nat B h00' hbot' hc hn i j

/-- `pumping_real` with `c = lcm(1..d−1)`. -/
theorem pumping_real_lcm {d : ℕ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ}
    (hnat : ∀ i j, ∃ k : ℕ, A i j = (k : ℝ)) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last d) j = if j = Fin.last d then 1 else 0)
    {n : ℕ} (hn : d - 1 ≤ n) :
    MatGE (A ^ (n + (Finset.Icc 1 (d - 1)).lcm id)) (A ^ n) :=
  pumping_real hnat h00 hbot
    (fun _ h1 h2 => Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨h1, h2⟩)) hn

/-- The instance `d = 3` (`sq_sq_ge_sq_dim3`, LU-C-K5), recovered from the general lemma. -/
theorem sq_sq_ge_sq_dim3' {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hnat : ∀ i j, ∃ k : ℕ, A i j = (k : ℝ)) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A 3 j = if j = 3 then 1 else 0) : MatGE ((A * A) * (A * A)) (A * A) := by
  have h := pumping_real (d := 3) (c := 2) (n := 2) hnat h00 hbot
    (fun ℓ h1 h2 => by interval_cases ℓ <;> decide) (by decide)
  have e4 : A ^ (2 + 2) = (A * A) * (A * A) := by
    rw [pow_add, pow_two]
  rwa [e4, pow_two] at h

end LogicUnity.Lanes.FableC1

#print axioms LogicUnity.Lanes.FableC1.pump_colRestrict
#print axioms LogicUnity.Lanes.FableC1.pumping_nat
#print axioms LogicUnity.Lanes.FableC1.pumping_nat_lcm
#print axioms LogicUnity.Lanes.FableC1.pumping_real
#print axioms LogicUnity.Lanes.FableC1.pumping_real_lcm
#print axioms LogicUnity.Lanes.FableC1.sq_sq_ge_sq_dim3'
