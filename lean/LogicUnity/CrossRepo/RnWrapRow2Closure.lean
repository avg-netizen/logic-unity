import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.RnIndexOmegaOmega
import LogicUnity.CrossRepo.RnKappaIndex
import R1Calculator.Correctness

/-!
# Row-2 Wrapping (`wrapRow2`), `H * ω²` Jump, `idxBelow` Multiplicativity, and `· ω^ω` Closure

Builds unconditionally on `RnCanonicalOrderTypeLaws` (`wrapMulOmega`, `valueIndex_add`,
`canonicalAnswer_two_eq_unmarkedOrderType`) and `RnIndexOmegaOmega` (`idxBelow`,
`idxBelow_eq_valueIndex`) in pure `R₂` (`presents (· ≤ 2) false rows`):

1. **Iterated `wrapMulOmega` and `· ω^n` / `· ω^ω` bounds below `coreBound`:**
   - `wrapMulOmega_iter_pattern`: `pattern 2 c → pattern 2 (wrapMulOmega^[n] c)`.
   - `mul_opow_nat_lt_wrapIter`: for `n ≥ 1`,
     `canonicalValue 2 c * ω ^ (n : O) < canonicalValue 2 (wrapMulOmega^[n] c)`.
   - `mul_opow_nat_lt_coreBound`: `∀ H ∈ unmarkedMaxima, ∀ n : ℕ, H * ω ^ (n : O) < coreBound`.
   - `mul_opow_omega_le_coreBound`: `∀ H ∈ unmarkedMaxima, H * ω ^ ω ≤ coreBound`.
2. **Explicit row-2 wrapper `wrapRow2` (same size `size c + 2`, adding `0 <₂ (size c + 1)`):**
   - `wrapRow2_pattern`: `pattern 2 c → pattern 2 (wrapRow2 c)`.
   - `wrapRow2_reflect_wrapMulOmega`: in every pure-`R₂` presentation, any realization `μ` of
     `wrapRow2 c` reflects a cover of `wrapMulOmega c` below `μ 0` above any `u < μ 0`, with
     its top point equal to `μ 0`.
   - `wrapMulOmega_mul_omega_le_root`:
     `canonicalValue 2 (wrapMulOmega c) * ω ≤ μ 0`.
   - `mul_omega_sq_lt_wrapRow2`:
     `canonicalValue 2 c * ω ^ (2 : O) < canonicalValue 2 (wrapRow2 c)`
     (strictly sharpening `wrapMulOmega`'s `H * ω` bound at the exact same code size `size c + 2`).
   - `mul_omega_sq_lt_coreBound`: `∀ H ∈ unmarkedMaxima, H * ω ^ (2 : O) < coreBound`.
3. **Exact `idxBelow` multiplicativity on hard walls (from `valueIndex_add` and continuity):**
   - `idxBelow_mul_nat`: `∀ H ∈ unmarkedMaxima, ∀ n : ℕ, idxBelow (H * n) = idxBelow H * n`.
   - `idxBelow_mul_omega`: `∀ H ∈ unmarkedMaxima, idxBelow (H * ω) = idxBelow H * ω`.
4. **Closure of `canonicalAnswer 2` (= `unmarkedOrderType`) under `· ω^n` and `· ω^ω`:**
   - `canonicalAnswer_two_mul_opow_nat_lt` / `unmarkedOrderType_mul_opow_nat_lt`.
   - `canonicalAnswer_two_mul_opow_omega_le` / `unmarkedOrderType_mul_opow_omega_le`.
5. **Executable `R1Calculator` checks below `ε₀` (`by decide`)** for the row-1 shadows.
-/

namespace LogicUnity.CrossRepo.RnWrapRow2Closure

open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnII3Canonical313
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnUnmarkedCore313
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnHardWall
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnIndexOmegaOmega
open LogicUnity.CrossRepo.RnAnFamily (shift_down sub_lt_sub_of_le)
open LogicUnity.CrossRepo.RnKappaIndex (closed)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev PMat := OriginalProblems.Patterns.Matrix

private theorem rowOne_of_rowTwo {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : O} (h2 : rows 2 a b) : rows 1 a b := by
  have ⟨hle, helem⟩ := (hR.2 2 (by decide) (by decide) a b).mp h2
  exact (hR.2 1 Nat.one_pos (by decide) a b).mpr
    ⟨hle, fun q hq => helem q (by omega)⟩

/-! ## 1. Iterated `wrapMulOmega` and `· ω^n` closure -/

theorem wrapMulOmega_iter_pattern {c : ℕ} (hc : pattern 2 c) :
    ∀ n : ℕ, pattern 2 (wrapMulOmega^[n] c)
  | 0 => hc
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact wrapMulOmega_pattern (wrapMulOmega_iter_pattern hc n)

theorem mul_opow_nat_lt_wrapIter {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) :
    ∀ n : ℕ, 1 ≤ n →
      canonicalValue 2 c * ω ^ (n : O) < canonicalValue 2 (wrapMulOmega^[n] c)
  | 0, h => (Nat.not_succ_le_zero 0 h).elim
  | 1, _ => by
    simpa [opow_one] using mul_omega_lt_wrapMulOmega hR hc
  | n + 2, _ => by
    have ih := mul_opow_nat_lt_wrapIter hR hc (n + 1) (Nat.succ_pos n)
    have hstep := mul_omega_lt_wrapMulOmega hR (wrapMulOmega_iter_pattern hc (n + 1))
    rw [Function.iterate_succ_apply']
    calc canonicalValue 2 c * ω ^ ((n + 2 : ℕ) : O)
        = (canonicalValue 2 c * ω ^ ((n + 1 : ℕ) : O)) * ω := by
            rw [Nat.cast_succ, opow_add, opow_one, mul_assoc]
      _ ≤ canonicalValue 2 (wrapMulOmega^[n + 1] c) * ω :=
            mul_le_mul_left ih.le ω
      _ < canonicalValue 2 (wrapMulOmega (wrapMulOmega^[n + 1] c)) := hstep

theorem mul_nat_mem_unmarkedMaxima {H : O} (hH : H ∈ unmarkedMaxima) :
    ∀ n : ℕ, H * (n : O) ∈ unmarkedMaxima
  | 0 => by
    simpa [unmarkedMaxima_eq_canonicalRange] using zero_mem_canonicalRange
  | n + 1 => by
    rw [Nat.cast_succ, mul_add_one]
    exact add_mem_unmarkedMaxima (mul_nat_mem_unmarkedMaxima hH n) hH

theorem mul_opow_nat_lt_coreBound {H : O} (hH : H ∈ unmarkedMaxima) (n : ℕ) :
    H * ω ^ (n : O) < coreBound := by
  cases n with
  | zero =>
    simpa using (mem_unmarkedMaxima_iff_wilkenHardWall.mp hH).1
  | succ k =>
    rw [unmarkedMaxima_eq_canonicalRange] at hH
    obtain ⟨c, hc, rfl⟩ := hH
    have hlt := mul_opow_nat_lt_wrapIter RnWilken313.presents_rows hc (k + 1) (Nat.succ_pos k)
    have hmem : canonicalValue 2 (wrapMulOmega^[k + 1] c) ∈ unmarkedMaxima := by
      rw [unmarkedMaxima_eq_canonicalRange]
      exact ⟨wrapMulOmega^[k + 1] c, wrapMulOmega_iter_pattern hc (k + 1), rfl⟩
    exact hlt.trans (mem_unmarkedMaxima_iff_wilkenHardWall.mp hmem).1

theorem mul_opow_omega_le_coreBound {H : O} (hH : H ∈ unmarkedMaxima) :
    H * ω ^ ω ≤ coreBound := by
  rcases eq_or_ne H 0 with rfl | hH0
  · simp
  have hnorm : Order.IsNormal (fun x : O => H * ω ^ x) :=
    (Ordinal.isNormal_mul_right (pos_iff_ne_zero.mpr hH0)).comp
      (Ordinal.isNormal_opow one_lt_omega0)
  refine (Order.isNormal_iff.1 hnorm).2 ω isSuccLimit_omega0 coreBound fun β hβ => ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  exact (mul_opow_nat_lt_coreBound hH n).le

/-! ## 2. Explicit `wrapRow2` wrapper and `H * ω² < canonicalValue 2 (wrapRow2 c)` -/

/-- Wrap any valid order-two code `c` with a fresh root `0` reaching every point in row 1,
a fresh top `size c + 1`, and the proper row-two edge `0 <₂ (size c + 1)`. -/
noncomputable def wrapRow2Rel (c r i j : ℕ) : Bool := by
  classical
  exact if r = 1 then
    decide (i = j ∨ (i = 0 ∧ j < size c + 2) ∨
      (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c 1 (i - 1) (j - 1)))
  else
    decide (i = j ∨ (i = 0 ∧ j = size c + 1) ∨
      (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c 2 (i - 1) (j - 1)))

@[irreducible] noncomputable def wrapRow2 (c : ℕ) : ℕ :=
  encodeMatrix 2 (size c + 2) (wrapRow2Rel c)

theorem wrapRow2_size (c : ℕ) : size (wrapRow2 c) = size c + 2 := by
  unfold wrapRow2; exact size_encodeMatrix _ _ _

theorem wrapRow2_first {c i j : ℕ} (hi : i < size c + 2) (hj : j < size c + 2) :
    rel (wrapRow2 c) 1 i j ↔
      i = j ∨ (i = 0 ∧ j < size c + 2) ∨
        (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c 1 (i - 1) (j - 1)) := by
  unfold wrapRow2
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp [wrapRow2Rel]

theorem wrapRow2_second {c i j : ℕ} (hi : i < size c + 2) (hj : j < size c + 2) :
    rel (wrapRow2 c) 2 i j ↔
      i = j ∨ (i = 0 ∧ j = size c + 1) ∨
        (0 < i ∧ i ≤ size c ∧ 0 < j ∧ j ≤ size c ∧ rel c 2 (i - 1) (j - 1)) := by
  unfold wrapRow2
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp [wrapRow2Rel]

private theorem pattern_rel_le' {c r x y : ℕ} (hc : pattern 2 c) (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (hx : x < size c) (hy : y < size c) (hxy : rel c r x y) : x ≤ y := by
  rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
  · have h := (hc.2 0 (by decide) x hx y hy y hy).2.1 hxy
    simpa [rel] using h
  · have h1 := (hc.2 1 (by decide) x hx y hy y hy).2.1 hxy
    have h0 := (hc.2 0 (by decide) x hx y hy y hy).2.1 h1
    simpa [rel] using h0

theorem wrapRow2_pattern {c : ℕ} (hc : pattern 2 c) : pattern 2 (wrapRow2 c) := by
  refine ⟨by rw [wrapRow2_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [wrapRow2_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (wrapRow2 c) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, wrapRow2_first hx hx, wrapRow2_first hx hy,
      wrapRow2_first hy hz, wrapRow2_first hx hz, hz0]
    refine ⟨Or.inl trivial, ?_, ?_, ?_⟩
    · rintro (rfl | ⟨rfl, _⟩ | ⟨hx0, hxs, hy0, hys, hxy⟩)
      · exact le_rfl
      · omega
      · have := pattern_rel_le' hc le_rfl (by decide) (by omega) (by omega) hxy
        omega
    · intro hxy hyz
      rcases hxy with rfl | ⟨rfl, _⟩ | ⟨hx0, hxs, hy0, hys, hxy⟩
      · exact hyz
      · exact Or.inr (Or.inl ⟨rfl, hz⟩)
      · rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, _, hz0', hzs, hyz⟩
        · exact Or.inr (Or.inr ⟨hx0, hxs, hy0, hys, hxy⟩)
        · omega
        · exact Or.inr (Or.inr ⟨hx0, hxs, hz0', hzs,
            (hc.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.1
              hxy hyz⟩)
    · intro hxy hyz hxz
      rcases hxz with rfl | ⟨rfl, _⟩ | ⟨hx0, hxs, hz0', hzs, hxz⟩
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨rfl, hy⟩)
      · exact Or.inr (Or.inr ⟨hx0, hxs, by omega, by omega,
          (hc.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2
            (by simpa [rel] using (show x - 1 ≤ y - 1 by omega))
            (by simpa [rel] using (show y - 1 ≤ z - 1 by omega))
            hxz⟩)
  · simp only [show 1 + 1 = 2 from rfl, wrapRow2_second hx hx, wrapRow2_second hx hy,
      wrapRow2_second hy hz, wrapRow2_second hx hz,
      wrapRow2_first hx hy, wrapRow2_first hy hz]
    refine ⟨Or.inl trivial, ?_, ?_, ?_⟩
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨hx0, hxs, hy0, hys, hxy⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · exact Or.inr (Or.inr ⟨hx0, hxs, hy0, hys,
          (hc.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (y - 1) (by omega)).2.1 hxy⟩)
    · intro hxy hyz
      rcases hxy with rfl | ⟨rfl, rfl⟩ | ⟨hx0, hxs, hy0, hys, hxy⟩
      · exact hyz
      · rcases hyz with rfl | ⟨h0, _⟩ | ⟨_, hle, _, _, _⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · omega
        · omega
      · rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, _, hz0', hzs, hyz⟩
        · exact Or.inr (Or.inr ⟨hx0, hxs, hy0, hys, hxy⟩)
        · omega
        · exact Or.inr (Or.inr ⟨hx0, hxs, hz0', hzs,
            (hc.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.1
              hxy hyz⟩)
    · intro hxy hyz hxz
      rcases hxz with rfl | ⟨rfl, rfl⟩ | ⟨hx0, hxs, hz0', hzs, hxz⟩
      · rcases hxy with rfl | ⟨rfl, _⟩ | ⟨hx0, hxs, hy0, hys, hxy⟩
        · exact Or.inl rfl
        · exact Or.inl (by omega)
        · rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, _, hz0', hzs, hyz⟩
          · exact Or.inl rfl
          · omega
          · have h1 := pattern_rel_le' hc le_rfl (by decide) (by omega) (by omega) hxy
            have h2 := pattern_rel_le' hc le_rfl (by decide) (by omega) (by omega) hyz
            exact Or.inl (by omega)
      · rcases hyz with rfl | ⟨rfl, _⟩ | ⟨hy0, hys, _, _, hyz'⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl rfl
        · omega
      · have hxy' : rel c 1 (x - 1) (y - 1) := by
          rcases hxy with rfl | ⟨hx0', _⟩ | ⟨_, _, _, _, h⟩
          · exact (hc.2 0 (by decide) (x - 1) (by omega) (x - 1) (by omega) (x - 1) (by omega)).1
          · omega
          · exact h
        have hyz' : rel c 1 (y - 1) (z - 1) := by
          rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, _, _, _, h⟩
          · exact (hc.2 0 (by decide) (y - 1) (by omega) (y - 1) (by omega) (y - 1) (by omega)).1
          · omega
          · exact h
        have hy_pos : 0 < y := by
          rcases hxy with rfl | ⟨hx0', _⟩ | ⟨_, _, hy0, _, _⟩ <;> omega
        have hy_le : y ≤ size c := by
          rcases hyz with rfl | ⟨hy0', _⟩ | ⟨_, hys, _, _, _⟩ <;> omega
        exact Or.inr (Or.inr ⟨hx0, hxs, hy_pos, hy_le,
          (hc.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2
            hxy' hyz' hxz⟩)

/-- A `Σ₂` reflection lemma: if `rows 2 a b` with `a < b` and `μ` covers `wrapRow2 c`
with `μ 0 = a` and `μ (size c + 1) = b`, then for every `u < a` there is a cover `ν` of
`wrapMulOmega c` with `u < ν 0` and top point `ν (size c + 1) = a`. -/
theorem wrapRow2_reflect_wrapMulOmega {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) {μ : Fin (size (wrapRow2 c)) → O}
    (hμ : covers rows 2 (wrapRow2 c) μ) {u : O}
    (hu : u < μ ⟨0, by rw [wrapRow2_size]; omega⟩) :
    ∃ ν : Fin (size (wrapMulOmega c)) → O,
      covers rows 2 (wrapMulOmega c) ν ∧
      u < ν ⟨0, by rw [wrapMulOmega_size]; omega⟩ ∧
      ν ⟨size c + 1, by rw [wrapMulOmega_size]; omega⟩ = μ ⟨0, by rw [wrapRow2_size]; omega⟩ := by
  let k : ℕ := size c + 1
  let a : O := μ ⟨0, by rw [wrapRow2_size]; omega⟩
  let b : O := μ ⟨k, by rw [wrapRow2_size]; omega⟩
  have hab : a < b := hμ.1 (by show 0 < k; omega)
  have h2ab : rows 2 a b := by
    apply hμ.2 2 le_rfl ⟨0, by rw [wrapRow2_size]; omega⟩ ⟨k, by rw [wrapRow2_size]; omega⟩
    change rel (wrapRow2 c) 2 0 k
    rw [wrapRow2_second (by omega) (by omega)]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h1ab : rows 1 a b := rowOne_of_rowTwo hR h2ab
  have hlima : Order.IsSuccLimit a :=
    Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hab h2ab
  -- Variables in `sigma rows (· ≤ 2) false X mat [k, 1] v`:
  --   `0` is the universally quantified `z < X`
  --   `1 .. k` are the existentially quantified `w 0 .. w (k - 1)` (shifted by +1)
  --   `k + 1` is the parameter `u`.
  let topAtom : PMat := .neg (.conj (.le 1 0) (.neg (.row 1 1 0)))
  let atomOf : (ℕ × ℕ) → PMat := fun ij =>
    let i := ij.1; let j := ij.2
    let m_lt : PMat := if i < j then .neg (.le (j + 1) (i + 1)) else .le 0 0
    let m_r1 : PMat := if rel (wrapMulOmega c) 1 i j then .row 1 (i + 1) (j + 1) else .le 0 0
    let m_r2 : PMat := if rel (wrapMulOmega c) 2 i j then .row 2 (i + 1) (j + 1) else .le 0 0
    .conj m_lt (.conj m_r1 m_r2)
  let pairs : List (ℕ × ℕ) :=
    (List.range k).flatMap fun i => (List.range k).map fun j => (i, j)
  let bodyOf : List (ℕ × ℕ) → PMat := fun ps =>
    ps.foldr (fun p acc => .conj (atomOf p) acc) (.le 0 0)
  let mat : PMat :=
    .conj (.neg (.le 1 (k + 1))) (.conj (bodyOf pairs) topAtom)
  have heval_body : ∀ (ps : List (ℕ × ℕ)) (ρ : ℕ → O),
      OriginalProblems.Patterns.Matrix.eval rows (· ≤ 2) false ρ (bodyOf ps) ↔
        ∀ p ∈ ps, OriginalProblems.Patterns.Matrix.eval rows (· ≤ 2) false ρ (atomOf p) := by
    intro ps ρ
    induction ps with
    | nil => simp [bodyOf, OriginalProblems.Patterns.Matrix.eval]
    | cons p ps ih => simp [bodyOf, OriginalProblems.Patterns.Matrix.eval, ih]
  have hscope_body : ∀ (ps : List (ℕ × ℕ)),
      (∀ p ∈ ps, p.1 < k ∧ p.2 < k) →
      OriginalProblems.Patterns.Matrix.inScope (k + 2) (bodyOf ps) := by
    intro ps hps
    induction ps with
    | nil => simp [bodyOf, OriginalProblems.Patterns.Matrix.inScope]
    | cons p ps ih =>
      have ⟨h1, h2⟩ := hps p (List.mem_cons_self ..)
      have hrest := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      simp only [bodyOf, List.foldr, OriginalProblems.Patterns.Matrix.inScope, hrest, and_true, atomOf]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs <;> simp [OriginalProblems.Patterns.Matrix.inScope] <;> omega
      · split_ifs <;> simp [OriginalProblems.Patterns.Matrix.inScope] <;> omega
      · split_ifs <;> simp [OriginalProblems.Patterns.Matrix.inScope] <;> omega
  have hpairs_lt : ∀ p ∈ pairs, p.1 < k ∧ p.2 < k := by
    intro p hp
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨i, hi, j, hj, rfl⟩ := hp
    exact ⟨hi, hj⟩
  have hscope : mat.inScope ([k, 1].sum + 1) := by
    have hsum : [k, 1].sum + 1 = k + 2 := by simp
    rw [hsum]
    refine ⟨⟨by omega, by omega⟩, hscope_body pairs hpairs_lt, ?_⟩
    simp [topAtom, OriginalProblems.Patterns.Matrix.inScope]
  let v : ℕ → O := fun _ => u
  have hv : ∀ i < 1, v i < a := fun _ _ => hu
  -- Show `sigma` holds at `b`, witnessed by `w i := μ i` (`i < k`).
  have hsat_b : sigma rows (· ≤ 2) false b mat [k, 1] v := by
    simp only [sigma]
    refine ⟨fun i => if h : i < k then μ ⟨i, by rw [wrapRow2_size]; omega⟩ else 0, ?_, ?_⟩
    · intro i
      have hi : i.val < k := i.isLt
      simp only [dif_pos hi]
      exact hμ.1 (by show i.val < k; exact hi)
    · rintro ⟨z, hz, hnot⟩
      apply hnot
      simp only [mat, OriginalProblems.Patterns.Matrix.eval]
      refine ⟨?_, ?_, ?_⟩
      · simp only [show ¬ (1 < 1) by omega, show 1 - 1 < k by omega,
          show ¬ (k + 1 < 1) by omega, show ¬ (k + 1 - 1 < k) by omega,
          dite_true, dite_false, v, Nat.sub_self, not_le]
        exact hu
      · rw [heval_body]
        intro p hp
        have ⟨hi, hj⟩ := hpairs_lt p hp
        simp only [atomOf, OriginalProblems.Patterns.Matrix.eval]
        refine ⟨?_, ?_, ?_⟩
        · split_ifs with hlt
          · simp only [OriginalProblems.Patterns.Matrix.eval,
              show ¬ (p.2 + 1 < 1) by omega, show ¬ (p.1 + 1 < 1) by omega,
              dite_false, Nat.add_sub_cancel, dif_pos hi, dif_pos hj, not_le]
            exact hμ.1 (Fin.mk_lt_mk.mpr hlt)
          · simp [OriginalProblems.Patterns.Matrix.eval]
        · split_ifs with hr1
          · simp only [OriginalProblems.Patterns.Matrix.eval,
              show ¬ (p.1 + 1 < 1) by omega, show ¬ (p.2 + 1 < 1) by omega,
              dite_false, Nat.add_sub_cancel, dif_pos hi, dif_pos hj]
            refine ⟨by decide, ?_⟩
            apply hμ.2 1 (by decide) ⟨p.1, by rw [wrapRow2_size]; omega⟩ ⟨p.2, by rw [wrapRow2_size]; omega⟩
            change rel (wrapRow2 c) 1 p.1 p.2
            rw [wrapMulOmega_first (by omega) (by omega)] at hr1
            rw [wrapRow2_first (by omega) (by omega)]
            exact hr1
          · simp [OriginalProblems.Patterns.Matrix.eval]
        · split_ifs with hr2
          · simp only [OriginalProblems.Patterns.Matrix.eval,
              show ¬ (p.1 + 1 < 1) by omega, show ¬ (p.2 + 1 < 1) by omega,
              dite_false, Nat.add_sub_cancel, dif_pos hi, dif_pos hj]
            refine ⟨by decide, ?_⟩
            apply hμ.2 2 le_rfl ⟨p.1, by rw [wrapRow2_size]; omega⟩ ⟨p.2, by rw [wrapRow2_size]; omega⟩
            change rel (wrapRow2 c) 2 p.1 p.2
            rw [wrapMulOmega_second (by omega) (by omega)] at hr2
            rw [wrapRow2_second (by omega) (by omega)]
            rcases hr2 with heq | h
            · exact Or.inl heq
            · exact Or.inr (Or.inr h)
          · simp [OriginalProblems.Patterns.Matrix.eval]
      · simp only [topAtom, OriginalProblems.Patterns.Matrix.eval,
          show ¬ (1 < 1) by omega, show 1 - 1 < k by omega, show (0 : ℕ) < 1 by omega,
          dite_true, dite_false, Nat.sub_self, not_and]
        intro hle hnr
        exact hnr (by decide) (rowOne_between hR (by decide) hle (hz ⟨0, Nat.zero_lt_one⟩).le h1ab)
  -- Reflect `sigma` from `b` to `a` via `rows 2 a b`.
  have hsat_a : sigma rows (· ≤ 2) false a mat [k, 1] v :=
    (((hR.2 2 (by decide) (by decide) a b).mp h2ab).2 [k, 1] (by simp) 1 mat hscope v hv).mpr hsat_b
  simp only [sigma] at hsat_a
  obtain ⟨w, hw_lt, hall⟩ := hsat_a
  have hstep : ∀ z < a,
      u < w ⟨0, by omega⟩ ∧
      (∀ p ∈ pairs, OriginalProblems.Patterns.Matrix.eval rows (· ≤ 2) false (fun idx =>
        if h0 : idx < 1 then z
        else if h1 : idx - 1 < k then w ⟨idx - 1, h1⟩
        else v (idx - 1 - k)) (atomOf p)) ∧
      (w ⟨0, by omega⟩ ≤ z → rows 1 (w ⟨0, by omega⟩) z) := by
    intro z hz
    by_contra hbad
    apply hall
    refine ⟨fun _ => z, fun _ => hz, ?_⟩
    simp only [mat, OriginalProblems.Patterns.Matrix.eval, heval_body, topAtom]
    intro ⟨h1, h2, h3⟩
    apply hbad
    refine ⟨by simpa [v, show 0 < k by omega] using h1, h2, ?_⟩
    intro hle
    by_contra hnr
    exact h3 ⟨by simpa [show 0 < k by omega] using hle, fun h => hnr (by simpa [show 0 < k by omega] using h.2)⟩
  have h0 := hstep (w ⟨0, by omega⟩) (hw_lt ⟨0, by omega⟩)
  have h1wa : rows 1 (w ⟨0, by omega⟩) a := by
    refine closed hR (w ⟨0, by omega⟩) a (hw_lt ⟨0, by omega⟩).le fun γ hγ => ?_
    let z := max (w ⟨0, by omega⟩) (Order.succ γ)
    have hza : z < a := max_lt (hw_lt ⟨0, by omega⟩) (hlima.succ_lt hγ)
    exact ⟨z, (Order.lt_succ γ).trans_le (le_max_right _ _), hza,
      (hstep z hza).2.2 (le_max_left _ _)⟩
  -- Pack `ν : Fin (size (wrapMulOmega c)) → O` with `ν i = w i` for `i < k` and `ν k = a`.
  let ν : Fin (size (wrapMulOmega c)) → O := fun i =>
    if h : i.val < k then w ⟨i.val, h⟩ else a
  have hp_mem : ∀ i j, i < k → j < k → (i, j) ∈ pairs := fun i j hi hj => by
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨i, hi, j, hj, rfl⟩
  have hν_strict : StrictMono ν := by
    intro i j hij
    have hi_sz : i.val < size c + 2 := wrapMulOmega_size c ▸ i.isLt
    have hj_sz : j.val < size c + 2 := wrapMulOmega_size c ▸ j.isLt
    by_cases hj : j.val < k
    · have hi : i.val < k := Nat.lt_trans hij hj
      simp only [ν, dif_pos hi, dif_pos hj]
      have hat := h0.2.1 (i.val, j.val) (hp_mem i.val j.val hi hj)
      have := hat.1
      simp only [OriginalProblems.Patterns.Matrix.eval,
        if_pos (show i.val < j.val from hij),
        show ¬ (j.val + 1 < 1) by omega, show ¬ (i.val + 1 < 1) by omega,
        dite_false, Nat.add_sub_cancel, dif_pos hi, dif_pos hj, not_le] at this
      exact this
    · have hi : i.val < k := by omega
      simp only [ν, dif_pos hi, dif_neg hj]
      exact hw_lt ⟨i.val, hi⟩
  refine ⟨ν, ⟨hν_strict, ?_⟩, ?_, ?_⟩
  · intro r hr i j hrel
    have hi_sz : i.val < size c + 2 := wrapMulOmega_size c ▸ i.isLt
    have hj_sz : j.val < size c + 2 := wrapMulOmega_size c ▸ j.isLt
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (hν_strict.monotone (by simpa [rel] using hrel))
    · by_cases hi : i.val < k
      · by_cases hj : j.val < k
        · simp only [ν, dif_pos hi, dif_pos hj]
          have hat := h0.2.1 (i.val, j.val) (hp_mem i.val j.val hi hj)
          have hrel' : rel (wrapMulOmega c) 1 i.val j.val := hrel
          have := hat.2.1
          simp only [if_pos hrel', Matrix.eval] at this
          simpa [hi, hj] using this
        · have hj_eq : j.val = k := by omega
          have hi0 : i.val = 0 := by
            rw [show rel (wrapMulOmega c) 1 i.val j.val ↔ _ from wrapMulOmega_first hi_sz hj_sz] at hrel
            rcases hrel with heq | ⟨h0, _⟩ | ⟨_, _, _, hle, _⟩ <;> omega
          simp only [ν, dif_pos hi, dif_neg hj]
          simpa [hi0] using h1wa
      · have hi_eq : i.val = k := by omega
        have hj_eq : j.val = k := by
          have := pattern_rel_le' (wrapMulOmega_pattern hc) le_rfl (by decide) i.isLt j.isLt hrel
          omega
        simp only [ν, dif_neg hi, dif_neg (show ¬ j.val < k by omega)]
        exact (hR.2 1 Nat.one_pos (by decide) a a).mpr ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
    · by_cases hi : i.val < k
      · by_cases hj : j.val < k
        · simp only [ν, dif_pos hi, dif_pos hj]
          have hat := h0.2.1 (i.val, j.val) (hp_mem i.val j.val hi hj)
          have hrel' : rel (wrapMulOmega c) 2 i.val j.val := hrel
          have := hat.2.2
          simp only [if_pos hrel', Matrix.eval] at this
          simpa [hi, hj] using this
        · exfalso
          rw [show rel (wrapMulOmega c) 2 i.val j.val ↔ _ from wrapMulOmega_second hi_sz hj_sz] at hrel
          rcases hrel with heq | ⟨_, _, _, hle, _⟩ <;> omega
      · have hi_eq : i.val = k := by omega
        have hj_eq : j.val = k := by
          have := pattern_rel_le' (wrapMulOmega_pattern hc) (by decide) le_rfl i.isLt j.isLt hrel
          omega
        simp only [ν, dif_neg hi, dif_neg (show ¬ j.val < k by omega)]
        exact (hR.2 2 (by decide) le_rfl a a).mpr ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
  · simp only [ν, dif_pos (show 0 < k by omega)]; exact h0.1
  · simp only [ν, dif_neg (show ¬ (size c + 1) < k by omega)]; rfl

/-- In any pure-`R₂` presentation, `canonicalValue 2 (wrapMulOmega c) * ω ≤ μ 0` for every
realization `μ` of `wrapRow2 c`. -/
theorem wrapMulOmega_mul_omega_le_root {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) {μ : Fin (size (wrapRow2 c)) → O}
    (hμ : covers rows 2 (wrapRow2 c) μ) :
    canonicalValue 2 (wrapMulOmega c) * ω ≤ μ ⟨0, by rw [wrapRow2_size]; omega⟩ := by
  let K : O := canonicalValue 2 (wrapMulOmega c)
  let a : O := μ ⟨0, by rw [wrapRow2_size]; omega⟩
  let b : O := μ ⟨size c + 1, by rw [wrapRow2_size]; omega⟩
  have hKc : valueIs rows 2 (wrapMulOmega c) K := by
    dsimp only [K]
    rw [← codeValue_eq_canonical hR (wrapMulOmega_pattern hc)]
    exact codeValue_valueIs hR (wrapMulOmega_pattern hc)
  have hKH : HardWall rows K :=
    hardWall_of_valueIs hR (by decide) (fun _ _ hk => hk) (wrapMulOmega_pattern hc) hKc
  have h2ab : rows 2 a b := by
    apply hμ.2 2 le_rfl ⟨0, by rw [wrapRow2_size]; omega⟩ ⟨size c + 1, by rw [wrapRow2_size]; omega⟩
    change rel (wrapRow2 c) 2 0 (size c + 1)
    rw [wrapRow2_second (by omega) (by omega)]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hstep : ∀ n : ℕ, K * (n : O) < a := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero]
      by_contra h
      have ha0 : a = 0 := le_antisymm (not_lt.mp h) zero_le
      have hlim := Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
        (hμ.1 (by show 0 < size c + 1; omega)) h2ab
      exact hlim.ne_bot ha0
    | succ n ih =>
      obtain ⟨ν, hν, huν, hνtop⟩ := wrapRow2_reflect_wrapMulOmega hR hc hμ ih
      have hKn : HardWall rows (K * (n : O)) := by
        clear ih huν hν hνtop
        induction n with
        | zero => simpa using hardWall_zero hR
        | succ m ihm =>
          rw [Nat.cast_succ, mul_add_one]
          exact hardWall_add hR ihm hKH
      let ν' : Fin (size (wrapMulOmega c)) → O := fun i => ν i - K * (n : O)
      have hK_le : ∀ i, K * (n : O) ≤ ν i := fun i =>
        huν.le.trans (hν.1.monotone (Nat.zero_le i.val))
      have hν'_cov : covers rows 2 (wrapMulOmega c) ν' := by
        refine ⟨fun i j hij => sub_lt_sub_of_le (hK_le i) (hν.1 hij), ?_⟩
        intro r hr i j hrel
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
        · have hij : i ≤ j := by simpa [rel] using hrel
          exact (hR.1 _ _).2 (by
            rcases hij.lt_or_eq with hlt | rfl
            · exact (sub_lt_sub_of_le (hK_le i) (hν.1 hlt)).le
            · exact le_rfl)
        · have h1 := hν.2 1 (by decide) i j hrel
          have hle := ((hR.2 1 Nat.one_pos (by decide) (ν i) (ν j)).mp h1).1
          exact (shift_down hR hKn (Or.inl rfl) (hK_le i) hle).mpr h1
        · have h2 := hν.2 2 le_rfl i j hrel
          have hle := ((hR.2 2 (by decide) le_rfl (ν i) (ν j)).mp h2).1
          exact (shift_down hR hKn (Or.inr rfl) (hK_le i) hle).mpr h2
      have htop_le : K ≤ ν' ⟨size c + 1, by rw [wrapMulOmega_size]; omega⟩ := by
        apply hKc.2
        refine ⟨ν', hν'_cov, ⟨⟨⟨size c + 1, by rw [wrapMulOmega_size]; omega⟩, rfl⟩, ?_⟩⟩
        rintro _ ⟨i, rfl⟩
        exact hν'_cov.1.monotone (Fin.le_def.mpr (by have := i.isLt; have hsz := wrapMulOmega_size c; dsimp; omega))
      have hsum_le : K * ((n + 1 : ℕ) : O) ≤ a := by
        rw [Nat.cast_succ, mul_add_one]
        calc K * (n : O) + K
            ≤ K * (n : O) + (a - K * (n : O)) := by
              apply add_le_add le_rfl
              simpa [ν', hνtop] using htop_le
          _ = a := Ordinal.add_sub_cancel_of_le ih.le
      refine lt_of_le_of_ne hsum_le ?_
      intro heq
      have hKn1 : HardWall rows (K * ((n + 1 : ℕ) : O)) := by
        rw [Nat.cast_succ, mul_add_one]
        exact hardWall_add hR hKn hKH
      have hab_lt : a < b := hμ.1 (show (⟨0, by rw [wrapRow2_size]; omega⟩ : Fin (size (wrapRow2 c))) <
        ⟨size c + 1, by rw [wrapRow2_size]; omega⟩ by show 0 < size c + 1; omega)
      exact hKn1 a heq.symm.le b (heq.trans_lt hab_lt) (rowOne_of_rowTwo hR h2ab)
  have hKpos : 0 < K := by
    by_contra h
    have hK0 : K = 0 := le_antisymm (not_lt.mp h) zero_le
    have := mul_omega_lt_wrapMulOmega hR hc
    rw [show canonicalValue 2 (wrapMulOmega c) = K from rfl, hK0] at this
    exact (not_lt_zero this).elim
  have hnorm := Ordinal.isNormal_mul_right hKpos
  refine (Order.isNormal_iff.1 hnorm).2 ω isSuccLimit_omega0 a fun β hβ => ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  exact (hstep n).le

/-- **Sharp `· ω²` jump from a single size-`(size c + 2)` wrapper `wrapRow2 c`**:
`canonicalValue 2 c * ω ^ 2 < canonicalValue 2 (wrapRow2 c)` in every pure-`R₂` presentation. -/
theorem mul_omega_sq_lt_wrapRow2 {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) :
    canonicalValue 2 c * ω ^ (2 : O) < canonicalValue 2 (wrapRow2 c) := by
  have hVw : valueIs rows 2 (wrapRow2 c) (canonicalValue 2 (wrapRow2 c)) := by
    rw [← codeValue_eq_canonical hR (wrapRow2_pattern hc)]
    exact codeValue_valueIs hR (wrapRow2_pattern hc)
  obtain ⟨μ, hμ, hμmax⟩ := hVw.1
  have hge := wrapMulOmega_mul_omega_le_root hR hc hμ
  have hstep := mul_omega_lt_wrapMulOmega hR hc
  have hlast : μ ⟨size c + 1, by rw [wrapRow2_size]; omega⟩ = canonicalValue 2 (wrapRow2 c) := by
    have := greatest_eq_last (wrapRow2_pattern hc).1 hμ.1 hμmax
    convert this using 2
    apply Fin.ext
    change size c + 1 = size (wrapRow2 c) - 1
    rw [wrapRow2_size]; omega
  calc canonicalValue 2 c * ω ^ (2 : O)
      = (canonicalValue 2 c * ω) * ω := by
          rw [show (2 : O) = 1 + 1 by norm_num, opow_add, opow_one, mul_assoc]
    _ ≤ canonicalValue 2 (wrapMulOmega c) * ω := mul_le_mul_left hstep.le ω
    _ ≤ μ ⟨0, by rw [wrapRow2_size]; omega⟩ := hge
    _ < μ ⟨size c + 1, by rw [wrapRow2_size]; omega⟩ := hμ.1 (by show 0 < size c + 1; omega)
    _ = canonicalValue 2 (wrapRow2 c) := hlast

theorem mul_omega_sq_lt_coreBound {H : O} (hH : H ∈ unmarkedMaxima) :
    H * ω ^ (2 : O) < coreBound := by
  rw [unmarkedMaxima_eq_canonicalRange] at hH
  obtain ⟨c, hc, rfl⟩ := hH
  have hlt := mul_omega_sq_lt_wrapRow2 RnWilken313.presents_rows hc
  have hmem : canonicalValue 2 (wrapRow2 c) ∈ unmarkedMaxima := by
    rw [unmarkedMaxima_eq_canonicalRange]
    exact ⟨wrapRow2 c, wrapRow2_pattern hc, rfl⟩
  exact hlt.trans (mem_unmarkedMaxima_iff_wilkenHardWall.mp hmem).1

/-! ## 3. Exact `idxBelow` multiplicativity on hard walls -/

theorem idxBelow_mul_nat {H : O} (hH : H ∈ unmarkedMaxima) :
    ∀ n : ℕ, idxBelow (H * (n : O)) = idxBelow H * (n : O)
  | 0 => by
    simp only [Nat.cast_zero, mul_zero]
    rw [idxBelow_eq_valueIndex ⟨0, zero_mem_canonicalRange⟩, valueIndex_zero]
  | n + 1 => by
    have hHn : H * (n : O) ∈ unmarkedMaxima := mul_nat_mem_unmarkedMaxima hH n
    have hH_c : H ∈ canonicalRange 2 := unmarkedMaxima_eq_canonicalRange ▸ hH
    have hHn_c : H * (n : O) ∈ canonicalRange 2 := unmarkedMaxima_eq_canonicalRange ▸ hHn
    rw [Nat.cast_succ, mul_add_one, mul_add_one]
    have h1 := idxBelow_eq_valueIndex (addRange ⟨H * (n : O), hHn_c⟩ ⟨H, hH_c⟩)
    change idxBelow (H * (n : O) + H) = valueIndex (addRange ⟨H * (n : O), hHn_c⟩ ⟨H, hH_c⟩) at h1
    rw [h1, valueIndex_add, ← idxBelow_eq_valueIndex ⟨H * (n : O), hHn_c⟩,
      ← idxBelow_eq_valueIndex ⟨H, hH_c⟩, idxBelow_mul_nat hH n]

theorem idxBelow_mul_omega {H : O} (hH : H ∈ unmarkedMaxima) :
    idxBelow (H * ω) = idxBelow H * ω := by
  rcases eq_or_ne H 0 with rfl | hH0
  · rw [zero_mul, idxBelow_eq_valueIndex ⟨0, zero_mem_canonicalRange⟩, valueIndex_zero, zero_mul]
  have hHpos : 0 < H := pos_iff_ne_zero.mpr hH0
  have hidx_pos : 0 < idxBelow H := idxBelow_pos_of_pos hHpos
  apply le_antisymm
  · refine idxBelow_le_of fun w hw => ?_
    have hlt : w.1 < ⨆ n : ℕ, H * (n : O) := by
      rwa [← Ordinal.mul_iSup, Ordinal.iSup_natCast]
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hlt
    have hHn_c : H * (n : O) ∈ canonicalRange 2 :=
      unmarkedMaxima_eq_canonicalRange ▸ mul_nat_mem_unmarkedMaxima hH n
    have hval_lt : valueIndex w < idxBelow H * (n : O) := by
      calc valueIndex w
          < valueIndex ⟨H * (n : O), hHn_c⟩ := (valueIndex_lt_iff w ⟨H * (n : O), hHn_c⟩).mpr hn
        _ = idxBelow (H * (n : O)) := (idxBelow_eq_valueIndex ⟨H * (n : O), hHn_c⟩).symm
        _ = idxBelow H * (n : O) := idxBelow_mul_nat hH n
    exact (Order.succ_le_of_lt hval_lt).trans
      (mul_le_mul_right (natCast_lt_omega0 n).le (idxBelow H))
  · have hnorm : Order.IsNormal (fun x : O => idxBelow H * x) :=
      Ordinal.isNormal_mul_right hidx_pos
    refine (Order.isNormal_iff.1 hnorm).2 ω isSuccLimit_omega0 (idxBelow (H * ω)) fun β hβ => ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
    rw [← idxBelow_mul_nat hH n]
    exact idxBelow_mono (mul_le_mul_right (natCast_lt_omega0 n).le H)

/-! ## 4. Closure of `canonicalAnswer 2` (= `unmarkedOrderType`) under `· ω^n` and `· ω^ω` -/

theorem canonicalAnswer_two_mul_opow_nat_lt {γ : O} (hγ : γ < canonicalAnswer 2) :
    ∀ n : ℕ, γ * ω ^ (n : O) < canonicalAnswer 2
  | 0 => by simpa using hγ
  | n + 1 => by
    rw [Nat.cast_succ, opow_add, opow_one, ← mul_assoc]
    exact canonicalAnswer_two_mul_omega_lt (canonicalAnswer_two_mul_opow_nat_lt hγ n)

theorem unmarkedOrderType_mul_opow_nat_lt {γ : O} (hγ : γ < unmarkedOrderType) (n : ℕ) :
    γ * ω ^ (n : O) < unmarkedOrderType := by
  rw [← canonicalAnswer_two_eq_unmarkedOrderType] at hγ ⊢
  exact canonicalAnswer_two_mul_opow_nat_lt hγ n

theorem canonicalAnswer_two_mul_opow_omega_le {γ : O} (hγ : γ < canonicalAnswer 2) :
    γ * ω ^ ω ≤ canonicalAnswer 2 := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · simp
  have hnorm : Order.IsNormal (fun x : O => γ * ω ^ x) :=
    (Ordinal.isNormal_mul_right (pos_iff_ne_zero.mpr hγ0)).comp
      (Ordinal.isNormal_opow one_lt_omega0)
  refine (Order.isNormal_iff.1 hnorm).2 ω isSuccLimit_omega0 (canonicalAnswer 2) fun β hβ => ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  exact (canonicalAnswer_two_mul_opow_nat_lt hγ n).le

theorem unmarkedOrderType_mul_opow_omega_le {γ : O} (hγ : γ < unmarkedOrderType) :
    γ * ω ^ ω ≤ unmarkedOrderType := by
  rw [← canonicalAnswer_two_eq_unmarkedOrderType] at hγ ⊢
  exact canonicalAnswer_two_mul_opow_omega_le hγ

/-! ## 5. Executable `R1Calculator` checks below `ε₀` (`by decide`) -/

open R1Calculator
private def oOne : ONote := .oadd .zero 1 .zero
private def oTwo : ONote := .oadd .zero 2 .zero
private def oThree : ONote := .oadd .zero 3 .zero
private def oOmega : ONote := .oadd oOne 1 .zero
private def oOmegaSq : ONote := .oadd oTwo 1 .zero
private def oOmegaPowOmega : ONote := .oadd oOmega 1 .zero

/-- `< ε₀` row-1 shadows verified by kernel computation (`by decide`). -/
theorem r1check_wrap_shadows :
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    endpoint oOmegaPowOmega = .oadd oOmega 1 (.oadd oOne 1 oOne) ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨.oadd oTwo 1 oThree, by decide⟩ = false := by
  decide

#print axioms wrapMulOmega_iter_pattern
#print axioms mul_opow_nat_lt_wrapIter
#print axioms mul_opow_nat_lt_coreBound
#print axioms mul_opow_omega_le_coreBound
#print axioms wrapRow2_pattern
#print axioms wrapRow2_reflect_wrapMulOmega
#print axioms wrapMulOmega_mul_omega_le_root
#print axioms mul_omega_sq_lt_wrapRow2
#print axioms mul_omega_sq_lt_coreBound
#print axioms idxBelow_mul_nat
#print axioms idxBelow_mul_omega
#print axioms canonicalAnswer_two_mul_opow_nat_lt
#print axioms canonicalAnswer_two_mul_opow_omega_le
#print axioms r1check_wrap_shadows

end LogicUnity.CrossRepo.RnWrapRow2Closure
