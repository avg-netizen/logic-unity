import LogicUnity.CrossRepo.RnRootsEps
import R1Calculator

/-!
# Unconditional `LimitAtoms`, `Roots rows (ε_ N)` for all `N : ℕ`, `OpenWall rows (ε_ ω)`,
`Roots rows (ε_ ω)`, and `ε_ ω · ω <₂ ε_ ω · (ω + 1)` in pure `R₂`

Setting: `presents (· ≤ 2) false rows` alone (no extra axioms or hypotheses).

This module closes the named blocking lemma `RnRootsEps.LimitAtoms` of A-R1106 unconditionally,
and extends the block-root and `<₂`-pair machinery uniformly across all finite epsilon numbers
`ε_ N` (`N : ℕ`) and through their limit `ε_ ω`.

## Main theorems

1. `sigma2_reach_avoid_ex`: general `Σ₂`-reflection lemma — if `a <₂ b`, `a` reaches all of
   `[a, b)` in row 1, and `a` avoids an existential predicate `Φ` (`Ex rows Φ`) below `b`, then
   some `x < a` reaches all of `[x, a)` in row 1 and avoids `Φ` below `a`.
2. `roots_of_engine`, `pair_of_engine`: unified block-root and `<₂`-pair engine for any
   additively principal open wall `E > P` with `E · ω < ε_(ω^m)` reaching `[E, E + E)` and
   equipped with a term-avoidance family below `E`.
3. `limitAtoms_eps_one`: unconditional proof of `RnRootsEps.LimitAtoms rows`, yielding
   `roots_eps_one : Roots rows (ε_ 1)`, `pair_eps_one : rows 2 (ε_ 1 * ω) (ε_ 1 * (ω + 1))`,
   and `pr_one_eps_one : Pr rows 1 (ε_ 1 * ω) (ε_ 1 * (ω + 1))`.
4. `openWall_eps_nat`, `roots_eps_nat`, `pair_eps_nat`, `pr_eps_nat`: uniform induction for all
   `N : ℕ`, giving `OpenWall rows (ε_ (N + 1))`, `Roots rows (ε_ N)`,
   `rows 2 (ε_ N * ω) (ε_ N * (ω + 1))`, and `Pr rows N (ε_ N * ω) (ε_ N * (ω + 1))`.
5. `eps_omega_openWall`, `eps_omega_reach`, `roots_eps_omega`, `pair_eps_omega`: unconditional
   `OpenWall rows (ε_ ω)`, `Roots rows (ε_ ω)`, and `rows 2 (ε_ ω * ω) (ε_ ω * (ω + 1))`.
-/

namespace LogicUnity.CrossRepo.RnLimitAtoms

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnDepthTwo
open LogicUnity.CrossRepo.RnRootsEps
open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two)
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. General `Σ₂`-reflection of reaching all above while avoiding an `Ex`-predicate -/

/-- Auxiliary `Σ₂` matrix for `∃ x, (∀ z, x ≤ z → x ≤₁ z) ∧ (∀ v₀..v_{n-1} y, (∀ i < n, v_i ≤ y) → ¬ p(v, y, x))`.
In the inner universal block of size `n + 2`:
- slots `0 .. n - 1` are witnesses `v_i`,
- slot `n` is `y`,
- slot `n + 1` is `z`,
- slot `n + 2` is the existential variable `x`. -/
def reachAvoidMx (n : ℕ) (p : OriginalProblems.Patterns.Matrix) :
    OriginalProblems.Patterns.Matrix :=
  let f : ℕ → ℕ := fun i => if i < n then i else if i = n then n else n + 2
  .conj
    (.neg (.conj (.le (n + 2) (n + 1)) (.neg (.row 1 (n + 2) (n + 1)))))
    (.neg (.conj (RnNest.conjRange (fun i => .le i n) n) (ren f p)))

theorem reachAvoidMx_inScope {n : ℕ} {p : OriginalProblems.Patterns.Matrix}
    (hs : p.inScope (n + 2)) :
    (reachAvoidMx n p).inScope ([1, n + 2].sum + 0) := by
  have he : [1, n + 2].sum + 0 = n + 3 := by simp; omega
  rw [he]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    ⟨RnNest.conjRange_scope (by omega) _ n (fun j hj => ⟨by omega, by omega⟩),
      ren_scope (fun i hi => by split_ifs <;> omega) p hs⟩⟩

theorem sigma_reachAvoidMx {Φ : Ord → Ord → Prop} {n : ℕ}
    {p : OriginalProblems.Patterns.Matrix} (hs : p.inScope (n + 2))
    (hp : ∀ u y, Φ u y ↔ ∃ v : ℕ → Ord, (∀ i < n, v i ≤ y) ∧ v n = y ∧ v (n + 1) = u ∧
      p.eval rows (· ≤ 2) false v) (bound : Ord) :
    sigma rows (· ≤ 2) false bound (reachAvoidMx n p) [1, n + 2] (fun _ => 0) ↔
      ∃ x < bound, (∀ z, x ≤ z → z < bound → rows 1 x z) ∧ (∀ y < bound, ¬ Φ x y) := by
  rw [sigma_two]
  constructor
  · rintro ⟨a, ha, hall⟩
    refine ⟨a 0, ha 0, ?_, ?_⟩
    · intro z hxz hz
      let yv : Fin (n + 2) → Ord := fun i => if i.val = n + 1 then z else a 0
      have hyv : ∀ i, yv i < bound := fun i => by
        dsimp [yv]; split_ifs; exact hz; exact ha 0
      have h := (hall yv hyv).1
      simp only [OriginalProblems.Patterns.Matrix.eval, not_and] at h
      have hz_eq : push (n + 2) yv (push 1 a (fun _ => 0)) (n + 1) = z := by
        simp [push, yv]
      have hx_eq : push (n + 2) yv (push 1 a (fun _ => 0)) (n + 2) = a 0 := by
        simp [push]
      rw [hz_eq, hx_eq] at h
      by_contra hnr
      exact h hxz (fun _ => hnr)
    · intro y hy hΦ
      obtain ⟨w, hw1, hw2, hw3, hw4⟩ := (hp (a 0) y).1 hΦ
      let yv : Fin (n + 2) → Ord := fun i =>
        if i.val < n then w i.val else if i.val = n then y else a 0
      have hyv : ∀ i, yv i < bound := fun i => by
        dsimp [yv]
        split_ifs with h1 h2
        · exact (hw1 i.val h1).trans_lt hy
        · exact hy
        · exact ha 0
      have h := (hall yv hyv).2
      simp only [OriginalProblems.Patterns.Matrix.eval, not_and] at h
      apply h
      · rw [RnNest.conjRange_eval]
        intro j hj
        have h1 : push (n + 2) yv (push 1 a (fun _ => 0)) j = w j := by
          simp [push, yv, hj, show j < n + 2 by omega]
        have h2 : push (n + 2) yv (push 1 a (fun _ => 0)) n = y := by
          simp [push, yv, show n < n + 2 by omega]
        change push (n + 2) yv (push 1 a (fun _ => 0)) j ≤
          push (n + 2) yv (push 1 a (fun _ => 0)) n
        rw [h1, h2]
        exact hw1 j hj
      · rw [ren_eval]
        refine (RnDepthTwo.eval_congr (m := n + 2) (fun i hi => ?_) p hs).1 hw4
        by_cases h1 : i < n
        · simp [push, yv, h1, show i < n + 2 by omega]
        · by_cases h2 : i = n
          · subst h2; simp [push, yv, hw2]
          · have h3 : i = n + 1 := by omega
            subst h3
            simp [push, hw3, show ¬ (n + 1 < n) by omega]
  · rintro ⟨x, hx, hreach, havoid⟩
    refine ⟨fun _ => x, fun _ => hx, fun yv hyv => ?_⟩
    simp only [reachAvoidMx, OriginalProblems.Patterns.Matrix.eval, not_and]
    constructor
    · intro hle hnr
      have hx_eq : push (n + 2) yv (push 1 (fun _ => x) (fun _ => 0)) (n + 2) = x := by
        simp [push]
      have hz_eq : push (n + 2) yv (push 1 (fun _ => x) (fun _ => 0)) (n + 1) =
          yv ⟨n + 1, by omega⟩ := by
        simp [push]
      rw [hx_eq, hz_eq] at hle hnr
      exact hnr (by decide) (hreach _ hle (hyv ⟨n + 1, by omega⟩))
    · intro hle hev
      rw [RnNest.conjRange_eval] at hle
      rw [ren_eval] at hev
      apply havoid (yv ⟨n, by omega⟩) (hyv ⟨n, by omega⟩)
      refine (hp x (yv ⟨n, by omega⟩)).2 ⟨fun i =>
        push (n + 2) yv (push 1 (fun _ => x) (fun _ => 0))
          (if i < n then i else if i = n then n else n + 2),
        fun i hi => ?_, ?_, ?_, hev⟩
      · have := hle i hi
        simp only [if_pos hi]
        simpa [OriginalProblems.Patterns.Matrix.eval, push, show i < n + 2 by omega,
          show n < n + 2 by omega] using this
      · simp [push]
      · simp [push, show ¬ (n + 1 < n) by omega]

/-- **`Σ₂`-reflection of reaching all above while avoiding an `Ex`-predicate.** -/
theorem sigma2_reach_avoid_ex (hR : presents (· ≤ 2) false rows) {Φ : Ord → Ord → Prop}
    (hΦ : Ex rows Φ) {a b : Ord} (hab : a < b) (h2 : rows 2 a b)
    (hreach : ∀ z, a ≤ z → z < b → rows 1 a z)
    (havoid : ∀ y < b, ¬ Φ a y) :
    ∃ x < a, (∀ z, x ≤ z → z < a → rows 1 x z) ∧ (∀ y < a, ¬ Φ x y) := by
  obtain ⟨n, p, hs, hp⟩ := hΦ
  have key := ((hR.2 2 two_pos le_rfl a b).1 h2).2 [1, n + 2] (by simp) 0
    (reachAvoidMx n p) (reachAvoidMx_inScope hs) (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  rw [sigma_reachAvoidMx hs hp, sigma_reachAvoidMx hs hp] at key
  exact key.2 ⟨a, hab, hreach, havoid⟩

/-! ### 2. Unified block-root, `LimitAtoms`, and `Roots` engine -/

/-- Input data for the unified block-root engine at an additively principal open wall `E > P`. -/
structure BlockData (rows : Rows) (E : Ord) (m : ℕ) : Prop where
  hm : 1 ≤ m
  ow : OpenWall rows E
  ap : IsPrincipal (· + ·) E
  gtP : P < E
  lev : E * ω < ε_ (ω ^ (m : Ord))
  reach : ∀ c < E, rows 1 E (E + c)
  avoid : ∀ l : Ord, 0 < l → l < E → (∀ o < l, o + 1 < l) →
    ∃ (δ : Ord) (t : Tm), 0 < δ ∧ δ < E ∧ (∀ c < l, rows 1 δ (δ + c)) ∧
      δ < ω ^ val t ∧ (∃ y < E, Cov rows t 1 y)

section BlockEngine

variable {E : Ord} {m : ℕ}

theorem BlockData.one_lt (D : BlockData rows E m) : (1 : Ord) < E :=
  (Order.one_le_iff_pos.2 P_pos).trans_lt D.gtP

theorem BlockData.pos (D : BlockData rows E m) : 0 < E :=
  zero_lt_one.trans D.one_lt

theorem BlockData.lim (D : BlockData rows E m) : ∀ o < E, o + 1 < E :=
  fun _ ho => D.ap ho D.one_lt

theorem BlockData.isoE (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    IsoBelow rows E eT (wT + eT + 1) :=
  isoE_of_principal hR D.ow D.ap D.one_lt D.gtP

theorem BlockData.mul_nat_lt_omega (D : BlockData rows E m) (k : ℕ) : E * (k : Ord) < E * ω :=
  (mul_lt_mul_iff_right₀ D.pos).2 (natCast_lt_omega0 k)

theorem BlockData.mul_nat_strictMono (D : BlockData rows E m) {j k : ℕ} (h : j < k) :
    E * (j : Ord) < E * (k : Ord) :=
  (mul_lt_mul_iff_right₀ D.pos).2 (by exact_mod_cast h)

theorem BlockData.nat_lt_of_mul_lt (_D : BlockData rows E m) {j k : ℕ}
    (h : E * (j : Ord) < E * (k : Ord)) : j < k := by
  by_contra hjk
  exact (not_lt.2 (mul_le_mul_right (by exact_mod_cast not_lt.1 hjk) E)) h

theorem BlockData.exists_block_above (D : BlockData rows E m) {α : Ord} (hα : α < E * ω) :
    ∃ k : ℕ, α < E * ((k + 1 : ℕ) : Ord) := by
  obtain ⟨k, hk⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt D.pos.ne').1 hα)
  refine ⟨k, ?_⟩
  have := Ordinal.lt_mul_succ_div α D.pos.ne'
  rwa [hk, Order.succ_eq_add_one, ← Nat.cast_succ] at this

theorem BlockData.le_mul_nat (_D : BlockData rows E m) {k : ℕ} (hk : 1 ≤ k) :
    E ≤ E * (k : Ord) := by
  have : (1 : Ord) ≤ (k : Ord) := by exact_mod_cast hk
  simpa using mul_le_mul_right this E

theorem BlockData.omega_principal (D : BlockData rows E m) :
    IsPrincipal (· + ·) (E * ω) := by
  intro a b ha hb
  obtain ⟨k, hk⟩ := D.exists_block_above ha
  obtain ⟨j, hj⟩ := D.exists_block_above hb
  calc a + b
      ≤ E * ((k + 1 : ℕ) : Ord) + b := add_le_add hk.le le_rfl
    _ < E * ((k + 1 : ℕ) : Ord) + E * ((j + 1 : ℕ) : Ord) := (add_lt_add_iff_left _).2 hj
    _ = E * (((k + 1 + (j + 1) : ℕ) : Ord)) := by rw [← mul_add, ← Nat.cast_add]
    _ < E * ω := D.mul_nat_lt_omega _

theorem BlockData.one_lt_mul_omega (D : BlockData rows E m) : (1 : Ord) < E * ω :=
  D.one_lt.trans_le (Ordinal.le_mul_left _ omega0_pos)

theorem BlockData.omega_not_succ (D : BlockData rows E m) : ∀ z : Ord, z + 1 ≠ E * ω :=
  not_succ_of_principal D.omega_principal D.one_lt_mul_omega

/-- Every finite block root `E · k` (`k ≥ 1`) is reached by `E` and reaches across its block. -/
theorem BlockData.blocks (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    ∀ k : ℕ, 1 ≤ k → rows 1 E (E * (k : Ord)) ∧
      ∀ c < E, rows 1 (E * (k : Ord)) (E * (k : Ord) + c) := by
  intro k hk
  induction k with
  | zero => exact absurd hk (by decide)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [zero_add, Nat.cast_one, mul_one]
      exact ⟨rows_refl hR one_pos (by decide) _, D.reach⟩
    obtain ⟨hchain, hblk⟩ := ih hk0
    have hfull : rows 1 (E * (k : Ord)) (E * ((k + 1 : ℕ) : Ord)) := by
      rw [eps_mul_succ']
      exact RnUpperWitness.reach_closed_block hR D.lim D.pos hblk
    have hchain' : rows 1 E (E * ((k + 1 : ℕ) : Ord)) :=
      RnUpperWitness.rows1_trans' hR hchain hfull
    refine ⟨hchain', ?_⟩
    intro c
    induction c using WellFoundedLT.induction with
    | ind c ihc =>
    intro hc
    have hsplit : E * ((k + 1 : ℕ) : Ord) + c = E + (E * (k : Ord) + c) := by
      rw [eps_mul_succ, add_assoc]
    have hreach : ∀ z, E ≤ z → z < E + (E * (k : Ord) + c) → rows 1 E z := by
      intro z hz hz'
      rw [← hsplit] at hz'
      rcases le_or_gt z (E * ((k + 1 : ℕ) : Ord)) with hle | hgt
      · exact RnUpperWitness.rows1_between' hR hz hle hchain'
      · have hd := offset_eq hgt.le
        set d := z - E * ((k + 1 : ℕ) : Ord)
        have hdc : d < c := by
          rw [← hd] at hz'; exact (add_lt_add_iff_left _).1 hz'
        rw [← hd]
        exact RnUpperWitness.rows1_trans' hR hchain' (ihc d hdc (hdc.trans hc))
    have hP1 : P + 1 ≤ E * (k : Ord) :=
      (Order.add_one_le_of_lt D.gtP).trans (D.le_mul_nat hk0)
    have key := translate hR D.ow D.ap D.one_lt D.gtP hP1 le_self_add hreach (Or.inl rfl)
    rw [eps_mul_succ, add_assoc, key]
    exact hblk c hc

theorem BlockData.step_full (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {k : ℕ} (hk : 1 ≤ k) :
    rows 1 (E * (k : Ord)) (E * ((k + 1 : ℕ) : Ord)) := by
  rw [eps_mul_succ']
  exact RnUpperWitness.reach_closed_block hR D.lim D.pos (D.blocks hR k hk).2

theorem BlockData.chain (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    rows 1 (E * (j : Ord)) (E * (k : Ord)) := by
  induction k, hjk using Nat.le_induction with
  | base => exact rows_refl hR one_pos (by decide) _
  | succ k hjk ih => exact RnUpperWitness.rows1_trans' hR ih (D.step_full hR (hj.trans hjk))

theorem BlockData.chain_omega (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {j : ℕ} (hj : 1 ≤ j) :
    rows 1 (E * (j : Ord)) (E * ω) := by
  refine RnKappaIndex.rows1_closed hR (D.mul_nat_lt_omega j).le fun α hα => ?_
  obtain ⟨k, hk⟩ := D.exists_block_above hα
  refine ⟨E * ((k + 1 + j : ℕ) : Ord), hk.trans_le ?_, D.mul_nat_lt_omega _,
    D.chain hR hj (by omega)⟩
  exact mul_le_mul_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + j)) E

/-- Inside a block, no point reaches the block end. -/
theorem BlockData.inside_block (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    ∀ j : ℕ, 1 ≤ j → ∀ b : Ord, 0 < b → b < E →
      ¬ rows 1 (E * (j : Ord) + b) (E * ((j + 1 : ℕ) : Ord)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro b hb0 hbE h
    simp only [Nat.cast_one, mul_one] at h
    rw [eps_mul_succ, Nat.cast_one, mul_one] at h
    by_cases hb : P + 1 ≤ b
    · have key := translate hR D.ow D.ap D.one_lt D.gtP hb hbE.le (fun z hz hz' => by
          have hd := offset_eq hz
          rw [← hd] at hz' ⊢
          exact D.reach _ ((add_lt_add_iff_left _).1 hz')) (Or.inl rfl)
      exact D.ow b hbE E le_rfl (key.1 h)
    · have hbP : b ≤ wT + eT := by
        have := Order.lt_add_one_iff.1 (not_le.1 hb)
        rwa [P_eq'] at this
      have hint := RnAnFamily.interior_of_iso hR D.ow (D.isoE hR) hb0 hbP
      apply hint
      refine RnUpperWitness.rows1_between' hR ?_ ?_ h
      · calc E + b ≤ E + (wT + eT) := (add_le_add_iff_left _).2 hbP
          _ = E + wT + eT := (add_assoc _ _ _).symm
          _ ≤ E + wT + eT + 1 := le_self_add
      · calc E + wT + eT + 1 = E + (P + 1) := by
              rw [P_eq', add_assoc E wT eT, add_assoc E (wT + eT) 1]
          _ ≤ E + E := (add_le_add_iff_left _).2 (Order.add_one_le_of_lt D.gtP)
  | succ j hj ih =>
    intro b hb0 hbE h
    have hx : P + 1 ≤ E * (j : Ord) + b :=
      ((Order.add_one_le_of_lt D.gtP).trans (D.le_mul_nat hj)).trans le_self_add
    have hxx' : E * (j : Ord) + b ≤ E * ((j + 1 : ℕ) : Ord) := by
      rw [eps_mul_succ']; exact (add_le_add_iff_left _).2 hbE.le
    have hreach : ∀ z, E ≤ z → z < E + E * ((j + 1 : ℕ) : Ord) → rows 1 E z := by
      intro z hz hz'
      rw [← eps_mul_succ] at hz'
      have := D.chain hR (le_refl 1) (show 1 ≤ j + 1 + 1 by omega)
      simp only [Nat.cast_one, mul_one] at this
      exact RnUpperWitness.rows1_between' hR hz hz'.le this
    have key := translate hR D.ow D.ap D.one_lt D.gtP hx hxx' hreach (Or.inl rfl)
    have e1 : E * ((j + 1 : ℕ) : Ord) + b = E + (E * (j : Ord) + b) := by
      rw [eps_mul_succ, add_assoc]
    have e2 : E * ((j + 1 + 1 : ℕ) : Ord) = E + E * ((j + 1 : ℕ) : Ord) :=
      eps_mul_succ E (j + 1)
    rw [e1, e2] at h
    exact ih b hb0 hbE (key.1 h)

/-- Below `E · ω`, a point reaching past the end of its block is a block root `E · j` (`j ≥ 1`). -/
theorem BlockData.reacher_eq (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {u y Y : Ord} (_huY : u < Y) (hYy : Y ≤ y)
    (hYmul : ∀ j : ℕ, E * (j : Ord) ≤ u → E * ((j + 1 : ℕ) : Ord) ≤ Y)
    (hu : u < E * ω) (h : rows 1 u y) : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord) := by
  obtain ⟨n, hn⟩ := lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt D.pos.ne').1 hu)
  have hdm := Ordinal.div_add_mod u E
  rw [hn] at hdm
  set b := u % E with hb
  have hbE : b < E := Ordinal.mod_lt u D.pos.ne'
  have hnu : E * (n : Ord) ≤ u := by rw [← hdm]; exact le_self_add
  have hY := hYmul n hnu
  have huE : u < E * ((n + 1 : ℕ) : Ord) := by
    rw [← hdm, eps_mul_succ']; exact (add_lt_add_iff_left _).2 hbE
  have hreach : rows 1 u (E * ((n + 1 : ℕ) : Ord)) :=
    RnUpperWitness.rows1_between' hR huE.le (hY.trans hYy) h
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [Nat.cast_zero, mul_zero, zero_add] at hdm
    simp only [zero_add, Nat.cast_one, mul_one] at hreach
    exact absurd hreach (D.ow u (by rw [← hdm]; exact hbE) E le_rfl)
  · rcases eq_zero_or_pos b with hb0 | hb0
    · exact ⟨n, hn0, by rw [← hdm, hb0, add_zero]⟩
    · rw [← hdm] at hreach
      exact absurd hreach (D.inside_block hR n hn0 b hb0 hbE)

theorem BlockData.hYmul_nat (D : BlockData rows E m) {k : ℕ} :
    ∀ u < E * (k : Ord), ∀ j : ℕ, E * (j : Ord) ≤ u →
      E * ((j + 1 : ℕ) : Ord) ≤ E * (k : Ord) := by
  intro u hu j hj
  have : j < k := D.nat_lt_of_mul_lt (hj.trans_lt hu)
  exact mul_le_mul_right (by exact_mod_cast this) E

theorem BlockData.hYmul_omega (D : BlockData rows E m) :
    ∀ u < E * ω, ∀ j : ℕ, E * (j : Ord) ≤ u →
      E * ((j + 1 : ℕ) : Ord) ≤ E * ω :=
  fun _ _ j _ => (D.mul_nat_lt_omega (j + 1)).le

theorem BlockData.root_succ_lt_omega (D : BlockData rows E m) (j : ℕ) :
    E * (j : Ord) + 1 < E * ω :=
  (((add_lt_add_iff_left _).2 D.one_lt).trans_eq (eps_mul_succ' E j).symm).trans
    (D.mul_nat_lt_omega (j + 1))

theorem BlockData.rootSource (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {j : ℕ} (hj : 1 ≤ j) {y : Ord} (hjy : E * (j : Ord) + 1 < y)
    (hreach : ∀ z, E * (j : Ord) ≤ z → z < y → rows 1 (E * (j : Ord)) z) :
    ¬ rows 2 (E * (j : Ord)) y := by
  refine not_rows2_of_reach_param hR (p := E * ((j - 1 : ℕ) : Ord))
    (D.mul_nat_strictMono (by omega)) hjy hreach fun x hpx hxs hxr => ?_
  obtain ⟨i, hi, rfl⟩ := D.reacher_eq hR hxs le_rfl (D.hYmul_nat x hxs)
    (hxs.trans (D.mul_nat_lt_omega j)) hxr
  have h1 := D.nat_lt_of_mul_lt hpx
  have h2 := D.nat_lt_of_mul_lt hxs
  omega

/-- Any term covered in `(1, y]` with `y < E` is covered inside every finite block
`[E · j, E · (j + 1))` (`j ≥ 1`). -/
theorem BlockData.cov_in_block (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {t : Tm} {y : Ord} (hy : y < E) (hC : Cov rows t 1 y) :
    ∀ j : ℕ, 1 ≤ j → ∃ z < E * ((j + 1 : ℕ) : Ord), Cov rows t (E * (j : Ord)) z := by
  have h1y : (1 : Ord) ≤ y := hC.le
  set d := y - 1 with hd
  have hdy : 1 + d = y := offset_eq h1y
  have hdle : d ≤ y := Ordinal.sub_le_self y 1
  have hroom : P + 1 + y < E := D.ap (D.ap D.gtP D.one_lt) hy
  have hI1 := relative_shift hR D.ow (D.isoE hR) (B := y)
    (fun z hz hz' => by
      have hdz := offset_eq hz
      rw [← hdz] at hz' ⊢
      have hlt : z - E < E := by
        have : E + (z - E) < E + (P + 1 + y) := by
          simpa [add_assoc] using hz'
        exact ((add_lt_add_iff_left E).1 this).trans hroom
      exact D.reach _ hlt)
  have hC' : Cov rows t (1 + 0) (1 + d) := by simpa [hdy] using hC
  have hC1 := cov_shift hI1 t 0 d (zero_le : (0 : Ord) ≤ d) (Order.lt_add_one_iff.2 hdle) hC'
  rw [add_zero] at hC1
  have hP1d : P + 1 + d < E :=
    ((add_le_add_iff_left _).2 hdle).trans_lt hroom
  -- Build `Cov rows t (E * j + P + 1) (E * j + P + 1 + d)` for every `j ≥ 1` via `blockIso_lt`
  intro j hj
  have hI_j : IsoBelow rows (E * (j : Ord)) E E :=
    RnUpperWitness.blockIso_lt hR D.hm D.lim
      ((D.mul_nat_lt_omega j).trans D.lev)
      ((D.le_mul_nat le_rfl |>.trans_lt (D.mul_nat_lt_omega 1)).trans D.lev)
      (D.blocks hR j hj).2 D.reach
  have hC1' : Cov rows t (E + (P + 1)) (E + (P + 1 + d)) := by
    simpa [add_assoc] using hC1
  have hCj := cov_shift hI_j t (P + 1) (P + 1 + d) le_self_add hP1d hC1'
  refine ⟨E * (j : Ord) + (P + 1 + d), ?_, cov_mono t hCj le_self_add le_rfl⟩
  rw [eps_mul_succ']
  exact (add_lt_add_iff_left _).2 hP1d

/-- **Unconditional `LimitAtoms` for any `BlockData`.** -/
theorem BlockData.limitAtoms (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    ∀ l : Ord, 0 < l → l < E → (∀ o < l, o + 1 < l) →
      rows 1 (E * ω) (E * ω + l) → ¬ rows 2 (E * ω) (E * ω + l) := by
  intro l hl0 hlE hlim h1 h2
  obtain ⟨δ, t, hδ0, hδE, hδreach, hδlt, y, hyE, hCy⟩ := D.avoid l hl0 hlE hlim
  have hδlev : δ < ε_ (ω ^ (m : Ord)) :=
    (hδE.trans (D.le_mul_nat le_rfl |>.trans_lt (D.mul_nat_lt_omega 1))).trans D.lev
  have hI : IsoBelow rows δ (E * ω) l :=
    RnUpperWitness.blockIso_lt hR D.hm hlim hδlev D.lev hδreach
      (fun c hc => RnUpperWitness.rows1_between' hR le_self_add ((add_le_add_iff_left _).2 hc.le) h1)
  have havoid : ∀ z < E * ω + l, ¬ Cov rows t (E * ω) z := by
    intro z hz hCz
    have hle : E * ω ≤ z := hCz.le
    have hdz := offset_eq hle
    set b := z - E * ω
    have hbl : b < l := by
      rw [← hdz] at hz; exact (add_lt_add_iff_left _).1 hz
    rw [← hdz] at hCz
    have hCz' : Cov rows t (E * ω + 0) (E * ω + b) := by simpa using hCz
    have hCδ := cov_shift hI t 0 b (zero_le : (0 : Ord) ≤ b) hbl hCz'
    rw [add_zero] at hCδ
    have hdvd := RnDepthTwo.rank hR (val t) t rfl δ (δ + b) (hδreach b hbl) hCδ
    exact (not_le.2 hδlt) (Ordinal.le_of_dvd hδ0.ne' hdvd)
  have hreach_all : ∀ z, E * ω ≤ z → z < E * ω + l → rows 1 (E * ω) z :=
    fun z hz hzl => RnUpperWitness.rows1_between' hR hz hzl.le h1
  obtain ⟨x, hx, hxreach, hxavoid⟩ :=
    sigma2_reach_avoid_ex hR (Cov.ex t) (lt_add_pos _ hl0) h2 hreach_all havoid
  have hxlim : ∀ q < E * ω, ∃ d < E * ω, q < d := fun q hq =>
    ⟨q + 1, D.omega_principal hq D.one_lt_mul_omega, lt_add_one q⟩
  have hxω : rows 1 x (E * ω) :=
    Proofs.N61.rowOne_right_at_limit hR (by decide) hx hxlim (fun d hxd hd => hxreach d hxd hd)
  obtain ⟨j, hj, rfl⟩ := D.reacher_eq hR hx le_rfl (D.hYmul_omega x hx) hx hxω
  obtain ⟨z, hz, hCz⟩ := D.cov_in_block hR hyE hCy j hj
  exact hxavoid z (hz.trans (D.mul_nat_lt_omega (j + 1))) hCz

theorem BlockData.constAbove_root (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {Y B : Ord} (hYω : Y ≤ E * ω)
    (hYmul : ∀ u < Y, ∀ j : ℕ, E * (j : Ord) ≤ u → E * ((j + 1 : ℕ) : Ord) ≤ Y)
    (hroot : ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < Y → ∀ y, Y ≤ y → y < Y + B →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y) :
    ConstAbove rows Y B := by
  intro u hu y z hy hy' hz hz'
  by_cases hroot' : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord)
  · obtain ⟨j, hj, rfl⟩ := hroot'
    obtain ⟨h1, h2⟩ := hroot j hj hu y hy hy'
    obtain ⟨h1', h2'⟩ := hroot j hj hu z hz hz'
    exact ⟨iff_of_true h1 h1', iff_of_false h2 h2'⟩
  · have hno : ∀ w, Y ≤ w → ¬ rows 1 u w := fun w hw hr =>
      hroot' (D.reacher_eq hR hu hw (hYmul u hu) (hu.trans_le hYω) hr)
    exact ⟨iff_of_false (hno y hy) (hno z hz),
      iff_of_false (fun h => hno y hy (rows2_rows1 hR h))
        (fun h => hno z hz (rows2_rows1 hR h))⟩

theorem BlockData.hroot_nat (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < E * (k : Ord) → ∀ y, E * (k : Ord) ≤ y →
      y < E * (k : Ord) + E →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y := by
  intro j hj hjk y hy hy'
  have hjk' : j ≤ k := (D.nat_lt_of_mul_lt hjk).le
  have hreach : ∀ z, E * (j : Ord) ≤ z → z < E * (k : Ord) + E →
      rows 1 (E * (j : Ord)) z := by
    intro z hz hz'
    rcases lt_or_ge z (E * (k : Ord)) with hzk | hzk
    · exact RnUpperWitness.rows1_between' hR hz hzk.le (D.chain hR hj hjk')
    · have hd := offset_eq hzk
      rw [← hd] at hz' ⊢
      exact RnUpperWitness.rows1_trans' hR (D.chain hR hj hjk')
        ((D.blocks hR k hk).2 _ ((add_lt_add_iff_left _).1 hz'))
  refine ⟨hreach y (hjk.le.trans hy) hy', ?_⟩
  have hym : y + (m : Ord) < E * (k : Ord) + E := by
    have hd := offset_eq hy
    rw [← hd] at hy' ⊢
    rw [add_assoc]
    exact (add_lt_add_iff_left _).2 (RnUpperWitness.add_nat_lt D.lim ((add_lt_add_iff_left _).1 hy') m)
  refine RnUpperWitness.not_rows2_of_reach_m hR D.hm
    ((D.mul_nat_lt_omega j).trans D.lev) (hjk.trans_le hy) ?_
  exact hreach (y + (m : Ord)) ((hjk.le.trans hy).trans le_self_add) hym

theorem BlockData.hroot_omega (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m)
    {B : Ord} (htop : ∀ a < B, rows 1 (E * ω) (E * ω + a)) :
    ∀ j : ℕ, 1 ≤ j → E * (j : Ord) < E * ω → ∀ y, E * ω ≤ y → y < E * ω + B →
      rows 1 (E * (j : Ord)) y ∧ ¬ rows 2 (E * (j : Ord)) y := by
  intro j hj _ y hy hy'
  have hreach : ∀ z, E * (j : Ord) ≤ z → z < E * ω + B → rows 1 (E * (j : Ord)) z := by
    intro z hz hz'
    rcases lt_or_ge z (E * ω) with hzk | hzk
    · exact RnUpperWitness.rows1_between' hR hz hzk.le (D.chain_omega hR hj)
    · have hd := offset_eq hzk
      rw [← hd] at hz' ⊢
      exact RnUpperWitness.rows1_trans' hR (D.chain_omega hR hj)
        (htop _ ((add_lt_add_iff_left _).1 hz'))
  refine ⟨hreach y ((D.mul_nat_lt_omega j).le.trans hy) hy', ?_⟩
  have hjy : E * (j : Ord) + 1 < y := (D.root_succ_lt_omega j).trans_le hy
  exact D.rootSource hR hj hjy fun z hz hzy => hreach z hz (hzy.trans hy')

/-- **Top block reach** `E · ω ≤₁ E · ω + c` for all `c < E`, unconditionally from `BlockData`. -/
theorem BlockData.top (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    ∀ c < E, rows 1 (E * ω) (E * ω + c) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
  intro hc
  have hX0 : 0 < E * ω := zero_lt_one.trans D.one_lt_mul_omega
  have hzeroX : ∀ c', c' < c → 0 < c' → ¬ rows 2 (E * ω) (E * ω + c') := by
    intro c' hc' hc'0
    by_cases hs : ∃ z, z + 1 = c'
    · obtain ⟨z, rfl⟩ := hs
      rw [← add_assoc]
      exact RnAnFamily.not_rows2_succ_target hR D.omega_not_succ
    · refine D.limitAtoms hR c' hc'0 (hc'.trans hc) (fun o ho => ?_) (ih c' hc' (hc'.trans hc))
      rcases (Order.add_one_le_of_lt ho).lt_or_eq with h2 | h2
      · exact h2
      · exact absurd ⟨o, h2⟩ hs
  refine rows1_of_copies hR hX0 fun γ hγ => ?_
  obtain ⟨K, hK⟩ := D.exists_block_above hγ
  have hk1 : 1 ≤ K + 1 := by omega
  set k := K + 1 with hk
  have hblkk := (D.blocks hR k hk1).2
  have hkE : ∀ a < E, E * (k : Ord) + a < E * ω := fun a ha =>
    (((add_lt_add_iff_left _).2 ha).trans_eq (eps_mul_succ' E k).symm).trans
      (D.mul_nat_lt_omega _)
  refine ⟨E * (k : Ord), hK, (hkE c hc).le, ?_, ?_⟩
  · intro a d had hdc
    have hdE : d < E := hdc.trans hc
    have hiso : IsoBelow rows (E * (k : Ord)) (E * ω) (d + 1) := by
      refine iso_of_zeroC hR
        (D.constAbove_root hR (D.mul_nat_lt_omega k).le D.hYmul_nat
          (fun j hj hjk y hy hy' => D.hroot_nat hR hk1 j hj hjk y hy
            (hy'.trans ((add_lt_add_iff_left _).2 hdE))))
        (D.constAbove_root hR le_rfl D.hYmul_omega
          (D.hroot_omega hR fun a' ha' => ih a' (ha'.trans hdc) ((ha'.trans hdc).trans hc)))
        fun c' hc' _ => ?_
      have hc'c : c' < c := hc'.trans_lt hdc
      refine ⟨iff_of_true (hblkk c' (hc'c.trans hc)) (ih c' hc'c (hc'c.trans hc)), ?_⟩
      rcases eq_zero_or_pos c' with h0 | hc'0
      · rw [h0, add_zero, add_zero]
        exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
      · refine iff_of_false ?_ (hzeroX c' hc'c hc'0)
        refine RnUpperWitness.not_rows2_of_reach_m hR D.hm
          ((D.mul_nat_lt_omega k).trans D.lev) (lt_add_pos _ hc'0) ?_
        rw [add_assoc]
        exact hblkk (c' + (m : Ord)) (RnUpperWitness.add_nat_lt D.lim (hc'c.trans hc) m)
    exact hiso a d had (lt_add_one d)
  · intro u hu a ha k' hk'
    have huk : u < E * (k : Ord) := hu.trans_lt hK
    by_cases hr : ∃ j : ℕ, 1 ≤ j ∧ u = E * (j : Ord)
    · obtain ⟨j, hj, rfl⟩ := hr
      obtain ⟨h1, h2⟩ := D.hroot_nat hR hk1 j hj huk (E * (k : Ord) + a) le_self_add
        ((add_lt_add_iff_left _).2 (ha.trans hc))
      obtain ⟨h1', h2'⟩ := D.hroot_omega hR (B := c) (fun a' ha' => ih a' ha' (ha'.trans hc))
        j hj (D.mul_nat_lt_omega j) (E * ω + a) le_self_add ((add_lt_add_iff_left _).2 ha)
      rcases hk' with rfl | rfl
      · exact iff_of_true h1 h1'
      · exact iff_of_false h2 h2'
    · have hnoK : ¬ rows 1 u (E * (k : Ord) + a) := fun h =>
        hr (D.reacher_eq hR huk le_self_add (D.hYmul_nat u huk)
          (huk.trans (D.mul_nat_lt_omega k)) h)
      have hnoX : ¬ rows 1 u (E * ω + a) := fun h =>
        hr (D.reacher_eq hR (huk.trans (D.mul_nat_lt_omega k)) le_self_add
          (D.hYmul_omega u (huk.trans (D.mul_nat_lt_omega k)))
          (huk.trans (D.mul_nat_lt_omega k)) h)
      rcases hk' with rfl | rfl
      · exact iff_of_false hnoK hnoX
      · exact iff_of_false (fun h => hnoK (rows2_rows1 hR h))
          (fun h => hnoX (rows2_rows1 hR h))

/-- **`Roots rows E`** unconditionally from `BlockData`. -/
theorem BlockData.roots (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    RnUpperWitness.Roots rows E where
  pos := D.pos
  lim := D.lim
  blk := fun k hk c hc => (D.blocks hR k hk).2 c hc
  top := D.top hR

/-- **`E · ω <₂ E · (ω + 1)`** unconditionally from `BlockData`. -/
theorem BlockData.pair (hR : presents (· ≤ 2) false rows) (D : BlockData rows E m) :
    rows 2 (E * ω) (E * (ω + 1)) := by
  rw [mul_add_one]
  exact RnUpperWitness.pair_of_roots hR (D.roots hR) D.hm D.lev

end BlockEngine

/-! ### 3. Uniform finite-epsilon tower `F_N`, `seedN`, and induction for all `N : ℕ` -/

/-- The shifted-exponential open-wall family at level `N`: `F_N N η = ω ^ (ε_ N + 2 + η)`. -/
noncomputable def F_N (N : ℕ) (η : Ord) : Ord := ω ^ (ε_ (N : Ord) + 2 + η)

/-- The seed term at level `N`: a depth-`(N+1)` nest followed by a point, of value `ε_ N + 1`. -/
def seedN (N : ℕ) : Tm := .nest N (.wrap .nil .nil)

theorem val_seedN (N : ℕ) : val (seedN N) = ε_ (N : Ord) + 1 := by
  simp [seedN, val]

theorem nfp_seedN (N : ℕ) : nfp (fun a => ω ^ a) (val (seedN N)) = ε_ ((N + 1 : ℕ) : Ord) := by
  rw [val_seedN]
  have h := epsilon_succ_eq_nfp (N : Ord)
  rw [Order.succ_eq_add_one, Order.succ_eq_add_one] at h
  simpa [Nat.cast_succ] using h.symm

theorem eps_principal (α : Ord) : IsPrincipal (· + ·) (ε_ α) := by
  have hp := isPrincipal_add_omega0_opow (ε_ α)
  rwa [omega0_opow_epsilon] at hp

theorem eps_mul_omega_add_one_lt_succ (α : Ord) :
    ε_ α * (ω + 1) + 1 < ω ^ (ε_ α + 2) := by
  rw [opow_add, omega0_opow_epsilon]
  have hω2 : ω + 1 + 1 < ω ^ (2 : Ord) := by
    have h1 : (1 : Ord) < ω := one_lt_omega0
    have hω : ω < ω ^ (2 : Ord) := by
      have := (opow_lt_opow_iff_right one_lt_omega0).2 (show (1 : Ord) < 2 by norm_num)
      rwa [opow_one] at this
    exact isPrincipal_add_omega0_opow 2 (isPrincipal_add_omega0_opow 2 hω (h1.trans hω))
      (h1.trans hω)
  have h1le : (1 : Ord) ≤ ε_ α := Order.one_le_iff_pos.2 (epsilon_pos α)
  calc ε_ α * (ω + 1) + 1
      ≤ ε_ α * (ω + 1) + ε_ α := (add_le_add_iff_left _).2 h1le
    _ = ε_ α * (ω + 1 + 1) := (mul_add_one _ _).symm
    _ < ε_ α * ω ^ (2 : Ord) := (mul_lt_mul_iff_right₀ (epsilon_pos α)).2 hω2

theorem P_lt_F_N (N : ℕ) (η : Ord) : P < F_N N η := by
  have h0 : P < ω ^ (ε_ (N : Ord) + 2) := by
    have hP_le : P ≤ ε_ (N : Ord) * (ω + 1) := by
      rw [P_eq']
      show ε₀ * ω + ε₀ ≤ ε_ (N : Ord) * (ω + 1)
      rw [← mul_add_one]
      exact mul_le_mul_left ((veblen_right_strictMono 1).monotone zero_le) _
    exact (hP_le.trans_lt (lt_add_one _)).trans (eps_mul_omega_add_one_lt_succ (N : Ord))
  exact h0.trans_le (opow_le_opow_right omega0_pos le_self_add)

theorem F_N_principal (N : ℕ) (η : Ord) : IsPrincipal (· + ·) (F_N N η) :=
  isPrincipal_add_omega0_opow _

theorem F_N_lt_F_N (N : ℕ) {η η' : Ord} (h : η' < η) : F_N N η' < F_N N η :=
  (opow_lt_opow_iff_right one_lt_omega0).2 ((add_lt_add_iff_left _).2 h)

theorem lt_eps_succ_of (N : ℕ) {η : Ord} (hη : η < ε_ ((N + 1 : ℕ) : Ord)) :
    ε_ (N : Ord) + 2 + η < ε_ ((N + 1 : ℕ) : Ord) := by
  have h0 : ε_ (N : Ord) < ε_ ((N + 1 : ℕ) : Ord) :=
    (veblen_right_strictMono 1) (by exact_mod_cast Nat.lt_succ_self N)
  have h2 : (2 : Ord) < ε_ ((N + 1 : ℕ) : Ord) := by
    exact_mod_cast natCast_lt_epsilon 2 ((N + 1 : ℕ) : Ord)
  exact eps_principal _ (eps_principal _ h0 h2) hη

theorem F_N_lt_eps_succ (N : ℕ) {η : Ord} (hη : η < ε_ ((N + 1 : ℕ) : Ord)) :
    F_N N η < ε_ ((N + 1 : ℕ) : Ord) := by
  have h := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_eps_succ_of N hη)
  rwa [omega0_opow_epsilon] at h

theorem one_lt_F_N (N : ℕ) (η : Ord) : (1 : Ord) < F_N N η :=
  (Order.one_le_iff_pos.2 P_pos).trans_lt (P_lt_F_N N η)

theorem le_F_N (N : ℕ) (η : Ord) : η ≤ F_N N η :=
  le_add_self.trans (right_le_opow (ε_ (N : Ord) + 2 + η) one_lt_omega0)

theorem F_N_not_succ (N : ℕ) (η : Ord) : ∀ z, z + 1 ≠ F_N N η :=
  not_succ_of_principal (F_N_principal N η) (one_lt_F_N N η)

theorem P_lt_eps_succ (N : ℕ) : P < ε_ ((N + 1 : ℕ) : Ord) :=
  (P_lt_F_N N 0).trans (F_N_lt_eps_succ N (epsilon_pos _))

theorem one_lt_eps_succ (N : ℕ) : (1 : Ord) < ε_ ((N + 1 : ℕ) : Ord) :=
  (Order.one_le_iff_pos.2 P_pos).trans_lt (P_lt_eps_succ N)

theorem eps_nat_mul_omega_lt_eps_omega (N : ℕ) :
    ε_ (N : Ord) * ω < ε_ (ω ^ ((1 : ℕ) : Ord)) := by
  rw [Nat.cast_one, opow_one]
  have h1 : ε_ (N : Ord) * ω < ε_ ((N + 1 : ℕ) : Ord) := by
    calc ε_ (N : Ord) * ω
        < ε_ (N : Ord) * (ω + 1) + 1 :=
          ((mul_lt_mul_iff_right₀ (epsilon_pos _)).2 (lt_add_one ω)).trans (lt_add_one _)
      _ < ω ^ (ε_ (N : Ord) + 2) := eps_mul_omega_add_one_lt_succ (N : Ord)
      _ = F_N N 0 := by simp [F_N]
      _ < ε_ ((N + 1 : ℕ) : Ord) := F_N_lt_eps_succ N (epsilon_pos _)
  exact h1.trans ((veblen_right_strictMono 1) (natCast_lt_omega0 (N + 1)))

/-- A `Pr N` pair below `ε_ (N + 1)` with `b + 1 ≤ ω ^ (ε_ N + 2)` yields `BlockData` at
`ε_ (N + 1)` and a `Pr (N + 1)` pair `(ε_ (N + 1) · ω, ε_ (N + 1) · (ω + 1))`. -/
theorem step_eps_nat (hR : presents (· ≤ 2) false rows) (N : ℕ)
    (hPrN : Pr rows N (ε_ (N : Ord) * ω) (ε_ (N : Ord) * (ω + 1))) :
    OpenWall rows (ε_ ((N + 1 : ℕ) : Ord)) ∧
      (∀ c < ε_ ((N + 1 : ℕ) : Ord),
        rows 1 (ε_ ((N + 1 : ℕ) : Ord)) (ε_ ((N + 1 : ℕ) : Ord) + c)) ∧
      RnUpperWitness.Roots rows (ε_ ((N + 1 : ℕ) : Ord)) ∧
      rows 2 (ε_ ((N + 1 : ℕ) : Ord) * ω) (ε_ ((N + 1 : ℕ) : Ord) * (ω + 1)) ∧
      Pr rows (N + 1) (ε_ ((N + 1 : ℕ) : Ord) * ω) (ε_ ((N + 1 : ℕ) : Ord) * (ω + 1)) := by
  set E := ε_ ((N + 1 : ℕ) : Ord) with hE_def
  have hEap : IsPrincipal (· + ·) E := eps_principal _
  have hPE : P < E := P_lt_eps_succ N
  have hE1 : (1 : Ord) < E := one_lt_eps_succ N
  have hE0 : 0 < E := epsilon_pos _
  have hElev : E * ω < ε_ (ω ^ ((1 : ℕ) : Ord)) := eps_nat_mul_omega_lt_eps_omega (N + 1)
  have hE_lt_lev : E < ε_ (ω ^ ((1 : ℕ) : Ord)) :=
    (Ordinal.le_mul_left E omega0_pos).trans_lt hElev
  -- Seed covering `Cov rows (seedN N) 1 (ε_ N * (ω + 1) + 1)`
  have h1c : (1 : Ord) < ε_ (N : Ord) * ω :=
    ((Order.one_le_iff_pos.2 (epsilon_pos _)).trans_lt
      (by
        have := (mul_lt_mul_iff_right₀ (epsilon_pos (N : Ord))).2 one_lt_omega0
        rwa [mul_one] at this))
  have hCovSeed : Cov rows (seedN N) 1 (ε_ (N : Ord) * (ω + 1) + 1) :=
    ⟨ε_ (N : Ord) * (ω + 1), ⟨ε_ (N : Ord) * ω, h1c, hPrN⟩,
      ⟨ε_ (N : Ord) * (ω + 1) + 1, ⟨ε_ (N : Ord) * (ω + 1) + 1, lt_add_one _, le_rfl,
        rows_refl hR one_pos (by decide) _⟩, le_rfl⟩⟩
  have hSeedLtF0 : ε_ (N : Ord) * (ω + 1) + 1 < F_N N 0 := by
    simpa [F_N] using eps_mul_omega_add_one_lt_succ (N : Ord)
  -- OpenWall for every additively principal `X` with `ε_ N * (ω + 1) + 1 < X ≤ E`
  have hOW : ∀ X : Ord, IsPrincipal (· + ·) X → P < X →
      ε_ (N : Ord) * (ω + 1) + 1 < X → X ≤ E → OpenWall rows X := by
    intro X hXap hPX hSX hXE u hu y hy hr
    have huX : rows 1 u X := RnUpperWitness.rows1_between' hR hu.le hy hr
    have hbound := tower_le_of_reach hR hXap hPX hu ((hu.trans_le hXE).trans hE_lt_lev) huX
      hCovSeed hSX
    rw [nfp_seedN N] at hbound
    exact (not_lt.2 hbound) (hu.trans_le hXE)
  have hOW_F : ∀ {η : Ord}, η < E → OpenWall rows (F_N N η) := fun {η} hη =>
    hOW (F_N N η) (F_N_principal N η) (P_lt_F_N N η)
      (hSeedLtF0.trans_le (opow_le_opow_right omega0_pos (by simp)))
      (F_N_lt_eps_succ N hη).le
  have hOW_E : OpenWall rows E :=
    hOW E hEap hPE (hSeedLtF0.trans (F_N_lt_eps_succ N hE0)) le_rfl
  -- Reach tower: `F_N N η` reaches `F_N N η + c` for all `c ≤ η < E`
  have hTower : ∀ η < E, ∀ c ≤ η, rows 1 (F_N N η) (F_N N η + c) := by
    intro η
    induction η using WellFoundedLT.induction with
    | ind η ih =>
    intro hη
    have hstep : ∀ η' < η, rows 1 (F_N N η) (F_N N η + (η' + 1)) := fun η' hη' =>
      (reach_step hR (hOW_F hη) (F_N_principal N η) (one_lt_F_N N η)
        (hOW_F (hη'.trans hη)) (zero_lt_one.trans (one_lt_F_N N η')) (F_N_not_succ N η')
        (F_N_lt_F_N N hη') (hη'.trans_le (le_F_N N η)) (ih η' hη' (hη'.trans hη))).2
    have hlt : ∀ c < η, rows 1 (F_N N η) (F_N N η + c) := fun c hc =>
      RnUpperWitness.rows1_between' hR le_self_add
        ((add_le_add_iff_left _).2 (le_self_add : c ≤ c + 1)) (hstep c hc)
    intro c hc
    rcases hc.lt_or_eq with hc | rfl
    · exact hlt c hc
    · rcases eq_zero_or_pos c with h0 | hc0
      · rw [h0, add_zero]; exact rows_refl hR one_pos (by decide) _
      · by_cases hsucc : ∃ η', η' + 1 = c
        · obtain ⟨η', rfl⟩ := hsucc
          exact hstep η' (lt_add_one η')
        · refine RnUpperWitness.reach_closed_block hR (fun o ho => ?_) hc0 hlt
          rcases (Order.add_one_le_of_lt ho).lt_or_eq with h1 | h1
          · exact h1
          · exact absurd ⟨o, h1⟩ hsucc
  -- `E` reaches `E + c` for all `c < E`
  have hEreach : ∀ c < E, rows 1 E (E + c) := by
    intro c hc
    have hs := (reach_step hR hOW_E hEap hE1 (hOW_F hc) (zero_lt_one.trans (one_lt_F_N N c))
      (F_N_not_succ N c) (F_N_lt_eps_succ N hc) hc (hTower c hc)).2
    exact RnUpperWitness.rows1_between' hR le_self_add
      ((add_le_add_iff_left _).2 (le_self_add : c ≤ c + 1)) hs
  -- Every tower iterate `tw (seedN N) n` is covered in `(1, y]` for some `y < E`
  have hCovTw : ∀ n : ℕ, ∃ y < E, Cov rows (tw (seedN N) n) 1 y := by
    intro n
    induction n with
    | zero => exact ⟨_, hSeedLtF0.trans (F_N_lt_eps_succ N hE0), hCovSeed⟩
    | succ n ih =>
      obtain ⟨y, hyE, hCy⟩ := ih
      have h1y : (1 : Ord) ≤ y := hCy.le
      set d := y - 1
      have hdy : 1 + d = y := offset_eq h1y
      have hdle : d ≤ y := Ordinal.sub_le_self y 1
      set η := P + 1 + y
      have hηE : η < E := hEap (hEap hPE hE1) hyE
      set ρ := F_N N η
      have hρE : ρ < E := F_N_lt_eps_succ N hηE
      have hIρ := relative_shift hR (hOW_F hηE)
        (isoE_of_principal hR (hOW_F hηE) (F_N_principal N η) (one_lt_F_N N η) (P_lt_F_N N η))
        (B := y) (fun z hz hz' => by
          have hdz := offset_eq hz
          rw [← hdz] at hz' ⊢
          have hle : z - ρ ≤ η := by
            have hz'' : ρ + (z - ρ) < ρ + η := by
              simpa only [ρ, η, add_assoc] using hz'
            exact ((add_lt_add_iff_left ρ).1 hz'').le
          exact hTower η hηE _ hle)
      have hC' : Cov rows (tw (seedN N) n) (1 + 0) (1 + d) := by simpa [hdy] using hCy
      have hC2 := cov_shift hIρ (tw (seedN N) n) 0 d (zero_le : (0 : Ord) ≤ d)
        (Order.lt_add_one_iff.2 hdle) hC'
      rw [add_zero] at hC2
      have hC3 : Cov rows (tw (seedN N) n) ρ (ρ + P + 1 + d) :=
        cov_mono _ hC2 (le_self_add.trans le_self_add) le_rfl
      have hP1d_le : P + 1 + d ≤ η := add_le_add le_rfl hdle
      have hρreach : rows 1 ρ (ρ + P + 1 + d) := by
        simpa [add_assoc] using hTower η hηE (P + 1 + d) hP1d_le
      have hy' : ρ + P + 1 + d < E := by
        have : ρ + P + 1 + d = ρ + (P + 1 + d) := by simp [add_assoc]
        rw [this]
        exact hEap hρE (hP1d_le.trans_lt hηE)
      exact ⟨ρ + P + 1 + d, hy',
        ⟨ρ + P + 1 + d, ⟨ρ, one_lt_F_N N η, hC3, hρreach⟩, le_rfl⟩⟩
  -- Build `BlockData rows E 1`
  have hD : BlockData rows E 1 := {
    hm := le_rfl
    ow := hOW_E
    ap := hEap
    gtP := hPE
    lev := hElev
    reach := hEreach
    avoid := by
      intro l hl0 hlE _
      have hl' : ε_ (N : Ord) + 2 + l < E := lt_eps_succ_of N hlE
      rw [hE_def, ← nfp_seedN N] at hl'
      obtain ⟨n, hn⟩ := (lt_nfp_iff).1 hl'
      rw [← val_tw (seedN N) n] at hn
      obtain ⟨y, hyE, hCy⟩ := hCovTw n
      refine ⟨F_N N l, tw (seedN N) n, zero_lt_one.trans (one_lt_F_N N l),
        F_N_lt_eps_succ N hlE, fun c hc => hTower l hlE c hc.le, ?_, y, hyE, hCy⟩
      exact (opow_lt_opow_iff_right one_lt_omega0).2 hn
  }
  have hRoots := hD.roots hR
  have hPair := hD.pair hR
  -- Build `Pr rows (N + 1) (E * ω) (E * (ω + 1))` by shifting `hPrN` into `(E * ω, E * (ω + 1))`
  have hPrNext : Pr rows (N + 1) (E * ω) (E * (ω + 1)) := by
    have hbE : ε_ (N : Ord) * (ω + 1) < E :=
      (lt_add_one _).trans (hSeedLtF0.trans (F_N_lt_eps_succ N hE0))
    set a := ε_ (N : Ord) * ω - 1
    set b := ε_ (N : Ord) * (ω + 1) - 1
    have ha1 : 1 + a = ε_ (N : Ord) * ω := offset_eq h1c.le
    have hb1 : 1 + b = ε_ (N : Ord) * (ω + 1) := offset_eq (h1c.trans hPrN.lt).le
    have hab : a ≤ b := sub_mono (h1c.trans hPrN.lt).le hPrN.lt.le
    have hble : b ≤ ε_ (N : Ord) * (ω + 1) := Ordinal.sub_le_self _ 1
    have hroom : P + 1 + ε_ (N : Ord) * (ω + 1) < E := hEap (hEap hPE hE1) hbE
    have hI1 := relative_shift hR hOW_E (hD.isoE hR) (B := ε_ (N : Ord) * (ω + 1))
      (fun z hz hz' => by
        have hdz := offset_eq hz
        rw [← hdz] at hz' ⊢
        have : E + (z - E) < E + (P + 1 + ε_ (N : Ord) * (ω + 1)) := by
          simpa [add_assoc] using hz'
        exact hEreach _ (((add_lt_add_iff_left E).1 this).trans hroom))
    have hPrN' : Pr rows N (1 + a) (1 + b) := by rwa [ha1, hb1]
    have hPrE := pr_shift hI1 N a b hab (Order.lt_add_one_iff.2 hble) hPrN'
    have hI2 : IsoBelow rows (E * ω) E E :=
      RnUpperWitness.blockIso_lt hR le_rfl hD.lim hElev hE_lt_lev hRoots.top hEreach
    have hPrE' : Pr rows N (E + (P + 1 + a)) (E + (P + 1 + b)) := by
      simpa [add_assoc] using hPrE
    have hP1b_lt : P + 1 + b < E := ((add_le_add_iff_left _).2 hble).trans_lt hroom
    have hPrTop := pr_shift hI2 N (P + 1 + a) (P + 1 + b)
      ((add_le_add_iff_left _).2 hab) hP1b_lt hPrE'
    refine ⟨⟨E * ω + (P + 1 + b), ⟨E * ω + (P + 1 + a), ?_, hPrTop⟩, ?_⟩, hPair⟩
    · exact lt_add_pos _ ((P_pos.trans (lt_add_one P)).trans_le le_self_add)
    · rw [mul_add_one]; exact (add_lt_add_iff_left _).2 hP1b_lt
  exact ⟨hOW_E, hEreach, hRoots, hPair, hPrNext⟩

/-- Base case `N = 0`: `Pr rows 0 (ε₀ · ω) (ε₀ · (ω + 1))`. -/
theorem pr_zero_eps_zero (hR : presents (· ≤ 2) false rows) :
    Pr rows 0 (ε_ ((0 : ℕ) : Ord) * ω) (ε_ ((0 : ℕ) : Ord) * (ω + 1)) := by
  simp only [Nat.cast_zero]
  rw [mul_add_one]
  exact ⟨lt_add_pos _ (epsilon_pos 0), rows2_w_P hR⟩

/-- **Uniform induction on `N : ℕ`:** for every `N : ℕ`, `Pr rows N (ε_ N · ω) (ε_ N · (ω + 1))`
and `Roots rows (ε_ N)` hold unconditionally in pure `R₂`. -/
theorem eps_nat_ind (hR : presents (· ≤ 2) false rows) :
    ∀ N : ℕ, Pr rows N (ε_ (N : Ord) * ω) (ε_ (N : Ord) * (ω + 1)) ∧
      RnUpperWitness.Roots rows (ε_ (N : Ord))
  | 0 => ⟨pr_zero_eps_zero hR, by simpa using RnUpperWitness.roots_epsilon_zero hR⟩
  | N + 1 =>
    let h := step_eps_nat hR N (eps_nat_ind hR N).1
    ⟨h.2.2.2.2, h.2.2.1⟩

/-- **`OpenWall rows (ε_ (N + 1))`** for every `N : ℕ`. -/
theorem openWall_eps_nat (hR : presents (· ≤ 2) false rows) (N : ℕ) :
    OpenWall rows (ε_ ((N + 1 : ℕ) : Ord)) :=
  (step_eps_nat hR N (eps_nat_ind hR N).1).1

/-- **`Roots rows (ε_ N)`** for every `N : ℕ`. -/
theorem roots_eps_nat (hR : presents (· ≤ 2) false rows) (N : ℕ) :
    RnUpperWitness.Roots rows (ε_ (N : Ord)) :=
  (eps_nat_ind hR N).2

/-- **`ε_ N · ω <₂ ε_ N · (ω + 1)`** for every `N : ℕ`. -/
theorem pair_eps_nat (hR : presents (· ≤ 2) false rows) (N : ℕ) :
    rows 2 (ε_ (N : Ord) * ω) (ε_ (N : Ord) * (ω + 1)) :=
  (eps_nat_ind hR N).1.two

/-- **`Pr rows N (ε_ N · ω) (ε_ N · (ω + 1))`** for every `N : ℕ`. -/
theorem pr_eps_nat (hR : presents (· ≤ 2) false rows) (N : ℕ) :
    Pr rows N (ε_ (N : Ord) * ω) (ε_ (N : Ord) * (ω + 1)) :=
  (eps_nat_ind hR N).1

/-! ### 4. Direct closure of A-R1106's `RnRootsEps.LimitAtoms` at `ε₁` -/

/-- **Unconditional `RnRootsEps.LimitAtoms rows`** (closes the named blocking lemma of A-R1106). -/
theorem limitAtoms_eps_one (hR : presents (· ≤ 2) false rows) :
    RnRootsEps.LimitAtoms rows :=
  (RnRootsEps.roots_eps_one_iff hR).1 (by simpa using roots_eps_nat hR 1)

/-- **Unconditional `Roots rows ε₁`.** -/
theorem roots_eps_one (hR : presents (· ≤ 2) false rows) :
    RnUpperWitness.Roots rows (ε_ 1) := by
  simpa using roots_eps_nat hR 1

/-- **Unconditional `ε₁ · ω <₂ ε₁ · ω + ε₁`.** -/
theorem pair_eps_one (hR : presents (· ≤ 2) false rows) :
    rows 2 (ε_ 1 * ω) (ε_ 1 * ω + ε_ 1) :=
  RnRootsEps.pair_eps_one_of hR (limitAtoms_eps_one hR)

/-! ### 5. `ε_ ω`: open wall, reach, `Roots rows (ε_ ω)`, and `ε_ ω · ω <₂ ε_ ω · (ω + 1)` -/

theorem lt_eps_omega_iff {x : Ord} (hx : x < ε_ ω) :
    ∃ N : ℕ, x < ε_ ((N + 1 : ℕ) : Ord) := by
  have hω : (ω : Ord) = ⨆ N : ℕ, ((N + 1 : ℕ) : Ord) := by
    apply le_antisymm
    · rw [← Ordinal.iSup_natCast]
      exact Ordinal.iSup_le fun N =>
        (by exact_mod_cast Nat.le_succ N : (N : Ord) ≤ ((N + 1 : ℕ) : Ord)).trans
          (Ordinal.le_iSup (fun M : ℕ => ((M + 1 : ℕ) : Ord)) N)
    · exact Ordinal.iSup_le fun N => (natCast_lt_omega0 (N + 1)).le
  have hsup : ε_ ω = ⨆ N : ℕ, ε_ ((N + 1 : ℕ) : Ord) := by
    conv_lhs => rw [hω]
    exact (isNormal_veblen 1).map_iSup ⟨ω, by rintro _ ⟨N, rfl⟩; exact (natCast_lt_omega0 (N + 1)).le⟩
  rw [hsup] at hx
  exact Ordinal.lt_iSup_iff.1 hx

/-- **`ε_ ω` is an open wall (`≤₁`-minimal) in pure `R₂`.** -/
theorem eps_omega_openWall (hR : presents (· ≤ 2) false rows) : OpenWall rows (ε_ ω) := by
  intro u hu y hy hr
  obtain ⟨N, hN⟩ := lt_eps_omega_iff hu
  have hlt : ε_ ((N + 1 : ℕ) : Ord) < ε_ ω :=
    (veblen_right_strictMono 1) (natCast_lt_omega0 (N + 1))
  exact openWall_eps_nat hR N u hN (ε_ ((N + 1 : ℕ) : Ord)) le_rfl
    (RnUpperWitness.rows1_between' hR hN.le (hlt.le.trans hy) hr)

theorem P_lt_eps_omega : P < ε_ ω :=
  (P_lt_eps_succ 0).trans ((veblen_right_strictMono 1) (natCast_lt_omega0 1))

theorem one_lt_eps_omega : (1 : Ord) < ε_ ω :=
  (Order.one_le_iff_pos.2 P_pos).trans_lt P_lt_eps_omega

/-- **`ε_ ω ≤₁ ε_ ω + c`** for every `c < ε_ ω`. -/
theorem eps_omega_reach (hR : presents (· ≤ 2) false rows) {c : Ord} (hc : c < ε_ ω) :
    rows 1 (ε_ ω) (ε_ ω + c) := by
  obtain ⟨N, hN⟩ := lt_eps_omega_iff hc
  have hN_lt : ε_ ((N + 1 : ℕ) : Ord) < ε_ ω :=
    (veblen_right_strictMono 1) (natCast_lt_omega0 (N + 1))
  have hnot : ∀ z, z + 1 ≠ ε_ ((N + 1 : ℕ) : Ord) :=
    not_succ_of_principal (eps_principal _) (one_lt_eps_succ N)
  have hreachN : ∀ d ≤ c, rows 1 (ε_ ((N + 1 : ℕ) : Ord)) (ε_ ((N + 1 : ℕ) : Ord) + d) := by
    intro d hd
    have hblk := (roots_eps_nat hR (N + 1)).blk 1 le_rfl d (hd.trans_lt hN)
    simpa [Nat.cast_one, mul_one] using hblk
  have hs := (reach_step hR (eps_omega_openWall hR) (eps_principal ω) one_lt_eps_omega
    (openWall_eps_nat hR N) (epsilon_pos _) hnot hN_lt hc hreachN).2
  exact RnUpperWitness.rows1_between' hR le_self_add
    ((add_le_add_iff_left _).2 (le_self_add : c ≤ c + 1)) hs

/-- **`ε_ ω ≤₁ ε_ ω · 2`.** -/
theorem eps_omega_reach_two (hR : presents (· ≤ 2) false rows) :
    rows 1 (ε_ ω) (ε_ ω * 2) := by
  have h2 : ε_ ω * 2 = ε_ ω + ε_ ω := by
    rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
  rw [h2]
  exact RnUpperWitness.reach_closed_block hR (fun _ ho => eps_principal ω ho one_lt_eps_omega)
    (epsilon_pos ω) (fun _ hc => eps_omega_reach hR hc)

/-- `BlockData` at `ε_ ω` with level `m = 2` (`ε_ ω · ω < ε_(ω²)`). -/
theorem blockData_eps_omega (hR : presents (· ≤ 2) false rows) :
    BlockData rows (ε_ ω) 2 where
  hm := by decide
  ow := eps_omega_openWall hR
  ap := eps_principal ω
  gtP := P_lt_eps_omega
  lev := by
    have h := RnUpperWitness.eps_pow_mul_omega_lt 1
    simpa [Nat.cast_one, opow_one] using h
  reach := fun _ hc => eps_omega_reach hR hc
  avoid := by
    intro l hl0 hlω _
    obtain ⟨N, hlN⟩ := lt_eps_omega_iff hlω
    -- Use `δ = ε_ (N + 1)`? No: `ω ^ ε_(N+1) = ε_(N+1) ∣ ε_(N+1)`!
    -- Use `δ = ε_ (N + 1)` with `t = .nest (N + 2) .nil` (val = `ε_(N+2) > ε_(N+1) = δ`)!
    have hN1_lt : ε_ ((N + 1 : ℕ) : Ord) < ε_ ω :=
      (veblen_right_strictMono 1) (natCast_lt_omega0 (N + 1))
    have hN2_lt : ε_ ((N + 2 : ℕ) : Ord) * (ω + 1) < ε_ ω := by
      have h1 : ε_ ((N + 2 : ℕ) : Ord) * (ω + 1) < ε_ ((N + 3 : ℕ) : Ord) :=
        (lt_add_one _).trans ((eps_mul_omega_add_one_lt_succ _).trans
          (by simpa [F_N, Nat.add_assoc] using F_N_lt_eps_succ (N + 2) (epsilon_pos _)))
      exact h1.trans ((veblen_right_strictMono 1) (natCast_lt_omega0 (N + 3)))
    have hreachN : ∀ c < l, rows 1 (ε_ ((N + 1 : ℕ) : Ord)) (ε_ ((N + 1 : ℕ) : Ord) + c) := by
      intro c hc
      have hblk := (roots_eps_nat hR (N + 1)).blk 1 le_rfl c (hc.trans hlN)
      simpa [Nat.cast_one, mul_one] using hblk
    have h1c : (1 : Ord) < ε_ ((N + 2 : ℕ) : Ord) * ω :=
      (Order.one_le_iff_pos.2 (epsilon_pos _)).trans_lt (by
        have := (mul_lt_mul_iff_right₀ (epsilon_pos ((N + 2 : ℕ) : Ord))).2 one_lt_omega0
        rwa [mul_one] at this)
    have hCov : Cov rows (.nest (N + 2) .nil) 1 (ε_ ((N + 2 : ℕ) : Ord) * (ω + 1)) :=
      ⟨ε_ ((N + 2 : ℕ) : Ord) * (ω + 1), ⟨ε_ ((N + 2 : ℕ) : Ord) * ω, h1c, pr_eps_nat hR (N + 2)⟩,
        le_rfl⟩
    refine ⟨ε_ ((N + 1 : ℕ) : Ord), .nest (N + 2) .nil, epsilon_pos _, hN1_lt, hreachN, ?_,
      ε_ ((N + 2 : ℕ) : Ord) * (ω + 1), hN2_lt, hCov⟩
    simp only [val, add_zero, omega0_opow_epsilon]
    exact (veblen_right_strictMono 1) (by exact_mod_cast Nat.lt_succ_self (N + 1))

/-- **`Roots rows (ε_ ω)`**, unconditionally in pure `R₂`. -/
theorem roots_eps_omega (hR : presents (· ≤ 2) false rows) :
    RnUpperWitness.Roots rows (ε_ ω) :=
  (blockData_eps_omega hR).roots hR

/-- **`ε_ ω · ω <₂ ε_ ω · (ω + 1)`**, unconditionally in pure `R₂`. -/
theorem pair_eps_omega (hR : presents (· ≤ 2) false rows) :
    rows 2 (ε_ ω * ω) (ε_ ω * (ω + 1)) :=
  (blockData_eps_omega hR).pair hR

/-! ### 6. Below-`ε₀` `R1Calculator` sanity checks (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : NONote := ⟨.oadd .zero 1 .zero, by decide⟩
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
private def nOmegaPlus2 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 2 .zero), by decide⟩

theorem r1calc_endpoint_one : endpoint nOne.val = nOne.val := by decide
theorem r1calc_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_interval_omega_omegaPlus1 : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem r1calc_interval_omega_omegaPlus2 : intervalCheck nOmega nOmegaPlus2 = false := by decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnLimitAtoms

#print axioms LogicUnity.CrossRepo.RnLimitAtoms.sigma2_reach_avoid_ex
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.BlockData.limitAtoms
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.BlockData.roots
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.BlockData.pair
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.limitAtoms_eps_one
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.roots_eps_one
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.pair_eps_one
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.openWall_eps_nat
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.roots_eps_nat
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.pair_eps_nat
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.pr_eps_nat
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.eps_omega_openWall
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.eps_omega_reach
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.eps_omega_reach_two
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.roots_eps_omega
#print axioms LogicUnity.CrossRepo.RnLimitAtoms.pair_eps_omega

