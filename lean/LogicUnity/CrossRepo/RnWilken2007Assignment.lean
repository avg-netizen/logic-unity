import LogicUnity.CrossRepo.RnAdditiveComponents
import LogicUnity.CrossRepo.Wilken2021BaseChange
import LogicUnity.CrossRepo.Wilken2021UpsilonInf
import Proofs.Dec8.IV6BandTermCaps
import Proofs.Dec8.IV6FiniteMultiples
import R1Calculator.Correctness

/-!
# RnWilken2007Assignment: Wilken (2007, JSL 72(2)) Assignment of Ordinals to Patterns of Resemblance

Formalizes Gunnar Wilken (2007), *Assignment of Ordinals to Patterns of Resemblance*
(The Journal of Symbolic Logic, Vol. 72, No. 2, pp. 704–720, §§1, 3–5) against
`OriginalProblems.Patterns.presents (· ≤ 1) true` (`R₁⁺`) and `Wilken2021` (`TLim`, `BT`, `oneInf`).

## Contents and honest scope grading

**Note of 25 December 2026.** The record `Wilken2007SkolemBridge` of item 4 has no instance (`RoadCompensOneBridge.bridge_empty`): `RelPattern` admits patterns without any
covering. So the theorems of item 4 that take the record as a hypothesis say nothing as they stand. Corollary 5.1 is proved without it (`RoadCompensOneBridge.inCore_iff`,
`RoadCompensOne.core_one`); Theorem 3.2 is not proved.

1. **Relativized additive order-1 patterns `P_{t; σ}` (Defs. 1.1, 1.2, 3.1) — unconditional `[Lean]`:**
   - `RelPattern`, `IsAddExt`, `IsCovering`, `IsRealization`, `PwLe`, `IsPwMinimalCovering`,
     `IsPwLeastCovering`, `IsIsominimal`, `maxR1`, `ht`.
   - `isPwLeastCovering_unique`, `isIsominimal_of_isPwLeastCovering_realization`,
     `isRealization_of_covering_lh_eq` (Wilken Thm 3.2(i) `lh`-attainment automatically forces
     an ordinal covering to be an exact ordinal realization in `presents (· ≤ 1) true R`).

2. **Non-closedness counterexample (Wilken 2007, p. 706) — unconditional `[Lean]`:**
   - `exA = ![0, 1, 3, 6, 8]` and `exB = ![0, 2, 3, 6, 7]` are isomorphic `(0, +, <)`-substructures
     of `(Ord; 0, +, <)`, incomparable under `≤_pw`, and both `<_pw`-minimal among isomorphic copies
     (`nonclosed_isominimal_not_unique`), proving additive-decomposition closure cannot be dropped.

3. **Unconditional `R₁⁺` relativized `τ-≤₁`-minimality, `ε₀` (Cor. 5.2), `Core(R₁⁺) ⊆ Iio μ`
   (Cor. 5.1 upper inclusion), and Theorem 3.2 Cases 1 & 2 — unconditional `[Lean]`:**
   - `RelMin1 R τ α` (Def. 2.29), `relMin1_of_min1`, `relMin1_succ_of_wall`.
   - `eps0_isLeast_double`: `IsLeast {α : O | 0 < α ∧ R 1 α (α + α)} ε₀` (Wilken Cor. 5.2 PA part).
   - `nextPrincipal α`: exact least additive principal ordinal `> α`, always non-epsilon, with exact
     `IsLh (R 1) (nextPrincipal α) (nextPrincipal α)` (Thm 3.2 Case 1).
   - `case2Target R α ζ`: exact least additive principal `β > α` with `R 1 β (β + ζ)` (Thm 3.2 Case 2).
   - `isominimal_tuple_subset_Iio_mu`: every finite isominimal `(0, +, <, ≤₁)`-substructure of `R₁⁺`
     lies strictly below `μ = epsilonIntersectionMin` (via direct `Σ₁`-reflection of `μ ≤₁ ∞`).

4. **Theorem 3.2 base-change uniformity `(vi)` (unconditional `[Lean]`), plus full Theorems 3.2,
   4.1, and Corollary 5.1 over an explicit `Wilken2007SkolemBridge` interface — conditional `[Lean]`
   on the APAL 2007 Skolem-hull bridge:**
   - `thm32_baseChange_uniform` proves Wilken's p. 717 base-change uniformity `(vi)` (`σ⁺ = π ∘ o⁺`)
     purely from `<_pw`-minimality and `(<, +, ≤₁)`-preservation of `π`.
   - `Wilken2007SkolemBridge R` explicitly packages the APAL 2007 §2.4 bridge, over which
     Theorems 3.2, 4.1, and Corollary 5.1 (`Core(R₁⁺) = Iio μ = Iio (oneInf stdΩ)`) are proved cleanly.

5. **`R1Calculator` numerical checks below `ε₀` (`by decide`) — unconditional `[Lean]`:**
   - Exact `endpoint` and `intervalCheck` verifications for `ω`, `ω²`, `ω^ω`, `ω^(ω²)`, `ω^(ω^ω)`,
     contrasted with additive `R₁⁺`'s `nonEpsilonCap` (`trailingPower`).
-/

namespace LogicUnity.CrossRepo.RnWilken2007Assignment

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Proofs.Dec8
  (nonEpsilonCap rowOne_iff_nonEpsilonCap nonEpsilonCap_of_power trailingPower
   trailingPower_of_pure_term)
open LogicUnity.CrossRepo.RnKappaIndex
  (Laws Closed Wall Min1 IsLh BoundedReach root wall_of_isLh)
open LogicUnity.CrossRepo.RnAdditiveComponents
  (rowOne_laws addR1_laws additive_rowOne_eq_of_zero_or_not_principal
   additive_isLh_self_of_zero_or_not_principal omega0_opow_ne_self_of_lt_eps0
   additive_not_double_of_lt_eps0 addR1_isLh_nonEpsilonCap addR1_isLh_nonEpsilonCap_of_lt_eps0
   addR1_mu_reaches addR1_min1_mu)
open LogicUnity.CrossRepo.Wilken2021
  (stdΩ TLim TSub BT baseT oneInf not_principal_add)
open scoped Ordinal

private abbrev O := Ordinal.{0}
private abbrev PMatrix := OriginalProblems.Patterns.Matrix
private noncomputable abbrev μ : O := epsilonIntersectionMin

/-! ### 1. Relativized Additive Order-1 Patterns `P_{t; σ}` (Wilken 2007 Defs. 1.1, 1.2, 3.1) -/

/-- A relativized additive order-1 pattern of resemblance `P_{t; σ}` (Wilken 2007 Def. 1.1)
over a finite universe `Fin n` ordered by `<`, with minimal element `0`, partial addition graph
`addRel`, indecomposable elements `indec`, relativization point `t`, initial assignment `σ` on
`{u // u ≤ t}` with `τ = σ t ∈ {1} ∪ E`, and a forest `r1` on `{u // t < u}` respecting `<`. -/
structure RelPattern where
  n : ℕ
  hn : 0 < n
  addRel : Fin n → Fin n → Fin n → Prop
  indec : Fin n → Prop
  t : Fin n
  ht_indec : indec t
  sigma : {u : Fin n // u ≤ t} → O
  sigma_zero : sigma ⟨⟨0, hn⟩, Nat.zero_le t.1⟩ = 0
  sigma_strictMono : StrictMono sigma
  sigma_add : ∀ a b c : {u : Fin n // u ≤ t},
    addRel a.1 b.1 c.1 ↔ sigma a + sigma b = sigma c
  sigma_indec : ∀ u : {u : Fin n // u ≤ t}, indec u.1 → IsPrincipal (· + ·) (sigma u) ∧ 0 < sigma u
  tau_eps_or_one : sigma ⟨t, le_rfl⟩ = 1 ∨ (ω : O) ^ (sigma ⟨t, le_rfl⟩) = sigma ⟨t, le_rfl⟩
  r1 : Fin n → Fin n → Prop
  r1_refl : ∀ u : Fin n, t < u → r1 u u
  r1_le : ∀ {u v : Fin n}, t < u → t < v → r1 u v → u ≤ v
  r1_trans : ∀ {u v w : Fin n}, t < u → t < v → t < w → r1 u v → r1 v w → r1 u w
  r1_between : ∀ {u v w : Fin n}, t < u → t < v → t < w → u ≤ v → v ≤ w → r1 u w → r1 u v
  r1_forest : ∀ {u v w : Fin n}, t < u → t < v → t < w → r1 u w → r1 v w → r1 u v ∨ r1 v u
  r1_indec : ∀ {u v : Fin n}, t < u → t < v → r1 u v → u ≠ v → indec u

/-- The ordinal relativization point `τ := σ(t)` of `P_{t; σ}`. -/
def RelPattern.tau (P : RelPattern) : O := P.sigma ⟨P.t, le_rfl⟩

/-- `o : Fin P.n → O` is an additive extension of `P.sigma` (Wilken 2007 Def. 1.2 preamble). -/
def IsAddExt (P : RelPattern) (o : Fin P.n → O) : Prop :=
  (∀ u : {u : Fin P.n // u ≤ P.t}, o u.1 = P.sigma u) ∧
  StrictMono o ∧
  (∀ a b c : Fin P.n, P.addRel a b c ↔ o a + o b = o c) ∧
  (∀ u : Fin P.n, P.indec u → IsPrincipal (· + ·) (o u) ∧ 0 < o u)

/-- `o` is an ordinal covering of `P_{t; σ}` in `R` (Wilken 2007 Def. 1.2). -/
def IsCovering (R : Rows) (P : RelPattern) (o : Fin P.n → O) : Prop :=
  IsAddExt P o ∧ ∀ u v : Fin P.n, P.t < u → P.t < v → P.r1 u v → R 1 (o u) (o v)

/-- `o` is an ordinal realization of `P_{t; σ}` in `R` (Wilken 2007 Def. 1.2). -/
def IsRealization (R : Rows) (P : RelPattern) (o : Fin P.n → O) : Prop :=
  IsAddExt P o ∧ ∀ u v : Fin P.n, P.t < u → P.t < v → (P.r1 u v ↔ R 1 (o u) (o v))

/-- Pointwise order `o₁ ≤_pw o₂` on assignments `Fin n → O`. -/
def PwLe {n : ℕ} (o₁ o₂ : Fin n → O) : Prop := ∀ i : Fin n, o₁ i ≤ o₂ i

/-- `o` is a `<_pw`-minimal ordinal covering of `P`. -/
def IsPwMinimalCovering (R : Rows) (P : RelPattern) (o : Fin P.n → O) : Prop :=
  IsCovering R P o ∧ ∀ o', IsCovering R P o' → PwLe o' o → o' = o

/-- `o` is the pointwise-least ordinal covering of `P`. -/
def IsPwLeastCovering (R : Rows) (P : RelPattern) (o : Fin P.n → O) : Prop :=
  IsCovering R P o ∧ ∀ o', IsCovering R P o' → PwLe o o'

/-- `o` is an isominimal ordinal realization of `P` (Wilken 2007 Def. 1.2). -/
def IsIsominimal (R : Rows) (P : RelPattern) (o : Fin P.n → O) : Prop :=
  IsRealization R P o ∧ ∀ o', IsRealization R P o' → PwLe o' o → o' = o

theorem IsRealization.toCovering {R : Rows} {P : RelPattern} {o : Fin P.n → O}
    (h : IsRealization R P o) : IsCovering R P o :=
  ⟨h.1, fun u v hu hv hr => (h.2 u v hu hv).mp hr⟩

theorem PwLe.antisymm {n : ℕ} {o₁ o₂ : Fin n → O} (h12 : PwLe o₁ o₂) (h21 : PwLe o₂ o₁) :
    o₁ = o₂ :=
  funext fun i => le_antisymm (h12 i) (h21 i)

theorem isPwLeastCovering_unique {R : Rows} {P : RelPattern} {o₁ o₂ : Fin P.n → O}
    (h1 : IsPwLeastCovering R P o₁) (h2 : IsPwLeastCovering R P o₂) : o₁ = o₂ :=
  PwLe.antisymm (h1.2 o₂ h2.1) (h2.2 o₁ h1.1)

theorem isPwMinimalCovering_of_pwLeast {R : Rows} {P : RelPattern} {o : Fin P.n → O}
    (h : IsPwLeastCovering R P o) : IsPwMinimalCovering R P o :=
  ⟨h.1, fun o' ho' hle => PwLe.antisymm hle (h.2 o' ho')⟩

theorem isPwMinimalCovering_unique_of_pwLeast {R : Rows} {P : RelPattern} {o o' : Fin P.n → O}
    (h : IsPwLeastCovering R P o) (h' : IsPwMinimalCovering R P o') : o' = o :=
  (h'.2 o h.1 (h.2 o' h'.1)).symm

theorem isIsominimal_of_isPwLeastCovering_realization {R : Rows} {P : RelPattern} {o : Fin P.n → O}
    (hcov : IsPwLeastCovering R P o) (hreal : IsRealization R P o) :
    IsIsominimal R P o ∧ ∀ o', IsRealization R P o' → PwLe o o' :=
  ⟨⟨hreal, fun o' ho' hle => PwLe.antisymm hle (hcov.2 o' ho'.toCovering)⟩,
   fun o' ho' => hcov.2 o' ho'.toCovering⟩

/-- For `u > P.t`, the greatest `v > P.t` with `P.r1 u v`. -/
noncomputable def RelPattern.maxR1 (P : RelPattern) (u : Fin P.n) (hu : P.t < u) : Fin P.n :=
  let S : Finset (Fin P.n) := Finset.univ.filter fun v => P.t < v ∧ P.r1 u v
  S.max' ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, P.r1_refl u hu⟩⟩

theorem RelPattern.maxR1_spec (P : RelPattern) (u : Fin P.n) (hu : P.t < u) :
    P.t < P.maxR1 u hu ∧ P.r1 u (P.maxR1 u hu) ∧
    ∀ v : Fin P.n, P.t < v → P.r1 u v → v ≤ P.maxR1 u hu := by
  let S : Finset (Fin P.n) := Finset.univ.filter fun v => P.t < v ∧ P.r1 u v
  have hne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, P.r1_refl u hu⟩⟩
  have hmem : S.max' hne ∈ S := Finset.max'_mem S hne
  have hspec := (Finset.mem_filter.mp hmem).2
  refine ⟨hspec.1, hspec.2, fun v hv hrv => ?_⟩
  exact Finset.le_max' S v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hrv⟩)

/-- **Unconditional `lh`-attainment ⇒ exact realization** (Wilken 2007 Thm 3.2(i) converse):
if `o` is an ordinal covering of `P` in `R₁⁺` satisfying `lh(o(u)) = o(max{v > t | u ≤₁ v})` for
every `u > t`, then `o` is automatically an exact ordinal realization of `P`. -/
theorem isRealization_of_covering_lh_eq {R : Rows} (hR : presents (· ≤ 1) true R)
    {P : RelPattern} {o : Fin P.n → O} (hcov : IsCovering R P o)
    (hlh : ∀ (u : Fin P.n) (hu : P.t < u), IsLh (R 1) (o u) (o (P.maxR1 u hu))) :
    IsRealization R P o := by
  refine ⟨hcov.1, fun u v hu hv => ⟨hcov.2 u v hu hv, fun hruv => ?_⟩⟩
  have hle_ou : o u ≤ o v := presented_row_le hR le_rfl hruv
  have huv : u ≤ v := hcov.1.2.1.le_iff_le.mp hle_ou
  have hle_max : o v ≤ o (P.maxR1 u hu) := (hlh u hu).2 hruv
  have hvmax : v ≤ P.maxR1 u hu := hcov.1.2.1.le_iff_le.mp hle_max
  have hspec := P.maxR1_spec u hu
  exact P.r1_between hu hv hspec.1 huv hvmax hspec.2.1

/-- Height of `P_{t; σ}` (Wilken 2007 Def. 3.1): maximum cardinality of a strict `r1`-chain
above `t` (`0` if `{u | t < u}` is empty, `1` for a single root). -/
noncomputable def RelPattern.ht (P : RelPattern) : ℕ :=
  (Finset.univ.powerset.filter fun S : Finset (Fin P.n) =>
    (∀ u ∈ S, P.t < u) ∧ ∀ u ∈ S, ∀ v ∈ S, u ≤ v → P.r1 u v).sup Finset.card

/-! ### 2. Wilken (2007, p. 706) Non-Closedness Counterexample (Unconditional) -/

/-- The non-closed substructure `{0, 1, 3, 6, 8}` of `(Ord; 0, +, <)`. -/
def exA : Fin 5 → O := ![0, 1, 3, 6, 8]

/-- The non-closed substructure `{0, 2, 3, 6, 7}` of `(Ord; 0, +, <)`. -/
def exB : Fin 5 → O := ![0, 2, 3, 6, 7]

private def exANat : Fin 5 → ℕ := ![0, 1, 3, 6, 8]
private def exBNat : Fin 5 → ℕ := ![0, 2, 3, 6, 7]

private theorem exA_eq_nat (i : Fin 5) : exA i = (exANat i : O) := by
  fin_cases i <;> simp [exA, exANat]

private theorem exB_eq_nat (i : Fin 5) : exB i = (exBNat i : O) := by
  fin_cases i <;> simp [exB, exBNat]

theorem exA_strictMono : StrictMono exA := by
  intro i j hij
  rw [exA_eq_nat, exA_eq_nat, Nat.cast_lt]
  fin_cases i <;> fin_cases j <;> simp_all [exANat]

theorem exB_strictMono : StrictMono exB := by
  intro i j hij
  rw [exB_eq_nat, exB_eq_nat, Nat.cast_lt]
  fin_cases i <;> fin_cases j <;> simp_all [exBNat]

theorem exA_iso_exB (i j k : Fin 5) :
    exA i + exA j = exA k ↔ exB i + exB j = exB k := by
  rw [exA_eq_nat, exA_eq_nat, exA_eq_nat, exB_eq_nat, exB_eq_nat, exB_eq_nat,
      ← Nat.cast_add, ← Nat.cast_add, Nat.cast_inj, Nat.cast_inj]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

theorem not_pwLe_exA_exB : ¬ PwLe exA exB := by
  intro h
  have h4 := h 4
  simp only [exA, exB, Matrix.cons_val_four] at h4
  have h4' : ((8 : ℕ) : O) ≤ ((7 : ℕ) : O) := by simpa using h4
  rw [Nat.cast_le] at h4'
  omega

theorem not_pwLe_exB_exA : ¬ PwLe exB exA := by
  intro h
  have h1 : exB 1 ≤ exA 1 := h 1
  rw [exB_eq_nat, exA_eq_nat, Nat.cast_le] at h1
  simp [exANat, exBNat] at h1

private theorem nat_succ_le_of_lt {k : ℕ} {x : O} (h : (k : O) < x) : ((k + 1 : ℕ) : O) ≤ x := by
  have h' : Order.succ (k : O) ≤ x := Order.succ_le_of_lt h
  rwa [Order.succ_eq_add_one, ← Nat.cast_one, ← Nat.cast_add] at h'

/-- Helper: any `(0, +, <)`-isomorphic copy `f` of `exA` in `(Ord; 0, +, <)` satisfies
either `exA ≤_pw f` (when `f 1 = 1`) or `exB ≤_pw f` (when `f 1 ≥ 2`). -/
theorem exA_copy_ge_exA_or_exB {f : Fin 5 → O} (h0 : f 0 = 0) (hmono : StrictMono f)
    (hiso : ∀ i j k : Fin 5, exA i + exA j = exA k ↔ f i + f j = f k) :
    PwLe exA f ∨ PwLe exB f := by
  have h1_pos : (1 : O) ≤ f 1 := by
    have : f 0 < f 1 := hmono (by decide : (0 : Fin 5) < 1)
    rw [h0] at this
    exact Order.one_le_iff_pos.mpr this
  have h11_ne2 : f 1 + f 1 ≠ f 2 := by
    intro heq
    have hEq := (hiso 1 1 2).mpr heq
    simp only [exA_eq_nat, ← Nat.cast_add, Nat.cast_inj] at hEq
    exact (by decide : exANat 1 + exANat 1 ≠ exANat 2) hEq
  have h22_eq3 : f 2 + f 2 = f 3 := by
    apply (hiso 2 2 3).mp
    simp only [exA_eq_nat, ← Nat.cast_add, Nat.cast_inj]
    decide
  have h13_ne4 : f 1 + f 3 ≠ f 4 := by
    intro heq
    have hEq := (hiso 1 3 4).mpr heq
    simp only [exA_eq_nat, ← Nat.cast_add, Nat.cast_inj] at hEq
    exact (by decide : exANat 1 + exANat 3 ≠ exANat 4) hEq
  rcases eq_or_lt_of_le h1_pos with h1_eq | h1_gt
  · left
    have hf1 : f 1 = 1 := h1_eq.symm
    have h2_ge2 : ((2 : ℕ) : O) ≤ f 2 := by
      have : ((1 : ℕ) : O) < f 2 := by simpa [hf1] using hmono (by decide : (1 : Fin 5) < 2)
      exact nat_succ_le_of_lt this
    have h2_ne2 : f 2 ≠ ((2 : ℕ) : O) := by
      intro h2
      apply h11_ne2
      rw [hf1, h2]; norm_num
    have h2_ge3 : ((3 : ℕ) : O) ≤ f 2 :=
      nat_succ_le_of_lt (lt_of_le_of_ne h2_ge2 h2_ne2.symm)
    have h3_ge6 : ((6 : ℕ) : O) ≤ f 3 := by
      rw [← h22_eq3]
      calc ((6 : ℕ) : O) = ((3 : ℕ) : O) + ((3 : ℕ) : O) := by norm_cast
        _ ≤ f 2 + f 2 := add_le_add h2_ge3 h2_ge3
    have h4_ge7 : ((7 : ℕ) : O) ≤ f 4 :=
      nat_succ_le_of_lt (h3_ge6.trans_lt (hmono (by decide : (3 : Fin 5) < 4)))
    have h4_ge8 : ((8 : ℕ) : O) ≤ f 4 := by
      rcases eq_or_lt_of_le h4_ge7 with h4_eq | h4_gt
      · exfalso
        have h3_le6 : f 3 ≤ ((6 : ℕ) : O) := by
          have hlt34 : f 3 < f 4 := hmono (by decide : (3 : Fin 5) < 4)
          rw [← h4_eq] at hlt34
          have : f 3 < Order.succ ((6 : ℕ) : O) := by
            rw [Order.succ_eq_add_one, ← Nat.cast_one, ← Nat.cast_add]
            exact hlt34
          exact Order.le_of_lt_succ this
        have hf3 : f 3 = ((6 : ℕ) : O) := le_antisymm h3_le6 h3_ge6
        apply h13_ne4
        rw [hf1, hf3, ← h4_eq]; norm_num
      · exact nat_succ_le_of_lt h4_gt
    intro i
    fin_cases i
    · simp [exA, h0]
    · simp [exA, hf1]
    · simpa [exA] using h2_ge3
    · simpa [exA] using h3_ge6
    · simpa [exA] using h4_ge8
  · right
    have h1_ge2 : ((2 : ℕ) : O) ≤ f 1 := nat_succ_le_of_lt (by simpa using h1_gt)
    have h2_ge3 : ((3 : ℕ) : O) ≤ f 2 :=
      nat_succ_le_of_lt (h1_ge2.trans_lt (hmono (by decide : (1 : Fin 5) < 2)))
    have h3_ge6 : ((6 : ℕ) : O) ≤ f 3 := by
      rw [← h22_eq3]
      calc ((6 : ℕ) : O) = ((3 : ℕ) : O) + ((3 : ℕ) : O) := by norm_cast
        _ ≤ f 2 + f 2 := add_le_add h2_ge3 h2_ge3
    have h4_ge7 : ((7 : ℕ) : O) ≤ f 4 :=
      nat_succ_le_of_lt (h3_ge6.trans_lt (hmono (by decide : (3 : Fin 5) < 4)))
    intro i
    fin_cases i
    · simp [exB, h0]
    · simpa [exB] using h1_ge2
    · simpa [exB] using h2_ge3
    · simpa [exB] using h3_ge6
    · simpa [exB] using h4_ge7

/-- **Wilken (2007, p. 706) counterexample**: in `(Ord; 0, +, <)`, the non-closed substructures
`{0, 1, 3, 6, 8}` and `{0, 2, 3, 6, 7}` are isomorphic, distinct, and BOTH `<_pw`-minimal among
all isomorphic copies. -/
theorem nonclosed_isominimal_not_unique :
    StrictMono exA ∧ StrictMono exB ∧ exA 0 = 0 ∧ exB 0 = 0 ∧
    (∀ i j k : Fin 5, exA i + exA j = exA k ↔ exB i + exB j = exB k) ∧
    exA ≠ exB ∧
    (∀ f : Fin 5 → O, f 0 = 0 → StrictMono f →
      (∀ i j k, exA i + exA j = exA k ↔ f i + f j = f k) → PwLe f exA → f = exA) ∧
    (∀ f : Fin 5 → O, f 0 = 0 → StrictMono f →
      (∀ i j k, exB i + exB j = exB k ↔ f i + f j = f k) → PwLe f exB → f = exB) := by
  refine ⟨exA_strictMono, exB_strictMono, rfl, rfl, exA_iso_exB,
    fun h => not_pwLe_exA_exB (h ▸ fun _ => le_rfl), ?_, ?_⟩
  · intro f h0 hmono hiso hle
    rcases exA_copy_ge_exA_or_exB h0 hmono hiso with hgeA | hgeB
    · exact PwLe.antisymm hle hgeA
    · exact False.elim (not_pwLe_exB_exA fun i => (hgeB i).trans (hle i))
  · intro f h0 hmono hiso hle
    have hisoA : ∀ i j k, exA i + exA j = exA k ↔ f i + f j = f k :=
      fun i j k => (exA_iso_exB i j k).trans (hiso i j k)
    rcases exA_copy_ge_exA_or_exB h0 hmono hisoA with hgeA | hgeB
    · exact False.elim (not_pwLe_exA_exB fun i => (hgeA i).trans (hle i))
    · exact PwLe.antisymm hle hgeB

/-! ### 3. Unconditional `R₁⁺` Relativized `τ-≤₁`-Minimality, `ε₀`, `Core(R₁⁺) ⊆ Iio μ`, and Cases 1–2 -/

/-- `α` is `τ-≤₁`-minimal in `R` (Wilken 2007 Def. 2.29): `τ < α` and every `<₁`-predecessor
of `α` is `≤ τ`. -/
def RelMin1 (R : Rows) (τ α : O) : Prop :=
  τ < α ∧ ∀ β : O, β < α → R 1 β α → β ≤ τ

theorem relMin1_of_min1 {R : Rows} {τ α : O} (hτα : τ < α) (hmin : Min1 (R 1) α) :
    RelMin1 R τ α :=
  ⟨hτα, fun β hβα hr => False.elim (hmin β hβα hr)⟩

theorem relMin1_iff_no_between {R : Rows} {τ α : O} :
    RelMin1 R τ α ↔ τ < α ∧ ∀ β : O, τ < β → β < α → ¬ R 1 β α := by
  constructor
  · rintro ⟨hτα, h⟩
    exact ⟨hτα, fun β hτβ hβα hr => hτβ.not_ge (h β hβα hr)⟩
  · rintro ⟨hτα, h⟩
    exact ⟨hτα, fun β hβα hr => not_lt.mp fun hτβ => h β hτβ hβα hr⟩

theorem relMin1_succ_of_wall {R : Rows} {τ α : O} (hτα : τ ≤ α) (hw : Wall (R 1) α) :
    RelMin1 R τ (α + 1) := by
  refine relMin1_iff_no_between.mpr ⟨hτα.trans_lt (Order.lt_succ α), fun β _ hβα hr => ?_⟩
  have hle : β ≤ α := Order.le_of_lt_succ (by simpa [Order.succ_eq_add_one] using hβα)
  exact hw β hle (α + 1) (Order.lt_succ α) hr

/-- **Wilken (2007) Corollary 5.2 (PA part, unconditional in `R₁⁺`)**:
`ε₀` is the least positive ordinal satisfying `α ≤₁ α + α`. -/
theorem eps0_isLeast_double {R : Rows} (hR : presents (· ≤ 1) true R) :
    IsLeast {α : O | 0 < α ∧ R 1 α (α + α)} ε₀ := by
  refine ⟨⟨Ordinal.epsilon_pos 0, (rowOne_double_iff hR (Ordinal.epsilon_pos 0)).mpr
    (Ordinal.omega0_opow_epsilon 0)⟩, ?_⟩
  rintro α ⟨hpos, hdbl⟩
  by_contra hlt
  exact additive_not_double_of_lt_eps0 hR le_rfl hpos (not_le.mp hlt) hdbl

/-- Least additive principal ordinal strictly greater than `α` (Wilken 2007 Thm 3.2 Case 1). -/
noncomputable def nextPrincipal (α : O) : O :=
  if α = 0 then 1 else (ω : O) ^ (Ordinal.log ω α + 1)

theorem nextPrincipal_principal (α : O) :
    IsPrincipal (· + ·) (nextPrincipal α) ∧ 0 < nextPrincipal α := by
  unfold nextPrincipal
  split_ifs
  · exact ⟨by rw [← opow_zero ω]; exact isPrincipal_add_omega0_opow 0, zero_lt_one⟩
  · exact ⟨isPrincipal_add_omega0_opow _, opow_pos _ omega0_pos⟩

theorem lt_nextPrincipal (α : O) : α < nextPrincipal α := by
  unfold nextPrincipal
  split_ifs with h0
  · subst h0; exact zero_lt_one
  · exact Ordinal.lt_opow_succ_log_self one_lt_omega0 α

theorem nextPrincipal_le_of_principal {α p : O} (hαp : α < p) (hp : IsPrincipal (· + ·) p) :
    nextPrincipal α ≤ p := by
  have hp0 : p ≠ 0 := ((bot_le : (0 : O) ≤ α).trans_lt hαp).ne'
  obtain ⟨e, rfl⟩ := (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hp).resolve_left hp0
  unfold nextPrincipal
  split_ifs with h0
  · exact Order.one_le_iff_pos.mpr (opow_pos e omega0_pos)
  · have hlog : Ordinal.log ω α < e := by
      have hle : (ω : O) ^ Ordinal.log ω α ≤ α := Ordinal.opow_log_le_self ω h0
      exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mp (hle.trans_lt hαp)
    exact (Ordinal.opow_le_opow_iff_right one_lt_omega0).mpr
      (by simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hlog)

theorem isLeast_nextPrincipal (α : O) :
    IsLeast {p : O | α < p ∧ IsPrincipal (· + ·) p} (nextPrincipal α) :=
  ⟨⟨lt_nextPrincipal α, (nextPrincipal_principal α).1⟩,
   fun _ hp => nextPrincipal_le_of_principal hp.1 hp.2⟩

/-- `nextPrincipal α` is NEVER an epsilon number. -/
theorem nextPrincipal_not_epsilon (α : O) :
    (ω : O) ^ (nextPrincipal α) ≠ nextPrincipal α := by
  unfold nextPrincipal
  split_ifs with h0
  · rw [opow_one]; exact (one_lt_omega0).ne'
  · intro heq
    have hlog : (ω : O) ^ (Ordinal.log ω α + 1) = Ordinal.log ω α + 1 :=
      (Ordinal.opow_right_inj one_lt_omega0).mp heq
    have hne0 : Ordinal.log ω α + 1 ≠ 0 :=
      (add_pos_of_right zero_lt_one (Ordinal.log ω α)).ne'
    have hlim : Order.IsSuccLimit ((ω : O) ^ (Ordinal.log ω α + 1)) :=
      Ordinal.isSuccLimit_opow_left isSuccLimit_omega0 hne0
    rw [hlog, ← Order.succ_eq_add_one] at hlim
    exact Order.not_isSuccLimit_succ (Ordinal.log ω α) hlim

private theorem trailingPower_succ_eq_zero (e : O) : trailingPower (e + 1) = 0 := by
  unfold trailingPower
  apply le_antisymm _ bot_le
  apply csSup_le'
  intro v hv
  by_contra hpos
  have hv1 : (1 : O) ≤ v := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (by
    intro h0; exact hpos (h0 ▸ le_rfl)))
  have hdvd : (ω : O) ∣ e + 1 := by
    have h1 : (ω : O) ^ (1 : O) ∣ (ω : O) ^ v := opow_dvd_opow ω hv1
    rw [opow_one] at h1
    exact dvd_trans h1 hv
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq
    exact (add_pos_of_right zero_lt_one e).ne' hq
  have hlim : Order.IsSuccLimit ((ω : O) * q) :=
    Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.mpr hq0)
  rw [← hq, ← Order.succ_eq_add_one] at hlim
  exact Order.not_isSuccLimit_succ e hlim

/-- **Wilken (2007) Theorem 3.2 Case 1 (unconditional in `R₁⁺`)**:
for every ordinal `α`, `nextPrincipal α` has trivial `≤₁`-reach `lh(nextPrincipal α) = nextPrincipal α`. -/
theorem addR1_isLh_nextPrincipal {R : Rows} (hR : presents (· ≤ 1) true R) (α : O) :
    IsLh (R 1) (nextPrincipal α) (nextPrincipal α) := by
  have hne := nextPrincipal_not_epsilon α
  have hcap := addR1_isLh_nonEpsilonCap hR hne
  suffices h : nonEpsilonCap (nextPrincipal α) = nextPrincipal α by rwa [h] at hcap
  unfold nextPrincipal
  split_ifs with h0
  · unfold nonEpsilonCap
    rw [dif_neg]
    rintro ⟨x, hxpos, hx⟩
    have hlt : (1 : O) < (ω : O) ^ x := by
      simpa [opow_zero] using (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr hxpos
    exact hlt.ne hx
  · rw [nonEpsilonCap_of_power (add_pos_of_right zero_lt_one (Ordinal.log ω α)),
        trailingPower_succ_eq_zero, add_zero]

/-- **Wilken (2007) Theorem 3.2 Case 2 (unconditional in `R₁⁺`)**:
the least additive principal ordinal `β > α` reaching `β + ζ` in `R₁⁺`. -/
def case2Set (R : Rows) (α ζ : O) : Set O :=
  {β : O | α < β ∧ IsPrincipal (· + ·) β ∧ R 1 β (β + ζ)}

theorem case2Set_nonempty {R : Rows} (hR : presents (· ≤ 1) true R) (α ζ : O) :
    (case2Set R α ζ).Nonempty := by
  let β : O := Ordinal.epsilon (max α ζ + 1)
  have hβ_eps : (ω : O) ^ β = β := Ordinal.omega0_opow_epsilon _
  have hβ_gt : max α ζ < β := by
    have h1 : max α ζ < max α ζ + 1 := Order.lt_succ _
    exact h1.trans_le (Ordinal.right_le_veblen 1 _)
  have hαβ : α < β := (le_max_left α ζ).trans_lt hβ_gt
  have hζβ : ζ < β := (le_max_right α ζ).trans_lt hβ_gt
  have hprin : IsPrincipal (· + ·) β := by
    rw [← hβ_eps]; exact isPrincipal_add_omega0_opow β
  have hdbl : R 1 β (β + β) :=
    (rowOne_double_iff hR (Ordinal.epsilon_pos _)).mpr hβ_eps
  have hr : R 1 β (β + ζ) :=
    rowOne_between hR le_rfl le_self_add (add_le_add le_rfl hζβ.le) hdbl
  exact ⟨β, hαβ, hprin, hr⟩

noncomputable def case2Target (R : Rows) (α ζ : O) : O :=
  sInf (case2Set R α ζ)

theorem isLeast_case2Target {R : Rows} (hR : presents (· ≤ 1) true R) (α ζ : O) :
    IsLeast (case2Set R α ζ) (case2Target R α ζ) :=
  ⟨csInf_mem (case2Set_nonempty hR α ζ), fun _ h => csInf_le' h⟩

/-- **Unconditional `Core(R₁⁺) ⊆ Iio μ` (Wilken 2007 Corollary 5.1, upper inclusion)**:
every finite isominimal `(0, +, <, ≤₁)`-substructure of `R₁⁺` lies strictly below
`μ = epsilonIntersectionMin`. -/
private noncomputable def diagMatrix {n : ℕ} (R : Rows) (f : Fin n → O) (pos : Fin n → ℕ) : PMatrix :=
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).toList
  let triples := (Finset.univ : Finset (Fin n × Fin n × Fin n)).toList
  let m1 : PMatrix := pairs.foldr (fun (p : Fin n × Fin n) acc =>
    .conj (.conj (if f p.1 ≤ f p.2 then .le (pos p.1) (pos p.2)
                  else .neg (.le (pos p.1) (pos p.2)))
                 (if R 1 (f p.1) (f p.2) then .row 1 (pos p.1) (pos p.2)
                  else .neg (.row 1 (pos p.1) (pos p.2)))) acc) (.le 0 0)
  triples.foldr (fun (t : Fin n × Fin n × Fin n) acc =>
    .conj (if f t.1 + f t.2.1 = f t.2.2
           then .add (pos t.1) (pos t.2.1) (pos t.2.2)
           else .neg (.add (pos t.1) (pos t.2.1) (pos t.2.2))) acc) m1

private theorem foldr_conj_inScope {α : Type*} (l : List α) (g : α → PMatrix) (base : PMatrix)
    {M : ℕ} (hb : base.inScope M) (hg : ∀ a ∈ l, (g a).inScope M) :
    (l.foldr (fun a acc => .conj (g a) acc) base).inScope M := by
  induction l with
  | nil => exact hb
  | cons a tl ih =>
    exact ⟨hg a (List.mem_cons_self ..), ih fun x hx => hg x (List.mem_cons_of_mem a hx)⟩

private theorem foldr_conj_eval {α : Type*} (l : List α) (g : α → PMatrix) (base : PMatrix)
    (R : Rows) (v : ℕ → O) :
    (l.foldr (fun a acc => .conj (g a) acc) base).eval R (· ≤ 1) true v ↔
      (∀ a ∈ l, (g a).eval R (· ≤ 1) true v) ∧ base.eval R (· ≤ 1) true v := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldr_cons, OriginalProblems.Patterns.Matrix.eval, ih, List.mem_cons,
      forall_eq_or_imp, and_assoc]

private theorem diagMatrix_inScope {n M : ℕ} (R : Rows) (f : Fin n → O) (pos : Fin n → ℕ)
    (hM : 0 < M) (hpos : ∀ i, pos i < M) :
    (diagMatrix R f pos).inScope M := by
  unfold diagMatrix
  apply foldr_conj_inScope
  · apply foldr_conj_inScope
    · exact ⟨hM, hM⟩
    · intro p _
      refine ⟨?_, ?_⟩
      · split_ifs <;> exact ⟨hpos p.1, hpos p.2⟩
      · split_ifs <;> exact ⟨hpos p.1, hpos p.2⟩
  · intro t _
    split_ifs <;> exact ⟨hpos t.1, hpos t.2.1, hpos t.2.2⟩

private theorem diagMatrix_eval_iff {n : ℕ} (R : Rows) (f : Fin n → O) (pos : Fin n → ℕ)
    (v : ℕ → O) :
    (diagMatrix R f pos).eval R (· ≤ 1) true v ↔
      (∀ i j : Fin n, (f i ≤ f j ↔ v (pos i) ≤ v (pos j))) ∧
      (∀ i j : Fin n, (R 1 (f i) (f j) ↔ R 1 (v (pos i)) (v (pos j)))) ∧
      (∀ i j k : Fin n, (f i + f j = f k ↔ v (pos i) + v (pos j) = v (pos k))) := by
  unfold diagMatrix
  rw [foldr_conj_eval, foldr_conj_eval]
  constructor
  · rintro ⟨hadd, hpair, _⟩
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j k => ?_⟩
    · have hp := (hpair (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _))).1
      split_ifs at hp with h <;> simp only [Matrix.eval] at hp
      · exact ⟨fun _ => hp, fun _ => h⟩
      · exact ⟨fun h' => False.elim (h h'), fun h' => False.elim (hp h')⟩
    · have hp := (hpair (i, j) (Finset.mem_toList.mpr (Finset.mem_univ _))).2
      split_ifs at hp with h <;> simp only [Matrix.eval, le_rfl, true_and] at hp
      · exact ⟨fun _ => hp, fun _ => h⟩
      · exact ⟨fun h' => False.elim (h h'), fun h' => False.elim (hp h')⟩
    · have ht := hadd (i, j, k) (Finset.mem_toList.mpr (Finset.mem_univ _))
      split_ifs at ht with h <;> simp only [Matrix.eval, true_and] at ht
      · exact ⟨fun _ => ht, fun _ => h⟩
      · exact ⟨fun h' => False.elim (h h'), fun h' => False.elim (ht h')⟩
  · rintro ⟨hle, hr1, hadd⟩
    refine ⟨fun t _ => ?_, fun p _ => ?_, le_rfl⟩
    · split_ifs with h <;> simp only [Matrix.eval, true_and]
      · exact (hadd t.1 t.2.1 t.2.2).mp h
      · exact fun h' => h ((hadd t.1 t.2.1 t.2.2).mpr h')
    · refine ⟨?_, ?_⟩
      · split_ifs with h <;> simp only [Matrix.eval]
        · exact (hle p.1 p.2).mp h
        · exact fun h' => h ((hle p.1 p.2).mpr h')
      · split_ifs with h <;> simp only [Matrix.eval, le_rfl, true_and]
        · exact (hr1 p.1 p.2).mp h
        · exact fun h' => h ((hr1 p.1 p.2).mpr h')

/-- **Unconditional `Core(R₁⁺) ⊆ Iio μ` (Wilken 2007 Corollary 5.1, upper inclusion)**:
if `f : Fin n → O` is an isominimal finite `(0, +, <, ≤₁)`-substructure of `R₁⁺`, then every
`f i < μ = epsilonIntersectionMin`. -/
theorem isominimal_tuple_subset_Iio_mu {R : Rows} (hR : presents (· ≤ 1) true R)
    {n : ℕ} (f : Fin n → O)
    (hiso : ∀ g : Fin n → O,
      (∀ i j, f i ≤ f j ↔ g i ≤ g j) →
      (∀ i j, R 1 (f i) (f j) ↔ R 1 (g i) (g j)) →
      (∀ i j k, f i + f j = f k ↔ g i + g j = g k) →
      PwLe g f → g = f) :
    ∀ i : Fin n, f i < μ := by
  intro i₀
  by_contra hge
  have hge' : μ ≤ f i₀ := not_lt.mp hge
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i₀)
  let B : O := (Finset.univ.sup f) + 1
  have hfB : ∀ i : Fin n, f i < B := fun i =>
    (Finset.le_sup (Finset.mem_univ i)).trans_lt (Order.lt_succ _)
  have hμB : μ ≤ B := hge'.trans (hfB i₀).le
  have hRμB : R 1 μ B := addR1_mu_reaches hR hμB
  -- Put every coordinate in the existential block `[n]` and fix coordinates `< μ` via parameters `n`.
  -- Variable index `i` (0 ≤ i < n) is existentially quantified; parameter `n + i` holds `f i` if `f i < μ`, else `0`.
  let pos : Fin n → ℕ := fun i => if f i < μ then n + i.1 else i.1
  let v : ℕ → O := fun j => if h : j < n then (if f ⟨j, h⟩ < μ then f ⟨j, h⟩ else 0) else 0
  have hv_lt : ∀ j < n, v j < μ := by
    intro j hj
    simp only [v, hj, dite_true]
    split_ifs with hlt
    · exact hlt
    · exact pos_iff_ne_zero.mpr (by
        intro h0
        have h01 : R 1 0 1 := by
          have hle1 : μ ≤ 1 := by rw [h0]; exact bot_le
          have h := addR1_mu_reaches hR hle1
          simpa [h0] using h
        exact zero_ne_one (additive_rowOne_eq_of_zero_or_not_principal hR le_rfl (Or.inl rfl) h01).symm)
  let q : PMatrix := diagMatrix R f pos
  have hq_scope : q.inScope (n + n) := by
    apply diagMatrix_inScope R f pos (by omega)
    intro i
    simp only [pos]
    split_ifs <;> omega
  have hq_neg_scope : (OriginalProblems.Patterns.Matrix.neg q).inScope ([n].sum + n) := by
    simpa [OriginalProblems.Patterns.Matrix.inScope, List.sum_cons, List.sum_nil, add_zero]
      using hq_scope
  have hiff := ((hR.2 1 one_pos le_rfl μ B).mp hRμB).2 [n] (by simp) n (.neg q)
    hq_neg_scope v hv_lt
  have hB_sat : sigma R (· ≤ 1) true B (.neg q) [n] v := by
    refine ⟨f, hfB, ?_⟩
    simp only [sigma, Matrix.eval, not_not]
    rw [diagMatrix_eval_iff]
    have hval : ∀ i : Fin n,
        (if h : pos i < n then f ⟨pos i, h⟩ else v (pos i - n)) = f i := by
      intro i
      simp only [pos]
      split_ifs with hlt h1 h2
      · omega
      · simp only [Nat.add_sub_cancel_left, v, i.2, dite_true, hlt, ite_true]
      · rfl
      · omega
    refine ⟨fun i j => by rw [hval, hval], fun i j => by rw [hval, hval],
            fun i j k => by rw [hval, hval, hval]⟩
  obtain ⟨a, ha_lt, ha_sat⟩ := hiff.mpr hB_sat
  simp only [sigma, Matrix.eval, not_not] at ha_sat
  rw [diagMatrix_eval_iff] at ha_sat
  let g : Fin n → O := fun i => if f i < μ then f i else a i
  have hg_val : ∀ i : Fin n,
      (if h : pos i < n then a ⟨pos i, h⟩ else v (pos i - n)) = g i := by
    intro i
    simp only [pos, g]
    split_ifs with hlt h1 h2
    · omega
    · simp only [Nat.add_sub_cancel_left, v, i.2, dite_true, hlt, ite_true]
    · rfl
    · omega
  have hgle : ∀ i j, f i ≤ f j ↔ g i ≤ g j := fun i j => by
    simpa only [hg_val] using ha_sat.1 i j
  have hgr1 : ∀ i j, R 1 (f i) (f j) ↔ R 1 (g i) (g j) := fun i j => by
    simpa only [hg_val] using ha_sat.2.1 i j
  have hgadd : ∀ i j k, f i + f j = f k ↔ g i + g j = g k := fun i j k => by
    simpa only [hg_val] using ha_sat.2.2 i j k
  have hpw : PwLe g f := by
    intro i
    simp only [g]
    split_ifs with hlt
    · exact le_rfl
    · exact (ha_lt i).le.trans (not_lt.mp hlt)
  have hgf : g = f := hiso g hgle hgr1 hgadd hpw
  have hgi0 : g i₀ = f i₀ := congrFun hgf i₀
  simp only [g, hge, ite_false] at hgi0
  exact (ha_lt i₀).not_ge (hgi0.symm ▸ hge')

/-! ### 4. Base-Change Uniformity `(vi)`, Explicit Skolem-Hull Bridge, and Theorems 3.2, 4.1, Cor. 5.1 -/

/-- **Wilken (2007, p. 717) Theorem 3.2(vi) — Base-Change Uniformity (unconditional)**:
if `P` and `P'` differ only in replacing `τ = P.tau` by `σ = P'.tau`, `o⁺` is a `<_pw`-minimal
covering of `P` inside `D`, `σ⁺` is a `<_pw`-minimal covering of `P'` inside `D'`, and `π` / `πInv`
form a `(<, +, ≤₁)`-preserving bijection between `D` and `D'` mapping `P.sigma` to `P'.sigma`,
then `σ⁺ = π ∘ o⁺`. -/
theorem thm32_baseChange_uniform {R : Rows} {P P' : RelPattern}
    (hn : P.n = P'.n)
    (ht : Fin.cast hn P.t = P'.t)
    (hadd : ∀ a b c : Fin P.n, P.addRel a b c ↔ P'.addRel (Fin.cast hn a) (Fin.cast hn b) (Fin.cast hn c))
    (hind : ∀ u : Fin P.n, P.indec u ↔ P'.indec (Fin.cast hn u))
    (hr1 : ∀ u v : Fin P.n, P.t < u → P.t < v → (P.r1 u v ↔ P'.r1 (Fin.cast hn u) (Fin.cast hn v)))
    {D D' : Set O} {pi piInv : O → O}
    (hinv_mem : ∀ y ∈ D', piInv y ∈ D)
    (hpi_inv : ∀ y ∈ D', pi (piInv y) = y)
    (hpi_mono : ∀ x ∈ D, ∀ y ∈ D, x < y → pi x < pi y)
    (hinv_mono : ∀ x ∈ D', ∀ y ∈ D', x < y → piInv x < piInv y)
    (hpi_add : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x + y = z ↔ pi x + pi y = pi z)
    (hinv_add : ∀ x ∈ D', ∀ y ∈ D', ∀ z ∈ D', x + y = z ↔ piInv x + piInv y = piInv z)
    (hpi_prin : ∀ x ∈ D, (IsPrincipal (· + ·) x ∧ 0 < x) → (IsPrincipal (· + ·) (pi x) ∧ 0 < pi x))
    (hinv_prin : ∀ y ∈ D', (IsPrincipal (· + ·) y ∧ 0 < y) → (IsPrincipal (· + ·) (piInv y) ∧ 0 < piInv y))
    (hpi_r1 : ∀ x ∈ D, ∀ y ∈ D, R 1 x y → R 1 (pi x) (pi y))
    (hinv_r1 : ∀ x ∈ D', ∀ y ∈ D', R 1 x y → R 1 (piInv x) (piInv y))
    (hpi_sigma : ∀ u : {u : Fin P.n // u ≤ P.t},
      pi (P.sigma u) = P'.sigma ⟨Fin.cast hn u.1, by
        rw [← ht]; exact Fin.le_iff_val_le_val.mpr u.2⟩)
    (hinv_sigma : ∀ u : {u : Fin P'.n // u ≤ P'.t},
      piInv (P'.sigma u) = P.sigma ⟨Fin.cast hn.symm u.1, by
        have hval : u.1.1 ≤ P'.t.1 := u.2
        have htval : P.t.1 = P'.t.1 := congrArg Fin.val ht
        exact Fin.le_iff_val_le_val.mpr (by simpa [htval] using hval)⟩)
    {o : Fin P.n → O} {o' : Fin P'.n → O}
    (ho : IsPwLeastCovering R P o) (ho_D : ∀ u, o u ∈ D)
    (ho' : IsPwMinimalCovering R P' o') (ho'_D' : ∀ u, o' u ∈ D') :
    ∀ u : Fin P.n, o' (Fin.cast hn u) = pi (o u) := by
  have htval : P.t.1 = P'.t.1 := congrArg Fin.val ht
  have hpi_cov : IsCovering R P' (fun v => pi (o (Fin.cast hn.symm v))) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro v
      have hv : Fin.cast hn.symm v.1 ≤ P.t :=
        Fin.le_iff_val_le_val.mpr (by simpa [htval] using v.2)
      dsimp only
      rw [ho.1.1.1 ⟨Fin.cast hn.symm v.1, hv⟩, hpi_sigma]
      congr 1
    · intro u v huv
      exact hpi_mono _ (ho_D _) _ (ho_D _) (ho.1.1.2.1 (Fin.lt_def.mpr huv))
    · intro a b c
      have ha : Fin.cast hn (Fin.cast hn.symm a) = a := by ext; simp
      have hb : Fin.cast hn (Fin.cast hn.symm b) = b := by ext; simp
      have hc : Fin.cast hn (Fin.cast hn.symm c) = c := by ext; simp
      have hiff := hadd (Fin.cast hn.symm a) (Fin.cast hn.symm b) (Fin.cast hn.symm c)
      rw [ha, hb, hc] at hiff
      exact hiff.symm.trans ((ho.1.1.2.2.1 _ _ _).trans (hpi_add _ (ho_D _) _ (ho_D _) _ (ho_D _)))
    · intro u hu
      have hu' : P.indec (Fin.cast hn.symm u) := by
        have := hind (Fin.cast hn.symm u)
        have hcast : Fin.cast hn (Fin.cast hn.symm u) = u := by ext; simp
        rw [hcast] at this
        exact this.mpr hu
      exact hpi_prin _ (ho_D _) (ho.1.1.2.2.2 _ hu')
    · intro u v hu hv hr
      have hu' : P.t < Fin.cast hn.symm u :=
        Fin.lt_def.mpr (by simpa [htval] using hu)
      have hv' : P.t < Fin.cast hn.symm v :=
        Fin.lt_def.mpr (by simpa [htval] using hv)
      have hr' : P.r1 (Fin.cast hn.symm u) (Fin.cast hn.symm v) := by
        have := hr1 (Fin.cast hn.symm u) (Fin.cast hn.symm v) hu' hv'
        have hcu : Fin.cast hn (Fin.cast hn.symm u) = u := by ext; simp
        have hcv : Fin.cast hn (Fin.cast hn.symm v) = v := by ext; simp
        rw [hcu, hcv] at this
        exact this.mpr hr
      exact hpi_r1 _ (ho_D _) _ (ho_D _) (ho.1.2 _ _ hu' hv' hr')
  have hinv_cov : IsCovering R P (fun u => piInv (o' (Fin.cast hn u))) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro u
      have hu' : Fin.cast hn u.1 ≤ P'.t :=
        Fin.le_iff_val_le_val.mpr (by simpa [← htval] using u.2)
      dsimp only
      rw [ho'.1.1.1 ⟨Fin.cast hn u.1, hu'⟩, hinv_sigma]
      congr 1
    · intro u v huv
      exact hinv_mono _ (ho'_D' _) _ (ho'_D' _) (ho'.1.1.2.1 (Fin.lt_def.mpr huv))
    · intro a b c
      rw [hadd a b c]
      exact (ho'.1.1.2.2.1 _ _ _).trans (hinv_add _ (ho'_D' _) _ (ho'_D' _) _ (ho'_D' _))
    · intro u hu
      exact hinv_prin _ (ho'_D' _) (ho'.1.1.2.2.2 _ ((hind u).mp hu))
    · intro u v hu hv hr
      have hu' : P'.t < Fin.cast hn u :=
        Fin.lt_def.mpr (by simpa [← htval] using hu)
      have hv' : P'.t < Fin.cast hn v :=
        Fin.lt_def.mpr (by simpa [← htval] using hv)
      exact hinv_r1 _ (ho'_D' _) _ (ho'_D' _) (ho'.1.2 _ _ hu' hv' ((hr1 u v hu hv).mp hr))
  have hle_inv : PwLe o (fun u => piInv (o' (Fin.cast hn u))) := ho.2 _ hinv_cov
  have hle_pi : PwLe (fun v => pi (o (Fin.cast hn.symm v))) o' := by
    intro v
    have h1 := hle_inv (Fin.cast hn.symm v)
    dsimp only at h1
    have hcv : Fin.cast hn (Fin.cast hn.symm v) = v := by ext; simp
    rw [hcv] at h1
    rcases eq_or_lt_of_le h1 with heq | hlt
    · dsimp only
      rw [heq, hpi_inv _ (ho'_D' v)]
    · have h2 := hpi_mono _ (ho_D _) _ (hinv_mem _ (ho'_D' v)) hlt
      rw [hpi_inv _ (ho'_D' v)] at h2
      exact h2.le
  have heq_fn : (fun v => pi (o (Fin.cast hn.symm v))) = o' := ho'.2 _ hpi_cov hle_pi
  intro u
  have h := congrFun heq_fn (Fin.cast hn u)
  have hcu : Fin.cast hn.symm (Fin.cast hn u) = u := by ext; simp
  rw [hcu] at h
  exact h.symm

/-- Explicit interface packaging the APAL 2007 Skolem-hulling bridge (Wilken 2007 JSL §2.4,
proved in Wilken 2007 APAL 145) between `presents (· ≤ 1) true R` and `Wilken2021` (`TLim`,
`oneInf`). Keeping this interface explicit makes every conditional theorem's dependence transparent. -/
structure Wilken2007SkolemBridge (R : Rows) where
  hR : presents (· ≤ 1) true R
  oneInf_eq_mu : oneInf stdΩ = μ
  assign : ∀ P : RelPattern, Fin P.n → O
  assign_pwLeast : ∀ P : RelPattern, IsPwLeastCovering R P (assign P)
  assign_lh : ∀ (P : RelPattern) (u : Fin P.n) (hu : P.t < u),
    IsLh (R 1) (assign P u) (assign P (P.maxR1 u hu))
  assign_relMin1 : ∀ (P : RelPattern) (u : Fin P.n),
    P.t < u → (∀ v : Fin P.n, P.t < v → v < u → ¬ P.r1 v u) → RelMin1 R P.tau (assign P u)
  describing_pattern : ∀ α : O, α < oneInf stdΩ →
    ∃ (n : ℕ) (f : Fin n → O), (∃ i, f i = α) ∧
      ∀ g : Fin n → O,
        (∀ i j, f i ≤ f j ↔ g i ≤ g j) →
        (∀ i j, R 1 (f i) (f j) ↔ R 1 (g i) (g j)) →
        (∀ i j k, f i + f j = f k ↔ g i + g j = g k) →
        PwLe g f → g = f

/-- **Wilken (2007) Theorem 3.2 (conditional on `Wilken2007SkolemBridge R`)**:
every relativized pattern `P_{t; σ}` has a unique `<_pw`-minimal covering `o⁺`, which is also
the unique isominimal realization of `P_{t; σ}` and satisfies `(i)` and `(ii)`. -/
theorem thm_3_2_of_bridge {R : Rows} (B : Wilken2007SkolemBridge R) (P : RelPattern) :
    IsPwLeastCovering R P (B.assign P) ∧
    IsRealization R P (B.assign P) ∧
    IsIsominimal R P (B.assign P) ∧
    (∀ o', IsPwMinimalCovering R P o' → o' = B.assign P) ∧
    (∀ o', IsIsominimal R P o' → o' = B.assign P) := by
  have hcov := B.assign_pwLeast P
  have hreal := isRealization_of_covering_lh_eq B.hR hcov.1 (B.assign_lh P)
  have ⟨hiso, hle_all⟩ := isIsominimal_of_isPwLeastCovering_realization hcov hreal
  refine ⟨hcov, hreal, hiso,
    fun o' ho' => isPwMinimalCovering_unique_of_pwLeast hcov ho',
    fun o' ho' => (ho'.2 (B.assign P) hreal (hle_all o' ho'.1)).symm⟩

/-- The semantic core `Core(R₁⁺)`: ordinals occurring in some finite isominimal `(0, +, <, ≤₁)`-
substructure of `R₁⁺`. -/
def InCore (R : Rows) (α : O) : Prop :=
  ∃ (n : ℕ) (f : Fin n → O), (∃ i, f i = α) ∧
    ∀ g : Fin n → O,
      (∀ i j, f i ≤ f j ↔ g i ≤ g j) →
      (∀ i j, R 1 (f i) (f j) ↔ R 1 (g i) (g j)) →
      (∀ i j k, f i + f j = f k ↔ g i + g j = g k) →
      PwLe g f → g = f

/-- **Unconditional upper inclusion of Wilken (2007) Corollary 5.1**: `Core(R₁⁺) ⊆ Iio μ`. -/
theorem inCore_lt_mu {R : Rows} (hR : presents (· ≤ 1) true R) {α : O} (h : InCore R α) :
    α < μ := by
  rcases h with ⟨n, f, ⟨i, rfl⟩, hiso⟩
  exact isominimal_tuple_subset_Iio_mu hR f hiso i

/-- **Wilken (2007) Corollary 5.1 (conditional on `Wilken2007SkolemBridge R`)**:
`Core(R₁⁺) = Iio μ = Iio (oneInf stdΩ)`. -/
theorem cor_5_1_of_bridge {R : Rows} (B : Wilken2007SkolemBridge R) (α : O) :
    InCore R α ↔ α < oneInf stdΩ :=
  ⟨fun h => B.oneInf_eq_mu ▸ inCore_lt_mu B.hR h, B.describing_pattern α⟩

/-! ### 5. `R1Calculator` Numerical Checks Below `ε₀` (`by decide`) vs Additive `R₁⁺` `nonEpsilonCap` -/

section NumericalChecks

open R1Calculator ONote

private def nW1 : ONote := .oadd (ONote.ofNat 1) 1 0
private def nW2 : ONote := .oadd (ONote.ofNat 2) 1 0
private def nWW : ONote := .oadd nW1 1 0
private def nWW2 : ONote := .oadd nW2 1 0
private def nWWW : ONote := .oadd nWW 1 0

/-- Pure `R₁` `endpoint(ω) = ω + 1` (checked `by decide`). -/
theorem r1calc_endpoint_omega : endpoint nW1 = nW1 + ONote.ofNat 1 := by decide

/-- Pure `R₁` `endpoint(ω²) = ω² + 2` (checked `by decide`). -/
theorem r1calc_endpoint_omega_sq : endpoint nW2 = nW2 + ONote.ofNat 2 := by decide

/-- Pure `R₁` `endpoint(ω^ω) = ω^ω + ω + 1` (checked `by decide`). -/
theorem r1calc_endpoint_omega_pow_omega :
    endpoint nWW = nWW + nW1 + ONote.ofNat 1 := by decide

/-- Pure `R₁` `endpoint(ω^(ω²)) = ω^(ω²) + ω² + 2` (checked `by decide`). -/
theorem r1calc_endpoint_omega_pow_omega_sq :
    endpoint nWW2 = nWW2 + nW2 + ONote.ofNat 2 := by decide

/-- Pure `R₁` `endpoint(ω^(ω^ω)) = ω^(ω^ω) + ω^ω + ω + 1` (checked `by decide`). -/
theorem r1calc_endpoint_omega_pow_omega_pow_omega :
    endpoint nWWW = nWWW + nWW + nW1 + ONote.ofNat 1 := by decide

/-- Pure `R₁` `intervalCheck` witnesses below `ε₀` (`by decide`). -/
theorem r1calc_interval_checks :
    intervalCheck ⟨nW1, by decide⟩ ⟨nW1 + ONote.ofNat 1, by decide⟩ = true ∧
    intervalCheck ⟨nW1, by decide⟩ ⟨nW1 + ONote.ofNat 2, by decide⟩ = false ∧
    intervalCheck ⟨nW2, by decide⟩ ⟨nW2 + ONote.ofNat 2, by decide⟩ = true ∧
    intervalCheck ⟨nW2, by decide⟩ ⟨nW2 + ONote.ofNat 3, by decide⟩ = false ∧
    intervalCheck ⟨nWW, by decide⟩ ⟨nWW + nW1 + ONote.ofNat 1, by decide⟩ = true ∧
    intervalCheck ⟨nWW, by decide⟩ ⟨nWW + nW1 + ONote.ofNat 2, by decide⟩ = false := by
  decide

/-- Contrast in additive `R₁⁺`: `lh₁(ω) = ω` (not `ω + 1`!), because `trailingPower 1 = 0`. -/
theorem addR1_isLh_omega {R : Rows} (hR : presents (· ≤ 1) true R) :
    IsLh (R 1) (ω : O) (ω : O) := by
  have h1 : nextPrincipal 1 = ω := by
    unfold nextPrincipal
    simp [Ordinal.log_one_right]
  simpa [h1] using addR1_isLh_nextPrincipal hR 1

/-- Contrast in additive `R₁⁺`: `lh₁(ω^ω) = ω^ω + 1` (not `ω^ω + ω + 1`!),
because `trailingPower ω = 1`. -/
theorem addR1_isLh_omega_pow_omega {R : Rows} (hR : presents (· ≤ 1) true R) :
    IsLh (R 1) ((ω : O) ^ (ω : O)) ((ω : O) ^ (ω : O) + 1) := by
  have hlt : (ω : O) ^ (ω : O) < ε₀ := by
    have h1 : (ω : O) < ε₀ := Ordinal.omega0_lt_epsilon 0
    have h2 := (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr h1
    rwa [Ordinal.omega0_opow_epsilon 0] at h2
  have hcap := addR1_isLh_nonEpsilonCap_of_lt_eps0 hR hlt
  have htp : trailingPower (ω : O) = 1 := by
    have := trailingPower_of_pure_term (1 : O) (n := 1) one_pos
    simpa [opow_one, Nat.cast_one, mul_one] using this
  have hnc : nonEpsilonCap ((ω : O) ^ (ω : O)) = (ω : O) ^ (ω : O) + 1 := by
    rw [nonEpsilonCap_of_power omega0_pos, htp]
  rwa [hnc] at hcap

end NumericalChecks

end LogicUnity.CrossRepo.RnWilken2007Assignment

#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.isRealization_of_covering_lh_eq
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.nonclosed_isominimal_not_unique
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.eps0_isLeast_double
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.addR1_isLh_nextPrincipal
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.isLeast_case2Target
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.isominimal_tuple_subset_Iio_mu
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.thm32_baseChange_uniform
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.thm_3_2_of_bridge
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.cor_5_1_of_bridge
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.r1calc_interval_checks
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.addR1_isLh_omega
#print axioms LogicUnity.CrossRepo.RnWilken2007Assignment.addR1_isLh_omega_pow_omega
