import LogicUnity.CrossRepo.RnAnFamilyPlacement
import LogicUnity.CrossRepo.RnSharedRootBoundary
import LogicUnity.CrossRepo.RnSharedRootComparison

/-!
# The chain `ε₀·ω^ω < W(2,0) < W(3,0) < … < B(1) < B(2) < … < σ < C(2,0)`

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-SHARED-CALIBRATION-draft.md`.
Checks the part of Gemini's chain
(`processed/2026-12-15-rn-revlex-coverability-unitblocks-and-an-vs-wb-hierarchy.md` §4) that
A-R1045 left unchecked.  Setting: `presents (· ≤ 2) false rows`.

Every link is already a theorem of an existing module; this file only assembles them, with the
codes named as in the existing files (abbreviations `Wv`, `Bv`, `sigma`, `Cv` here):

* `W(k,n)` = `RnSharedRootCode.value k n` (shared-root code, `sharedCode k n`);
* `B(j)` = `RnLimitRowCode.value j` (sibling code, `siblingCode j`);
* `σ` = `RnLimitIterationCode.iterationSup` = `⨆ j, B(j)`;
* `C(k,n)` = `RnCrossBlockCode.value k n` (saturated chain code, `chainCode k n`).

Links: `ε₀·ω^ω < W(2,0)` (`RnAnFamily.sup_lt_shared`); `W` lexicographic in `(k,n)`
(`RnSharedRootComparison.value_lt_iff`); `W(k,n) < B(1)` (`RnSharedRootJump.value_lt_first_sibling`);
`B` strictly increasing (`RnLimitRowCode.value_strictMono`); `B(j) < σ`
(`RnLimitIterationCode.value_lt_iterationSup`); `σ < C(k,n)` for `k ≥ 2`
(`RnLimitIterationCode.iterationSup_lt_chain_value`).  No link of the chain is false.
-/

namespace LogicUnity.CrossRepo.RnSharedCalibration

open Ordinal OriginalProblems.Patterns
open scoped Ordinal

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e

/-- `Wv(k,n)`, Astra's shared-root value. -/
noncomputable abbrev Wv (k n : ℕ) : Ordinal := RnSharedRootCode.value k n

/-- `Bv(j)`, the sibling-code value. -/
noncomputable abbrev Bv (j : ℕ) : Ordinal := RnLimitRowCode.value j

/-- `Cv(k,n)`, the saturated chain-code value. -/
noncomputable abbrev Cv (k n : ℕ) : Ordinal := RnCrossBlockCode.value k n

/-- `sigma = sup_j Bv(j)`. -/
noncomputable abbrev sigma : Ordinal := RnLimitIterationCode.iterationSup

theorem W_succ_lt {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k)
    (n m : ℕ) : Wv k n < Wv (k + 1) m :=
  (RnSharedRootComparison.value_lt_iff hR hk (by omega) n m).2 (Or.inl (Nat.lt_succ_self k))

theorem W_lt_B_one {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k)
    (n : ℕ) : Wv k n < Bv 1 :=
  RnSharedRootJump.value_lt_first_sibling hR hk n

theorem sup_W_le_B_one {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    (⨆ k : ℕ, Wv (k + 1) 0) ≤ Bv 1 :=
  Ordinal.iSup_le fun k => (W_lt_B_one hR (Nat.succ_pos k) 0).le

theorem sigma_eq : sigma = ⨆ j : ℕ, Bv j := rfl

/-- **The chain after `ε₀·ω^ω`** (Gemini §4), every link strict:
`ε₀·ω^ω < Wv(2,0)`, `Wv(k,0) < Wv(k+1,0)` (`k ≥ 1`), every `Wv(k,n) < Bv(1)` (`k ≥ 1`),
`Bv` strictly increasing, every `Bv(j) < sigma = sup Bv`, and `sigma < Cv(k,n)` for `k ≥ 2`. -/
theorem chain {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    eT * ω ^ ω < Wv 2 0 ∧
    (∀ k : ℕ, 0 < k → Wv k 0 < Wv (k + 1) 0) ∧
    (∀ k n : ℕ, 0 < k → Wv k n < Bv 1) ∧
    StrictMono Bv ∧
    (∀ j : ℕ, Bv j < sigma) ∧
    (∀ k n : ℕ, 2 ≤ k → sigma < Cv k n) :=
  ⟨RnAnFamily.sup_lt_shared hR le_rfl 0, fun _ hk => W_succ_lt hR hk 0 0,
    fun _ n hk => W_lt_B_one hR hk n, RnLimitRowCode.value_strictMono hR,
    RnLimitIterationCode.value_lt_iterationSup hR,
    fun _ n hk => RnLimitIterationCode.iterationSup_lt_chain_value hR hk n⟩

/-- The displayed chain `… < Wv(2,0) < Wv(3,0) < … < Bv(1) < Bv(2) < … < sigma < Cv(2,0)`, link by link
at the indices Gemini writes. -/
theorem chain_displayed {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    eT * ω ^ ω < Wv 2 0 ∧ (∀ k, 2 ≤ k → Wv k 0 < Wv (k + 1) 0) ∧
    (∀ k, 2 ≤ k → Wv k 0 < Bv 1) ∧ (∀ j, 1 ≤ j → Bv j < Bv (j + 1)) ∧
    (∀ j, Bv j < sigma) ∧ sigma < Cv 2 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := chain hR
  exact ⟨h1, fun k hk => h2 k (by omega), fun k hk => h3 k 0 (by omega),
    fun j _ => h4 (Nat.lt_succ_self j), h5, h6 2 0 le_rfl⟩

end LogicUnity.CrossRepo.RnSharedCalibration

#print axioms LogicUnity.CrossRepo.RnSharedCalibration.chain
#print axioms LogicUnity.CrossRepo.RnSharedCalibration.chain_displayed
