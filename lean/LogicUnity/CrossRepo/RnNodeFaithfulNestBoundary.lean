import LogicUnity.CrossRepo.RnNodeFaithfulBNest
import LogicUnity.CrossRepo.RnNodeEncoderFaithfulness
import LogicUnity.CrossRepo.RnCarlsonWilkenTracking
import LogicUnity.CrossRepo.RnKappaRecursion

/-!
# Extending `E'` Rank-Faithfulness: Full Cure of Leaf and Nested-`ε_j` Inits, Below-`ε₀` Fan Calibration, and `NoEmptyUnit` Necessity

Continuing A-R1105 (`RnNodeFaithfulBNest`, I-1 Component 5), this module maps the
rank-faithfulness behavior of the nested-init node encoder `E'`:

1. **Below-`ε₀` pure-`<₁` fan calibration (`R1Calculator`-verified):**
   Corroborated by `R1Calculator` (`by decide`), `endpoint (ω ^ n) = ω ^ n + n` (`n = 1, 2, 3`),
   `endpoint (ω ^ 2 + ω) = ω ^ 2 + ω + 1`, `endpoint (ω ^ ω) = ω ^ ω + ω + 1`,
   `endpoint (ω ^ (ω + 1)) = ω ^ (ω + 1) + ω + 2`, and
   `endpoint (ω ^ (ω ^ 2 + 1)) = ω ^ (ω ^ 2 + 1) + ω ^ 2 + 3`.
   Consequently, on the unit-free pure-`<₁` family `{fan 1, fan 2, fanSucc, fanTwo, fan 3}`:
   - `fan 1` (rank `ω`) has exact `E'`-value `ω + 1`,
   - `fan 2` (rank `ω ^ 2`) has exact `E'`-value `ω ^ 2 + 2`,
   - `fanSucc` (rank `ω ^ 2 + 1`) has exact `E'`-value `ω ^ 2 + 3`,
   - `fanTwo` (rank `ω ^ 2 + ω`) has exact `E'`-value `ω ^ 2 + ω + 1`,
   - `fan 3` (rank `ω ^ 3`) has exact `E'`-value `ω ^ 3 + 3`,
   which is strictly rank-faithful.
   By contrast, dropping `NoEmptyUnit` breaks `E'` immediately: `U.unit .nil .nil` (rank `1`)
   has literally the same `E'`-code as `U.unit .nil (leaves 1)` (rank `ε₀`), with value
   `B 0 = ε₀ · (ω + 1)`, strictly reversing rank order against `fan 1` (`1 < ω`, `ω + 1 < B 0`).

2. **Full cure of A-R1084's 2-parameter leaf-init obstruction (`leafInitUnit`, `rootedLeafInitUnit`):**
   For every `a, k : ℕ`, `leafInitUnit a k := U.unit (leaves a) (leaves (k + 1))` and
   `rootedLeafInitUnit a k := U.child .nil (leafInitUnit a k)` satisfy
   `U.t = U.t (source k)` and `canonicalValue 2 (E' _) = RnLimitRowCode.value k` (`= B k`).
   In particular, A-R1084's `constRankUnit n = leafInitUnit n 0` (which blew up to `σ` under
   `nodeCode` and `E`) collapses to the constant value `B 0 = ε₀ · (ω + 1)` under `E'`.

3. **Full cure of nested-`ε_j` inits inside higher limit-row units (`nestInitUnit`, `rootedNestInitUnit`):**
   For every `j : ℕ` and `k ≥ 1`, `nestInitUnit j k := U.unit (repeated 0 j) (leaves (k + 1))`
   and `rootedNestInitUnit j k := U.child .nil (nestInitUnit j k)` satisfy
   `U.t = U.t (source k)` and `canonicalValue 2 (E' _) = RnLimitRowCode.value k` (`= B k`),
   proved by embedding the `repeated 0 j` nest inside the `(c, b)` pair of `B k` via
   `RnNest.nest_lemma`.

4. **Extended rank-faithfulness (`faithfulNestExt`):**
   `E'` is rank-faithful (`≤`, `<`, `=`) on the union `FragNExt` of A-R1105's `FragN`,
   the below-`ε₀` pure-`<₁` fans, all `leafInitUnit` / `rootedLeafInitUnit` terms, and all
   `nestInitUnit` / `rootedNestInitUnit` (`k ≥ 1`) terms.
-/

namespace LogicUnity.CrossRepo.RnNodeFaithfulNestBoundary

open Ordinal OriginalProblems.Patterns Proofs.N61 R1Calculator
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnNodeFaithful
open LogicUnity.CrossRepo.RnNodeFaithfulFragment
open LogicUnity.CrossRepo.RnNodeFaithfulB
open LogicUnity.CrossRepo.RnNodeFaithfulBNest
open LogicUnity.CrossRepo.RnNodeEncoderFaithfulness (constRankUnit J_one_nat J0_mono J0_iter_mono_arg
  nat_le_J0_iter)
open LogicUnity.CrossRepo.RnLimitRowCode (leaves leaves_value leaves_noEmptyUnit)
open LogicUnity.CrossRepo.RnLimitIterationSource (repeated first_repeated_value
  repeated_lt_next_limitRow)
open LogicUnity.CrossRepo.RnUnitWrapping (NoEmptyUnit)
open LogicUnity.CrossRepo.RnKappaRecursion (pureR2_isLh_note)
open scoped Ordinal

/-! ### 1. `R1Calculator` checks and below-`ε₀` row-1 bounds -/

private def nOne : ONote := .oadd .zero 1 .zero
private def nTwo : ONote := .oadd .zero 2 .zero
private def nThree : ONote := .oadd .zero 3 .zero
private def nFour : ONote := .oadd .zero 4 .zero
private def nOmega : ONote := .oadd nOne 1 .zero
private def nOmegaPlus1 : ONote := .oadd nOne 1 nOne
private def nOmegaPlus2 : ONote := .oadd nOne 1 nTwo
private def nOmegaSq : ONote := .oadd nTwo 1 .zero
private def nOmegaSqPlus1 : ONote := .oadd nTwo 1 nOne
private def nOmegaSqPlus2 : ONote := .oadd nTwo 1 nTwo
private def nOmegaSqPlus3 : ONote := .oadd nTwo 1 nThree
private def nOmegaSqPlusOmega : ONote := .oadd nTwo 1 nOmega
private def nOmegaSqPlusOmegaPlus1 : ONote := .oadd nTwo 1 nOmegaPlus1
private def nOmegaSqPlusOmegaPlus2 : ONote := .oadd nTwo 1 nOmegaPlus2
private def nOmegaCube : ONote := .oadd nThree 1 .zero
private def nOmegaCubePlus3 : ONote := .oadd nThree 1 nThree
private def nOmegaCubePlus4 : ONote := .oadd nThree 1 nFour
private def nOmegaPowOmega : ONote := .oadd nOmega 1 .zero
private def nOmegaPowOmegaPlusOmegaPlus1 : ONote := .oadd nOmega 1 nOmegaPlus1
private def nOmegaPowOmegaPlus1 : ONote := .oadd nOmegaPlus1 1 .zero
private def nOmegaPowOmegaPlus1End : ONote := .oadd nOmegaPlus1 1 nOmegaPlus2
private def nOmegaPowOmegaSqPlus1 : ONote := .oadd nOmegaSqPlus1 1 .zero
private def nOmegaPowOmegaSqPlus1End : ONote := .oadd nOmegaSqPlus1 1 nOmegaSqPlus3

def noteOmega : NONote := ⟨nOmega, by decide⟩
def noteOmegaPlus1 : NONote := ⟨nOmegaPlus1, by decide⟩
def noteOmegaPlus2 : NONote := ⟨nOmegaPlus2, by decide⟩
def noteOmegaSq : NONote := ⟨nOmegaSq, by decide⟩
def noteOmegaSqPlus2 : NONote := ⟨nOmegaSqPlus2, by decide⟩
def noteOmegaSqPlus3 : NONote := ⟨nOmegaSqPlus3, by decide⟩
def noteOmegaSqPlusOmega : NONote := ⟨nOmegaSqPlusOmega, by decide⟩
def noteOmegaSqPlusOmegaPlus1 : NONote := ⟨nOmegaSqPlusOmegaPlus1, by decide⟩
def noteOmegaSqPlusOmegaPlus2 : NONote := ⟨nOmegaSqPlusOmegaPlus2, by decide⟩
def noteOmegaCube : NONote := ⟨nOmegaCube, by decide⟩
def noteOmegaCubePlus3 : NONote := ⟨nOmegaCubePlus3, by decide⟩
def noteOmegaCubePlus4 : NONote := ⟨nOmegaCubePlus4, by decide⟩
def noteOmegaPowOmega : NONote := ⟨nOmegaPowOmega, by decide⟩
def noteOmegaPowOmegaPlus1 : NONote := ⟨nOmegaPowOmegaPlus1, by decide⟩
def noteOmegaPowOmegaSqPlus1 : NONote := ⟨nOmegaPowOmegaSqPlus1, by decide⟩

theorem r1calc_endpoint_omega :
    (R1Calculator.endpointNF noteOmega).val = nOmegaPlus1 := by decide
theorem r1calc_endpoint_omegaSq :
    (R1Calculator.endpointNF noteOmegaSq).val = nOmegaSqPlus2 := by decide
theorem r1calc_endpoint_omegaSqPlusOmega :
    (R1Calculator.endpointNF noteOmegaSqPlusOmega).val = nOmegaSqPlusOmegaPlus1 := by decide
theorem r1calc_endpoint_omegaCube :
    (R1Calculator.endpointNF noteOmegaCube).val = nOmegaCubePlus3 := by decide
theorem r1calc_endpoint_omegaPowOmega :
    (R1Calculator.endpointNF noteOmegaPowOmega).val = nOmegaPowOmegaPlusOmegaPlus1 := by decide
theorem r1calc_endpoint_omegaPowOmegaPlus1 :
    (R1Calculator.endpointNF noteOmegaPowOmegaPlus1).val = nOmegaPowOmegaPlus1End := by decide
theorem r1calc_endpoint_omegaPowOmegaSqPlus1 :
    (R1Calculator.endpointNF noteOmegaPowOmegaSqPlus1).val = nOmegaPowOmegaSqPlus1End := by decide

theorem r1calc_interval_omega_plus1 :
    intervalCheck noteOmega noteOmegaPlus1 = true := by decide
theorem r1calc_interval_omega_plus2 :
    intervalCheck noteOmega noteOmegaPlus2 = false := by decide
theorem r1calc_interval_omegaSq_plus2 :
    intervalCheck noteOmegaSq noteOmegaSqPlus2 = true := by decide
theorem r1calc_interval_omegaSq_plus3 :
    intervalCheck noteOmegaSq noteOmegaSqPlus3 = false := by decide
theorem r1calc_interval_omegaSqPlusOmega_plus1 :
    intervalCheck noteOmegaSqPlusOmega noteOmegaSqPlusOmegaPlus1 = true := by decide
theorem r1calc_interval_omegaSqPlusOmega_plus2 :
    intervalCheck noteOmegaSqPlusOmega noteOmegaSqPlusOmegaPlus2 = false := by decide
theorem r1calc_interval_omegaCube_plus3 :
    intervalCheck noteOmegaCube noteOmegaCubePlus3 = true := by decide
theorem r1calc_interval_omegaCube_plus4 :
    intervalCheck noteOmegaCube noteOmegaCubePlus4 = false := by decide

private theorem noteOmega_repr : noteOmega.repr = ω := by
  change nOmega.repr = _; simp [nOmega, nOne, ONote.repr]

private theorem noteOmegaPlus1_repr : noteOmegaPlus1.repr = ω + 1 := by
  change nOmegaPlus1.repr = _; simp [nOmegaPlus1, nOne, ONote.repr]

private theorem noteOmegaSq_repr : noteOmegaSq.repr = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) := by
  change nOmegaSq.repr = _; simp [nOmegaSq, nTwo, ONote.repr]

private theorem noteOmegaSqPlus2_repr :
    noteOmegaSqPlus2.repr = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 2 := by
  change nOmegaSqPlus2.repr = _; simp [nOmegaSqPlus2, nTwo, ONote.repr]

private theorem noteOmegaSqPlusOmega_repr :
    noteOmegaSqPlusOmega.repr = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω := by
  change nOmegaSqPlusOmega.repr = _; simp [nOmegaSqPlusOmega, nOmega, nTwo, nOne, ONote.repr]

private theorem noteOmegaSqPlusOmegaPlus1_repr :
    noteOmegaSqPlusOmegaPlus1.repr = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1 := by
  change nOmegaSqPlusOmegaPlus1.repr = _
  simp [nOmegaSqPlusOmegaPlus1, nOmegaPlus1, nTwo, nOne, ONote.repr, add_assoc]

private theorem noteOmegaCube_repr :
    noteOmegaCube.repr = (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) := by
  change nOmegaCube.repr = _; simp [nOmegaCube, nThree, ONote.repr]

private theorem noteOmegaCubePlus3_repr :
    noteOmegaCubePlus3.repr = (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) + 3 := by
  change nOmegaCubePlus3.repr = _; simp [nOmegaCubePlus3, nThree, ONote.repr]

theorem rowOne_omega_reach {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 1 (ω : Ordinal.{0}) (ω + 1) := by
  have h := (pureR2_isLh_note hR noteOmega).1
  rw [noteOmega_repr] at h
  have hr : (R1Calculator.endpointNF noteOmega).repr = ω + 1 := by
    change (R1Calculator.endpointNF noteOmega).val.repr = _
    rw [r1calc_endpoint_omega]; exact noteOmegaPlus1_repr
  rwa [hr] at h

theorem rowOne_omegaSq_reach {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 1 ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0}))
      ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 2) := by
  have h := (pureR2_isLh_note hR noteOmegaSq).1
  rw [noteOmegaSq_repr] at h
  have hr : (R1Calculator.endpointNF noteOmegaSq).repr =
      (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 2 := by
    change (R1Calculator.endpointNF noteOmegaSq).val.repr = _
    rw [r1calc_endpoint_omegaSq]; exact noteOmegaSqPlus2_repr
  rwa [hr] at h

theorem rowOne_omegaSqPlusOmega_reach {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 1 ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω)
      ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1) := by
  have h := (pureR2_isLh_note hR noteOmegaSqPlusOmega).1
  rw [noteOmegaSqPlusOmega_repr] at h
  have hr : (R1Calculator.endpointNF noteOmegaSqPlusOmega).repr =
      (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1 := by
    change (R1Calculator.endpointNF noteOmegaSqPlusOmega).val.repr = _
    rw [r1calc_endpoint_omegaSqPlusOmega]; exact noteOmegaSqPlusOmegaPlus1_repr
  rwa [hr] at h

theorem rowOne_omegaCube_reach {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 1 ((ω : Ordinal.{0}) ^ (3 : Ordinal.{0}))
      ((ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) + 3) := by
  have h := (pureR2_isLh_note hR noteOmegaCube).1
  rw [noteOmegaCube_repr] at h
  have hr : (R1Calculator.endpointNF noteOmegaCube).repr =
      (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) + 3 := by
    change (R1Calculator.endpointNF noteOmegaCube).val.repr = _
    rw [r1calc_endpoint_omegaCube]; exact noteOmegaCubePlus3_repr
  rwa [hr] at h

private def noteOmegaMul (k : ℕ+) : NONote :=
  ⟨.oadd nOne k .zero, ONote.NF.oadd (by decide) k ONote.NFBelow.zero⟩

private theorem endpoint_omegaMul_val (k : ℕ+) :
    (R1Calculator.endpointNF (noteOmegaMul k)).val = .oadd nOne k nOne := rfl

private theorem noteOmegaMul_repr (k : ℕ+) :
    (noteOmegaMul k).repr = ω * (k.val : Ordinal.{0}) := by
  change (ONote.oadd nOne k .zero).repr = _
  simp [nOne, ONote.repr]

private theorem endpoint_omegaMul_repr (k : ℕ+) :
    (R1Calculator.endpointNF (noteOmegaMul k)).repr = ω * (k.val : Ordinal.{0}) + 1 := by
  change (R1Calculator.endpointNF (noteOmegaMul k)).val.repr = _
  rw [endpoint_omegaMul_val k]
  simp [nOne, ONote.repr]

private def noteOmegaSqMul (m : ℕ+) : NONote :=
  ⟨.oadd nTwo m .zero, ONote.NF.oadd (by decide) m ONote.NFBelow.zero⟩

private theorem endpoint_omegaSqMul_val (m : ℕ+) :
    (R1Calculator.endpointNF (noteOmegaSqMul m)).val = .oadd nTwo m nTwo := rfl

private theorem noteOmegaSqMul_repr (m : ℕ+) :
    (noteOmegaSqMul m).repr = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) := by
  change (ONote.oadd nTwo m .zero).repr = _
  simp [nTwo, ONote.repr]

private theorem endpoint_omegaSqMul_repr (m : ℕ+) :
    (R1Calculator.endpointNF (noteOmegaSqMul m)).repr =
      (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) + 2 := by
  change (R1Calculator.endpointNF (noteOmegaSqMul m)).val.repr = _
  rw [endpoint_omegaSqMul_val m]
  simp [nTwo, ONote.repr]

private def noteOmegaSqMulAddOmegaMul (m k : ℕ+) : NONote :=
  ⟨.oadd nTwo m (.oadd nOne k .zero),
    ONote.NF.oadd (by decide) m
      (ONote.NFBelow.oadd (by decide) ONote.NFBelow.zero
        (by simp [nTwo, nOne, ONote.repr]))⟩

private theorem endpoint_omegaSqMulAddOmegaMul_val (m k : ℕ+) :
    (R1Calculator.endpointNF (noteOmegaSqMulAddOmegaMul m k)).val =
      .oadd nTwo m (.oadd nOne k nOne) := rfl

private theorem noteOmegaSqMulAddOmegaMul_repr (m k : ℕ+) :
    (noteOmegaSqMulAddOmegaMul m k).repr =
      (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) + ω * (k.val : Ordinal.{0}) := by
  change (ONote.oadd nTwo m (.oadd nOne k .zero)).repr = _
  simp [nTwo, nOne, ONote.repr]

private theorem endpoint_omegaSqMulAddOmegaMul_repr (m k : ℕ+) :
    (R1Calculator.endpointNF (noteOmegaSqMulAddOmegaMul m k)).repr =
      (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) +
        ω * (k.val : Ordinal.{0}) + 1 := by
  change (R1Calculator.endpointNF (noteOmegaSqMulAddOmegaMul m k)).val.repr = _
  rw [endpoint_omegaSqMulAddOmegaMul_val m k]
  simp [nTwo, nOne, ONote.repr, add_assoc]

theorem isSuccLimit_of_strict_rowOne {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ordinal.{0}} (hab : a < b) (hr : rows 1 a b) : Order.IsSuccLimit a :=
  strict_row_source_isLimit hR Nat.one_pos (by decide : (1 : ℕ) ≤ 2) hab hr

private theorem not_isSuccLimit_add_one (x : Ordinal.{0}) : ¬ Order.IsSuccLimit (x + 1) := by
  intro hlim
  have hlt := hlim.succ_lt (show x < x + 1 from lt_add_of_pos_right x one_pos)
  rw [Order.succ_eq_add_one] at hlt
  exact lt_irrefl _ hlt

private theorem eq_omega_mul_of_lt_omegaSq_limit {a : Ordinal.{0}}
    (hlt : a < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0})) (hlim : Order.IsSuccLimit a) :
    ∃ k : ℕ+, a = ω * (k.val : Ordinal.{0}) := by
  have h2 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) = ω * ω := by
    rw [show (2 : Ordinal.{0}) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  rw [h2] at hlt
  have hdiv : a / ω < ω := (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).1 hlt
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hdiv
  have hmod : a % ω = 0 := by
    have hltm : a % ω < ω := Ordinal.mod_lt a omega0_ne_zero
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hltm
    rcases m with _ | m
    · simpa using hm
    · exfalso
      have ha : a = ω * (k : Ordinal.{0}) + (m : Ordinal.{0}) + 1 := by
        calc a = ω * (a / ω) + a % ω := (Ordinal.div_add_mod a ω).symm
          _ = ω * (k : Ordinal.{0}) + ((m + 1 : ℕ) : Ordinal.{0}) := by rw [hk, hm]
          _ = ω * (k : Ordinal.{0}) + (m : Ordinal.{0}) + 1 := by rw [Nat.cast_succ, add_assoc]
      exact not_isSuccLimit_add_one _ (ha ▸ hlim)
  have ha : a = ω * (k : Ordinal.{0}) := by
    calc a = ω * (a / ω) + a % ω := (Ordinal.div_add_mod a ω).symm
      _ = ω * (k : Ordinal.{0}) := by rw [hk, hmod, add_zero]
  rcases k with _ | k
  · exfalso; rw [Nat.cast_zero, mul_zero] at ha; exact hlim.ne_bot ha
  · exact ⟨⟨k + 1, Nat.succ_pos k⟩, ha⟩

private theorem eq_omegaSq_decomp_of_lt_omegaCube_limit {a : Ordinal.{0}}
    (hlt : a < (ω : Ordinal.{0}) ^ (3 : Ordinal.{0})) (hlim : Order.IsSuccLimit a) :
    (∃ k : ℕ+, a = ω * (k.val : Ordinal.{0})) ∨
    (∃ m : ℕ+, a = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0})) ∨
    (∃ m k : ℕ+, a = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) +
      ω * (k.val : Ordinal.{0})) := by
  have h3 : (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * ω := by
    rw [show (3 : Ordinal.{0}) = 2 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  have hne : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) ≠ 0 :=
    (Ordinal.opow_pos (2 : Ordinal.{0}) omega0_pos).ne'
  rw [h3] at hlt
  have hdiv : a / (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) < ω :=
    (Ordinal.lt_mul_iff_div_lt hne).1 hlt
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hdiv
  have hmod_lt : a % (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) :=
    Ordinal.mod_lt a hne
  have ha_split : a = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m : Ordinal.{0}) +
      a % (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) := by
    rw [← hm, Ordinal.div_add_mod]
  rcases m with _ | m
  · left
    rw [Nat.cast_zero, mul_zero, zero_add] at ha_split
    exact eq_omega_mul_of_lt_omegaSq_limit (ha_split ▸ hmod_lt) hlim
  · by_cases hrem : a % (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) = 0
    · right; left
      rw [hrem, add_zero] at ha_split
      exact ⟨⟨m + 1, Nat.succ_pos m⟩, ha_split⟩
    · right; right
      have hrem_lim : Order.IsSuccLimit (a % (ω : Ordinal.{0}) ^ (2 : Ordinal.{0})) := by
        refine ⟨?_, ?_⟩
        · intro hmin
          exact hrem (le_antisymm (hmin bot_le) bot_le)
        · intro x hcov
          have hx : x < a % (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) := hcov.lt
          have hlt_a : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * ((m + 1 : ℕ) : Ordinal.{0}) + x < a := by
            rw [ha_split]; exact (add_lt_add_iff_left _).2 hx
          have hsucc := hlim.succ_lt hlt_a
          rw [Order.succ_eq_add_one, add_assoc] at hsucc
          rw [ha_split] at hsucc
          have hx1 := (add_lt_add_iff_left _).1 hsucc
          rw [← Order.succ_eq_add_one] at hx1
          exact (hcov.succ_eq ▸ hx1).false
      obtain ⟨k, hk⟩ := eq_omega_mul_of_lt_omegaSq_limit hmod_lt hrem_lim
      exact ⟨⟨m + 1, Nat.succ_pos m⟩, k, by rw [ha_split, hk]; rfl⟩

/-- Any strict row-1 edge (`a < b`) has source `≥ ω`. -/
theorem omega_le_of_strict_rowOne {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ordinal.{0}} (hab : a < b) (hr : rows 1 a b) : (ω : Ordinal.{0}) ≤ a := by
  have hlim := isSuccLimit_of_strict_rowOne hR hab hr
  refine Ordinal.omega0_le.2 (fun n => ?_)
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    have hlt : (n : Ordinal.{0}) < a := by
      rcases ih.lt_or_eq with h | rfl
      · exact h
      · exfalso
        cases n with
        | zero => exact hlim.ne_bot rfl
        | succ n =>
          rw [Nat.cast_succ] at hlim
          exact not_isSuccLimit_add_one _ hlim
    have hs := hlim.succ_lt hlt
    rw [Order.succ_eq_add_one, ← Nat.cast_succ] at hs
    exact hs.le

/-- Any row-1 edge spanning at least two steps (`a + 2 ≤ b`) has source `≥ ω ^ 2`. -/
theorem omega_sq_le_of_rowOne_two_step {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ordinal.{0}} (hab : a + 2 ≤ b) (hr : rows 1 a b) :
    (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) ≤ a := by
  by_contra hlt
  push Not at hlt
  have hlt_ab : a < b := lt_of_lt_of_le (lt_add_of_pos_right a (by norm_num)) hab
  have hlim := isSuccLimit_of_strict_rowOne hR hlt_ab hr
  obtain ⟨k, rfl⟩ := eq_omega_mul_of_lt_omegaSq_limit hlt hlim
  have hlh := pureR2_isLh_note hR (noteOmegaMul k)
  rw [noteOmegaMul_repr k, endpoint_omegaMul_repr k] at hlh
  have hle : b ≤ ω * (k.val : Ordinal.{0}) + 1 := hlh.2 hr
  have : ω * (k.val : Ordinal.{0}) + 2 ≤ ω * (k.val : Ordinal.{0}) + 1 := hab.trans hle
  exact ((add_lt_add_iff_left _).2 (show (1 : Ordinal.{0}) < 2 by norm_num)).not_ge this

/-- Any row-1 edge spanning at least three steps (`a + 3 ≤ b`) has source `≥ ω ^ 3`. -/
theorem omega_cube_le_of_rowOne_three_step {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ordinal.{0}} (hab : a + 3 ≤ b) (hr : rows 1 a b) :
    (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) ≤ a := by
  by_contra hlt
  push Not at hlt
  have hlt_ab : a < b := lt_of_lt_of_le (lt_add_of_pos_right a (by norm_num)) hab
  have hlim := isSuccLimit_of_strict_rowOne hR hlt_ab hr
  rcases eq_omegaSq_decomp_of_lt_omegaCube_limit hlt hlim with ⟨k, rfl⟩ | ⟨m, rfl⟩ | ⟨m, k, rfl⟩
  · have hlh := pureR2_isLh_note hR (noteOmegaMul k)
    rw [noteOmegaMul_repr k, endpoint_omegaMul_repr k] at hlh
    have : ω * (k.val : Ordinal.{0}) + 3 ≤ ω * (k.val : Ordinal.{0}) + 1 := hab.trans (hlh.2 hr)
    exact ((add_lt_add_iff_left _).2 (show (1 : Ordinal.{0}) < 3 by norm_num)).not_ge this
  · have hlh := pureR2_isLh_note hR (noteOmegaSqMul m)
    rw [noteOmegaSqMul_repr m, endpoint_omegaSqMul_repr m] at hlh
    have : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) + 3 ≤
        (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) + 2 := hab.trans (hlh.2 hr)
    exact ((add_lt_add_iff_left _).2 (show (2 : Ordinal.{0}) < 3 by norm_num)).not_ge this
  · have hlh := pureR2_isLh_note hR (noteOmegaSqMulAddOmegaMul m k)
    rw [noteOmegaSqMulAddOmegaMul_repr m k, endpoint_omegaSqMulAddOmegaMul_repr m k] at hlh
    have : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) +
        ω * (k.val : Ordinal.{0}) + 3 ≤
        (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) * (m.val : Ordinal.{0}) +
        ω * (k.val : Ordinal.{0}) + 1 := hab.trans (hlh.2 hr)
    exact ((add_lt_add_iff_left _).2 (show (1 : Ordinal.{0}) < 3 by norm_num)).not_ge this

/-- Any strict row-1 source strictly above `ω ^ 2` is at least `ω ^ 2 + ω`. -/
theorem omega_sq_add_omega_le_of_rowOne_above {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ordinal.{0}} (ha : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) < a)
    (hab : a < b) (hr : rows 1 a b) :
    (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω ≤ a := by
  have hlim := isSuccLimit_of_strict_rowOne hR hab hr
  by_contra hlt
  push Not at hlt
  have hdiff : a - (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) < ω :=
    Ordinal.sub_lt_of_lt_add hlt omega0_pos
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hdiff
  have ha_eq : a = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + (m : Ordinal.{0}) := by
    rw [← hm, Ordinal.add_sub_cancel_of_le ha.le]
  rcases m with _ | m
  · rw [Nat.cast_zero, add_zero] at ha_eq
    exact ha.ne ha_eq.symm
  · have hsucc : a = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + (m : Ordinal.{0}) + 1 := by
      rw [ha_eq, Nat.cast_succ, add_assoc]
    exact not_isSuccLimit_add_one _ (hsucc ▸ hlim)

/-! ### 2. Below-`ε₀` pure-`<₁` fan calibration and necessity of `NoEmptyUnit` -/

/-- Single `<₁`-root over `n` leaves: rank `ω ^ n`. -/
def fan (n : ℕ) : U := .child .nil (leaves n)

/-- `fan 2` followed by an isolated leaf: rank `ω ^ 2 + 1`. -/
def fanSucc : U := .child (fan 2) .nil

/-- `fan 2` followed by a rooted leaf (`ω`): rank `ω ^ 2 + ω`. -/
def fanTwo : U := .child (fan 2) (leaves 1)

theorem N_leaves : ∀ n : ℕ, N (leaves n) = leaves n
  | 0 => rfl
  | n + 1 => by
    show U.child (N (leaves n)) (strip .nil) = U.child (leaves n) .nil
    rw [N_leaves n]; rfl

theorem strip_leaves : ∀ n : ℕ, strip (leaves n) = leaves n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show U.child (N (leaves (n + 1))) (strip .nil) = U.child (leaves (n + 1)) .nil
    rw [N_leaves (n + 1)]; rfl

theorem InitFree_leaves : ∀ n : ℕ, InitFree (leaves n)
  | 0 => trivial
  | n + 1 => ⟨InitFree_leaves n, trivial⟩

theorem lay'_leaves : ∀ n : ℕ, lay' (leaves n) = List.replicate n (0, 0)
  | 0 => rfl
  | n + 1 => by
    rw [leaves, U.rep]
    simp only [lay', List.length_nil]
    rw [← leaves, lay'_leaves n, List.replicate_succ']

theorem N_fan (n : ℕ) : N (fan n) = fan n := by
  show U.child (N .nil) (strip (leaves n)) = U.child .nil (leaves n)
  rw [strip_leaves]; rfl

theorem N_fanSucc : N fanSucc = fanSucc := by
  show U.child (N (fan 2)) (strip .nil) = U.child (fan 2) .nil
  rw [N_fan]; rfl

theorem N_fanTwo : N fanTwo = fanTwo := by
  show U.child (N (fan 2)) (strip (leaves 1)) = U.child (fan 2) (leaves 1)
  rw [N_fan, strip_leaves]

theorem fan_noEmptyUnit (n : ℕ) : NoEmptyUnit (fan n) := ⟨trivial, leaves_noEmptyUnit n⟩
theorem fanSucc_noEmptyUnit : NoEmptyUnit fanSucc := ⟨fan_noEmptyUnit 2, trivial⟩
theorem fanTwo_noEmptyUnit : NoEmptyUnit fanTwo := ⟨fan_noEmptyUnit 2, leaves_noEmptyUnit 1⟩

theorem fan_initFree (n : ℕ) : InitFree (N (fan n)) := by
  rw [N_fan]; exact ⟨trivial, InitFree_leaves n⟩

theorem fanSucc_initFree : InitFree (N fanSucc) := by
  rw [N_fanSucc]; exact ⟨⟨trivial, InitFree_leaves 2⟩, trivial⟩

theorem fanTwo_initFree : InitFree (N fanTwo) := by
  rw [N_fanTwo]; exact ⟨⟨trivial, InitFree_leaves 2⟩, InitFree_leaves 1⟩

theorem t_fan (n : ℕ) : U.t (fan n) = (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) := by
  simp [fan, U.t, leaves_value]

theorem t_fanSucc : U.t fanSucc = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 1 := by
  simp [fanSucc, U.t, t_fan]

theorem t_fanTwo : U.t fanTwo = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω := by
  simp [fanTwo, U.t, t_fan, leaves_value]

theorem lay'_fan (n : ℕ) : lay' (N (fan n)) = (n, 0) :: List.replicate n (0, 0) := by
  rw [N_fan]; simp [fan, lay', lay'_leaves]

theorem lay'_fanSucc : lay' (N fanSucc) = [(2, 0), (0, 0), (0, 0), (0, 0)] := by
  rw [N_fanSucc]; rfl

theorem lay'_fanTwo : lay' (N fanTwo) = [(2, 0), (0, 0), (0, 0), (1, 0), (0, 0)] := by
  rw [N_fanTwo]; rfl

theorem E'_fan_size (n : ℕ) : size (E' (fan n)) = n + 1 := by
  rw [E', layCode'_size, lay'_fan]; simp

theorem E'_fanSucc_size : size (E' fanSucc) = 4 := by
  rw [E', layCode'_size, lay'_fanSucc]; rfl

theorem E'_fanTwo_size : size (E' fanTwo) = 5 := by
  rw [E', layCode'_size, lay'_fanTwo]; rfl

private theorem lay'_fan_sp (n i : ℕ) :
    sp' (lay' (N (fan n))) i = if i = 0 then n else 0 := by
  rw [lay'_fan]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [sp', List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD]
    by_cases hi : i < n
    · rw [List.getElem?_replicate, if_pos hi]; rfl
    · rw [List.getElem?_replicate, if_neg hi]; rfl

private theorem lay'_fan_tg (n i : ℕ) : tg' (lay' (N (fan n))) i = 0 := by
  rw [lay'_fan]
  cases i with
  | zero => rfl
  | succ i =>
    simp only [tg', List.getD_cons_succ]
    simp only [List.getD_eq_getElem?_getD]
    by_cases hi : i < n
    · rw [List.getElem?_replicate, if_pos hi]; rfl
    · rw [List.getElem?_replicate, if_neg hi]; rfl

private theorem E'_fan_rel1 {n i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) :
    rel (E' (fan n)) 1 i j ↔ i = j ∨ (i = 0 ∧ j ≤ n) := by
  have hlen : (lay' (N (fan n))).length = n + 1 := by rw [lay'_fan]; simp
  rw [E', layCode'_one (hlen ▸ hi) (hlen ▸ hj)]
  unfold R1'
  rw [lay'_fan_sp n i]
  split_ifs with h0
  · subst h0; omega
  · omega

private theorem E'_fan_rel2 {n i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) :
    rel (E' (fan n)) 2 i j ↔ i = j := by
  have hlen : (lay' (N (fan n))).length = n + 1 := by rw [lay'_fan]; simp
  rw [E', layCode'_two (hlen ▸ hi) (hlen ▸ hj)]
  unfold R2'
  rw [lay'_fan_tg n i]; simp

theorem E'_fan_pattern (n : ℕ) : pattern 2 (E' (fan n)) := by
  refine ⟨by rw [E'_fan_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_fan_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (E' (fan n)) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, E'_fan_rel1 hx hx, E'_fan_rel1 hx hy, E'_fan_rel1 hy hz,
      E'_fan_rel1 hx hz, hz0, true_or, true_and]
    omega
  · simp only [show 1 + 1 = 2 from rfl, E'_fan_rel2 hx hx, E'_fan_rel2 hx hy,
      E'_fan_rel2 hy hz, E'_fan_rel2 hx hz, E'_fan_rel1 hx hy, E'_fan_rel1 hy hz, true_and]
    omega

private theorem E'_fanSucc_rel1 {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel (E' fanSucc) 1 i j ↔ i = j ∨ (i = 0 ∧ j ≤ 2) := by
  have hlen : (lay' (N fanSucc)).length = 4 := by rw [lay'_fanSucc]; rfl
  rw [E', layCode'_one (hlen ▸ hi) (hlen ▸ hj)]
  unfold R1' sp'
  rw [lay'_fanSucc]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp <;> omega

private theorem E'_fanSucc_rel2 {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel (E' fanSucc) 2 i j ↔ i = j := by
  have hlen : (lay' (N fanSucc)).length = 4 := by rw [lay'_fanSucc]; rfl
  rw [E', layCode'_two (hlen ▸ hi) (hlen ▸ hj)]
  unfold R2' tg'
  rw [lay'_fanSucc]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp

theorem E'_fanSucc_pattern : pattern 2 (E' fanSucc) := by
  refine ⟨by rw [E'_fanSucc_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_fanSucc_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (E' fanSucc) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, E'_fanSucc_rel1 hx hx, E'_fanSucc_rel1 hx hy, E'_fanSucc_rel1 hy hz,
      E'_fanSucc_rel1 hx hz, hz0, true_or, true_and]
    omega
  · simp only [show 1 + 1 = 2 from rfl, E'_fanSucc_rel2 hx hx, E'_fanSucc_rel2 hx hy,
      E'_fanSucc_rel2 hy hz, E'_fanSucc_rel2 hx hz, E'_fanSucc_rel1 hx hy, E'_fanSucc_rel1 hy hz,
      true_and]
    omega

private theorem E'_fanTwo_rel1 {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    rel (E' fanTwo) 1 i j ↔ i = j ∨ (i = 0 ∧ j ≤ 2) ∨ (i = 3 ∧ j = 4) := by
  have hlen : (lay' (N fanTwo)).length = 5 := by rw [lay'_fanTwo]; rfl
  rw [E', layCode'_one (hlen ▸ hi) (hlen ▸ hj)]
  unfold R1' sp'
  rw [lay'_fanTwo]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    simp <;> omega

private theorem E'_fanTwo_rel2 {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    rel (E' fanTwo) 2 i j ↔ i = j := by
  have hlen : (lay' (N fanTwo)).length = 5 := by rw [lay'_fanTwo]; rfl
  rw [E', layCode'_two (hlen ▸ hi) (hlen ▸ hj)]
  unfold R2' tg'
  rw [lay'_fanTwo]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem E'_fanTwo_pattern : pattern 2 (E' fanTwo) := by
  refine ⟨by rw [E'_fanTwo_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_fanTwo_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (E' fanTwo) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, E'_fanTwo_rel1 hx hx, E'_fanTwo_rel1 hx hy, E'_fanTwo_rel1 hy hz,
      E'_fanTwo_rel1 hx hz, hz0, true_or, true_and]
    omega
  · simp only [show 1 + 1 = 2 from rfl, E'_fanTwo_rel2 hx hx, E'_fanTwo_rel2 hx hy,
      E'_fanTwo_rel2 hy hz, E'_fanTwo_rel2 hx hz, E'_fanTwo_rel1 hx hy, E'_fanTwo_rel1 hy hz,
      true_and]
    omega

private theorem strictMono_add_nat {m : ℕ} {f : Fin m → Ordinal.{0}} (hf : StrictMono f) :
    ∀ k (hk : k < m), f ⟨0, by omega⟩ + (k : Ordinal.{0}) ≤ f ⟨k, hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := strictMono_add_nat hf k (by omega)
    have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (by show k < k + 1; omega)
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (ih.trans_lt hlt)

/-- `E' (fan 1)` has exact value `ω + 1` (rank `ω`). -/
theorem E'_fan1_value : canonicalValue 2 (E' (fan 1)) = ω + 1 := by
  have hR := RnWilken313.presents_rows
  have hpat := E'_fan_pattern 1
  have hsz := E'_fan_size 1
  apply le_antisymm
  · let g : Fin (size (E' (fan 1))) → Ordinal.{0} := fun i => ω + (i.val : Ordinal.{0})
    have hcov : covers RnWilken313.rows 2 (E' (fan 1)) g := by
      refine ⟨fun a b hab => (add_lt_add_iff_left _).2 (Nat.cast_lt.2 hab), ?_⟩
      intro r hr i j hrel
      have hi : i.val < 2 := by have := i.2; omega
      have hj : j.val < 2 := by have := j.2; omega
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
        exact (hR.1 _ _).2 ((add_le_add_iff_left _).2 (Nat.cast_le.2 hle))
      · rw [E'_fan_rel1 hi hj] at hrel
        rcases hrel with hij | ⟨hi0, hj1⟩
        · rw [congrArg g (Fin.ext hij)]
          exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
            (RnExtentGap.second_refl_of_presents hR (by decide) _)
        · have hgi : g i = ω := by dsimp only [g]; rw [hi0, Nat.cast_zero, add_zero]
          rw [hgi]
          exact Proofs.N61.rowOne_between hR (by decide) le_self_add
            ((add_le_add_iff_left _).2 (show (j.val : Ordinal.{0}) ≤ 1 by exact_mod_cast hj1))
            (rowOne_omega_reach hR)
      · rw [E'_fan_rel2 hi hj] at hrel
        rw [congrArg g (Fin.ext hrel)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
    have hgreat : IsGreatest (Set.range g) (ω + 1) := by
      refine ⟨⟨⟨1, by omega⟩, by dsimp only [g]; simp⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : i.val ≤ 1 := by have := i.2; omega
      exact (add_le_add_iff_left _).2 (by exact_mod_cast hi)
    exact (valueIs_canonical hR hpat).2 ⟨g, hcov, hgreat⟩
  · obtain ⟨f, hcov, hgreat⟩ := (valueIs_canonical hR hpat).1
    let p0 : Fin (size (E' (fan 1))) := ⟨0, by omega⟩
    let p1 : Fin (size (E' (fan 1))) := ⟨1, by omega⟩
    have hlt01 : f p0 < f p1 := hcov.1 (by show 0 < 1; omega)
    have hr01 : RnWilken313.rows 1 (f p0) (f p1) :=
      hcov.2 1 (by decide) p0 p1 ((E'_fan_rel1 (by omega) (by omega)).2 (Or.inr ⟨rfl, by omega⟩))
    have h0 : ω ≤ f p0 := omega_le_of_strict_rowOne hR hlt01 hr01
    have h1 : ω + 1 ≤ f p1 := by
      rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (h0.trans_lt hlt01)
    exact h1.trans (hgreat.2 ⟨p1, rfl⟩)

/-- `E' (fan 2)` has exact value `ω ^ 2 + 2` (rank `ω ^ 2`). -/
theorem E'_fan2_value :
    canonicalValue 2 (E' (fan 2)) = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 2 := by
  have hR := RnWilken313.presents_rows
  have hpat := E'_fan_pattern 2
  have hsz := E'_fan_size 2
  apply le_antisymm
  · let g : Fin (size (E' (fan 2))) → Ordinal.{0} :=
      fun i => (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + (i.val : Ordinal.{0})
    have hcov : covers RnWilken313.rows 2 (E' (fan 2)) g := by
      refine ⟨fun a b hab => (add_lt_add_iff_left _).2 (Nat.cast_lt.2 hab), ?_⟩
      intro r hr i j hrel
      have hi : i.val < 3 := by have := i.2; omega
      have hj : j.val < 3 := by have := j.2; omega
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
        exact (hR.1 _ _).2 ((add_le_add_iff_left _).2 (Nat.cast_le.2 hle))
      · rw [E'_fan_rel1 hi hj] at hrel
        rcases hrel with hij | ⟨hi0, hj2⟩
        · rw [congrArg g (Fin.ext hij)]
          exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
            (RnExtentGap.second_refl_of_presents hR (by decide) _)
        · have hgi : g i = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) := by
            dsimp only [g]; rw [hi0, Nat.cast_zero, add_zero]
          rw [hgi]
          exact Proofs.N61.rowOne_between hR (by decide) le_self_add
            ((add_le_add_iff_left _).2 (show (j.val : Ordinal.{0}) ≤ 2 by exact_mod_cast hj2))
            (rowOne_omegaSq_reach hR)
      · rw [E'_fan_rel2 hi hj] at hrel
        rw [congrArg g (Fin.ext hrel)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
    have hgreat : IsGreatest (Set.range g) ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 2) := by
      refine ⟨⟨⟨2, by omega⟩, by dsimp only [g]; norm_num⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : i.val ≤ 2 := by have := i.2; omega
      exact (add_le_add_iff_left _).2 (by exact_mod_cast hi)
    exact (valueIs_canonical hR hpat).2 ⟨g, hcov, hgreat⟩
  · obtain ⟨f, hcov, hgreat⟩ := (valueIs_canonical hR hpat).1
    let p0 : Fin (size (E' (fan 2))) := ⟨0, by omega⟩
    let p2 : Fin (size (E' (fan 2))) := ⟨2, by omega⟩
    have hstep : f p0 + 2 ≤ f p2 := by
      simpa [p0, p2] using strictMono_add_nat hcov.1 2 (by omega)
    have hr02 : RnWilken313.rows 1 (f p0) (f p2) :=
      hcov.2 1 (by decide) p0 p2 ((E'_fan_rel1 (by omega) (by omega)).2 (Or.inr ⟨rfl, by omega⟩))
    have h0 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) ≤ f p0 :=
      omega_sq_le_of_rowOne_two_step hR hstep hr02
    exact ((add_le_add h0 le_rfl).trans hstep).trans (hgreat.2 ⟨p2, rfl⟩)

/-- `E' (fan 3)` has exact value `ω ^ 3 + 3` (rank `ω ^ 3`). -/
theorem E'_fan3_value :
    canonicalValue 2 (E' (fan 3)) = (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) + 3 := by
  have hR := RnWilken313.presents_rows
  have hpat := E'_fan_pattern 3
  have hsz := E'_fan_size 3
  apply le_antisymm
  · let g : Fin (size (E' (fan 3))) → Ordinal.{0} :=
      fun i => (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) + (i.val : Ordinal.{0})
    have hcov : covers RnWilken313.rows 2 (E' (fan 3)) g := by
      refine ⟨fun a b hab => (add_lt_add_iff_left _).2 (Nat.cast_lt.2 hab), ?_⟩
      intro r hr i j hrel
      have hi : i.val < 4 := by have := i.2; omega
      have hj : j.val < 4 := by have := j.2; omega
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
        exact (hR.1 _ _).2 ((add_le_add_iff_left _).2 (Nat.cast_le.2 hle))
      · rw [E'_fan_rel1 hi hj] at hrel
        rcases hrel with hij | ⟨hi0, hj3⟩
        · rw [congrArg g (Fin.ext hij)]
          exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
            (RnExtentGap.second_refl_of_presents hR (by decide) _)
        · have hgi : g i = (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) := by
            dsimp only [g]; rw [hi0, Nat.cast_zero, add_zero]
          rw [hgi]
          exact Proofs.N61.rowOne_between hR (by decide) le_self_add
            ((add_le_add_iff_left _).2 (show (j.val : Ordinal.{0}) ≤ 3 by exact_mod_cast hj3))
            (rowOne_omegaCube_reach hR)
      · rw [E'_fan_rel2 hi hj] at hrel
        rw [congrArg g (Fin.ext hrel)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
    have hgreat : IsGreatest (Set.range g) ((ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) + 3) := by
      refine ⟨⟨⟨3, by omega⟩, by dsimp only [g]; norm_num⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : i.val ≤ 3 := by have := i.2; omega
      exact (add_le_add_iff_left _).2 (by exact_mod_cast hi)
    exact (valueIs_canonical hR hpat).2 ⟨g, hcov, hgreat⟩
  · obtain ⟨f, hcov, hgreat⟩ := (valueIs_canonical hR hpat).1
    let p0 : Fin (size (E' (fan 3))) := ⟨0, by omega⟩
    let p3 : Fin (size (E' (fan 3))) := ⟨3, by omega⟩
    have hstep : f p0 + 3 ≤ f p3 := by
      simpa [p0, p3] using strictMono_add_nat hcov.1 3 (by omega)
    have hr03 : RnWilken313.rows 1 (f p0) (f p3) :=
      hcov.2 1 (by decide) p0 p3 ((E'_fan_rel1 (by omega) (by omega)).2 (Or.inr ⟨rfl, by omega⟩))
    have h0 : (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) ≤ f p0 :=
      omega_cube_le_of_rowOne_three_step hR hstep hr03
    exact ((add_le_add h0 le_rfl).trans hstep).trans (hgreat.2 ⟨p3, rfl⟩)

/-- `E' fanSucc` has exact value `ω ^ 2 + 3` (rank `ω ^ 2 + 1`). -/
theorem E'_fanSucc_value :
    canonicalValue 2 (E' fanSucc) = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 3 := by
  have hR := RnWilken313.presents_rows
  have hpat := E'_fanSucc_pattern
  have hsz := E'_fanSucc_size
  apply le_antisymm
  · let g : Fin (size (E' fanSucc)) → Ordinal.{0} :=
      fun i => (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + (i.val : Ordinal.{0})
    have hcov : covers RnWilken313.rows 2 (E' fanSucc) g := by
      refine ⟨fun a b hab => (add_lt_add_iff_left _).2 (Nat.cast_lt.2 hab), ?_⟩
      intro r hr i j hrel
      have hi : i.val < 4 := by have := i.2; omega
      have hj : j.val < 4 := by have := j.2; omega
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
        exact (hR.1 _ _).2 ((add_le_add_iff_left _).2 (Nat.cast_le.2 hle))
      · rw [E'_fanSucc_rel1 hi hj] at hrel
        rcases hrel with hij | ⟨hi0, hj2⟩
        · rw [congrArg g (Fin.ext hij)]
          exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
            (RnExtentGap.second_refl_of_presents hR (by decide) _)
        · have hgi : g i = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) := by
            dsimp only [g]; rw [hi0, Nat.cast_zero, add_zero]
          rw [hgi]
          exact Proofs.N61.rowOne_between hR (by decide) le_self_add
            ((add_le_add_iff_left _).2 (show (j.val : Ordinal.{0}) ≤ 2 by exact_mod_cast hj2))
            (rowOne_omegaSq_reach hR)
      · rw [E'_fanSucc_rel2 hi hj] at hrel
        rw [congrArg g (Fin.ext hrel)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
    have hgreat : IsGreatest (Set.range g) ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 3) := by
      refine ⟨⟨⟨3, by omega⟩, by dsimp only [g]; norm_num⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : i.val ≤ 3 := by have := i.2; omega
      exact (add_le_add_iff_left _).2 (by exact_mod_cast hi)
    exact (valueIs_canonical hR hpat).2 ⟨g, hcov, hgreat⟩
  · obtain ⟨f, hcov, hgreat⟩ := (valueIs_canonical hR hpat).1
    let p0 : Fin (size (E' fanSucc)) := ⟨0, by omega⟩
    let p2 : Fin (size (E' fanSucc)) := ⟨2, by omega⟩
    let p3 : Fin (size (E' fanSucc)) := ⟨3, by omega⟩
    have hstep2 : f p0 + 2 ≤ f p2 := by
      simpa [p0, p2] using strictMono_add_nat hcov.1 2 (by omega)
    have hr02 : RnWilken313.rows 1 (f p0) (f p2) :=
      hcov.2 1 (by decide) p0 p2 ((E'_fanSucc_rel1 (by omega) (by omega)).2 (Or.inr ⟨rfl, le_rfl⟩))
    have h0 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) ≤ f p0 :=
      omega_sq_le_of_rowOne_two_step hR hstep2 hr02
    have hstep3 : f p0 + 3 ≤ f p3 := by
      simpa [p0, p3] using strictMono_add_nat hcov.1 3 (by omega)
    exact ((add_le_add h0 le_rfl).trans hstep3).trans (hgreat.2 ⟨p3, rfl⟩)

/-- `E' fanTwo` has exact value `ω ^ 2 + ω + 1` (rank `ω ^ 2 + ω`). -/
theorem E'_fanTwo_value :
    canonicalValue 2 (E' fanTwo) = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1 := by
  have hR := RnWilken313.presents_rows
  have hpat := E'_fanTwo_pattern
  have hsz := E'_fanTwo_size
  apply le_antisymm
  · let G : ℕ → Ordinal.{0} := fun i =>
      if i < 3 then (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + (i : Ordinal.{0})
      else if i = 3 then (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω
      else (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1
    let g : Fin (size (E' fanTwo)) → Ordinal.{0} := fun i => G i.val
    have hGlt : ∀ a b, a < b → b < 5 → G a < G b := by
      intro a b hab hb
      dsimp only [G]
      by_cases ha : a < 3
      · rw [if_pos ha]
        by_cases hb3 : b < 3
        · rw [if_pos hb3]; exact (add_lt_add_iff_left _).2 (Nat.cast_lt.2 hab)
        · rw [if_neg hb3]
          by_cases hb3' : b = 3
          · rw [if_pos hb3']; exact (add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 a)
          · rw [if_neg hb3']
            exact ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 a)).trans
              (lt_add_of_pos_right _ one_pos)
      · have hb3 : ¬ b < 3 := by omega
        have ha3 : a = 3 := by omega
        have hb4 : b ≠ 3 := by omega
        rw [if_neg ha, if_pos ha3, if_neg hb3, if_neg hb4]
        exact lt_add_of_pos_right _ one_pos
    have hGle : ∀ a b, a ≤ b → b < 5 → G a ≤ G b := fun a b hab hb => by
      rcases hab.lt_or_eq with h | rfl
      · exact (hGlt a b h hb).le
      · exact le_rfl
    have hcov : covers RnWilken313.rows 2 (E' fanTwo) g := by
      refine ⟨fun a b hab => hGlt _ _ hab (by have := b.2; omega), ?_⟩
      intro r hr i j hrel
      have hi : i.val < 5 := by have := i.2; omega
      have hj : j.val < 5 := by have := j.2; omega
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
        exact (hR.1 _ _).2 (hGle _ _ hle hj)
      · rw [E'_fanTwo_rel1 hi hj] at hrel
        rcases hrel with hij | ⟨hi0, hj2⟩ | ⟨hi3, hj4⟩
        · rw [congrArg g (Fin.ext hij)]
          exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
            (RnExtentGap.second_refl_of_presents hR (by decide) _)
        · have hgi : g i = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) := by
            dsimp only [g, G]; rw [hi0, if_pos (by omega), Nat.cast_zero, add_zero]
          have hgj : g j = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + (j.val : Ordinal.{0}) := by
            dsimp only [g, G]; rw [if_pos (by omega)]
          rw [hgi, hgj]
          exact Proofs.N61.rowOne_between hR (by decide) le_self_add
            ((add_le_add_iff_left _).2 (show (j.val : Ordinal.{0}) ≤ 2 by exact_mod_cast hj2))
            (rowOne_omegaSq_reach hR)
        · have hgi : g i = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω := by
            dsimp only [g, G]; rw [hi3, if_neg (by omega), if_pos rfl]
          have hgj : g j = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1 := by
            dsimp only [g, G]; rw [hj4, if_neg (by omega), if_neg (by omega)]
          rw [hgi, hgj]
          exact rowOne_omegaSqPlusOmega_reach hR
      · rw [E'_fanTwo_rel2 hi hj] at hrel
        rw [congrArg g (Fin.ext hrel)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
    have hG4 : G 4 = (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1 := by
      dsimp only [G]; rw [if_neg (by omega), if_neg (by omega)]
    have hgreat : IsGreatest (Set.range g) ((ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1) := by
      refine ⟨⟨⟨4, by omega⟩, hG4⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact hG4 ▸ hGle i.val 4 (by have := i.2; omega) (by omega)
    exact (valueIs_canonical hR hpat).2 ⟨g, hcov, hgreat⟩
  · obtain ⟨f, hcov, hgreat⟩ := (valueIs_canonical hR hpat).1
    let p0 : Fin (size (E' fanTwo)) := ⟨0, by omega⟩
    let p2 : Fin (size (E' fanTwo)) := ⟨2, by omega⟩
    let p3 : Fin (size (E' fanTwo)) := ⟨3, by omega⟩
    let p4 : Fin (size (E' fanTwo)) := ⟨4, by omega⟩
    have hstep2 : f p0 + 2 ≤ f p2 := by
      simpa [p0, p2] using strictMono_add_nat hcov.1 2 (by omega)
    have hr02 : RnWilken313.rows 1 (f p0) (f p2) :=
      hcov.2 1 (by decide) p0 p2 ((E'_fanTwo_rel1 (by omega) (by omega)).2 (Or.inr (Or.inl ⟨rfl, le_rfl⟩)))
    have h0 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) ≤ f p0 :=
      omega_sq_le_of_rowOne_two_step hR hstep2 hr02
    have h0_lt_3 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) < f p3 :=
      h0.trans_lt (hcov.1 (by show 0 < 3; omega))
    have h3_lt_4 : f p3 < f p4 := hcov.1 (by show 3 < 4; omega)
    have hr34 : RnWilken313.rows 1 (f p3) (f p4) :=
      hcov.2 1 (by decide) p3 p4 ((E'_fanTwo_rel1 (by omega) (by omega)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have h3 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω ≤ f p3 :=
      omega_sq_add_omega_le_of_rowOne_above hR h0_lt_3 h3_lt_4 hr34
    have h4 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1 ≤ f p4 := by
      rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (h3.trans_lt h3_lt_4)
    exact h4.trans (hgreat.2 ⟨p4, rfl⟩)

/-- **Necessity of `NoEmptyUnit` for `E'`:**
`U.unit .nil .nil` (rank `1`) has literally the same `E'`-code as `U.unit .nil (leaves 1)`
(rank `ε₀`), with value `B 0 = ε₀ · (ω + 1)`. -/
theorem E'_emptyUnit_eq : E' (.unit .nil .nil) = E' (.unit .nil (leaves 1)) := rfl

theorem t_emptyUnit : U.t (.unit .nil .nil) = 1 := by
  simp [U.t, J_zero]

/-! ### 3. Full cure of A-R1084's 2-parameter leaf-init obstruction -/

/-- The 2-parameter leaf-init unit family generalizing A-R1084's `constRankUnit a = leafInitUnit a 0`. -/
def leafInitUnit (a k : ℕ) : U := .unit (leaves a) (leaves (k + 1))

/-- Rooted version (`child .nil (leafInitUnit a k)`). -/
def rootedLeafInitUnit (a k : ℕ) : U := .child .nil (leafInitUnit a k)

theorem leafInitUnit_zero (a : ℕ) : leafInitUnit a 0 = constRankUnit a := rfl

theorem leafInitUnit_noEmptyUnit (a k : ℕ) : NoEmptyUnit (leafInitUnit a k) := by
  refine ⟨by simp [leaves, U.rep], leaves_noEmptyUnit a, leaves_noEmptyUnit (k + 1)⟩

theorem rootedLeafInitUnit_noEmptyUnit (a k : ℕ) : NoEmptyUnit (rootedLeafInitUnit a k) :=
  ⟨trivial, leafInitUnit_noEmptyUnit a k⟩

private theorem J_mono_arg : ∀ (k : ℕ) {a b : Ordinal.{0}}, a ≤ b → J (k : Ordinal.{0}) a ≤ J (k : Ordinal.{0}) b
  | 0, _, _, h => J0_mono h
  | k + 1, a, b, h => by
    rw [Nat.cast_succ, J_add_one, J_add_one]
    refine Ordinal.iSup_le (fun n => ?_)
    have hiter : ∀ m, (J (k : Ordinal.{0}))^[m] a ≤ (J (k : Ordinal.{0}))^[m] b := by
      intro m
      induction m with
      | zero => exact h
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact J_mono_arg k ih
    exact (hiter n).trans (Ordinal.le_iSup (fun m => (J (k : Ordinal.{0}))^[m] b) n)

private theorem J_iter_mono_arg (k m : ℕ) {a b : Ordinal.{0}} (h : a ≤ b) :
    (J (k : Ordinal.{0}))^[m] a ≤ (J (k : Ordinal.{0}))^[m] b := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact J_mono_arg k ih

private theorem J_eq_zero_of_lt_succ : ∀ (k : ℕ) {x : Ordinal.{0}},
    x < J ((k + 1 : ℕ) : Ordinal.{0}) 0 →
      J ((k + 1 : ℕ) : Ordinal.{0}) x = J ((k + 1 : ℕ) : Ordinal.{0}) 0 := by
  intro k x hx
  apply le_antisymm
  · simp only [Nat.cast_succ, J_add_one] at hx ⊢
    obtain ⟨M, hM⟩ := Ordinal.lt_iSup_iff.1 hx
    refine Ordinal.iSup_le (fun m => ?_)
    have h1 : (J (k : Ordinal.{0}))^[m] x ≤ (J (k : Ordinal.{0}))^[m] ((J (k : Ordinal.{0}))^[M] 0) :=
      J_iter_mono_arg k m hM.le
    rw [← Function.iterate_add_apply] at h1
    exact h1.trans (Ordinal.le_iSup (fun n => (J (k : Ordinal.{0}))^[n] 0) (m + M))
  · exact J_mono_arg (k + 1) bot_le

theorem J_le_succ (k : ℕ) (x : Ordinal.{0}) :
    J (k : Ordinal.{0}) x ≤ J ((k + 1 : ℕ) : Ordinal.{0}) x := by
  rw [Nat.cast_succ, J_add_one]
  simpa using Ordinal.le_iSup (fun n => (J (k : Ordinal.{0}))^[n] x) 1

private theorem J_mono_level {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : Ordinal.{0}) :
    J (k₁ : Ordinal.{0}) x ≤ J (k₂ : Ordinal.{0}) x := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (J_le_succ _ x)

private theorem omega0_opow_J_succ (k : ℕ) :
    (ω : Ordinal.{0}) ^ (J ((k + 1 : ℕ) : Ordinal.{0}) 0) = J ((k + 1 : ℕ) : Ordinal.{0}) 0 := by
  have h_le : J ((k + 1 : ℕ) : Ordinal.{0}) 0 ≤ (ω : Ordinal.{0}) ^ (J ((k + 1 : ℕ) : Ordinal.{0}) 0) :=
    Ordinal.right_le_opow _ one_lt_omega0
  apply le_antisymm _ h_le
  rw [Nat.cast_succ, J_add_one]
  have hstep : ∀ y : Ordinal.{0}, (ω : Ordinal.{0}) ^ y ≤ J (k : Ordinal.{0}) y := fun y =>
    (by rw [J_zero]; exact le_add_self :
      (ω : Ordinal.{0}) ^ y ≤ J (0 : Ordinal.{0}) y).trans (J_mono_level (Nat.zero_le k) y)
  have hlim : Order.IsSuccLimit (⨆ n : ℕ, (J (k : Ordinal.{0}))^[n] 0) := by
    refine ⟨?_, ?_⟩
    · intro hmin
      have hpos : (0 : Ordinal.{0}) < (J (k : Ordinal.{0}))^[1] 0 :=
        (Ordinal.opow_pos (0 : Ordinal.{0}) omega0_pos).trans_le (hstep 0)
      exact (hpos.trans_le (Ordinal.le_iSup (fun n => (J (k : Ordinal.{0}))^[n] 0) 1)).not_ge
        (hmin bot_le)
    · intro x hcov
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hcov.lt
      have hsucc : Order.succ x ≤ (J (k : Ordinal.{0}))^[n] 0 := Order.succ_le_of_lt hn
      have hlt_next : (J (k : Ordinal.{0}))^[n] 0 < (J (k : Ordinal.{0}))^[n + 1] 0 := by
        rw [Function.iterate_succ_apply']
        have hy : (J (k : Ordinal.{0}))^[n] 0 < J (0 : Ordinal.{0}) ((J (k : Ordinal.{0}))^[n] 0) := by
          rw [J_zero]
          exact lt_add_of_pos_right _ (Ordinal.opow_pos _ omega0_pos)
        exact hy.trans_le (J_mono_level (Nat.zero_le k) _)
      have hlt_sup : Order.succ x < ⨆ m : ℕ, (J (k : Ordinal.{0}))^[m] 0 :=
        (hsucc.trans_lt hlt_next).trans_le (Ordinal.le_iSup (fun m => (J (k : Ordinal.{0}))^[m] 0) (n + 1))
      exact (hcov.succ_eq ▸ hlt_sup).false
  refine (Ordinal.isNormal_opow one_lt_omega0).mem_lowerBounds_upperBounds_of_isSuccLimit hlim ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
  calc (ω : Ordinal.{0}) ^ x
      ≤ (ω : Ordinal.{0}) ^ ((J (k : Ordinal.{0}))^[n] 0) :=
        Ordinal.opow_le_opow_right omega0_pos hn.le
    _ ≤ J (k : Ordinal.{0}) ((J (k : Ordinal.{0}))^[n] 0) := hstep _
    _ = (J (k : Ordinal.{0}))^[n + 1] 0 := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ ⨆ m : ℕ, (J (k : Ordinal.{0}))^[m] 0 := Ordinal.le_iSup (fun m => (J (k : Ordinal.{0}))^[m] 0) (n + 1)

private theorem source_t_eq_J (k : ℕ) :
    U.t (RnLimitRowCode.source k) = J ((k + 1 : ℕ) : Ordinal.{0}) 0 := by
  rw [RnLimitRowCode.source_value k, omega0_opow_J_succ k, omega0_opow_J_succ k]

theorem J_nat_eq_zero (k a : ℕ) :
    J ((k + 1 : ℕ) : Ordinal.{0}) (a : Ordinal.{0}) = J ((k + 1 : ℕ) : Ordinal.{0}) 0 := by
  have hlt1 : (a : Ordinal.{0}) < J ((1 : ℕ) : Ordinal.{0}) 0 := by
    have h1 : J ((1 : ℕ) : Ordinal.{0}) 0 = ε₀ := by simpa using J_one_nat 0
    rw [h1]
    exact (Ordinal.natCast_lt_omega0 a).trans (Ordinal.omega0_lt_epsilon 0)
  have hlt : (a : Ordinal.{0}) < J ((k + 1 : ℕ) : Ordinal.{0}) 0 :=
    hlt1.trans_le (J_mono_level (by omega : 1 ≤ k + 1) 0)
  exact J_eq_zero_of_lt_succ k hlt

theorem t_leafInitUnit (a k : ℕ) :
    U.t (leafInitUnit a k) = U.t (RnLimitRowCode.source k) := by
  rw [leafInitUnit, U.t, leaves_value, leaves_value, J_nat_eq_zero k a, source_t_eq_J k]

theorem t_rootedLeafInitUnit (a k : ℕ) :
    U.t (rootedLeafInitUnit a k) = U.t (RnLimitRowCode.source k) := by
  rw [rootedLeafInitUnit, U.t, U.t, zero_add, t_leafInitUnit, source_t_eq_J k, omega0_opow_J_succ k]

private theorem dropFirst_leaves_succ : ∀ k : ℕ, dropFirst (leaves (k + 1)) = leaves k
  | 0 => rfl
  | k + 1 => by
    show dropFirst (.child (leaves (k + 1)) .nil) = .child (leaves k) .nil
    cases k with
    | zero => rfl
    | succ k =>
      change U.child (dropFirst (leaves (k + 2))) .nil = U.child (leaves (k + 1)) .nil
      rw [dropFirst_leaves_succ (k + 1)]

theorem N_leafInitUnit (a k : ℕ) :
    N (leafInitUnit a k) = .unit (leaves a) (leaves k) := by
  show U.unit (N (leaves a)) (dropFirst (N (leaves (k + 1)))) = U.unit (leaves a) (leaves k)
  rw [N_leaves a, N_leaves (k + 1), dropFirst_leaves_succ k]

theorem N_rootedLeafInitUnit (a k : ℕ) :
    N (rootedLeafInitUnit a k) = .child .nil (.unit (leaves a) (leaves k)) := by
  show U.child (N .nil) (strip (leafInitUnit a k)) = _
  change U.child .nil (N (leafInitUnit a k)) = _
  rw [N_leafInitUnit]

theorem lay'_leafInitUnit (a k : ℕ) :
    lay' (N (leafInitUnit a k)) =
      (a + 1 + k, a + 1) :: (List.replicate a (0, 0) ++ (0, 0) :: List.replicate k (0, 0)) := by
  rw [N_leafInitUnit]
  simp [lay', lay'_leaves]

theorem lay'_rootedLeafInitUnit (a k : ℕ) :
    lay' (N (rootedLeafInitUnit a k)) =
      (a + 2 + k, 0) :: (a + 1 + k, a + 1) ::
        (List.replicate a (0, 0) ++ (0, 0) :: List.replicate k (0, 0)) := by
  rw [N_rootedLeafInitUnit]
  simp only [lay', List.nil_append, lay'_leaves, List.length_cons, List.length_append,
    List.length_replicate]
  congr 1; congr 1; omega

theorem lay'_leafInitUnit_length (a k : ℕ) :
    (lay' (N (leafInitUnit a k))).length = a + k + 2 := by
  rw [lay'_leafInitUnit]; simp; omega

theorem lay'_rootedLeafInitUnit_length (a k : ℕ) :
    (lay' (N (rootedLeafInitUnit a k))).length = a + k + 3 := by
  rw [lay'_rootedLeafInitUnit]; simp; omega

theorem E'_leafInitUnit_size (a k : ℕ) : size (E' (leafInitUnit a k)) = a + k + 2 := by
  rw [E', layCode'_size, lay'_leafInitUnit_length]

theorem E'_rootedLeafInitUnit_size (a k : ℕ) : size (E' (rootedLeafInitUnit a k)) = a + k + 3 := by
  rw [E', layCode'_size, lay'_rootedLeafInitUnit_length]

private theorem tail_getD_zero (a k i : ℕ) :
    (List.replicate a (0, 0) ++ (0, 0) :: List.replicate k (0, 0)).getD i (0, 0) = (0, 0) := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < a
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos hi]; rfl
  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    rcases Nat.eq_or_lt_of_le (show a ≤ i by omega) with rfl | hgt
    · simp
    · rw [show i - a = (i - a - 1) + 1 by omega, List.getElem?_cons_succ]
      by_cases hk : i - a - 1 < k
      · rw [List.getElem?_replicate, if_pos hk]; rfl
      · rw [List.getElem?_replicate, if_neg hk]; rfl

private theorem lay'_leafInitUnit_rel1 {a k i j : ℕ} (hi : i < a + k + 2) (hj : j < a + k + 2) :
    rel (E' (leafInitUnit a k)) 1 i j ↔ i = j ∨ i = 0 := by
  have hlen := lay'_leafInitUnit_length a k
  rw [E', layCode'_one (hlen ▸ hi) (hlen ▸ hj)]
  unfold R1' sp'
  rw [lay'_leafInitUnit]
  cases i with
  | zero => simp; omega
  | succ i =>
    rw [List.getD_cons_succ, tail_getD_zero]
    simp; omega

private theorem lay'_leafInitUnit_rel2 {a k i j : ℕ} (hi : i < a + k + 2) (hj : j < a + k + 2) :
    rel (E' (leafInitUnit a k)) 2 i j ↔ i = j ∨ (i = 0 ∧ j = a + 1) := by
  have hlen := lay'_leafInitUnit_length a k
  rw [E', layCode'_two (hlen ▸ hi) (hlen ▸ hj)]
  unfold R2' tg'
  rw [lay'_leafInitUnit]
  cases i with
  | zero => simp
  | succ i =>
    rw [List.getD_cons_succ, tail_getD_zero]
    simp

private theorem lay'_rootedLeafInitUnit_rel1 {a k i j : ℕ}
    (hi : i < a + k + 3) (hj : j < a + k + 3) :
    rel (E' (rootedLeafInitUnit a k)) 1 i j ↔ i = j ∨ i = 0 ∨ (i = 1 ∧ 1 ≤ j) := by
  have hlen := lay'_rootedLeafInitUnit_length a k
  rw [E', layCode'_one (hlen ▸ hi) (hlen ▸ hj)]
  unfold R1' sp'
  rw [lay'_rootedLeafInitUnit]
  cases i with
  | zero => simp; omega
  | succ i =>
    cases i with
    | zero => simp; omega
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ, tail_getD_zero]
      simp; omega

private theorem lay'_rootedLeafInitUnit_rel2 {a k i j : ℕ}
    (hi : i < a + k + 3) (hj : j < a + k + 3) :
    rel (E' (rootedLeafInitUnit a k)) 2 i j ↔ i = j ∨ (i = 1 ∧ j = a + 2) := by
  have hlen := lay'_rootedLeafInitUnit_length a k
  rw [E', layCode'_two (hlen ▸ hi) (hlen ▸ hj)]
  unfold R2' tg'
  rw [lay'_rootedLeafInitUnit]
  cases i with
  | zero => simp
  | succ i =>
    cases i with
    | zero => simp; omega
    | succ i =>
      rw [List.getD_cons_succ, List.getD_cons_succ, tail_getD_zero]
      simp

theorem E'_leafInitUnit_pattern (a k : ℕ) : pattern 2 (E' (leafInitUnit a k)) := by
  refine ⟨by rw [E'_leafInitUnit_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_leafInitUnit_size] at hx hy hz
  have hz0 (u v : ℕ) : rel (E' (leafInitUnit a k)) 0 u v ↔ u ≤ v := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, lay'_leafInitUnit_rel1 hx hx, lay'_leafInitUnit_rel1 hx hy,
      lay'_leafInitUnit_rel1 hy hz, lay'_leafInitUnit_rel1 hx hz, hz0,
      true_or, true_and]
    omega
  · simp only [show 1 + 1 = 2 from rfl, lay'_leafInitUnit_rel2 hx hx,
      lay'_leafInitUnit_rel2 hx hy, lay'_leafInitUnit_rel2 hy hz,
      lay'_leafInitUnit_rel2 hx hz, lay'_leafInitUnit_rel1 hx hy,
      lay'_leafInitUnit_rel1 hy hz, true_or, true_and]
    omega

theorem E'_rootedLeafInitUnit_pattern (a k : ℕ) : pattern 2 (E' (rootedLeafInitUnit a k)) := by
  refine ⟨by rw [E'_rootedLeafInitUnit_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_rootedLeafInitUnit_size] at hx hy hz
  have hz0 (u v : ℕ) : rel (E' (rootedLeafInitUnit a k)) 0 u v ↔ u ≤ v := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, lay'_rootedLeafInitUnit_rel1 hx hx, lay'_rootedLeafInitUnit_rel1 hx hy,
      lay'_rootedLeafInitUnit_rel1 hy hz, lay'_rootedLeafInitUnit_rel1 hx hz, hz0,
      true_or, true_and]
    omega
  · simp only [show 1 + 1 = 2 from rfl, lay'_rootedLeafInitUnit_rel2 hx hx,
      lay'_rootedLeafInitUnit_rel2 hx hy, lay'_rootedLeafInitUnit_rel2 hy hz,
      lay'_rootedLeafInitUnit_rel2 hx hz, lay'_rootedLeafInitUnit_rel1 hx hy,
      lay'_rootedLeafInitUnit_rel1 hy hz, true_or, true_and]
    omega

private theorem add_nat_lt_of_rowTwo {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c b : Ordinal.{0}} (hcb : c < b) (hp : rows 2 c b) :
    ∀ m : ℕ, c + (m : Ordinal.{0}) < b
  | 0 => by simpa using hcb
  | m + 1 => by
    have hb_lim : Order.IsSuccLimit b :=
      strict_higher_row_target_isLimit hR (le_refl 2) (by decide) hcb hp
    have ih := add_nat_lt_of_rowTwo hR hcb hp m
    rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one]
    exact hb_lim.succ_lt ih

theorem E'_leafInitUnit_le (a k : ℕ) :
    canonicalValue 2 (E' (leafInitUnit a k)) ≤ RnLimitRowCode.value k := by
  have hR := RnWilken313.presents_rows
  obtain ⟨r, c, b, _, hcb, _, hc, hp, hv⟩ := RnWilkenLandmarksSibling.value_pair hR k
  have hsz := E'_leafInitUnit_size a k
  let G : ℕ → Ordinal.{0} := fun i =>
    if i ≤ a then c + (i : Ordinal.{0}) else b + ((i - (a + 1) : ℕ) : Ordinal.{0})
  let g : Fin (size (E' (leafInitUnit a k))) → Ordinal.{0} := fun i => G i.val
  have hG0 : G 0 = c := by dsimp only [G]; rw [if_pos (Nat.zero_le _), Nat.cast_zero, add_zero]
  have hGtop : G (a + k + 1) = b + (k : Ordinal.{0}) := by
    dsimp only [G]; rw [if_neg (by omega), show a + k + 1 - (a + 1) = k by omega]
  have hGlt : ∀ i j, i < j → G i < G j := by
    intro i j hij
    dsimp only [G]
    by_cases hi : i ≤ a
    · by_cases hj : j ≤ a
      · rw [if_pos hi, if_pos hj]; exact (add_lt_add_iff_left _).2 (Nat.cast_lt.2 hij)
      · rw [if_pos hi, if_neg hj]
        exact (add_nat_lt_of_rowTwo hR hcb hp i).trans_le le_self_add
    · have hj : ¬ j ≤ a := by omega
      rw [if_neg hi, if_neg hj]
      exact (add_lt_add_iff_left _).2 (Nat.cast_lt.2 (by omega))
  have hGle : ∀ i j, i ≤ j → G i ≤ G j := fun i j hij => by
    rcases hij.lt_or_eq with h | rfl
    · exact (hGlt i j h).le
    · exact le_rfl
  have hcov : covers RnWilken313.rows 2 (E' (leafInitUnit a k)) g := by
    refine ⟨fun i j hij => hGlt i.val j.val hij, ?_⟩
    intro r' hr' i j hrel
    have hi : i.val < a + k + 2 := by have := i.2; omega
    have hj : j.val < a + k + 2 := by have := j.2; omega
    rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
    · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
      exact (hR.1 _ _).2 (hGle i.val j.val hle)
    · rw [lay'_leafInitUnit_rel1 hi hj] at hrel
      rcases hrel with hij | hi0
      · rw [congrArg g (Fin.ext hij)]
        exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
          (RnExtentGap.second_refl_of_presents hR (by decide) _)
      · have hgi : g i = c := by dsimp only [g]; rw [hi0, hG0]
        have hgj_ge : c ≤ g j := hG0 ▸ hGle 0 j.val (Nat.zero_le _)
        have hgj_le : g j ≤ b + (k : Ordinal.{0}) := hGtop ▸ hGle j.val (a + k + 1) (by omega)
        rw [hgi]
        exact Proofs.N61.rowOne_between hR (by decide) hgj_ge hgj_le hc
    · rw [lay'_leafInitUnit_rel2 hi hj] at hrel
      rcases hrel with hij | ⟨hi0, hj1⟩
      · rw [congrArg g (Fin.ext hij)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
      · have hgi : g i = c := by dsimp only [g]; rw [hi0, hG0]
        have hgj : g j = b := by
          dsimp only [g, G]; rw [hj1, if_neg (by omega), Nat.sub_self, Nat.cast_zero, add_zero]
        rw [hgi, hgj]; exact hp
  have hgreat : IsGreatest (Set.range g) (b + (k : Ordinal.{0})) := by
    refine ⟨⟨⟨a + k + 1, by omega⟩, hGtop⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hGtop ▸ hGle i.val (a + k + 1) (by have := i.2; omega)
  rw [hv]
  exact (valueIs_canonical hR (E'_leafInitUnit_pattern a k)).2 ⟨g, hcov, hgreat⟩

theorem E'_rootedLeafInitUnit_le (a k : ℕ) :
    canonicalValue 2 (E' (rootedLeafInitUnit a k)) ≤ RnLimitRowCode.value k := by
  have hR := RnWilken313.presents_rows
  obtain ⟨r, c, b, hrc, hcb, hr, hc, hp, hv⟩ := RnWilkenLandmarksSibling.value_pair hR k
  have hsz := E'_rootedLeafInitUnit_size a k
  let G : ℕ → Ordinal.{0} := fun i =>
    if i = 0 then r
    else if i ≤ a + 1 then c + ((i - 1 : ℕ) : Ordinal.{0})
    else b + ((i - (a + 2) : ℕ) : Ordinal.{0})
  let g : Fin (size (E' (rootedLeafInitUnit a k))) → Ordinal.{0} := fun i => G i.val
  have hG0 : G 0 = r := by dsimp only [G]; rw [if_pos rfl]
  have hG1 : G 1 = c := by
    dsimp only [G]; rw [if_neg (by omega), if_pos (by omega), Nat.sub_self, Nat.cast_zero, add_zero]
  have hGtop : G (a + k + 2) = b + (k : Ordinal.{0}) := by
    dsimp only [G]; rw [if_neg (by omega), if_neg (by omega), show a + k + 2 - (a + 2) = k by omega]
  have hGlt : ∀ i j, i < j → G i < G j := by
    intro i j hij
    dsimp only [G]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_neg (by omega)]
      by_cases hj : j ≤ a + 1
      · rw [if_pos hj]; exact hrc.trans_le le_self_add
      · rw [if_neg hj]; exact (hrc.trans hcb).trans_le le_self_add
    · have hj0 : j ≠ 0 := by omega
      rw [if_neg hi0, if_neg hj0]
      by_cases hi : i ≤ a + 1
      · by_cases hj : j ≤ a + 1
        · rw [if_pos hi, if_pos hj]; exact (add_lt_add_iff_left _).2 (Nat.cast_lt.2 (by omega))
        · rw [if_pos hi, if_neg hj]
          exact (add_nat_lt_of_rowTwo hR hcb hp (i - 1)).trans_le le_self_add
      · have hj : ¬ j ≤ a + 1 := by omega
        rw [if_neg hi, if_neg hj]
        exact (add_lt_add_iff_left _).2 (Nat.cast_lt.2 (by omega))
  have hGle : ∀ i j, i ≤ j → G i ≤ G j := fun i j hij => by
    rcases hij.lt_or_eq with h | rfl
    · exact (hGlt i j h).le
    · exact le_rfl
  have hcov : covers RnWilken313.rows 2 (E' (rootedLeafInitUnit a k)) g := by
    refine ⟨fun i j hij => hGlt i.val j.val hij, ?_⟩
    intro r' hr' i j hrel
    have hi : i.val < a + k + 3 := by have := i.2; omega
    have hj : j.val < a + k + 3 := by have := j.2; omega
    rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
    · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
      exact (hR.1 _ _).2 (hGle i.val j.val hle)
    · rw [lay'_rootedLeafInitUnit_rel1 hi hj] at hrel
      rcases hrel with hij | hi0 | ⟨hi1, hj1⟩
      · rw [congrArg g (Fin.ext hij)]
        exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
          (RnExtentGap.second_refl_of_presents hR (by decide) _)
      · have hgi : g i = r := by dsimp only [g]; rw [hi0, hG0]
        have hgj_ge : r ≤ g j := hG0 ▸ hGle 0 j.val (Nat.zero_le _)
        have hgj_le : g j ≤ b + (k : Ordinal.{0}) := hGtop ▸ hGle j.val (a + k + 2) (by omega)
        rw [hgi]
        exact Proofs.N61.rowOne_between hR (by decide) hgj_ge hgj_le hr
      · have hgi : g i = c := by dsimp only [g]; rw [hi1, hG1]
        have hgj_ge : c ≤ g j := hG1 ▸ hGle 1 j.val hj1
        have hgj_le : g j ≤ b + (k : Ordinal.{0}) := hGtop ▸ hGle j.val (a + k + 2) (by omega)
        rw [hgi]
        exact Proofs.N61.rowOne_between hR (by decide) hgj_ge hgj_le hc
    · rw [lay'_rootedLeafInitUnit_rel2 hi hj] at hrel
      rcases hrel with hij | ⟨hi1, hj2⟩
      · rw [congrArg g (Fin.ext hij)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
      · have hgi : g i = c := by dsimp only [g]; rw [hi1, hG1]
        have hgj : g j = b := by
          dsimp only [g, G]; rw [hj2, if_neg (by omega), if_neg (by omega), Nat.sub_self,
            Nat.cast_zero, add_zero]
        rw [hgi, hgj]; exact hp
  have hgreat : IsGreatest (Set.range g) (b + (k : Ordinal.{0})) := by
    refine ⟨⟨⟨a + k + 2, by omega⟩, hGtop⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hGtop ▸ hGle i.val (a + k + 2) (by have := i.2; omega)
  rw [hv]
  exact (valueIs_canonical hR (E'_rootedLeafInitUnit_pattern a k)).2 ⟨g, hcov, hgreat⟩

/-- Lower bound helper: any code containing a `<₂`-pair `s <₂ t` with `s <_1` the top `k` points
`t < p_1 < ... < p_k` has canonical value at least `B k = RnLimitRowCode.value k`. -/
private theorem B_le_of_pair_tail {c : ℕ} (hpat : pattern 2 c) (k : ℕ)
    {s t : ℕ} (ht : t + k < size c) (hst : s < t)
    (h1 : ∀ j, j ≤ k → rel c 1 s (t + j))
    (h2 : rel c 2 s t) :
    RnLimitRowCode.value k ≤ canonicalValue 2 c := by
  have hR := RnWilken313.presents_rows
  obtain ⟨f, hcov, hgreat⟩ := (valueIs_canonical hR hpat).1
  let ps : Fin (size c) := ⟨s, by omega⟩
  let pt : Fin (size c) := ⟨t, by omega⟩
  have hst_f : f ps < f pt := hcov.1 (by show s < t; omega)
  have hr2 : RnWilken313.rows 2 (f ps) (f pt) := hcov.2 2 le_rfl ps pt h2
  have hpos : 0 < f ps := (strict_row_source_isLimit hR (by decide) (by decide) hst_f hr2).bot_lt
  obtain ⟨r, _, hrc, hr1⟩ :=
    RnCarlsonWilkenTracking.rowTwo_source_cofinal_rowOne hR (by decide) le_rfl hst_f hr2 0 hpos
  have hsk : RnWilken313.rows 1 (f ps) (f ⟨t + k, ht⟩) :=
    hcov.2 1 (by decide) ps ⟨t + k, ht⟩ (h1 k le_rfl)
  have hrk : RnWilken313.rows 1 r (f ⟨t + k, ht⟩) :=
    Proofs.N61.rowOne_transitive hR (by decide) hr1 hsk
  have hsz_sib : size (RnLimitRowCode.siblingCode k) = 3 + k := RnLimitRowCode.siblingCode_size k
  let G : ℕ → Ordinal.{0} := fun i =>
    if i = 0 then r
    else if i = 1 then f ps
    else if h : t + (i - 2) < size c then f ⟨t + (i - 2), h⟩ else 0
  have G0 : G 0 = r := by simp [G]
  have G1 : G 1 = f ps := by simp [G]
  have Gtail : ∀ (i : ℕ) (_ : 2 ≤ i) (_ : i < 3 + k), G i = f ⟨t + (i - 2), by omega⟩ :=
    fun i h2 hlt => by
      dsimp only [G]; rw [if_neg (by omega), if_neg (by omega), dif_pos (by omega)]
  have Glt : ∀ a b, a < b → b < 3 + k → G a < G b := by
    intro a b hab hb
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [G0]
      by_cases hb1 : b = 1
      · rw [hb1, G1]; exact hrc
      · rw [Gtail b (by omega) hb]
        exact hrc.trans (hcov.1 (by show s < t + (b - 2); omega))
    · by_cases ha1 : a = 1
      · rw [ha1, G1, Gtail b (by omega) hb]
        exact hcov.1 (by show s < t + (b - 2); omega)
      · rw [Gtail a (by omega) (by omega), Gtail b (by omega) hb]
        exact hcov.1 (by show t + (a - 2) < t + (b - 2); omega)
  have Gle : ∀ a b, a ≤ b → b < 3 + k → G a ≤ G b := fun a b hab hb => by
    rcases hab.lt_or_eq with h | rfl
    · exact (Glt a b h hb).le
    · exact le_rfl
  let g : Fin (size (RnLimitRowCode.siblingCode k)) → Ordinal.{0} := fun i => G i.val
  have hcov_sib : covers RnWilken313.rows 2 (RnLimitRowCode.siblingCode k) g := by
    refine ⟨fun i j hij => Glt i.val j.val hij (by have := j.2; omega), ?_⟩
    intro r' hr' i j hrel
    have hi : i.val < 3 + k := by have := i.2; omega
    have hj : j.val < 3 + k := by have := j.2; omega
    rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
    · have hle : i.val ≤ j.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
      exact (hR.1 _ _).2 (Gle i.val j.val hle hj)
    · rw [RnLimitRowCode.siblingCode_first hi hj] at hrel
      obtain ⟨hle, hij | hi01⟩ := hrel
      · rw [congrArg g (Fin.ext hij)]
        exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
          (RnExtentGap.second_refl_of_presents hR (by decide) _)
      · rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1
        · have hgi : g i = r := by dsimp only [g]; rw [hi0, G0]
          have hgj_ge : r ≤ g j := G0 ▸ Gle 0 j.val (Nat.zero_le _) hj
          have hgj_le : g j ≤ f ⟨t + k, ht⟩ := by
            have htop : G (2 + k) = f ⟨t + k, ht⟩ := by
              rw [Gtail (2 + k) (by omega) (by omega)]
              exact congrArg f (Fin.ext (by simp))
            exact htop ▸ Gle j.val (2 + k) (by omega) (by omega)
          rw [hgi]
          exact Proofs.N61.rowOne_between hR (by decide) hgj_ge hgj_le hrk
        · have hgi : g i = f ps := by dsimp only [g]; rw [hi1, G1]
          by_cases hj1' : j.val = 1
          · have hgj : g j = f ps := by dsimp only [g]; rw [hj1', G1]
            rw [hgi, hgj]
            exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
              (RnExtentGap.second_refl_of_presents hR (by decide) _)
          · have hgj : g j = f ⟨t + (j.val - 2), by omega⟩ := by
              dsimp only [g]; exact Gtail j.val (by omega) hj
            rw [hgi, hgj]
            exact hcov.2 1 (by decide) ps ⟨t + (j.val - 2), by omega⟩ (h1 (j.val - 2) (by omega))
    · rw [RnLimitRowCode.siblingCode_second hi hj] at hrel
      rcases hrel with hij | ⟨hi1, hj2⟩
      · rw [congrArg g (Fin.ext hij)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
      · have hgi : g i = f ps := by dsimp only [g]; rw [hi1, G1]
        have hgj : g j = f pt := by
          dsimp only [g]; rw [hj2, Gtail 2 le_rfl (by omega)]
          exact congrArg f (Fin.ext (by simp [pt]))
        rw [hgi, hgj]; exact hr2
  have hGtop : G (2 + k) = f ⟨t + k, ht⟩ := by
    rw [Gtail (2 + k) (by omega) (by omega)]
    exact congrArg f (Fin.ext (by simp))
  have hgreat_sib : IsGreatest (Set.range g) (f ⟨t + k, ht⟩) := by
    refine ⟨⟨⟨2 + k, by omega⟩, hGtop⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hGtop ▸ Gle i.val (2 + k) (by have := i.2; omega) (by omega)
  have hval : canonicalValue 2 (RnLimitRowCode.siblingCode k) ≤ f ⟨t + k, ht⟩ :=
    (valueIs_canonical hR (RnLimitRowCode.siblingCode_pattern k)).2 ⟨g, hcov_sib, hgreat_sib⟩
  change canonicalValue 2 (RnLimitRowCode.siblingCode k) ≤ canonicalValue 2 c
  exact hval.trans (hgreat.2 ⟨⟨t + k, ht⟩, rfl⟩)

/-- **Full cure of A-R1084's 2-parameter leaf-init obstruction:**
for every `a, k : ℕ`, `canonicalValue 2 (E' (leafInitUnit a k)) = RnLimitRowCode.value k`. -/
theorem E'_leafInitUnit_value (a k : ℕ) :
    canonicalValue 2 (E' (leafInitUnit a k)) = RnLimitRowCode.value k := by
  apply le_antisymm (E'_leafInitUnit_le a k)
  refine B_le_of_pair_tail (E'_leafInitUnit_pattern a k) k (s := 0) (t := a + 1)
    (by rw [E'_leafInitUnit_size]; omega) (by omega) ?_ ?_
  · intro j hj
    exact (lay'_leafInitUnit_rel1 (by omega) (by omega)).2 (Or.inr rfl)
  · exact (lay'_leafInitUnit_rel2 (by omega) (by omega)).2 (Or.inr ⟨rfl, rfl⟩)

/-- Rooted version: `canonicalValue 2 (E' (rootedLeafInitUnit a k)) = RnLimitRowCode.value k`. -/
theorem E'_rootedLeafInitUnit_value (a k : ℕ) :
    canonicalValue 2 (E' (rootedLeafInitUnit a k)) = RnLimitRowCode.value k := by
  apply le_antisymm (E'_rootedLeafInitUnit_le a k)
  refine B_le_of_pair_tail (E'_rootedLeafInitUnit_pattern a k) k (s := 1) (t := a + 2)
    (by rw [E'_rootedLeafInitUnit_size]; omega) (by omega) ?_ ?_
  · intro j hj
    exact (lay'_rootedLeafInitUnit_rel1 (by omega) (by omega)).2 (Or.inr (Or.inr ⟨rfl, by omega⟩))
  · exact (lay'_rootedLeafInitUnit_rel2 (by omega) (by omega)).2 (Or.inr ⟨rfl, rfl⟩)

/-- A-R1084's `constRankUnit n = leafInitUnit n 0` collapses to `B 0 = ε₀ · (ω + 1)` under `E'`. -/
theorem E'_constRankUnit_cured (n : ℕ) :
    canonicalValue 2 (E' (constRankUnit n)) = RnLimitRowCode.value 0 :=
  E'_leafInitUnit_value n 0

/-- **Necessity of `NoEmptyUnit` for `E'` (strict order reversal against `fan 1`):**
`U.unit .nil .nil` has rank `1 < ω = U.t (fan 1)` while its `E'`-value is `B 0 = ε₀ · (ω + 1) > ω + 1`. -/
theorem E'_emptyUnit_value :
    canonicalValue 2 (E' (.unit .nil .nil)) = RnLimitRowCode.value 0 := by
  rw [E'_emptyUnit_eq]
  exact E'_leafInitUnit_value 0 0

theorem E'_emptyUnit_reverses_fan1 :
    U.t (.unit .nil .nil) < U.t (fan 1) ∧
    canonicalValue 2 (E' (fan 1)) < canonicalValue 2 (E' (.unit .nil .nil)) := by
  refine ⟨?_, ?_⟩
  · rw [t_emptyUnit, t_fan]; simp
  · rw [E'_fan1_value, E'_emptyUnit_value, ← E'_limitRow_value 0, RnLimitRowCode.source_zero]
    have h0 : ω + 1 < ε₀ := by
      have hω : ω < ε₀ := Ordinal.omega0_lt_epsilon 0
      have h1 : (1 : Ordinal.{0}) < ε₀ :=
        (show (1 : Ordinal.{0}) < ω by simp).trans hω
      have hadd : IsPrincipal (· + ·) (ε₀ : Ordinal.{0}) := by
        have := isPrincipal_add_omega0_opow (ε₀ : Ordinal.{0})
        rwa [omega0_opow_epsilon] at this
      exact hadd hω h1
    have hrep0 : repeated 0 0 = pEp := rfl
    have hle : ε₀ ≤ canonicalValue 2 (E' pEp) := by
      have := RnNodeFaithfulBNest.eps_le_E'_repeated 0
      rw [hrep0] at this
      simpa using this
    exact h0.trans_le hle



/-! ### 4. Full cure of nested-`ε_j` inits inside higher limit-row units (`k ≥ 1`) -/

/-- Nested-`ε_j` init inside a higher limit-row unit (`k ≥ 1`). -/
def nestInitUnit (j k : ℕ) : U := .unit (repeated 0 j) (leaves (k + 1))

/-- Rooted version (`child .nil (nestInitUnit j k)`). -/
def rootedNestInitUnit (j k : ℕ) : U := .child .nil (nestInitUnit j k)

private theorem repUnit_noEmptyUnit : ∀ m : ℕ, NoEmptyUnit (U.repUnit m .nil (leaves 1))
  | 0 => trivial
  | m + 1 => ⟨by simp [leaves, U.rep], repUnit_noEmptyUnit m, leaves_noEmptyUnit 1⟩

private theorem repeated_noEmptyUnit (j : ℕ) : NoEmptyUnit (repeated 0 j) :=
  ⟨trivial, trivial, repUnit_noEmptyUnit (j + 1)⟩

theorem nestInitUnit_noEmptyUnit (j k : ℕ) : NoEmptyUnit (nestInitUnit j k) :=
  ⟨by simp [leaves, U.rep], repeated_noEmptyUnit j, leaves_noEmptyUnit (k + 1)⟩

theorem rootedNestInitUnit_noEmptyUnit (j k : ℕ) : NoEmptyUnit (rootedNestInitUnit j k) :=
  ⟨trivial, nestInitUnit_noEmptyUnit j k⟩

theorem t_nestInitUnit (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    U.t (nestInitUnit j k) = U.t (RnLimitRowCode.source k) := by
  have hlt1 : U.t (repeated 0 j) < J (2 : Ordinal.{0}) 0 := by
    have h := repeated_lt_next_limitRow 0 j
    rwa [source_t_eq_J 1] at h
  have hlt : U.t (repeated 0 j) < J ((k + 1 : ℕ) : Ordinal.{0}) 0 :=
    hlt1.trans_le (J_mono_level (show 2 ≤ k + 1 by omega) 0)
  rw [nestInitUnit, U.t, leaves_value, J_eq_zero_of_lt_succ k hlt, source_t_eq_J k]

theorem t_rootedNestInitUnit (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    U.t (rootedNestInitUnit j k) = U.t (RnLimitRowCode.source k) := by
  rw [rootedNestInitUnit, U.t, U.t, zero_add, t_nestInitUnit j hk, source_t_eq_J k,
    omega0_opow_J_succ k]

theorem N_nestInitUnit (j k : ℕ) :
    N (nestInitUnit j k) = .unit (N (repeated 0 j)) (leaves k) := by
  show U.unit (N (repeated 0 j)) (dropFirst (N (leaves (k + 1)))) = _
  rw [N_leaves (k + 1), dropFirst_leaves_succ k]

theorem N_rootedNestInitUnit (j k : ℕ) :
    N (rootedNestInitUnit j k) = .child .nil (.unit (N (repeated 0 j)) (leaves k)) := by
  show U.child (N .nil) (strip (nestInitUnit j k)) = _
  change U.child .nil (N (nestInitUnit j k)) = _
  rw [N_nestInitUnit]

theorem lay'_nestInitUnit (j k : ℕ) :
    lay' (N (nestInitUnit j k)) =
      (2 * j + 4 + k, 2 * j + 4) ::
        (lay' (N (repeated 0 j)) ++ (0, 0) :: List.replicate k (0, 0)) := by
  rw [N_nestInitUnit]
  simp only [lay', layN_length, lay'_leaves, List.length_replicate]

theorem lay'_rootedNestInitUnit (j k : ℕ) :
    lay' (N (rootedNestInitUnit j k)) =
      (2 * j + 5 + k, 0) :: (2 * j + 4 + k, 2 * j + 4) ::
        (lay' (N (repeated 0 j)) ++ (0, 0) :: List.replicate k (0, 0)) := by
  rw [N_rootedNestInitUnit]
  simp only [lay', List.nil_append, layN_length, lay'_leaves, List.length_cons,
    List.length_append, List.length_replicate]
  congr 1; congr 1; omega

theorem lay'_nestInitUnit_length (j k : ℕ) :
    (lay' (N (nestInitUnit j k))).length = 2 * j + k + 5 := by
  rw [lay'_nestInitUnit]; simp [layN_length]; omega

theorem lay'_rootedNestInitUnit_length (j k : ℕ) :
    (lay' (N (rootedNestInitUnit j k))).length = 2 * j + k + 6 := by
  rw [lay'_rootedNestInitUnit]; simp [layN_length]; omega

theorem E'_nestInitUnit_size (j k : ℕ) : size (E' (nestInitUnit j k)) = 2 * j + k + 5 := by
  rw [E', layCode'_size, lay'_nestInitUnit_length]

theorem E'_rootedNestInitUnit_size (j k : ℕ) : size (E' (rootedNestInitUnit j k)) = 2 * j + k + 6 := by
  rw [E', layCode'_size, lay'_rootedNestInitUnit_length]

private theorem nestInitUnit_getD (j k i : ℕ) :
    (lay' (N (nestInitUnit j k))).getD i (0, 0) =
      if i = 0 then (2 * j + 4 + k, 2 * j + 4)
      else if i ≤ 2 * j + 3 then (lay' (N (repeated 0 j))).getD (i - 1) (0, 0)
      else (0, 0) := by
  rw [lay'_nestInitUnit]
  cases i with
  | zero => simp
  | succ i =>
    rw [if_neg (by omega), List.getD_cons_succ]
    by_cases hi : i < 2 * j + 3
    · rw [if_pos (by omega), List.getD_append _ _ _ _ (by rw [layN_length]; exact hi)]
      simp
    · rw [if_neg (by omega), List.getD_append_right _ _ _ _ (by rw [layN_length]; omega),
        layN_length]
      rcases Nat.eq_or_lt_of_le (show 2 * j + 3 ≤ i by omega) with rfl | hgt
      · simp
      · rw [show i - (2 * j + 3) = (i - (2 * j + 3) - 1) + 1 by omega, List.getD_cons_succ]
        simp only [List.getD_eq_getElem?_getD]
        by_cases hk : i - (2 * j + 3) - 1 < k
        · rw [List.getElem?_replicate, if_pos hk]; rfl
        · rw [List.getElem?_replicate, if_neg hk]; rfl

private theorem lay'_repeated_getD (j i : ℕ) (hi : i < 2 * j + 3) :
    (lay' (N (repeated 0 j))).getD i (0, 0) =
      if i = 0 then (2 * (j + 1), 0)
      else if i ≤ j + 1 then (2 * (j + 1) - 1 - 2 * (i - 1), 2 * (j + 1) - 1 - 2 * (i - 1))
      else (0, 0) := by
  rw [layN]
  cases i with
  | zero => simp
  | succ i =>
    rw [if_neg (by omega), List.getD_cons_succ, pairs'_pt (j + 1) i (by omega)]
    by_cases him : i < j + 1
    · rw [if_pos him, if_pos (by omega)]; simp
    · rw [if_neg him, if_neg (by omega)]

private theorem lay'_nestInitUnit_rel1 {j k i i' : ℕ}
    (hi : i < 2 * j + k + 5) (hi' : i' < 2 * j + k + 5) :
    rel (E' (nestInitUnit j k)) 1 i i' ↔
      i ≤ i' ∧ (i = i' ∨ i = 0 ∨ (i = 1 ∧ i' ≤ 2 * j + 3) ∨
        (2 ≤ i ∧ i ≤ j + 2 ∧ i' ≤ 2 * j + 5 - i)) := by
  have hlen := lay'_nestInitUnit_length j k
  rw [E', layCode'_one (hlen ▸ hi) (hlen ▸ hi')]
  unfold R1' sp'
  rw [nestInitUnit_getD j k i]
  split_ifs with h0 h1
  · subst h0; simp; omega
  · rw [lay'_repeated_getD j (i - 1) (by omega)]
    split_ifs <;> simp <;> omega
  · simp; omega

private theorem lay'_nestInitUnit_rel2 {j k i i' : ℕ}
    (hi : i < 2 * j + k + 5) (hi' : i' < 2 * j + k + 5) :
    rel (E' (nestInitUnit j k)) 2 i i' ↔
      i = i' ∨ (i = 0 ∧ i' = 2 * j + 4) ∨ (2 ≤ i ∧ i ≤ j + 2 ∧ i' = 2 * j + 5 - i) := by
  have hlen := lay'_nestInitUnit_length j k
  rw [E', layCode'_two (hlen ▸ hi) (hlen ▸ hi')]
  unfold R2' tg'
  rw [nestInitUnit_getD j k i]
  split_ifs with h0 h1
  · subst h0; simp
  · rw [lay'_repeated_getD j (i - 1) (by omega)]
    split_ifs <;> simp <;> omega
  · simp; omega

private theorem lay'_rootedNestInitUnit_rel1 {j k i i' : ℕ}
    (hi : i < 2 * j + k + 6) (hi' : i' < 2 * j + k + 6) :
    rel (E' (rootedNestInitUnit j k)) 1 i i' ↔
      i ≤ i' ∧ (i = i' ∨ i = 0 ∨ (1 ≤ i ∧ rel (E' (nestInitUnit j k)) 1 (i - 1) (i' - 1))) := by
  have hlen := lay'_rootedNestInitUnit_length j k
  have hlen' := lay'_nestInitUnit_length j k
  have heq : lay' (N (rootedNestInitUnit j k)) =
      (2 * j + 5 + k, 0) :: lay' (N (nestInitUnit j k)) := by
    rw [lay'_rootedNestInitUnit, lay'_nestInitUnit]
  rw [E', layCode'_one (hlen ▸ hi) (hlen ▸ hi')]
  unfold R1' sp'
  cases i with
  | zero =>
    rw [heq]; simp; omega
  | succ i =>
    cases i' with
    | zero => simp
    | succ i' =>
      rw [heq, List.getD_cons_succ]
      rw [E', layCode'_one (hlen' ▸ (by omega)) (hlen' ▸ (by omega))]
      unfold R1' sp'
      simp; omega

private theorem lay'_rootedNestInitUnit_rel2 {j k i i' : ℕ}
    (hi : i < 2 * j + k + 6) (hi' : i' < 2 * j + k + 6) :
    rel (E' (rootedNestInitUnit j k)) 2 i i' ↔
      i = i' ∨ (1 ≤ i ∧ 1 ≤ i' ∧ rel (E' (nestInitUnit j k)) 2 (i - 1) (i' - 1)) := by
  have hlen := lay'_rootedNestInitUnit_length j k
  have hlen' := lay'_nestInitUnit_length j k
  have heq : lay' (N (rootedNestInitUnit j k)) =
      (2 * j + 5 + k, 0) :: lay' (N (nestInitUnit j k)) := by
    rw [lay'_rootedNestInitUnit, lay'_nestInitUnit]
  rw [E', layCode'_two (hlen ▸ hi) (hlen ▸ hi')]
  unfold R2' tg'
  cases i with
  | zero => rw [heq]; simp
  | succ i =>
    cases i' with
    | zero => rw [heq]; simp; omega
    | succ i' =>
      rw [heq, List.getD_cons_succ]
      rw [E', layCode'_two (hlen' ▸ (by omega)) (hlen' ▸ (by omega))]
      unfold R2' tg'
      simp; omega

theorem E'_nestInitUnit_pattern (j k : ℕ) : pattern 2 (E' (nestInitUnit j k)) := by
  refine ⟨by rw [E'_nestInitUnit_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_nestInitUnit_size] at hx hy hz
  have hz0 (u v : ℕ) : rel (E' (nestInitUnit j k)) 0 u v ↔ u ≤ v := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, lay'_nestInitUnit_rel1 hx hx, lay'_nestInitUnit_rel1 hx hy,
      lay'_nestInitUnit_rel1 hy hz, lay'_nestInitUnit_rel1 hx hz, hz0, le_refl, true_or, and_true, true_and]
    omega
  · simp only [show 1 + 1 = 2 from rfl, lay'_nestInitUnit_rel2 hx hx,
      lay'_nestInitUnit_rel2 hx hy, lay'_nestInitUnit_rel2 hy hz,
      lay'_nestInitUnit_rel2 hx hz, lay'_nestInitUnit_rel1 hx hy,
      lay'_nestInitUnit_rel1 hy hz, true_or, true_and]
    omega

theorem E'_rootedNestInitUnit_pattern (j k : ℕ) : pattern 2 (E' (rootedNestInitUnit j k)) := by
  have hP := E'_nestInitUnit_pattern j k
  have hsz0 := E'_nestInitUnit_size j k
  refine ⟨by rw [E'_rootedNestInitUnit_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_rootedNestInitUnit_size] at hx hy hz
  have hz0 (u v : ℕ) : rel (E' (rootedNestInitUnit j k)) 0 u v ↔ u ≤ v := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, lay'_rootedNestInitUnit_rel1 hx hx, lay'_rootedNestInitUnit_rel1 hx hy,
      lay'_rootedNestInitUnit_rel1 hy hz, lay'_rootedNestInitUnit_rel1 hx hz, hz0, le_refl, true_or, and_true, true_and]
    refine ⟨fun hxy => hxy.1, ?_, ?_⟩
    · rintro ⟨hxy, rfl | rfl | ⟨hx1, hxy0⟩⟩ ⟨hyz, rfl | rfl | ⟨hy1, hyz0⟩⟩
      · exact ⟨hyz, Or.inl rfl⟩
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inr (Or.inr ⟨hy1, hyz0⟩)⟩
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨by omega, Or.inr (Or.inr ⟨hx1, hxy0⟩)⟩
      · omega
      · exact ⟨by omega, Or.inr (Or.inr ⟨hx1,
          (hP.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.1 hxy0 hyz0⟩)⟩
    · rintro hxy hyz ⟨hxz, rfl | rfl | ⟨hx1, hxz0⟩⟩
      · exact ⟨by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, Or.inr (Or.inl rfl)⟩
      · exact ⟨hxy, Or.inr (Or.inr ⟨hx1,
          (hP.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2
            (by simp [rel]; omega) (by simp [rel]; omega) hxz0⟩)⟩
  · simp only [show 1 + 1 = 2 from rfl, lay'_rootedNestInitUnit_rel2 hx hx,
      lay'_rootedNestInitUnit_rel2 hx hy, lay'_rootedNestInitUnit_rel2 hy hz,
      lay'_rootedNestInitUnit_rel2 hx hz, lay'_rootedNestInitUnit_rel1 hx hy,
      lay'_rootedNestInitUnit_rel1 hy hz, true_or, true_and]
    refine ⟨?_, ?_, ?_⟩
    · rintro (rfl | ⟨hx1, hy1, hxy0⟩)
      · exact ⟨le_rfl, Or.inl rfl⟩
      · have h1 := (hP.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.1 hxy0
        have hle := (hP.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.1 h1
        simp only [rel, ite_true] at hle
        exact ⟨by omega, Or.inr (Or.inr ⟨hx1, h1⟩)⟩
    · rintro (rfl | ⟨hx1, hy1, hxy0⟩) (rfl | ⟨hy1', hz1, hyz0⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy1', hz1, hyz0⟩
      · exact Or.inr ⟨hx1, hy1, hxy0⟩
      · exact Or.inr ⟨hx1, hz1,
          (hP.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.1 hxy0 hyz0⟩
    · rintro ⟨hxy, hxyr⟩ ⟨hyz, hyzr⟩ (rfl | ⟨hx1, hz1, hxz0⟩)
      · exact Or.inl (by omega)
      · rcases hxyr with rfl | rfl | ⟨_, hxy0⟩
        · exact Or.inl rfl
        · omega
        · rcases hyzr with rfl | rfl | ⟨_, hyz0⟩
          · exact Or.inr ⟨hx1, hz1, hxz0⟩
          · omega
          · exact Or.inr ⟨hx1, by omega,
              (hP.2 1 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2 hxy0 hyz0 hxz0⟩

/-- Helper: given a depth-`(j + 2)` nest `x` inside `(c, b)` (`rows 2 c b`, `rows 1 c (b + k)`),
build a covering map for `E' (nestInitUnit j k)` with maximum `b + k`. -/
private theorem nestInitUnit_cover_in_pair {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (j : ℕ) {k : ℕ} (hk : 1 ≤ k) {c b : Ordinal.{0}} (hcb : c < b)
    (hp : rows 2 c b) (hc : rows 1 c (b + (k : Ordinal.{0}))) :
    ∃ g : Fin (size (E' (nestInitUnit j k))) → Ordinal.{0},
      covers rows 2 (E' (nestInitUnit j k)) g ∧
      (∀ i, c ≤ g i ∧ g i ≤ b + (k : Ordinal.{0})) ∧
      IsGreatest (Set.range g) (b + (k : Ordinal.{0})) := by
  have hc1 : rows 1 c (b + 1) :=
    Proofs.N61.rowOne_between hR (by decide) (hcb.le.trans le_self_add)
      ((add_le_add_iff_left b).2 (by exact_mod_cast hk)) hc
  obtain ⟨x, hx, hN⟩ := (RnNest.nest_lemma hR hcb hp hc1 (j + 2)).2 c hcb
  have step_s : ∀ a, a + 1 < j + 2 → x (2 * a) < x (2 * (a + 1)) := fun a ha => by
    have := (hN.2 a (by omega)).1; rwa [show 2 * (a + 1) = 2 * a + 2 by ring]
  have step_t : ∀ a, a + 1 < j + 2 → x (2 * (a + 1) + 1) < x (2 * a + 1) := fun a ha => by
    have := (hN.2 a (by omega)).2; rwa [show 2 * (a + 1) + 1 = 2 * a + 3 by ring]
  have hsrc : ∀ a b', a < b' → b' < j + 2 → x (2 * a) < x (2 * b') := by
    intro a b' hab hb
    induction b' with
    | zero => omega
    | succ b' ih =>
      rcases Nat.lt_or_ge a b' with h | h
      · exact (ih h (by omega)).trans (step_s b' hb)
      · rw [show a = b' by omega]; exact step_s b' hb
  have htgt : ∀ a b', a < b' → b' < j + 2 → x (2 * b' + 1) < x (2 * a + 1) := by
    intro a b' hab hb
    induction b' with
    | zero => omega
    | succ b' ih =>
      rcases Nat.lt_or_ge a b' with h | h
      · exact (step_t b' hb).trans (ih h (by omega))
      · rw [show a = b' by omega]; exact step_t b' hb
  have hsle : ∀ a b', a ≤ b' → b' < j + 2 → x (2 * a) ≤ x (2 * b') := fun a b' h hb => by
    rcases h.lt_or_eq with h | rfl
    · exact (hsrc a b' h hb).le
    · exact le_rfl
  have htle : ∀ a b', a ≤ b' → b' < j + 2 → x (2 * b' + 1) ≤ x (2 * a + 1) := fun a b' h hb => by
    rcases h.lt_or_eq with h | rfl
    · exact (htgt a b' h hb).le
    · exact le_rfl
  have hst : ∀ a b', a < j + 2 → b' < j + 2 → x (2 * a) < x (2 * b' + 1) := fun a b' ha hb =>
    ((hsle a (j + 1) (by omega) (by omega)).trans_lt (hN.1 (j + 1) (by omega)).2.1).trans_le
      (htle b' (j + 1) (by omega) (by omega))
  have hu : ∀ a, a < j + 2 → c < x (2 * a) := fun a ha => (hN.1 a ha).2.2
  -- G 0 = c; G 1 = x 0; G i = x (2*(i-1)) for 2 ≤ i ≤ j+2;
  -- G i = x (2*(2*j+4-i)+1) for j+3 ≤ i ≤ 2*j+3; G i = b + (i - (2*j+4)) for i ≥ 2*j+4.
  let G : ℕ → Ordinal.{0} := fun i =>
    if i = 0 then c
    else if i ≤ j + 2 then x (2 * (i - 1))
    else if i ≤ 2 * j + 3 then x (2 * (2 * j + 4 - i) + 1)
    else b + ((i - (2 * j + 4) : ℕ) : Ordinal.{0})
  have G0 : G 0 = c := by simp [G]
  have Gs : ∀ i, 1 ≤ i → i ≤ j + 2 → G i = x (2 * (i - 1)) := fun i h1 h2 => by
    dsimp only [G]; rw [if_neg (by omega), if_pos h2]
  have Gt : ∀ i, j + 2 < i → i ≤ 2 * j + 3 → G i = x (2 * (2 * j + 4 - i) + 1) := fun i h1 h2 => by
    dsimp only [G]; rw [if_neg (by omega), if_neg (by omega), if_pos h2]
  have Gb : ∀ i, 2 * j + 4 ≤ i → G i = b + ((i - (2 * j + 4) : ℕ) : Ordinal.{0}) := fun i h1 => by
    dsimp only [G]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have Glt : ∀ i i', i < i' → G i < G i' := by
    intro i i' hii
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [G0]
      by_cases h1 : i' ≤ j + 2
      · rw [Gs i' (by omega) h1]; exact hu _ (by omega)
      · by_cases h2 : i' ≤ 2 * j + 3
        · rw [Gt i' (by omega) h2]
          exact (hu 0 (by omega)).trans (hst 0 _ (by omega) (by omega))
        · rw [Gb i' (by omega)]; exact hcb.trans_le le_self_add
    · by_cases hi1 : i ≤ j + 2
      · rw [Gs i hi0 hi1]
        by_cases h1' : i' ≤ j + 2
        · rw [Gs i' (by omega) h1']; exact hsrc _ _ (by omega) (by omega)
        · by_cases h2' : i' ≤ 2 * j + 3
          · rw [Gt i' (by omega) h2']; exact hst _ _ (by omega) (by omega)
          · rw [Gb i' (by omega)]; exact (hx _ (by omega)).trans_le le_self_add
      · by_cases hi2 : i ≤ 2 * j + 3
        · rw [Gt i (by omega) hi2]
          by_cases h2' : i' ≤ 2 * j + 3
          · rw [Gt i' (by omega) h2']; exact htgt _ _ (by omega) (by omega)
          · rw [Gb i' (by omega)]; exact (hx _ (by omega)).trans_le le_self_add
        · rw [Gb i (by omega), Gb i' (by omega)]
          exact (add_lt_add_iff_left b).2 (Nat.cast_lt.2 (by omega))
  have Gle : ∀ i i', i ≤ i' → G i ≤ G i' := fun i i' h => by
    rcases h.lt_or_eq with h | rfl
    · exact (Glt i i' h).le
    · exact le_rfl
  have hsz := E'_nestInitUnit_size j k
  let g : Fin (size (E' (nestInitUnit j k))) → Ordinal.{0} := fun i => G i.val
  have hG_top : G (2 * j + k + 4) = b + (k : Ordinal.{0}) := by
    rw [Gb _ (by omega), show 2 * j + k + 4 - (2 * j + 4) = k by omega]
  have hbounds : ∀ i : Fin (size (E' (nestInitUnit j k))), c ≤ g i ∧ g i ≤ b + (k : Ordinal.{0}) := by
    intro i
    have hi : i.val ≤ 2 * j + k + 4 := by have := i.2; omega
    exact ⟨G0 ▸ Gle 0 i.val (Nat.zero_le _), hG_top ▸ Gle i.val (2 * j + k + 4) hi⟩
  have hcov : covers rows 2 (E' (nestInitUnit j k)) g := by
    refine ⟨fun a b' hab => Glt a.val b'.val hab, ?_⟩
    intro r' hr' i i' hrel
    have hi : i.val < 2 * j + k + 5 := by have := i.2; omega
    have hi' : i'.val < 2 * j + k + 5 := by have := i'.2; omega
    rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
    · have hle : i.val ≤ i'.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
      exact (hR.1 _ _).2 (Gle i.val i'.val hle)
    · rw [lay'_nestInitUnit_rel1 hi hi'] at hrel
      obtain ⟨hle, h | h | ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩⟩ := hrel
      · rw [congrArg g (Fin.ext h)]
        exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
          (RnExtentGap.second_refl_of_presents hR (by decide) _)
      · have hgi : g i = c := by dsimp only [g]; rw [h, G0]
        rw [hgi]
        exact Proofs.N61.rowOne_between hR (by decide) (hbounds i').1 (hbounds i').2 hc
      · have hgi : g i = x 0 := by dsimp only [g]; rw [h1', Gs 1 le_rfl (by omega)]
        have hp0 : rows 1 (x 0) (x 1) :=
          RnUnitWrapping.first_of_second hR (by decide) (by decide) (hN.1 0 (by omega)).1
        have hge : x 0 ≤ g i' := hgi ▸ Gle i.val i'.val hle
        have hle1 : g i' ≤ x 1 := by
          dsimp only [g]
          by_cases hm : i'.val ≤ j + 2
          · rw [Gs i'.val (by omega) hm]; exact (hst _ 0 (by omega) (by omega)).le
          · rw [Gt i'.val (by omega) h2']; exact htle 0 _ (Nat.zero_le _) (by omega)
        rw [hgi]
        exact Proofs.N61.rowOne_between hR (by decide) hge hle1 hp0
      · have hgi : g i = x (2 * (i.val - 1)) := by dsimp only [g]; exact Gs i.val (by omega) h2'
        have hpair := (hN.1 (i.val - 1) (by omega)).1
        have hp1 := RnUnitWrapping.first_of_second hR (by decide) (by decide) hpair
        have hge : x (2 * (i.val - 1)) ≤ g i' := hgi ▸ Gle i.val i'.val hle
        have hle1 : g i' ≤ x (2 * (i.val - 1) + 1) := by
          have := Gle i'.val (2 * j + 5 - i.val) h3'
          rwa [Gt (2 * j + 5 - i.val) (by omega) (by omega),
            show 2 * j + 4 - (2 * j + 5 - i.val) = i.val - 1 by omega] at this
        rw [hgi]
        exact Proofs.N61.rowOne_between hR (by decide) hge hle1 hp1
    · rw [lay'_nestInitUnit_rel2 hi hi'] at hrel
      rcases hrel with h | ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩
      · rw [congrArg g (Fin.ext h)]
        exact RnExtentGap.second_refl_of_presents hR (by decide) _
      · have hgi : g i = c := by dsimp only [g]; rw [h1', G0]
        have hgi' : g i' = b := by
          dsimp only [g]; rw [h2', Gb _ le_rfl, Nat.sub_self, Nat.cast_zero, add_zero]
        rw [hgi, hgi']; exact hp
      · have hgi : g i = x (2 * (i.val - 1)) := by dsimp only [g]; exact Gs i.val (by omega) h2'
        have hgi' : g i' = x (2 * (i.val - 1) + 1) := by
          dsimp only [g]
          rw [h3', Gt (2 * j + 5 - i.val) (by omega) (by omega),
            show 2 * j + 4 - (2 * j + 5 - i.val) = i.val - 1 by omega]
        rw [hgi, hgi']; exact (hN.1 (i.val - 1) (by omega)).1
  refine ⟨g, hcov, hbounds, ?_⟩
  refine ⟨⟨⟨2 * j + k + 4, by omega⟩, hG_top⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (hbounds i).2

/-- **Full cure of nested-`ε_j` inits inside higher limit-row units (`k ≥ 1`):**
`canonicalValue 2 (E' (nestInitUnit j k)) = RnLimitRowCode.value k`. -/
theorem E'_nestInitUnit_value (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    canonicalValue 2 (E' (nestInitUnit j k)) = RnLimitRowCode.value k := by
  have hR := RnWilken313.presents_rows
  apply le_antisymm
  · obtain ⟨_, c, b, _, hcb, _, hc, hp, hv⟩ := RnWilkenLandmarksSibling.value_pair hR k
    obtain ⟨g, hcov, _, hgreat⟩ := nestInitUnit_cover_in_pair hR j hk hcb hp hc
    rw [hv]
    exact (valueIs_canonical hR (E'_nestInitUnit_pattern j k)).2 ⟨g, hcov, hgreat⟩
  · refine B_le_of_pair_tail (E'_nestInitUnit_pattern j k) k (s := 0) (t := 2 * j + 4)
      (by rw [E'_nestInitUnit_size]; omega) (by omega) ?_ ?_
    · intro m hm
      exact (lay'_nestInitUnit_rel1 (by omega) (by omega)).2 ⟨by omega, Or.inr (Or.inl rfl)⟩
    · exact (lay'_nestInitUnit_rel2 (by omega) (by omega)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Rooted version: `canonicalValue 2 (E' (rootedNestInitUnit j k)) = RnLimitRowCode.value k`. -/
theorem E'_rootedNestInitUnit_value (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    canonicalValue 2 (E' (rootedNestInitUnit j k)) = RnLimitRowCode.value k := by
  have hR := RnWilken313.presents_rows
  apply le_antisymm
  · obtain ⟨r, c, b, hrc, hcb, hr, hc, hp, hv⟩ := RnWilkenLandmarksSibling.value_pair hR k
    obtain ⟨g0, hcov0, hbounds0, hgreat0⟩ := nestInitUnit_cover_in_pair hR j hk hcb hp hc
    have hsz := E'_rootedNestInitUnit_size j k
    have hsz0 := E'_nestInitUnit_size j k
    let g : Fin (size (E' (rootedNestInitUnit j k))) → Ordinal.{0} := fun i =>
      if h : i.val = 0 then r else g0 ⟨i.val - 1, by have := i.2; omega⟩
    have hcov : covers RnWilken313.rows 2 (E' (rootedNestInitUnit j k)) g := by
      refine ⟨?_, ?_⟩
      · intro i i' hii
        dsimp only [g]
        by_cases hi0 : i.val = 0
        · rw [dif_pos hi0, dif_neg (by omega)]
          exact hrc.trans_le (hbounds0 _).1
        · rw [dif_neg hi0, dif_neg (by omega)]
          exact hcov0.1 (by show i.val - 1 < i'.val - 1; omega)
      · intro r' hr' i i' hrel
        have hi : i.val < 2 * j + k + 6 := by have := i.2; omega
        have hi' : i'.val < 2 * j + k + 6 := by have := i'.2; omega
        rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl
        · have hle : i.val ≤ i'.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
          apply (hR.1 _ _).2
          rcases hle.lt_or_eq with h | h
          · dsimp only [g]
            by_cases hi0 : i.val = 0
            · rw [dif_pos hi0, dif_neg (by omega)]; exact (hrc.trans_le (hbounds0 _).1).le
            · rw [dif_neg hi0, dif_neg (by omega)]
              exact (hcov0.1 (by show i.val - 1 < i'.val - 1; omega)).le
          · rw [congrArg g (Fin.ext h)]
        · rw [lay'_rootedNestInitUnit_rel1 hi hi'] at hrel
          obtain ⟨hle, h | h | ⟨h1', hrel0⟩⟩ := hrel
          · rw [congrArg g (Fin.ext h)]
            exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
              (RnExtentGap.second_refl_of_presents hR (by decide) _)
          · have hgi : g i = r := by dsimp only [g]; rw [dif_pos h]
            have hge : r ≤ g i' := by
              dsimp only [g]
              by_cases hi'0 : i'.val = 0
              · rw [dif_pos hi'0]
              · rw [dif_neg hi'0]; exact (hrc.trans_le (hbounds0 _).1).le
            have hle_top : g i' ≤ b + (k : Ordinal.{0}) := by
              dsimp only [g]
              by_cases hi'0 : i'.val = 0
              · rw [dif_pos hi'0]; exact (hrc.trans hcb).le.trans le_self_add
              · rw [dif_neg hi'0]; exact (hbounds0 _).2
            rw [hgi]
            exact Proofs.N61.rowOne_between hR (by decide) hge hle_top hr
          · have hgi : g i = g0 ⟨i.val - 1, by omega⟩ := by dsimp only [g]; rw [dif_neg (by omega)]
            have hgi' : g i' = g0 ⟨i'.val - 1, by omega⟩ := by
              dsimp only [g]; rw [dif_neg (by omega)]
            rw [hgi, hgi']
            exact hcov0.2 1 (by decide) ⟨i.val - 1, by omega⟩ ⟨i'.val - 1, by omega⟩ hrel0
        · rw [lay'_rootedNestInitUnit_rel2 hi hi'] at hrel
          rcases hrel with h | ⟨h1', h2', hrel0⟩
          · rw [congrArg g (Fin.ext h)]
            exact RnExtentGap.second_refl_of_presents hR (by decide) _
          · have hgi : g i = g0 ⟨i.val - 1, by omega⟩ := by dsimp only [g]; rw [dif_neg (by omega)]
            have hgi' : g i' = g0 ⟨i'.val - 1, by omega⟩ := by
              dsimp only [g]; rw [dif_neg (by omega)]
            rw [hgi, hgi']
            exact hcov0.2 2 le_rfl ⟨i.val - 1, by omega⟩ ⟨i'.val - 1, by omega⟩ hrel0
    have hgreat : IsGreatest (Set.range g) (b + (k : Ordinal.{0})) := by
      obtain ⟨⟨m0, hm0⟩, hmem⟩ := hgreat0
      refine ⟨⟨⟨m0.val + 1, by have := m0.2; omega⟩, ?_⟩, ?_⟩
      · dsimp only [g]; rw [dif_neg (by omega)]
        have hidx : (⟨m0.val + 1 - 1, by have := m0.2; omega⟩ : Fin (size (E' (nestInitUnit j k)))) = m0 :=
          Fin.ext (Nat.add_sub_cancel m0.val 1)
        rw [hidx]; exact hm0
      · rintro _ ⟨i, rfl⟩
        dsimp only [g]
        by_cases hi0 : i.val = 0
        · rw [dif_pos hi0]; exact (hrc.trans hcb).le.trans le_self_add
        · rw [dif_neg hi0]; exact (hbounds0 _).2
    rw [hv]
    exact (valueIs_canonical hR (E'_rootedNestInitUnit_pattern j k)).2 ⟨g, hcov, hgreat⟩
  · refine B_le_of_pair_tail (E'_rootedNestInitUnit_pattern j k) k (s := 1) (t := 2 * j + 5)
      (by rw [E'_rootedNestInitUnit_size]; omega) (by omega) ?_ ?_
    · intro m hm
      refine (lay'_rootedNestInitUnit_rel1 (by omega) (by omega)).2 ⟨by omega, Or.inr (Or.inr ⟨le_rfl, ?_⟩)⟩
      exact (lay'_nestInitUnit_rel1 (by omega) (by omega)).2 ⟨by omega, Or.inr (Or.inl rfl)⟩
    · refine (lay'_rootedNestInitUnit_rel2 (by omega) (by omega)).2 (Or.inr ⟨le_rfl, by omega, ?_⟩)
      exact (lay'_nestInitUnit_rel2 (by omega) (by omega)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-! ### 5. Extended rank-faithfulness theorem `faithfulNestExt` -/

/-- Pure-`<₁` fans calibrated below `ε₀`. -/
def BelowEpsFan (x : U) : Prop :=
  x = fan 1 ∨ x = fan 2 ∨ x = fanSucc ∨ x = fanTwo ∨ x = fan 3

/-- Extended fragment combining A-R1105's `FragN`, the below-`ε₀` pure-`<₁` fans,
all 2-parameter leaf-init units, and all nested-`ε_j` init units (`k ≥ 1`). -/
def FragNExt (x : U) : Prop :=
  FragN x ∨
  BelowEpsFan x ∨
  (∃ a k, x = leafInitUnit a k ∨ x = rootedLeafInitUnit a k) ∨
  (∃ j k, 1 ≤ k ∧ (x = nestInitUnit j k ∨ x = rootedNestInitUnit j k))

private theorem fan_val_lt_eps0 {x : U} (hx : BelowEpsFan x) :
    U.t x < ε₀ ∧ canonicalValue 2 (E' x) < ε₀ := by
  have hω : ω < ε₀ := Ordinal.omega0_lt_epsilon 0
  have hadd : IsPrincipal (· + ·) (ε₀ : Ordinal.{0}) := by
    have := isPrincipal_add_omega0_opow (ε₀ : Ordinal.{0})
    rwa [omega0_opow_epsilon] at this
  have hpow : ∀ n : ℕ, (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) < ε₀ := fun n => by
    have hlt : (n : Ordinal.{0}) < ε₀ := (Ordinal.natCast_lt_omega0 n).trans hω
    calc (ω : Ordinal.{0}) ^ (n : Ordinal.{0})
        < (ω : Ordinal.{0}) ^ (ε₀ : Ordinal.{0}) :=
          (Ordinal.isNormal_opow one_lt_omega0).strictMono hlt
      _ = ε₀ := omega0_opow_epsilon 0
  have hnat : ∀ n : ℕ, (n : Ordinal.{0}) < ε₀ := fun n => (Ordinal.natCast_lt_omega0 n).trans hω
  have h1 : (1 : Ordinal.{0}) < ε₀ := by simpa using hnat 1
  have h2 : (2 : Ordinal.{0}) < ε₀ := by simpa using hnat 2
  have h3 : (3 : Ordinal.{0}) < ε₀ := by simpa using hnat 3
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [t_fan, E'_fan1_value]; exact ⟨by simpa using hω, hadd hω h1⟩
  · rw [t_fan, E'_fan2_value]; exact ⟨by simpa using hpow 2, hadd (by simpa using hpow 2) h2⟩
  · rw [t_fanSucc, E'_fanSucc_value]
    exact ⟨hadd (by simpa using hpow 2) h1, hadd (by simpa using hpow 2) h3⟩
  · rw [t_fanTwo, E'_fanTwo_value]
    exact ⟨hadd (by simpa using hpow 2) hω, hadd (hadd (by simpa using hpow 2) hω) h1⟩
  · rw [t_fan, E'_fan3_value]; exact ⟨by simpa using hpow 3, hadd (by simpa using hpow 3) h3⟩

private theorem belowEpsFan_faithful {x y : U} (hx : BelowEpsFan x) (hy : BelowEpsFan y) :
    U.t x ≤ U.t y ↔ canonicalValue 2 (E' x) ≤ canonicalValue 2 (E' y) := by
  have h1ω : (1 : Ordinal.{0}) < ω := by simp
  have h12 : (ω : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) := by
    simpa using (Ordinal.isNormal_opow one_lt_omega0).strictMono (show (1 : Ordinal.{0}) < 2 by norm_num)
  have h23 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) :=
    (Ordinal.isNormal_opow one_lt_omega0).strictMono (show (2 : Ordinal.{0}) < 3 by norm_num)
  have h2s : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 1 :=
    lt_add_of_pos_right _ one_pos
  have hs2w : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 1 < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω :=
    (add_lt_add_iff_left _).2 h1ω
  have h2w3 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω < (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) := by
    have hp : IsPrincipal (· + ·) ((ω : Ordinal.{0}) ^ (3 : Ordinal.{0})) :=
      isPrincipal_add_omega0_opow 3
    exact hp h23 (h12.trans h23)
  have hv12 : ω + 1 < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 2 :=
    (isPrincipal_add_omega0_opow 2 h12 (h1ω.trans h12)).trans
      (lt_add_of_pos_right _ (show (0 : Ordinal.{0}) < 2 by norm_num))
  have hv2s : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 2 < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 3 :=
    (add_lt_add_iff_left _).2 (by norm_num)
  have hvs2w : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + 3 < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1 :=
    ((add_lt_add_iff_left _).2 (by simpa using Ordinal.natCast_lt_omega0 3)).trans
      (lt_add_of_pos_right _ one_pos)
  have hv2w3 : (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) + ω + 1 < (ω : Ordinal.{0}) ^ (3 : Ordinal.{0}) + 3 :=
    (isPrincipal_add_omega0_opow 3 h2w3 (h1ω.trans (h12.trans h23))).trans
      (lt_add_of_pos_right _ (show (0 : Ordinal.{0}) < 3 by norm_num))
  have r01 := h12
  have r02 := h12.trans h2s
  have r03 := r02.trans hs2w
  have r04 := h12.trans h23
  have r12 := h2s
  have r13 := h2s.trans hs2w
  have r14 := h23
  have r23 := hs2w
  have r24 := hs2w.trans h2w3
  have r34 := h2w3
  have v01 := hv12
  have v02 := hv12.trans hv2s
  have v03 := v02.trans hvs2w
  have v04 := v03.trans hv2w3
  have v12 := hv2s
  have v13 := hv2s.trans hvs2w
  have v14 := v13.trans hv2w3
  have v23 := hvs2w
  have v24 := hvs2w.trans hv2w3
  have v34 := hv2w3
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
  rcases hy with rfl | rfl | rfl | rfl | rfl <;>
  simp only [t_fan, t_fanSucc, t_fanTwo, Nat.cast_one, Nat.cast_ofNat, Ordinal.opow_one,
    E'_fan1_value, E'_fan2_value, E'_fanSucc_value, E'_fanTwo_value, E'_fan3_value]
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · exact ⟨fun _ => v01.le, fun _ => r01.le⟩
  · exact ⟨fun _ => v02.le, fun _ => r02.le⟩
  · exact ⟨fun _ => v03.le, fun _ => r03.le⟩
  · exact ⟨fun _ => v04.le, fun _ => r04.le⟩
  · exact ⟨fun h => absurd h r01.not_ge, fun h => absurd h v01.not_ge⟩
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · exact ⟨fun _ => v12.le, fun _ => r12.le⟩
  · exact ⟨fun _ => v13.le, fun _ => r13.le⟩
  · exact ⟨fun _ => v14.le, fun _ => r14.le⟩
  · exact ⟨fun h => absurd h r02.not_ge, fun h => absurd h v02.not_ge⟩
  · exact ⟨fun h => absurd h r12.not_ge, fun h => absurd h v12.not_ge⟩
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · exact ⟨fun _ => v23.le, fun _ => r23.le⟩
  · exact ⟨fun _ => v24.le, fun _ => r24.le⟩
  · exact ⟨fun h => absurd h r03.not_ge, fun h => absurd h v03.not_ge⟩
  · exact ⟨fun h => absurd h r13.not_ge, fun h => absurd h v13.not_ge⟩
  · exact ⟨fun h => absurd h r23.not_ge, fun h => absurd h v23.not_ge⟩
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · exact ⟨fun _ => v34.le, fun _ => r34.le⟩
  · exact ⟨fun h => absurd h r04.not_ge, fun h => absurd h v04.not_ge⟩
  · exact ⟨fun h => absurd h r14.not_ge, fun h => absurd h v14.not_ge⟩
  · exact ⟨fun h => absurd h r24.not_ge, fun h => absurd h v24.not_ge⟩
  · exact ⟨fun h => absurd h r34.not_ge, fun h => absurd h v34.not_ge⟩
  · exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩

private theorem fragN_rep {x : U} (hx : FragNExt x) :
    BelowEpsFan x ∨ ∃ y, FragN y ∧ U.t x = U.t y ∧ canonicalValue 2 (E' x) = canonicalValue 2 (E' y) := by
  rcases hx with h | h | ⟨a, k, rfl | rfl⟩ | ⟨j, k, hk, rfl | rfl⟩
  · exact Or.inr ⟨x, h, rfl, rfl⟩
  · exact Or.inl h
  · right
    rcases k with _ | k
    · refine ⟨pEp, Or.inl (Or.inl ⟨[0], 0, by simp, rfl⟩), ?_, ?_⟩
      · rw [t_leafInitUnit a 0, RnLimitRowCode.source_zero]
      · rw [E'_leafInitUnit_value a 0, ← E'_limitRow_value 0, RnLimitRowCode.source_zero]
    · refine ⟨RnLimitRowCode.source (k + 1), Or.inr (Or.inr ⟨k + 1, by omega, rfl⟩),
        t_leafInitUnit a (k + 1), ?_⟩
      rw [E'_leafInitUnit_value a (k + 1), E'_limitRow_value (k + 1)]
  · right
    rcases k with _ | k
    · refine ⟨pEp, Or.inl (Or.inl ⟨[0], 0, by simp, rfl⟩), ?_, ?_⟩
      · rw [t_rootedLeafInitUnit a 0, RnLimitRowCode.source_zero]
      · rw [E'_rootedLeafInitUnit_value a 0, ← E'_limitRow_value 0, RnLimitRowCode.source_zero]
    · refine ⟨RnLimitRowCode.source (k + 1), Or.inr (Or.inr ⟨k + 1, by omega, rfl⟩),
        t_rootedLeafInitUnit a (k + 1), ?_⟩
      rw [E'_rootedLeafInitUnit_value a (k + 1), E'_limitRow_value (k + 1)]
  · right
    refine ⟨RnLimitRowCode.source k, Or.inr (Or.inr ⟨k, hk, rfl⟩), t_nestInitUnit j hk, ?_⟩
    rw [E'_nestInitUnit_value j hk, E'_limitRow_value k]
  · right
    refine ⟨RnLimitRowCode.source k, Or.inr (Or.inr ⟨k, hk, rfl⟩), t_rootedNestInitUnit j hk, ?_⟩
    rw [E'_rootedNestInitUnit_value j hk, E'_limitRow_value k]

private theorem eps0_le_fragN {y : U} (hy : FragN y) :
    ε₀ ≤ U.t y ∧ ε₀ ≤ canonicalValue 2 (E' y) := by
  have hp : FragN pEp := Or.inl (Or.inl ⟨[0], 0, by simp, rfl⟩)
  have ht_pEp : U.t pEp = ε₀ := by
    rw [← RnLimitRowCode.source_zero, source_t_eq_J 0]
    simpa using J_one_nat 0
  have hv_pEp : ε₀ ≤ canonicalValue 2 (E' pEp) := by
    have hrep0 : repeated 0 0 = pEp := rfl
    have := RnNodeFaithfulBNest.eps_le_E'_repeated 0
    rw [hrep0] at this
    simpa using this
  have hle_t : U.t pEp ≤ U.t y := by
    rcases hy with h | ⟨j, _, rfl⟩ | ⟨k, _, rfl⟩
    · rw [ht_pEp]
      obtain ⟨c, hc, hta, _⟩ := RnNodeFaithfulOrder.frag_key h
      rw [hta]
      cases c with
      | ser k n =>
        simp only [RnNodeFaithfulOrder.Key.ok] at hc
        change ε₀ ≤ RnCompositionalSource.keyValue k n
        rw [RnCompositionalSource.keyValue]
        have hk : (1 : Ordinal.{0}) ≤ (k : Ordinal.{0}) := by exact_mod_cast hc
        exact (by simpa using mul_le_mul_right hk ε₀ : ε₀ ≤ ε₀ * (k : Ordinal.{0})).trans le_self_add
      | an n =>
        simp only [RnNodeFaithfulOrder.Key.ok] at hc
        change ε₀ ≤ ε₀ * (ω : Ordinal.{0}) ^ (n : Ordinal.{0})
        have h1 : (1 : Ordinal.{0}) ≤ (ω : Ordinal.{0}) ^ (n : Ordinal.{0}) :=
          (Ordinal.opow_zero ω).symm.le.trans (Ordinal.opow_le_opow_right omega0_pos bot_le)
        simpa using mul_le_mul_right h1 ε₀
      | sh k n =>
        simp only [RnNodeFaithfulOrder.Key.ok] at hc
        change ε₀ ≤ RnCrossBlockSource.rootedKeyValue k n
        rw [RnCrossBlockSource.rootedKeyValue]
        have hk : (1 : Ordinal.{0}) ≤ (k : Ordinal.{0}) := by exact_mod_cast (show 1 ≤ k by omega)
        have hmul : ε₀ ≤ ε₀ * (k : Ordinal.{0}) := by simpa using mul_le_mul_right hk ε₀
        exact ((omega0_opow_epsilon 0).symm.le.trans
          (Ordinal.opow_le_opow_right omega0_pos hmul)).trans le_self_add
    · rw [ht_pEp, first_repeated_value]
      exact eps_mono bot_le
    · rw [ht_pEp, source_t_eq_J k]
      have h1 : J ((1 : ℕ) : Ordinal.{0}) 0 = ε₀ := by simpa using J_one_nat 0
      rw [← h1]
      exact J_mono_level (show 1 ≤ k + 1 by omega) 0
  have hle_v : canonicalValue 2 (E' pEp) ≤ canonicalValue 2 (E' y) :=
    (faithfulNest_le hp hy).1 hle_t
  exact ⟨ht_pEp ▸ hle_t, hv_pEp.trans hle_v⟩

/-- **Extended rank-faithfulness of `E'` (`≤`):**
rank order and canonical value order agree on all of `FragNExt`. -/
theorem faithfulNestExt_le {x y : U} (hx : FragNExt x) (hy : FragNExt y) :
    U.t x ≤ U.t y ↔ canonicalValue 2 (E' x) ≤ canonicalValue 2 (E' y) := by
  rcases fragN_rep hx with hx_fan | ⟨x', hx', htx, hvx⟩ <;>
  rcases fragN_rep hy with hy_fan | ⟨y', hy', hty, hvy⟩
  · exact belowEpsFan_faithful hx_fan hy_fan
  · have hfx := fan_val_lt_eps0 hx_fan
    have hfy := eps0_le_fragN hy'
    rw [hty, hvy]
    exact ⟨fun _ => (hfx.2.trans_le hfy.2).le, fun _ => (hfx.1.trans_le hfy.1).le⟩
  · have hfx := eps0_le_fragN hx'
    have hfy := fan_val_lt_eps0 hy_fan
    rw [htx, hvx]
    exact ⟨fun h => absurd (hfx.1.trans h) hfy.1.not_ge,
      fun h => absurd (hfx.2.trans h) hfy.2.not_ge⟩
  · rw [htx, hty, hvx, hvy]
    exact faithfulNest_le hx' hy'

/-- **Extended rank-faithfulness of `E'` (`<`):** -/
theorem faithfulNestExt {x y : U} (hx : FragNExt x) (hy : FragNExt y) :
    U.t x < U.t y ↔ canonicalValue 2 (E' x) < canonicalValue 2 (E' y) := by
  rw [← not_le, ← not_le, faithfulNestExt_le hy hx]

/-- **Extended rank-faithfulness of `E'` (`=`):** -/
theorem faithfulNestExt_eq {x y : U} (hx : FragNExt x) (hy : FragNExt y) :
    U.t x = U.t y ↔ canonicalValue 2 (E' x) = canonicalValue 2 (E' y) := by
  rw [le_antisymm_iff, le_antisymm_iff, faithfulNestExt_le hx hy, faithfulNestExt_le hy hx]

#print axioms r1calc_endpoint_omegaSq
#print axioms E'_fan1_value
#print axioms E'_fan2_value
#print axioms E'_fanSucc_value
#print axioms E'_fanTwo_value
#print axioms E'_fan3_value
#print axioms E'_emptyUnit_reverses_fan1
#print axioms E'_leafInitUnit_value
#print axioms E'_rootedLeafInitUnit_value
#print axioms E'_constRankUnit_cured
#print axioms E'_nestInitUnit_value
#print axioms E'_rootedNestInitUnit_value
#print axioms faithfulNestExt_le
#print axioms faithfulNestExt
#print axioms faithfulNestExt_eq

end LogicUnity.CrossRepo.RnNodeFaithfulNestBoundary

