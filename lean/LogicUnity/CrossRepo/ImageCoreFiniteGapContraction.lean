import Mathlib.SetTheory.Ordinal.Arithmetic
import LogicUnity.CrossRepo.SubtleOmegaSystem
import LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
import LogicUnity.CrossRepo.ImageCoreSlidingInterval
import LogicUnity.CrossRepo.ImageCoreCovBlockReset
import R1Calculator.Correctness

/-!
# Finite-Gap (`IterSucc`) Contraction in `SubtleOmega.Fact`, Upper Pinning, and Case-2 `covBy`-Block Closure

This module advances ROADMAP Active Target #2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side:
`Covers S_I S_I` and `PosCovers S_I^+ S_I^+`) by porting the unconditional ZFC finite-gap
(`IterSucc k`) contraction theorem from the `E`-side (`JointPinsFiniteGapRigidity`) to the
`I`-side (`SubtleOmega.Fact`) at every stride `l ≥ 1`, and deriving two immediate structural
consequences:

1. **Part 1 — All-stride finite-gap contraction in `SubtleOmega.Fact` (ZFC):**
   For any `Fact zs l` (`l ≥ 1`) and `i + l + 2 < zs.length`, every finite subset of the shifted
   gap `(zs[i + l], zs[i + l + 1])` injects into `(zs[i], zs[i + 1])` via `SubtleReflection.Refl`
   (`gap_inj_of_fact`). Hence `IterSucc (k + 1) zs[i] zs[i + 1]` forces
   `∃ k' ≤ k, IterSucc (k' + 1) zs[i + l] zs[i + l + 1]` (`fact_iterSucc_shift`) and by induction
   `∃ k' ≤ k, IterSucc (k' + 1) zs[i + m * l] zs[i + m * l + 1]` for every `m` with
   `i + m * l + 2 < zs.length` (`fact_iterSucc_iter_shift`). For step-1 `Fact`s (`l = 1`),
   a single finite-gap pair `IterSucc (k + 1) zs[i] zs[i + 1]` forces every subsequent `dropLast`
   entry `zs[j]` (`i ≤ j < zs.length - 1`) to satisfy `IterSucc K zs[i] zs[j]` for some
   `K ≤ (j - i) * (k + 1)` (`fact_step_one_dropLast_iterSucc_of_pair`). On `Ordinal.{u}`, this
   yields `zs[i + m * l + 1] ≤ zs[i + m * l] + (k + 1)` and `zs[j] < zs[i] + ω`.

2. **Part 2 — Universal finite-gap upper pinning for `PosCovers` and `Covers`:**
   Generalizing the `covBy`-only pinning (`k = 0`), if ANY `Fact zs l` (`l ≥ 1`), `m ≥ 1`,
   `i + m * l + 2 < zs.length`, and `k : ℕ` satisfy `IterSucc (k + 1) zs[i] zs[i + 1]`,
   `zs[i + m * l] < q`, and `zs[i + m * l + 1] = q`, then every `PosCopy q zs.toFinset h` maps
   `q` into the finite set `{u | ∃ k' ≤ k, IterSucc (k' + 1) zs[i + m * l] u}`
   (`posCopy_maps_into_iterSucc_of_fact`). Combining with `posCovers_succ_of_finite_images` /
   `covers_succ_of_finite_images` lifts `PosCovers q b → PosCovers p b` and
   `Covers q b → Covers p b` for `q ⋖ p`. Contrapositively, no such finite-gap pinning `Fact`
   can exist at any failing threshold `q ⋖ p` (in particular at the canonical threshold of
   `S_I < C_I` or `S_I^+ < C_I^+`).

3. **Part 3 — Case-2 `covBy`-block closure (`ImageCoreCovBlockReset`):**
   Bridging `InCovBlock` / `FinSuccAbove` with `IterSucc`, if a step-1 `Fact ys 1` meets
   `InCovBlock q F` in ANY two distinct points `u < v` inside `ys.dropLast` (without requiring
   `r ⋖ q` to appear in `ys`), then EVERY `y ∈ ys.dropLast` with `q ≤ y` lies in the finite
   successor hull `{y | ∃ K, IterSucc K q y}` (`fact_step_one_two_in_covBlock_dropLast_iterSucc`),
   and there is a finite extension `F' ⊇ F ∪ ys.toFinset` such that `ys.dropLast ⊆ Iio q ∪ InCovBlock q F'`
   and `ys.dropLast.map (resetCovBlock q F' f) = ys.dropLast`
   (`exists_finset_covBlock_containing_step_one_dropLast`).

4. **Part 4 — `R1Calculator` `< ε₀` kernel verification (`by decide`).**

All theorems are proved in ZFC with standard axioms `{propext, Classical.choice, Quot.sound}` only
(zero `sorry`, zero `native_decide`).
-/

namespace LogicUnity.CrossRepo.ImageCoreFiniteGapContraction

open Ordinal
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.ImageCoreSlidingInterval
open LogicUnity.CrossRepo.ImageCoreCovBlockReset

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ## Part 1: All-Stride Finite-Gap (`IterSucc`) Contraction in `SubtleOmega.Fact` -/

section FactFiniteGapContraction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Gap Injection in `SubtleOmega.Fact` (All Strides `l ≥ 1`):**
for any `Fact zs l` and index `i` with `i + l + 2 < zs.length`, every finite subset `s` of the
shifted open interval `(zs[i + l], zs[i + l + 1])` injects order-preservingly into the earlier
open interval `(zs[i], zs[i + 1])`. -/
theorem gap_inj_of_fact {zs : List Ω} {l i : ℕ}
    (hf : Fct zs l) (hi : i + l + 2 < zs.length)
    (s : Finset Ω)
    (hs : ∀ u ∈ s, zs[i + l]'(by omega) < u ∧ u < zs[i + l + 1]'(by omega)) :
    ∃ h : Ω → Ω, Set.InjOn h s ∧
      ∀ u ∈ s, zs[i]'(by omega) < h u ∧ h u < zs[i + 1]'(by omega) := by
  classical
  have hsh := SubtleOmega.fact_shape hf
  have hpw : zs.Pairwise (· < ·) := hsh.1
  have hne : zs ≠ [] := by intro h; simp [h] at hi
  let c : Ω := zs.getLast hne
  have hlast : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hceq : c = zs[zs.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have hlt_c : ∀ j (hj : j < zs.length - 1), zs[j]'(by omega) < c := by
    intro j hj
    rw [hceq]
    exact List.pairwise_iff_getElem.mp hpw j (zs.length - 1) (by omega) (by omega) hj
  let a : Ω := zs[i + l]'(by omega)
  let b : Ω := zs[i + l + 1]'(by omega)
  let F : Finset Ω := insert a (insert b s)
  have hF_lt : ∀ y ∈ F, y < c := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hlt_c (i + l) (by omega)
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hlt_c (i + l + 1) (by omega)
      · exact (hs y hy).2.trans (hlt_c (i + l + 1) (by omega))
  have hrefl := (SubtleOmega.fact_unfold hlast hf).1.2.1
  obtain ⟨h, hmono, _, hpin, _⟩ := hrefl F hF_lt
  have hdl_len : zs.dropLast.length = zs.length - 1 := List.length_dropLast
  have ha_mem : a ∈ F := Finset.mem_insert_self a _
  have hb_mem : b ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hs_mem : ∀ u ∈ s, u ∈ F := fun u hu =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  have hpin_a : h a = zs[i]'(by omega) := by
    apply hpin i (zs[i]'(by omega)) a
    · rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    · rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    · exact ha_mem
  have hpin_b : h b = zs[i + 1]'(by omega) := by
    have hidx : i + 1 + l = i + l + 1 := by omega
    apply hpin (i + 1) (zs[i + 1]'(by omega)) b
    · rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
    · rw [List.getElem?_eq_getElem (by omega), List.getElem_dropLast (by omega)]
      simp only [b, hidx]
    · exact hb_mem
  refine ⟨h, ?_, ?_⟩
  · intro u hu v hv hhv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · exact absurd hhv (ne_of_lt (hmono u (hs_mem u hu) v (hs_mem v hv) hlt))
    · rfl
    · exact absurd hhv (ne_of_gt (hmono v (hs_mem v hv) u (hs_mem u hu) hgt))
  · intro u hu
    refine ⟨?_, ?_⟩
    · rw [← hpin_a]
      exact hmono a ha_mem u (hs_mem u hu) (hs u hu).1
    · rw [← hpin_b]
      exact hmono u (hs_mem u hu) b hb_mem (hs u hu).2

/-- **Single-Shift Finite-Gap Contraction in `SubtleOmega.Fact` (All Strides `l ≥ 1`, ZFC):**
if `Fact zs l` holds with `i + l + 2 < zs.length` and `IterSucc (k + 1) zs[i] zs[i + 1]`, then
the shifted gap `(zs[i + l], zs[i + l + 1])` has finite successor length `≤ k + 1`. -/
theorem fact_iterSucc_shift {zs : List Ω} {l i k : ℕ}
    (hf : Fct zs l) (hi : i + l + 2 < zs.length)
    (hgap : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega))) :
    ∃ k' ≤ k, IterSucc (k' + 1) (zs[i + l]'(by omega)) (zs[i + l + 1]'(by omega)) := by
  classical
  have hsh := SubtleOmega.fact_shape hf
  have hlt : zs[i + l]'(by omega) < zs[i + l + 1]'(by omega) :=
    List.pairwise_iff_getElem.mp hsh.1 (i + l) (i + l + 1) (by omega) (by omega) (by omega)
  refine exists_iterSucc_of_Ioo_card_le k hlt fun s hs => ?_
  obtain ⟨h, hinj, hmaps⟩ := gap_inj_of_fact hf hi s hs
  have hcard : (s.image h).card ≤ k := by
    refine iterSucc_Ioo_card_le hgap (s.image h) ?_
    intro v hv
    obtain ⟨u, hus, rfl⟩ := Finset.mem_image.mp hv
    exact hmaps u hus
  rwa [Finset.card_image_of_injOn hinj] at hcard

/-- **Iterated-Shift Finite-Gap Contraction in `SubtleOmega.Fact` (All Strides `l ≥ 1`, ZFC):**
for any `m : ℕ` with `i + m * l + 2 < zs.length`, `IterSucc (k + 1) zs[i] zs[i + 1]` propagates
to `∃ k' ≤ k, IterSucc (k' + 1) zs[i + m * l] zs[i + m * l + 1]`. -/
theorem fact_iterSucc_iter_shift {zs : List Ω} {l i k : ℕ}
    (hf : Fct zs l) :
    ∀ (m : ℕ), (hi : i + m * l + 2 < zs.length) →
      IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)) →
      ∃ k' ≤ k, IterSucc (k' + 1) (zs[i + m * l]'(by omega)) (zs[i + m * l + 1]'(by omega))
  | 0, _, hgap => ⟨k, le_rfl, by simpa using hgap⟩
  | m + 1, hi, hgap => by
    have hml : (m + 1) * l = m * l + l := Nat.succ_mul m l
    obtain ⟨k₁, hk₁_le, hk₁⟩ := fact_iterSucc_iter_shift hf m (by omega) hgap
    obtain ⟨k₂, hk₂_le, hk₂⟩ := fact_iterSucc_shift hf (i := i + m * l) (by omega) hk₁
    refine ⟨k₂, hk₂_le.trans hk₁_le, ?_⟩
    have h1 : i + m * l + l = i + (m + 1) * l := by omega
    have h2 : i + m * l + l + 1 = i + (m + 1) * l + 1 := by omega
    simpa only [h1, h2] using hk₂

/-- Immediate corollary: `zs[i + m * l + 1]` has a `covBy`-predecessor whenever
`IterSucc (k + 1) zs[i] zs[i + 1]` and `i + m * l + 2 < zs.length`. -/
theorem exists_covBy_pred_of_fact_iterSucc_shift {zs : List Ω} {l i k m : ℕ}
    (hf : Fct zs l) (hi : i + m * l + 2 < zs.length)
    (hgap : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega))) :
    ∃ w, w ⋖ zs[i + m * l + 1]'(by omega) := by
  obtain ⟨k', _, c, _, hcov⟩ := fact_iterSucc_iter_shift hf m hi hgap
  exact ⟨c, hcov⟩

/-- **Step-1 `dropLast` Finite-Gap Hull:**
for `Fact zs 1`, if a single adjacent pair below the top has finite successor gap
`IterSucc (k + 1) zs[i] zs[i + 1]`, then EVERY subsequent `dropLast` entry `zs[j]`
(`i ≤ j < zs.length - 1`) lies within `(j - i) * (k + 1)` iterated successors of `zs[i]`. -/
theorem fact_step_one_dropLast_iterSucc_of_pair {zs : List Ω} {i k : ℕ}
    (hf : Fct zs 1) (hi : i + 1 < zs.length - 1)
    (hgap : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega))) :
    ∀ j, i ≤ j → (hj : j < zs.length - 1) →
      ∃ K ≤ (j - i) * (k + 1), IterSucc K (zs[i]'(by omega)) (zs[j]'(by omega)) := by
  have hstep : ∀ d : ℕ, (hd : i + d < zs.length - 1) →
      ∃ K ≤ d * (k + 1), IterSucc K (zs[i]'(by omega)) (zs[i + d]'(by omega)) := by
    intro d
    induction d with
    | zero =>
      intro _
      exact ⟨0, Nat.zero_le _, by simpa using (iterSucc_zero (a := zs[i]'(by omega)) (b := zs[i]'(by omega))).mpr rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨K, hK_le, hK⟩ := ih (by omega)
      have hhi : i + d * 1 + 2 < zs.length := by omega
      obtain ⟨k', hk'_le, hk'⟩ := fact_iterSucc_iter_shift hf d hhi hgap
      have hk'' : IterSucc (k' + 1) (zs[i + d]'(by omega)) (zs[i + (d + 1)]'(by omega)) := by
        simpa [Nat.mul_one, Nat.add_assoc] using hk'
      refine ⟨K + (k' + 1), ?_, iterSucc_add.mpr ⟨zs[i + d]'(by omega), hK, hk''⟩⟩
      calc K + (k' + 1)
          ≤ d * (k + 1) + (k + 1) := Nat.add_le_add hK_le (Nat.succ_le_succ hk'_le)
        _ = (d + 1) * (k + 1) := (Nat.succ_mul d (k + 1)).symm
  intro j hij hj
  have hEq : i + (j - i) = j := Nat.add_sub_cancel' hij
  obtain ⟨K, hK_le, hK⟩ := hstep (j - i) (by omega)
  exact ⟨K, hK_le, by simpa only [hEq] using hK⟩

end FactFiniteGapContraction

/-! ### Ordinal Specializations of Finite-Gap Contraction -/

section OrdinalFiniteGapContraction

/-- On `Ordinal.{u}`, if `Fact zs l` has `zs[i + 1] = zs[i] + (k + 1)` and
`i + m * l + 2 < zs.length`, then `zs[i + m * l + 1] ≤ zs[i + m * l] + (k + 1)`. -/
theorem fact_ordinal_le_add_of_iterSucc {zs : List Ordinal.{u}} {l i k m : ℕ}
    (hf : Fct zs l) (hi : i + m * l + 2 < zs.length)
    (hgap : zs[i + 1]'(by omega) = zs[i]'(by omega) + ((k + 1 : ℕ) : Ordinal.{u})) :
    ∃ k' ≤ k, zs[i + m * l + 1]'(by omega) = zs[i + m * l]'(by omega) + ((k' + 1 : ℕ) : Ordinal.{u}) := by
  have hiter : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)) :=
    iterSucc_ordinal_iff.mpr hgap
  obtain ⟨k', hk'_le, hk'⟩ := fact_iterSucc_iter_shift hf m hi hiter
  exact ⟨k', hk'_le, iterSucc_ordinal_iff.mp hk'⟩

/-- On `Ordinal.{u}`, if `Fact zs 1` has `zs[i + 1] < zs[i] + ω` with `i + 1 < zs.length - 1`,
then EVERY subsequent `dropLast` entry `zs[j]` (`i ≤ j < zs.length - 1`) satisfies
`zs[j] < zs[i] + ω`. -/
theorem fact_step_one_dropLast_lt_add_omega_ordinal {zs : List Ordinal.{u}} {i : ℕ}
    (hf : Fct zs 1) (hi : i + 1 < zs.length - 1)
    (hgap : zs[i + 1]'(by omega) < zs[i]'(by omega) + (ω : Ordinal.{u})) :
    ∀ j, i ≤ j → (hj : j < zs.length - 1) →
      zs[j]'(by omega) < zs[i]'(by omega) + (ω : Ordinal.{u}) := by
  have hsh := SubtleOmega.fact_shape hf
  have hlt : zs[i]'(by omega) < zs[i + 1]'(by omega) :=
    List.pairwise_iff_getElem.mp hsh.1 i (i + 1) (by omega) (by omega) (by omega)
  have hsub_lt : zs[i + 1]'(by omega) - zs[i]'(by omega) < (ω : Ordinal.{u}) := by
    by_contra hnot
    have hadd : zs[i]'(by omega) + (ω : Ordinal.{u}) ≤
        zs[i]'(by omega) + (zs[i + 1]'(by omega) - zs[i]'(by omega)) :=
      add_le_add le_rfl (not_lt.mp hnot)
    rw [Ordinal.add_sub_cancel_of_le hlt.le] at hadd
    exact not_lt_of_ge hadd hgap
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub_lt
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have hle : zs[i + 1]'(by omega) ≤ zs[i]'(by omega) := by
        have := Ordinal.add_sub_cancel_of_le hlt.le
        rw [hn, Nat.cast_zero, add_zero] at this
        exact this.symm.le
      exact (not_lt_of_ge hle hlt).elim
    · exact hpos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hnpos)
  have heq : zs[i + 1]'(by omega) = zs[i]'(by omega) + ((k + 1 : ℕ) : Ordinal.{u}) := by
    have := Ordinal.add_sub_cancel_of_le hlt.le
    rw [hn] at this
    exact this.symm
  have hiter : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)) :=
    iterSucc_ordinal_iff.mpr heq
  intro j hij hj
  obtain ⟨K, _, hK⟩ := fact_step_one_dropLast_iterSucc_of_pair hf hi hiter j hij hj
  rw [iterSucc_ordinal_iff.mp hK]
  exact (add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 K)

end OrdinalFiniteGapContraction

/-! ## Part 2: Universal Finite-Gap Upper Pinning for `PosCopy`, `PosCovers`, and `Covers` -/

section FiniteGapUpperPinning

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Finite-Gap Image Bound under `PosCopy`:**
if `Fact zs l` holds with `m ≥ 1`, `i + m * l + 2 < zs.length`,
`IterSucc (k + 1) zs[i] zs[i + 1]`, `zs[i + m * l] < q`, and `zs[i + m * l + 1] = q`,
then every `PosCopy q F h` (for `F ⊇ zs`) maps `q` into the finite set
`{u | ∃ k' ≤ k, IterSucc (k' + 1) zs[i + m * l] u}`. -/
theorem posCopy_maps_into_iterSucc_of_fact {q : Ω} {zs : List Ω} {l i k m : ℕ}
    {F : Finset Ω} {h : Ω → Ω}
    (hf : Fct zs l) (hm : 1 ≤ m) (hi : i + m * l + 2 < zs.length)
    (hgap : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)))
    (hlow : zs[i + m * l]'(by omega) < q)
    (hq_eq : zs[i + m * l + 1]'(by omega) = q)
    (hsub : ∀ y ∈ zs, y ∈ F)
    (ch : PosCopy q F h) :
    ∃ k' ≤ k, IterSucc (k' + 1) (zs[i + m * l]'(by omega)) (h q) := by
  have hsh := SubtleOmega.fact_shape hf
  have hpw : zs.Pairwise (· < ·) := hsh.1
  have hlpos : 0 < l := hsh.2.1
  have hml_ge : 1 ≤ m * l := Nat.mul_pos (by omega) hlpos
  have hi1_le_iml : i + 1 ≤ i + m * l := by omega
  have hzi1_le_ziml : zs[i + 1]'(by omega) ≤ zs[i + m * l]'(by omega) := by
    rcases hi1_le_iml.eq_or_lt with heq | hlt
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hpw (i + 1) (i + m * l) (by omega) (by omega) hlt).le
  have hzi1_lt_q : zs[i + 1]'(by omega) < q := lt_of_le_of_lt hzi1_le_ziml hlow
  have hzi_lt_q : zs[i]'(by omega) < q :=
    (List.pairwise_iff_getElem.mp hpw i (i + 1) (by omega) (by omega) (by omega)).trans hzi1_lt_q
  have hf_map : Fct (zs.map h) l := ch.2.2 zs l hsub hf
  have hlen_map : (zs.map h).length = zs.length := List.length_map ..
  have hfix_i : (zs.map h)[i]'(by omega) = zs[i]'(by omega) := by
    rw [List.getElem_map]
    exact ch.2.1 _ (hsub _ (List.getElem_mem _)) hzi_lt_q
  have hfix_i1 : (zs.map h)[i + 1]'(by omega) = zs[i + 1]'(by omega) := by
    rw [List.getElem_map]
    exact ch.2.1 _ (hsub _ (List.getElem_mem _)) hzi1_lt_q
  have hfix_iml : (zs.map h)[i + m * l]'(by omega) = zs[i + m * l]'(by omega) := by
    rw [List.getElem_map]
    exact ch.2.1 _ (hsub _ (List.getElem_mem _)) hlow
  have hmap_q : (zs.map h)[i + m * l + 1]'(by omega) = h q := by
    rw [List.getElem_map, hq_eq]
  have hgap_map : IterSucc (k + 1) ((zs.map h)[i]'(by omega)) ((zs.map h)[i + 1]'(by omega)) := by
    rwa [hfix_i, hfix_i1]
  obtain ⟨k', hk'_le, hk'⟩ := fact_iterSucc_iter_shift hf_map m (by omega) hgap_map
  rw [hfix_iml, hmap_q] at hk'
  exact ⟨k', hk'_le, hk'⟩

/-- **Universal Finite-Gap Upper Pinning (`PosCovers`):**
generalizes `covBy`-only upper pinning (`k = 0`) to arbitrary finite gaps `k : ℕ`, arbitrary
strides `l ≥ 1`, and arbitrary shift counts `m ≥ 1`. If `q ⋖ p`, `PosCovers q b`, and any
`Fact zs l` satisfies `IterSucc (k + 1) zs[i] zs[i + 1]`, `zs[i + m * l] < q`, and
`zs[i + m * l + 1] = q` (with `i + m * l + 2 < zs.length`), then `PosCovers p b`. -/
theorem posCovers_succ_of_fact_iterSucc_pin {b q p : Ω} {zs : List Ω} {l i k m : ℕ}
    (hqp : q ⋖ p) (hcov : PosCovers q b)
    (hf : Fct zs l) (hm : 1 ≤ m) (hi : i + m * l + 2 < zs.length)
    (hgap : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)))
    (hlow : zs[i + m * l]'(by omega) < q)
    (hq_eq : zs[i + m * l + 1]'(by omega) = q) :
    PosCovers p b := by
  classical
  refine posCovers_succ_of_finite_images hqp hcov ⟨zs.toFinset, ?_⟩
  refine (iterSucc_finite (k + 1) (zs[i + m * l]'(by omega))).subset ?_
  rintro y ⟨h, ch, _, rfl⟩
  obtain ⟨k', hk'_le, hk'⟩ := posCopy_maps_into_iterSucc_of_fact hf hm hi hgap hlow hq_eq
    (fun z hz => List.mem_toFinset.mpr hz) ch
  exact ⟨k' + 1, Nat.succ_le_succ hk'_le, hk'⟩

/-- **Universal Finite-Gap Upper Pinning (Signed `Covers`):**
same finite-gap pinning for signed `Covers q b → Covers p b`. -/
theorem covers_succ_of_fact_iterSucc_pin {b q p : Ω} {zs : List Ω} {l i k m : ℕ}
    (hqp : q ⋖ p) (hcov : Covers q b)
    (hf : Fct zs l) (hm : 1 ≤ m) (hi : i + m * l + 2 < zs.length)
    (hgap : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)))
    (hlow : zs[i + m * l]'(by omega) < q)
    (hq_eq : zs[i + m * l + 1]'(by omega) = q) :
    Covers p b := by
  classical
  refine covers_succ_of_finite_images hqp hcov ⟨zs.toFinset, ?_⟩
  refine (iterSucc_finite (k + 1) (zs[i + m * l]'(by omega))).subset ?_
  rintro y ⟨h, ch, _, rfl⟩
  obtain ⟨k', hk'_le, hk'⟩ := posCopy_maps_into_iterSucc_of_fact hf hm hi hgap hlow hq_eq
    (fun z hz => List.mem_toFinset.mpr hz) (posCopy_of_copy ch)
  exact ⟨k' + 1, Nat.succ_le_succ hk'_le, hk'⟩

/-- **No Finite-Gap Pinning at Any Failing Positive Threshold:**
at any `q ⋖ p` with `PosCovers q b` and `¬ PosCovers p b`, no `Fact zs l` (`l ≥ 1`) can
finite-gap pin `q` at any shift `m ≥ 1`. -/
theorem not_fact_iterSucc_pin_at_failing_pos_threshold {b q p : Ω} {zs : List Ω} {l i k m : ℕ}
    (hqp : q ⋖ p) (hcov : PosCovers q b) (hncov : ¬ PosCovers p b)
    (hf : Fct zs l) (hm : 1 ≤ m) (hi : i + m * l + 2 < zs.length)
    (hgap : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)))
    (hlow : zs[i + m * l]'(by omega) < q)
    (hq_eq : zs[i + m * l + 1]'(by omega) = q) :
    False :=
  hncov (posCovers_succ_of_fact_iterSucc_pin hqp hcov hf hm hi hgap hlow hq_eq)

/-- **No Finite-Gap Pinning at Any Failing Signed Threshold:** -/
theorem not_fact_iterSucc_pin_at_failing_signed_threshold {b q p : Ω} {zs : List Ω} {l i k m : ℕ}
    (hqp : q ⋖ p) (hcov : Covers q b) (hncov : ¬ Covers p b)
    (hf : Fct zs l) (hm : 1 ≤ m) (hi : i + m * l + 2 < zs.length)
    (hgap : IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)))
    (hlow : zs[i + m * l]'(by omega) < q)
    (hq_eq : zs[i + m * l + 1]'(by omega) = q) :
    False :=
  hncov (covers_succ_of_fact_iterSucc_pin hqp hcov hf hm hi hgap hlow hq_eq)

/-- **Canonical Signed Threshold Exclusion (`S_I < C_I`):**
if `S_I < C_I`, the canonical least failing predecessor `q ⋖ p < S_I` cannot be finite-gap
pinned by ANY `Fact zs l` at any stride `l ≥ 1`, any shift `m ≥ 1`, and any finite gap `k`. -/
theorem exists_stageOneI_threshold_no_iterSucc_pin (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) :
    ∃ q p : Ω, q ⋖ p ∧ p < stageOneI reg ∧
      Covers q (stageOneI reg) ∧ ¬ Covers p (stageOneI reg) ∧
      ∀ (zs : List Ω) (l i k m : ℕ), Fct zs l → 1 ≤ m → (hi : i + m * l + 2 < zs.length) →
        IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)) →
        zs[i + m * l]'(by omega) < q → zs[i + m * l + 1]'(by omega) = q → False := by
  obtain ⟨q, p, _, hqp, hpS, hcov, hncov, -, -, -, -⟩ :=
    stageOneI_sliding_dichotomy reg hlt
  exact ⟨q, p, hqp, hpS, hcov, hncov, fun zs l i k m hf hm hi hgap hlow hq_eq =>
    not_fact_iterSucc_pin_at_failing_signed_threshold hqp hcov hncov hf hm hi hgap hlow hq_eq⟩

/-- **Canonical Positive Threshold Exclusion (`S_I^+ < C_I^+`):**
if `S_I^+ < C_I^+`, the canonical least failing positive predecessor `q ⋖ p < S_I^+` cannot be
finite-gap pinned by ANY `Fact zs l` at any stride `l ≥ 1`, any shift `m ≥ 1`, and any `k`. -/
theorem exists_posStageOneI_threshold_no_iterSucc_pin (reg : Reg Ω)
    (hlt : posStageOneI reg < leastPosCoreI reg) :
    ∃ q p : Ω, q ⋖ p ∧ p < posStageOneI reg ∧
      PosCovers q (posStageOneI reg) ∧ ¬ PosCovers p (posStageOneI reg) ∧
      ∀ (zs : List Ω) (l i k m : ℕ), Fct zs l → 1 ≤ m → (hi : i + m * l + 2 < zs.length) →
        IterSucc (k + 1) (zs[i]'(by omega)) (zs[i + 1]'(by omega)) →
        zs[i + m * l]'(by omega) < q → zs[i + m * l + 1]'(by omega) = q → False := by
  obtain ⟨q, p, _, hqp, hpS, hcov, hncov, -, -, -, -⟩ :=
    posStageOneI_sliding_dichotomy reg hlt
  exact ⟨q, p, hqp, hpS, hcov, hncov, fun zs l i k m hf hm hi hgap hlow hq_eq =>
    not_fact_iterSucc_pin_at_failing_pos_threshold hqp hcov hncov hf hm hi hgap hlow hq_eq⟩

end FiniteGapUpperPinning

/-! ## Part 3: Case-2 `covBy`-Block Closure (`ImageCoreCovBlockReset`) -/

section CaseTwoCovBlockClosure

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every element of `InCovBlock q F` is a finite iterated `covBy`-successor of `q`. -/
theorem iterSucc_of_inCovBlock {q : Ω} {F : Finset Ω} {x : Ω} (hx : InCovBlock q F x) :
    ∃ k : ℕ, IterSucc k q x := by
  induction hx with
  | base _ => exact ⟨0, rfl⟩
  | step _ _ hcov ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, _, hk, hcov⟩

/-- Exact characterization of `InCovBlock q F`: `x` lies in `InCovBlock q F` iff `IterSucc k q x`
for some `k` and every intermediate iterated successor `u` (`m ≤ k`) belongs to `F`. -/
theorem inCovBlock_iff_iterSucc_and_closed {q : Ω} {F : Finset Ω} {x : Ω} :
    InCovBlock q F x ↔
      ∃ k : ℕ, IterSucc k q x ∧ ∀ m ≤ k, ∀ u, IterSucc m q u → u ∈ F := by
  constructor
  · intro hx
    induction hx with
    | base hq =>
      refine ⟨0, rfl, fun m hm u hu => ?_⟩
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      obtain rfl : q = u := hu
      exact hq
    | @step a b ha hb hcov ih =>
      obtain ⟨k, hk, hcl⟩ := ih
      refine ⟨k + 1, ⟨a, hk, hcov⟩, fun m hm u hu => ?_⟩
      rcases Nat.le_succ_iff.mp hm with hle | rfl
      · exact hcl m hle u hu
      · have heq : u = b := iterSucc_unique_right hu ⟨a, hk, hcov⟩
        rwa [heq]
  · rintro ⟨k, hk, hcl⟩
    induction k generalizing x with
    | zero =>
      obtain rfl : q = x := hk
      exact InCovBlock.base (hcl 0 le_rfl q rfl)
    | succ k ih =>
      obtain ⟨a, ha, hcov⟩ := hk
      have ha_in : InCovBlock q F a := ih ha (fun m hm u hu => hcl m (Nat.le_succ_of_le hm) u hu)
      have hx_mem : x ∈ F := hcl (k + 1) le_rfl x ⟨a, ha, hcov⟩
      exact InCovBlock.step ha_in hx_mem hcov

/-- Exact bridge between `ImageCoreCovBlockReset.FinSuccAbove` and
`JointPinsFiniteGapRigidity.IterSucc`: `FinSuccAbove q x ↔ ∃ k, IterSucc (k + 1) q x`. -/
theorem finSuccAbove_iff_exists_iterSucc_pos {q x : Ω} :
    FinSuccAbove q x ↔ ∃ k : ℕ, IterSucc (k + 1) q x := by
  constructor
  · intro h
    induction h with
    | cov hcov => exact ⟨0, iterSucc_one.mpr hcov⟩
    | step _ hcov ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, hk, hcov⟩
  · rintro ⟨k, hk⟩
    induction k generalizing x with
    | zero => exact FinSuccAbove.cov (iterSucc_one.mp hk)
    | succ k ih =>
      obtain ⟨a, ha, hcov⟩ := hk
      exact FinSuccAbove.step (ih ha) hcov

/-- Helper: any finite iterated `covBy`-chain `IterSucc K q x` is contained in a finite set `C`
such that every superset `F ⊇ C` places all intermediate points `m ≤ K` into `InCovBlock q F`. -/
theorem exists_finset_inCovBlock_of_iterSucc :
    ∀ {K : ℕ} {q x : Ω}, IterSucc K q x →
      ∃ C : Finset Ω, ∀ F : Finset Ω, C ⊆ F →
        ∀ m ≤ K, ∀ u, IterSucc m q u → InCovBlock q F u
  | 0, q, x, hx => by
    obtain rfl : q = x := hx
    refine ⟨{q}, fun F hCF m hm u hu => ?_⟩
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    obtain rfl : q = u := hu
    exact InCovBlock.base (hCF (Finset.mem_singleton_self q))
  | K + 1, q, x, ⟨c, hc, hcx⟩ => by
    classical
    obtain ⟨C₀, hC₀⟩ := exists_finset_inCovBlock_of_iterSucc hc
    refine ⟨insert x C₀, fun F hCF m hm u hu => ?_⟩
    have hC₀F : C₀ ⊆ F := fun z hz => hCF (Finset.mem_insert_of_mem hz)
    rcases Nat.le_succ_iff.mp hm with hle | rfl
    · exact hC₀ F hC₀F m hle u hu
    · have hux : u = x := iterSucc_unique_right hu ⟨c, hc, hcx⟩
      subst hux
      exact InCovBlock.step (hC₀ F hC₀F K le_rfl c hc) (hCF (Finset.mem_insert_self u C₀)) hcx

/-- **Case-2 Step-1 `dropLast` Hull Rigidity (Without Requiring `r ⋖ q ∈ ys`):**
if a step-1 `Fact ys 1` meets `InCovBlock q F` in ANY two distinct elements `u < v` inside
`ys.dropLast`, then EVERY `y ∈ ys.dropLast` with `q ≤ y` is a finite iterated `covBy`-successor
of `q` (`∃ K, IterSucc K q y`, i.e., `y = q ∨ FinSuccAbove q y`). -/
theorem fact_step_one_two_in_covBlock_dropLast_iterSucc {q u v : Ω} {F : Finset Ω} {ys : List Ω}
    (hf : Fct ys 1)
    (hu_mem : u ∈ ys.dropLast) (hv_mem : v ∈ ys.dropLast)
    (huv : u < v)
    (hu_in : InCovBlock q F u) (hv_in : InCovBlock q F v) :
    ∀ y ∈ ys.dropLast, q ≤ y → ∃ K : ℕ, IterSucc K q y := by
  have hsh := SubtleOmega.fact_shape hf
  have hpw : ys.Pairwise (· < ·) := hsh.1
  obtain ⟨ku, hku⟩ := iterSucc_of_inCovBlock hu_in
  obtain ⟨kv, hkv⟩ := iterSucc_of_inCovBlock hv_in
  have hku_lt_kv : ku < kv := by
    by_contra hnot
    exact not_lt_of_ge (iterSucc_mono (not_lt.mp hnot) hkv hku) huv
  have hkv_eq : kv = ku + (kv - ku) := (Nat.add_sub_cancel' hku_lt_kv.le).symm
  have hiter_uv : IterSucc (kv - ku) u v := by
    have hkv' : IterSucc (ku + (kv - ku)) q v := hkv_eq ▸ hkv
    obtain ⟨u', hu', hrem⟩ := iterSucc_add.mp hkv'
    have heq : u' = u := iterSucc_unique_right hu' hku
    rwa [heq] at hrem
  obtain ⟨d, hd⟩ : ∃ d : ℕ, kv - ku = d + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  have hiter_uv' : IterSucc (d + 1) u v := hd ▸ hiter_uv
  obtain ⟨iu, hiu_dl, hyu_dl⟩ := List.getElem_of_mem hu_mem
  obtain ⟨iv, hiv_dl, hyv_dl⟩ := List.getElem_of_mem hv_mem
  have hyu : ys[iu]'(by rw [List.length_dropLast] at hiu_dl; omega) = u := by
    simpa [List.getElem_dropLast hiu_dl] using hyu_dl
  have hyv : ys[iv]'(by rw [List.length_dropLast] at hiv_dl; omega) = v := by
    simpa [List.getElem_dropLast hiv_dl] using hyv_dl
  rw [List.length_dropLast] at hiu_dl hiv_dl
  have hiu_lt_iv : iu < iv := by
    by_contra hnot
    rcases (not_lt.mp hnot).eq_or_lt with rfl | hgt
    · exact huv.ne (hyu.symm.trans hyv)
    · have := List.pairwise_iff_getElem.mp hpw iv iu (by omega) (by omega) hgt
      rw [hyv, hyu] at this
      exact lt_asymm huv this
  have hiu1_le_iv : iu + 1 ≤ iv := by omega
  have hyiu1_le_v : ys[iu + 1]'(by omega) ≤ v := by
    rcases hiu1_le_iv.eq_or_lt with heq | hlt
    · simp [heq, hyv]
    · rw [← hyv]
      exact (List.pairwise_iff_getElem.mp hpw (iu + 1) iv (by omega) (by omega) hlt).le
  have hyu_lt_iu1 : ys[iu]'(by omega) < ys[iu + 1]'(by omega) :=
    List.pairwise_iff_getElem.mp hpw iu (iu + 1) (by omega) (by omega) (by omega)
  obtain ⟨k0, _, hk0⟩ : ∃ k0 ≤ d, IterSucc (k0 + 1) (ys[iu]'(by omega)) (ys[iu + 1]'(by omega)) := by
    refine exists_iterSucc_of_Ioo_card_le d hyu_lt_iu1 fun s hs => ?_
    refine iterSucc_Ioo_card_le hiter_uv' s fun z hz => ?_
    exact ⟨hyu ▸ (hs z hz).1, lt_of_lt_of_le (hs z hz).2 hyiu1_le_v⟩
  intro y hy hqy
  obtain ⟨j, hj_dl, hyj_dl⟩ := List.getElem_of_mem hy
  have hyj : ys[j]'(by rw [List.length_dropLast] at hj_dl; omega) = y := by
    simpa [List.getElem_dropLast hj_dl] using hyj_dl
  rw [List.length_dropLast] at hj_dl
  by_cases hju : j < iu
  · have hy_lt_u : y < u := by
      rw [← hyj, ← hyu]
      exact List.pairwise_iff_getElem.mp hpw j iu (by omega) (by omega) hju
    exact iterSucc_of_inCovBlock (inCovBlock_downward_closed hu_in hqy hy_lt_u.le)
  · have hiu_le_j : iu ≤ j := not_lt.mp hju
    obtain ⟨K, _, hK⟩ := fact_step_one_dropLast_iterSucc_of_pair hf (by omega) hk0 j hiu_le_j hj_dl
    rw [hyu, hyj] at hK
    exact ⟨ku + K, iterSucc_add.mpr ⟨u, hku, hK⟩⟩

/-- **Case-2 Finite Hull Extension & Complete `dropLast` Fixity:**
under the same hypotheses (`Fact ys 1` meeting `InCovBlock q F` in two distinct points `u < v`
inside `ys.dropLast`), there exists a finite extension `F' ⊇ F ∪ ys.toFinset` such that
`ys.dropLast ⊆ Iio q ∪ InCovBlock q F'` and `resetCovBlock q F' f` fixes `ys.dropLast`
verbatim for every `f` fixing `F' ∩ Iio q`. -/
theorem exists_finset_covBlock_containing_step_one_dropLast {q u v : Ω} {F : Finset Ω}
    {ys : List Ω} (hf : Fct ys 1)
    (hu_mem : u ∈ ys.dropLast) (hv_mem : v ∈ ys.dropLast)
    (huv : u < v)
    (hu_in : InCovBlock q F u) (hv_in : InCovBlock q F v) :
    ∃ F' : Finset Ω, F ⊆ F' ∧ (∀ y ∈ ys, y ∈ F') ∧
      (∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F' y) ∧
      ∀ f : Ω → Ω, (∀ x ∈ F', x < q → f x = x) →
        ys.dropLast.map (resetCovBlock q F' f) = ys.dropLast := by
  classical
  have hsh := SubtleOmega.fact_shape hf
  have hpw : ys.Pairwise (· < ·) := hsh.1
  have hne_dl : ys.dropLast ≠ [] := fun h => by simp [h] at hu_mem
  let m : Ω := ys.dropLast.getLast hne_dl
  have hm_mem : m ∈ ys.dropLast := List.getLast_mem hne_dl
  have hlen_dl : 0 < ys.dropLast.length := List.length_pos_iff.mpr hne_dl
  have hdl_le_m : ∀ y ∈ ys.dropLast, y ≤ m := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hmeq : m = ys.dropLast[ys.dropLast.length - 1]'(by omega) := List.getLast_eq_getElem hne_dl
    rw [hmeq]
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with hlt | heq
    · have hpw_dl : ys.dropLast.Pairwise (· < ·) := hpw.sublist (List.dropLast_sublist ys)
      exact (List.pairwise_iff_getElem.mp hpw_dl j (ys.dropLast.length - 1) hj (by omega) hlt).le
    · simp [heq]
  have hqm : q ≤ m := (inCovBlock_ge hu_in).trans (hdl_le_m u hu_mem)
  obtain ⟨Km, hKm⟩ := fact_step_one_two_in_covBlock_dropLast_iterSucc hf hu_mem hv_mem huv hu_in hv_in
    m hm_mem hqm
  obtain ⟨C, hC⟩ := exists_finset_inCovBlock_of_iterSucc hKm
  let F' : Finset Ω := F ∪ ys.toFinset ∪ C
  have hFF' : F ⊆ F' := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hysF' : ∀ y ∈ ys, y ∈ F' := fun y hy =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr hy))
  have hCF' : C ⊆ F' := fun x hx => Finset.mem_union_right _ hx
  have hall : ∀ y ∈ ys.dropLast, y < q ∨ InCovBlock q F' y := by
    intro y hy
    rcases lt_or_ge y q with hlt | hge
    · exact Or.inl hlt
    · right
      obtain ⟨Ky, hKy⟩ := fact_step_one_two_in_covBlock_dropLast_iterSucc hf hu_mem hv_mem huv
        hu_in hv_in y hy hge
      have hKy_le : Ky ≤ Km := by
        by_contra hgt
        exact not_lt_of_ge (hdl_le_m y hy) (iterSucc_strictMono (not_le.mp hgt) hKm hKy)
      exact hC F' hCF' Ky hKy_le y hKy
  refine ⟨F', hFF', hysF', hall, fun f hfix => ?_⟩
  exact map_resetCovBlock_eq_self_of_lt_or_in hfix
    (fun y hy => hysF' y (List.dropLast_subset ys hy)) hall

end CaseTwoCovBlockClosure

/-! ## Part 4: `R1Calculator` `< ε₀` Kernel Verification (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmegaAdd4 : ONote := ONote.oadd oOne 1 oFour
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqAdd2 : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqAdd3 : ONote := ONote.oadd oTwo 1 oThree
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaEnd : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaEndPlus : ONote := ONote.oadd oOmega 1 oOmegaAdd2
private def oOmegaPowOmegaAdd1 : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaAdd1End : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmegaPowOmegaAdd1EndPlus : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3
private def oOmegaPowOmegaAdd2 : ONote := ONote.oadd oOmegaAdd2 1 ONote.zero
private def oOmegaPowOmegaAdd2End : ONote := ONote.oadd oOmegaAdd2 1 oOmegaAdd3
private def oOmegaPowOmegaAdd2EndPlus : ONote := ONote.oadd oOmegaAdd2 1 oOmegaAdd4

/-- Kernel-verified `R1Calculator` checks (`by decide`) for `< ε₀` finite-gap and
stage-1 landmarks:
- `endpoint (ω) = ω + 1` (gap 1);
- `endpoint (ω^2) = ω^2 + 2` (gap 2);
- `endpoint (ω^ω) = ω^ω + ω + 1`;
- `endpoint (ω^(ω + 1)) = ω^(ω + 1) + ω + 2`;
- `endpoint (ω^(ω + 2)) = ω^(ω + 2) + ω + 3`. -/
theorem r1check_finite_gap_contraction_landmarks :
    endpoint oOmega = oOmegaAdd1 ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    endpoint oOmegaSq = oOmegaSqAdd2 ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd3, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaEnd ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEndPlus, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaAdd1 = oOmegaPowOmegaAdd1End ∧
    intervalCheck ⟨oOmegaPowOmegaAdd1, by decide⟩ ⟨oOmegaPowOmegaAdd1End, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaAdd1, by decide⟩ ⟨oOmegaPowOmegaAdd1EndPlus, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaAdd2 = oOmegaPowOmegaAdd2End ∧
    intervalCheck ⟨oOmegaPowOmegaAdd2, by decide⟩ ⟨oOmegaPowOmegaAdd2End, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaAdd2, by decide⟩ ⟨oOmegaPowOmegaAdd2EndPlus, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreFiniteGapContraction

#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.gap_inj_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.fact_iterSucc_shift
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.fact_iterSucc_iter_shift
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.exists_covBy_pred_of_fact_iterSucc_shift
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.fact_step_one_dropLast_iterSucc_of_pair
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.fact_ordinal_le_add_of_iterSucc
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.fact_step_one_dropLast_lt_add_omega_ordinal
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.posCopy_maps_into_iterSucc_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.posCovers_succ_of_fact_iterSucc_pin
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.covers_succ_of_fact_iterSucc_pin
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.not_fact_iterSucc_pin_at_failing_pos_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.not_fact_iterSucc_pin_at_failing_signed_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.exists_stageOneI_threshold_no_iterSucc_pin
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.exists_posStageOneI_threshold_no_iterSucc_pin
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.iterSucc_of_inCovBlock
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.inCovBlock_iff_iterSucc_and_closed
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.finSuccAbove_iff_exists_iterSucc_pos
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.exists_finset_inCovBlock_of_iterSucc
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.fact_step_one_two_in_covBlock_dropLast_iterSucc
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.exists_finset_covBlock_containing_step_one_dropLast
#print axioms LogicUnity.CrossRepo.ImageCoreFiniteGapContraction.r1check_finite_gap_contraction_landmarks
