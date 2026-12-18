import LogicUnity.CrossRepo.ImageCoreNoCrossingShift
import LogicUnity.CrossRepo.ImageCoreStageOne
import R1Calculator.Correctness

/-!
# `ImageCore` (`I`-Side): `NoCrossing` Successor-Step Law, `GoodCut` Semigroup Algebra,
# Zero-Pinning-Block Stage-1 Closure, and the Unconditional `GoodCut`-Desert Theorem

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side)
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses).

## Main results

1. **`NoCrossing` Successor-Step & Closure Laws (`Section 1: NoCrossingStepLaws`):**
   - `noCrossing_succ_iff_no_nontrivial_head`: for any `D` with `NoCrossing D`,
     `NoCrossing (D + 1) ↔ ¬ ∃ zs l, Fact zs l ∧ l + 2 ≤ zs.length ∧ zs[0] = D`.
   - `noCrossing_succ_of_noCrossing_succ`, `noCrossing_add_nat_of_succ`,
     `noCrossing_add_omega_of_succ`: every `NoCrossing` successor `D₀ + 1` automatically
     propagates to `D₀ + 1 + n` (`∀ n : ℕ`) and to `D₀ + ω`.
   - `not_fact_triple_pin_le_prev_last_of_noCrossing`: corollary of `lt_pin_of_noCrossing_fact`
     forbidding `Fact [a, b, d] 1` with `b ≤ c < d` whenever `NoCrossing a` and a nontrivial
     `Fact` starts at `a` with last element `c`.

2. **`IsLeastTopType` and `GoodCut` Semigroup Algebra (`Section 2: GoodCutAlgebra`):**
   Define `IsLeastTopType t := ∃ P : Finset O, LeastTopTypeParam 0 P t` and
   `GoodCut D₀ := NoCrossing (D₀ + 1) ∧ IsLeastTopType D₀`.
   - `isLeastTopType_zero`, `isLeastTopType_succ`, `isLeastTopType_add_nat`,
     `isLeastTopType_lt_stageOneI`.
   - `exists_bounded_pinning_of_isLeastTopType`: every `IsLeastTopType D₀` has a finite witness
     `P₀ ⊆ Iic D₀` pinning `[D₀ + 1, ∞)` under every `Copy 0`.
   - `isLeastTopType_add_of_goodCut`: `GoodCut D₀ → IsLeastTopType b → IsLeastTopType ((D₀ + 1) + b)`.
   - `goodCut_add`: `GoodCut D₀ → GoodCut E₀ → GoodCut ((D₀ + 1) + E₀)` (semigroup closure).
   - `goodCut_succ`, `goodCut_add_nat`, `goodCut_mul_succ`: for every `GoodCut D₀` and `n : ℕ`,
     `(D₀ + 1) * (n + 1)` is a `GoodCut`-successor.
   - Concrete witnesses: `goodCut_zero`, `goodCut_omega_pow_omega_add_three`,
     `goodCut_iter` (`ω^ω * (k + 1) + ω + 3` for all `k : ℕ`).

3. **Zero-Pinning-Block Stage-1 Closure, Unconditional `GoodCut`-Desert Theorem, and
   Unconditional Cofinal-`GoodCut` Criterion (`Section 3: GoodCutStageOneClosure`):**
   - `add_lt_stageOneI_of_goodCut` & `add_stageOneI_eq_of_goodCut`:
     `GoodCut D₀ → (D₀ + 1) + S_I = S_I`.
   - `covers_stageOneI_of_goodCut` & `next_eq_stageOneI_of_goodCut`:
     `GoodCut D₀ → Covers (D₀ + 1) S_I ∧ next (D₀ + 1) = S_I`.
   - `covers_mul_omega_stageOneI_of_goodCut`:
     `GoodCut D₀ → NoCrossing ((D₀ + 1) * ω) ∧ (D₀ + 1) * ω ≤ S_I ∧ Covers ((D₀ + 1) * ω) S_I ∧ next ((D₀ + 1) * ω) = S_I`.
   - `goodCut_mul_omega_le_failing_threshold` & `no_goodCut_at_or_above_failing_threshold`:
     if `Covers q S_I ∧ ¬ Covers (q + 1) S_I`, then **unconditionally (without assuming
     `Ordinal.IsPrincipal (· + ·) S_I`)**, every `GoodCut D₀` satisfies `(D₀ + 1) * ω ≤ q`
     and `D₀ < q`, so `[q, S_I)` contains NO `GoodCut` at all (in particular `¬ GoodCut q`).
   - `stageOneI_eq_leastCoreI_and_isPrincipal_of_cofinal_goodCut`:
     if `GoodCut`s are cofinal in `S_I`, then **unconditionally**
     `S_I = C_I ∧ Ordinal.IsPrincipal (· + ·) S_I`.
   - `stageOneI_lt_leastCoreI_goodCut_desert`: bundled unconditional desert theorem for `S_I < C_I`.

4. **`R1Calculator` kernel checks below `ε₀` (`Section 4: R1Checks`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreGoodCutClosure

open Ordinal Order
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers
  (NoCrossing fact_head_isSuccLimit_of_nontrivial lt_pin_of_noCrossing_fact
   covers_stageOneI_of_noCrossing_pinnedBlock)
open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaAddOmega
  (omegaPowOmegaBlock omega_pow_omega_add_three_le_copy_zero
   noCrossing_omega_pow_omega_add_omega_four)
open LogicUnity.CrossRepo.ImageCoreNoCrossingShift
open scoped Ordinal

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}
private noncomputable abbrev SI : O := ImageCoreStageOne.stageOneI ImageCore.reg_ordinal.{0}
private noncomputable abbrev CI : O := ImageCoreStageOne.leastCoreI ImageCore.reg_ordinal.{0}

private lemma SI_eq : SI = ImageCoreOmegaPowOmegaCovers.stageOneI := by
  simp only [SI, ImageCoreStageOne.stageOneI, ImageCoreStageOne.botI_ordinal,
    ImageCoreOmegaPowOmegaCovers.stageOneI]

private lemma countable_Iio_zero_ord : (Set.Iio (0 : O)).Countable := by
  rw [← ImageCoreStageOne.botI_ordinal]
  exact ImageCoreStageOne.Iio_botI_countable ImageCore.reg_ordinal.{0}

private lemma covers_zero_SI : ImageCore.Covers (0 : O) SI := by
  rw [SI_eq]
  exact (ImageCore.next_spec ImageCore.reg_ordinal countable_Iio_zero_ord).2.1

private lemma sub_lt_of_ge_of_lt_add {D y top : O} (hD : D ≤ y) (hlt : y < D + top) :
    y - D < top := by
  have h1 : D + (y - D) < D + top := by rwa [Ordinal.add_sub_cancel_of_le hD]
  exact (add_lt_add_iff_left D).mp h1

private lemma sub_lt_sub_of_ge_of_lt {D x y : O} (hD : D ≤ x) (hxy : x < y) :
    x - D < y - D := by
  have hDy : D ≤ y := hD.trans hxy.le
  have h1 : D + (x - D) < D + (y - D) := by
    rw [Ordinal.add_sub_cancel_of_le hD, Ordinal.add_sub_cancel_of_le hDy]
    exact hxy
  exact (add_lt_add_iff_left D).mp h1

/-! ### 1. Exact `NoCrossing` Successor-Step Law, Propagation, and Triple-Pin Exclusion -/

section NoCrossingStepLaws

/-- **Exact `NoCrossing` Successor-Step Law:** given `NoCrossing D`, `NoCrossing (D + 1)`
holds iff `D` is not the head of any nontrivial `SubtleOmega.Fact`. -/
theorem noCrossing_succ_iff_no_nontrivial_head {D : O} (hnc : NoCrossing D) :
    NoCrossing (D + 1) ↔
      ¬ ∃ (zs : List O) (l : ℕ),
        SubtleOmega.Fact zs l ∧ ∃ (hlen : l + 2 ≤ zs.length), zs[0]'(by omega) = D := by
  constructor
  · rintro hnc1 ⟨zs, l, hf, hlen, h0⟩
    have hsh := fact_shape hf
    have hne : zs ≠ [] := by intro h; simp [h] at hlen
    have hlast_lt : zs.getLast hne < D + 1 :=
      hnc1 zs l hf hlen (h0 ▸ lt_add_one D) _ (List.getLast_mem hne)
    have h0_lt_last : zs[0]'(by omega) < zs.getLast hne := by
      rw [List.getLast_eq_getElem hne]
      exact List.pairwise_iff_getElem.mp hsh.1 0 (zs.length - 1)
        (by omega) (by omega) (by omega)
    rw [h0] at h0_lt_last
    have hD1_le : D + 1 ≤ zs.getLast hne := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt h0_lt_last
    exact not_lt_of_ge hD1_le hlast_lt
  · intro hno zs l hf hlen h0lt z hz
    have hle : zs[0]'(by omega) ≤ D := by
      have : zs[0]'(by omega) < Order.succ D := by rwa [Order.succ_eq_add_one]
      exact Order.le_of_lt_succ this
    rcases hle.eq_or_lt with heq | hlt
    · exact absurd ⟨zs, l, hf, hlen, heq⟩ hno
    · exact (hnc zs l hf hlen hlt z hz).trans (lt_add_one D)

/-- Every `NoCrossing` successor automatically propagates to the next successor:
`NoCrossing (D₀ + 1) → NoCrossing (D₀ + 2)`. -/
theorem noCrossing_succ_of_noCrossing_succ {D₀ : O} (hnc : NoCrossing (D₀ + 1)) :
    NoCrossing (D₀ + 2) := by
  have h2 : D₀ + 2 = (D₀ + 1) + 1 := by
    rw [add_assoc]; norm_num
  rw [h2, noCrossing_succ_iff_no_nontrivial_head hnc]
  rintro ⟨zs, l, hf, hlen, h0⟩
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  rw [h0, ← Order.succ_eq_add_one] at hlim
  exact hlim.2 D₀ (Order.covBy_succ D₀)

/-- Every `NoCrossing` successor propagates through all finite additions `+ n`. -/
theorem noCrossing_add_nat_of_succ {D₀ : O} (hnc : NoCrossing (D₀ + 1)) (n : ℕ) :
    NoCrossing (D₀ + 1 + (n : O)) := by
  induction n with
  | zero => simpa using hnc
  | succ n ih =>
    have hstep : D₀ + 1 + ((n + 1 : ℕ) : O) = (D₀ + 1 + (n : O)) + 1 := by
      rw [Nat.cast_succ]; simp only [add_assoc]
    rw [hstep, noCrossing_succ_iff_no_nontrivial_head ih]
    rintro ⟨zs, l, hf, hlen, h0⟩
    have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
    have hsucc : D₀ + 1 + (n : O) = Order.succ (D₀ + (n : O)) := by
      cases n with
      | zero => simp [Order.succ_eq_add_one]
      | succ m =>
        rw [Nat.cast_succ, Order.succ_eq_add_one, add_assoc]
        have h1 : (1 : O) + ((m : O) + 1) = (m : O) + 1 + 1 := by
          have : (1 : O) + (m : O) = (m : O) + 1 := by
            rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm, Nat.cast_add, Nat.cast_one]
          rw [← add_assoc, this]
        rw [h1, ← add_assoc]
    rw [h0, hsucc] at hlim
    exact hlim.2 (D₀ + (n : O)) (Order.covBy_succ _)

/-- Every `NoCrossing` successor propagates to the `+ ω` limit: `NoCrossing (D₀ + ω)`. -/
theorem noCrossing_add_omega_of_succ {D₀ : O} (hnc : NoCrossing (D₀ + 1)) :
    NoCrossing (D₀ + ω) := by
  refine noCrossing_of_cofinal fun β hβ => ?_
  by_cases hlt : β < D₀ + 1
  · refine ⟨D₀ + 1, hlt, ?_, hnc⟩
    exact (add_le_add_iff_left D₀).mpr (Ordinal.one_lt_omega0.le)
  · have hge : D₀ + 1 ≤ β := not_lt.mp hlt
    have hD₀ : D₀ ≤ β := le_self_add.trans hge
    have hsub_lt : β - D₀ < ω := sub_lt_of_ge_of_lt_add hD₀ hβ
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hsub_lt
    have hβ_eq : β = D₀ + (n : O) := by
      rw [← hn, Ordinal.add_sub_cancel_of_le hD₀]
    refine ⟨D₀ + 1 + (n : O), ?_, ?_, noCrossing_add_nat_of_succ hnc n⟩
    · rw [hβ_eq, add_assoc]
      have hcomm : (1 : O) + (n : O) = (n : O) + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm, Nat.cast_add, Nat.cast_one]
      rw [hcomm, ← add_assoc]
      exact lt_add_one _
    · rw [add_assoc]
      have hlt_w : (1 : O) + (n : O) < ω := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact Ordinal.natCast_lt_omega0 (1 + n)
      exact (add_le_add_iff_left D₀).mpr hlt_w.le

/-- **Triple-pin exclusion at any `NoCrossing a`:** if `NoCrossing a` and a nontrivial
`Fact ts m` starts at `a` with last element `c`, then no triple `Fact [a, b, d] 1` can have
`b ≤ c < d`. -/
theorem not_fact_triple_pin_le_prev_last_of_noCrossing {a b c d : O} (hnc : NoCrossing a)
    {ts : List O} {m : ℕ} (hft : SubtleOmega.Fact ts m) (hlent : m + 2 ≤ ts.length)
    (ht0 : ts[0]'(by omega) = a)
    (htlast : ts.getLast (by intro h; simp [h] at hlent) = c)
    (hbc : b ≤ c) (hcd : c < d) :
    ¬ SubtleOmega.Fact [a, b, d] 1 := by
  intro hf
  have hlt := lt_pin_of_noCrossing_fact hnc hf (by simp : 1 + 2 ≤ ([a, b, d] : List O).length)
    rfl hft hlent ht0 (by simpa [htlast] using hcd)
  simp only [htlast, List.getElem_cons_succ, List.getElem_cons_zero] at hlt
  exact not_lt_of_ge hbc hlt

end NoCrossingStepLaws

/-! ### 2. `IsLeastTopType` and `GoodCut` Semigroup Algebra -/

section GoodCutAlgebra

/-- `t` is the unparameterized signed `LeastTopType` of some finite set `P ⊆ Ordinal.{0}`. -/
def IsLeastTopType (t : O) : Prop :=
  ∃ P : Finset O, LeastTopTypeParam (0 : O) P t

/-- A `GoodCut` is an ordinal `D₀` whose successor is `NoCrossing` and which is itself an
unparameterized `LeastTopType`. -/
def GoodCut (D₀ : O) : Prop :=
  NoCrossing (D₀ + 1) ∧ IsLeastTopType D₀

theorem isLeastTopType_zero : IsLeastTopType (0 : O) := by
  refine ⟨{0}, ⟨id, copy_id 0 {0}, by simp⟩, fun h _ => ⟨0, by simp, zero_le⟩⟩

theorem isLeastTopType_lt_stageOneI {t : O} (ht : IsLeastTopType t) : t < SI := by
  obtain ⟨P, hP⟩ := ht
  exact leastTopTypeParam_lt_of_covers covers_zero_SI hP

/-- **Bounded pinning theorem for `IsLeastTopType`:** every `IsLeastTopType D₀` is attained
by a finite set `P₀ ⊆ [0, D₀]` which automatically pins `[D₀ + 1, ∞)` under every `Copy 0`. -/
theorem exists_bounded_pinning_of_isLeastTopType {D₀ : O} (h : IsLeastTopType D₀) :
    ∃ P₀ : Finset O,
      (∀ x ∈ P₀, x ≤ D₀) ∧
      LeastTopTypeParam (0 : O) P₀ D₀ ∧
      (∀ (F : Finset O) (g : O → O), P₀ ⊆ F → ImageCore.Copy (0 : O) F g →
        ∀ q ∈ F, D₀ + 1 ≤ q → D₀ + 1 ≤ g q) := by
  classical
  obtain ⟨P, ⟨g₀, cg₀, hg₀le⟩, hPmin⟩ := h
  let P₀ : Finset O := P.image g₀
  have hP₀_le : ∀ x ∈ P₀, x ≤ D₀ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hg₀le y hy
  have hP₀_min : ∀ g, ImageCore.Copy (0 : O) P₀ g → ∃ x ∈ P₀, D₀ ≤ g x := by
    intro g cg
    have hcomp : ImageCore.Copy (0 : O) P (g ∘ g₀) :=
      cg₀.comp (fun y hy => Finset.mem_image_of_mem g₀ hy) cg
    obtain ⟨y, hy, hyge⟩ := hPmin (g ∘ g₀) hcomp
    exact ⟨g₀ y, Finset.mem_image_of_mem g₀ hy, hyge⟩
  have hP₀_ltp : LeastTopTypeParam (0 : O) P₀ D₀ :=
    ⟨⟨id, copy_id 0 P₀, hP₀_le⟩, hP₀_min⟩
  refine ⟨P₀, hP₀_le, hP₀_ltp, fun F g hsub cg q hq hqge => ?_⟩
  obtain ⟨x, hxP₀, hxgx⟩ := hP₀_min g (copy_mono_subset cg hsub)
  have hxq : x < q := (hP₀_le x hxP₀).trans_lt ((lt_add_one D₀).trans_le hqge)
  have hD₀_lt_gq : D₀ < g q := hxgx.trans_lt (cg.1 x (hsub hxP₀) q hq hxq)
  rw [← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt hD₀_lt_gq

/-- `IsLeastTopType` is closed under `+ 1`. -/
theorem isLeastTopType_succ {t : O} (ht : IsLeastTopType t) : IsLeastTopType (t + 1) := by
  classical
  obtain ⟨P₀, hP₀_le, _, hpin⟩ := exists_bounded_pinning_of_isLeastTopType ht
  let P₁ : Finset O := insert (t + 1) P₀
  refine ⟨P₁, ⟨id, copy_id 0 P₁, fun x hx => ?_⟩, fun g cg => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hxP₀
    · exact le_rfl
    · exact (hP₀_le x hxP₀).trans (lt_add_one t).le
  · refine ⟨t + 1, Finset.mem_insert_self _ _, ?_⟩
    exact hpin P₁ g (Finset.subset_insert _ _) cg (t + 1) (Finset.mem_insert_self _ _) le_rfl

/-- `IsLeastTopType` is closed under `+ n` for every `n : ℕ`. -/
theorem isLeastTopType_add_nat {t : O} (ht : IsLeastTopType t) (n : ℕ) :
    IsLeastTopType (t + (n : O)) := by
  induction n with
  | zero => simpa using ht
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact isLeastTopType_succ ih

/-- **Additive shift of `IsLeastTopType` across any `GoodCut`:**
if `GoodCut D₀` and `IsLeastTopType b`, then `IsLeastTopType ((D₀ + 1) + b)`. -/
theorem isLeastTopType_add_of_goodCut {D₀ b : O}
    (hD : GoodCut D₀) (hb : IsLeastTopType b) :
    IsLeastTopType ((D₀ + 1) + b) := by
  classical
  let D : O := D₀ + 1
  obtain ⟨P₀, hP₀_le, _, hpinD⟩ := exists_bounded_pinning_of_isLeastTopType hD.2
  obtain ⟨Q₀, hQ₀_le, hQ₀_ltp, _⟩ := exists_bounded_pinning_of_isLeastTopType hb
  let F : Finset O := P₀ ∪ Q₀.image (D + ·)
  refine ⟨F, ⟨id, copy_id 0 F, fun x hx => ?_⟩, fun g cg => ?_⟩
  · rcases Finset.mem_union.mp hx with hxP | hxQ
    · exact (hP₀_le x hxP).trans ((lt_add_one D₀).le.trans le_self_add)
    · obtain ⟨y, hyQ, rfl⟩ := Finset.mem_image.mp hxQ
      exact (add_le_add_iff_left D).mpr (hQ₀_le y hyQ)
  · have hmem_img : ∀ y ∈ Q₀, D + y ∈ F := fun y hy =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    have hg_ge : ∀ y ∈ Q₀, D ≤ g (D + y) := fun y hy =>
      hpinD F g Finset.subset_union_left cg (D + y) (hmem_img y hy) le_self_add
    let h : O → O := fun y => g (D + y) - D
    have hD_add_h : ∀ y ∈ Q₀, D + h y = g (D + y) := fun y hy =>
      Ordinal.add_sub_cancel_of_le (hg_ge y hy)
    have ch : ImageCore.Copy (0 : O) Q₀ h := by
      refine ⟨?_, fun _ _ hp => absurd hp (not_lt_of_ge zero_le), ?_⟩
      · intro x hx y hy hxy
        have h1 : D + h x < D + h y := by
          rw [hD_add_h x hx, hD_add_h y hy]
          exact cg.1 (D + x) (hmem_img x hx) (D + y) (hmem_img y hy)
            ((add_lt_add_iff_left D).mpr hxy)
        exact (add_lt_add_iff_left D).mp h1
      · intro ys m hys
        have hys_img : ∀ z ∈ ys.map (D + ·), z ∈ F := by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact hmem_img y (hys y hy)
        have hmap_eq : (ys.map (D + ·)).map g = (ys.map h).map (D + ·) := by
          simp only [List.map_map]
          exact List.map_congr_left fun y hy => by simp [hD_add_h y (hys y hy)]
        calc SubtleOmega.Fact ys m
            ↔ SubtleOmega.Fact (ys.map (D + ·)) m :=
              (fact_map_add_iff_of_noCrossing_succ hD.1 ys m).symm
          _ ↔ SubtleOmega.Fact ((ys.map (D + ·)).map g) m :=
              cg.2.2 (ys.map (D + ·)) m hys_img
          _ ↔ SubtleOmega.Fact ((ys.map h).map (D + ·)) m := by rw [hmap_eq]
          _ ↔ SubtleOmega.Fact (ys.map h) m :=
              fact_map_add_iff_of_noCrossing_succ hD.1 (ys.map h) m
    obtain ⟨y, hyQ, hby⟩ := hQ₀_ltp.2 h ch
    refine ⟨D + y, hmem_img y hyQ, ?_⟩
    calc D + b ≤ D + h y := (add_le_add_iff_left D).mpr hby
      _ = g (D + y) := hD_add_h y hyQ

/-- **Semigroup closure of `GoodCut`:** `GoodCut D₀ → GoodCut E₀ → GoodCut ((D₀ + 1) + E₀)`. -/
theorem goodCut_add {D₀ E₀ : O} (hD : GoodCut D₀) (hE : GoodCut E₀) :
    GoodCut ((D₀ + 1) + E₀) := by
  refine ⟨?_, isLeastTopType_add_of_goodCut hD hE.2⟩
  rw [add_assoc]
  exact noCrossing_add_of_succ hD.1 hE.1

/-- `GoodCut` is closed under `+ 1`. -/
theorem goodCut_succ {D₀ : O} (hD : GoodCut D₀) : GoodCut (D₀ + 1) := by
  refine ⟨?_, isLeastTopType_succ hD.2⟩
  have h2 : D₀ + 1 + 1 = D₀ + 2 := by rw [add_assoc]; norm_num
  rw [h2]
  exact noCrossing_succ_of_noCrossing_succ hD.1

/-- `GoodCut` is closed under `+ n` for every `n : ℕ`. -/
theorem goodCut_add_nat {D₀ : O} (hD : GoodCut D₀) (n : ℕ) : GoodCut (D₀ + (n : O)) := by
  induction n with
  | zero => simpa using hD
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact goodCut_succ ih

/-- **Uniform finite-multiple `GoodCut` closure:** for every `GoodCut D₀` and every `n : ℕ`,
`(D₀ + 1) * (n + 1)` is the successor of a `GoodCut`. -/
theorem goodCut_mul_succ {D₀ : O} (hD : GoodCut D₀) (n : ℕ) :
    ∃ E : O, E + 1 = (D₀ + 1) * ((n + 1 : ℕ) : O) ∧ GoodCut E := by
  induction n with
  | zero =>
    exact ⟨D₀, by simp, hD⟩
  | succ n ih =>
    obtain ⟨E, hEeq, hEgc⟩ := ih
    refine ⟨(D₀ + 1) + E, ?_, goodCut_add hD hEgc⟩
    calc (D₀ + 1) + E + 1 = (D₀ + 1) + (E + 1) := by rw [add_assoc]
      _ = (D₀ + 1) + (D₀ + 1) * ((n + 1 : ℕ) : O) := by rw [hEeq]
      _ = (D₀ + 1) * (1 + ((n + 1 : ℕ) : O)) := by rw [mul_add, mul_one]
      _ = (D₀ + 1) * (((1 + (n + 1) : ℕ) : O)) := by simp [Nat.cast_add]
      _ = (D₀ + 1) * (((n + 2 : ℕ) : O)) := by rw [show 1 + (n + 1) = n + 2 by omega]

/-- Concrete witness: `0` is a `GoodCut`. -/
theorem goodCut_zero : GoodCut (0 : O) := by
  refine ⟨?_, isLeastTopType_zero⟩
  intro zs l hf hlen h0
  have hlim := fact_head_isSuccLimit_of_nontrivial hf hlen
  have hw : (ω : O) ≤ zs[0]'(by omega) := by
    rw [Ordinal.omega0_le]
    intro n
    induction n with
    | zero => exact zero_le
    | succ n ih =>
      rcases ih.eq_or_lt with heq | hlt
      · exfalso
        cases n with
        | zero => exact hlim.1 (fun _ _ => heq ▸ zero_le)
        | succ m =>
          have hs : Order.succ (m : O) = zs[0]'(by omega) := by
            rw [← heq, Order.succ_eq_add_one, Nat.cast_succ]
          exact hlim.2 _ (hs ▸ Order.covBy_succ _)
      · have hs : ((n + 1 : ℕ) : O) = Order.succ (n : O) := by
          rw [Nat.cast_succ, Order.succ_eq_add_one]
        exact (hs ▸ hlim.succ_lt hlt).le
  exact absurd (hw.trans_lt h0) (not_lt_of_ge (by simpa using Ordinal.one_lt_omega0.le))

/-- Concrete witness: `ω^ω + ω + 3` is a `GoodCut`. -/
theorem goodCut_omega_pow_omega_add_three :
    GoodCut ((ω : O) ^ (ω : O) + ω + 3) := by
  refine ⟨?_, ⟨omegaPowOmegaBlock, ⟨id, copy_id 0 omegaPowOmegaBlock, ?_⟩, ?_⟩⟩
  · have h4 : (ω : O) ^ (ω : O) + ω + 3 + 1 = (ω : O) ^ (ω : O) + ω + 4 := by
      rw [add_assoc]; norm_num
    rw [h4]
    exact noCrossing_omega_pow_omega_add_omega_four
  · intro x hx
    simp only [omegaPowOmegaBlock, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact le_self_add.trans le_self_add
    · exact le_self_add
    · exact (add_le_add_iff_left _).mpr (by norm_num : (1 : O) ≤ 3)
    · exact (add_le_add_iff_left _).mpr (by norm_num : (2 : O) ≤ 3)
    · exact le_rfl
  · intro g cg
    exact ⟨(ω : O) ^ (ω : O) + ω + 3, by simp [omegaPowOmegaBlock],
      (omega_pow_omega_add_three_le_copy_zero (Finset.Subset.refl _) cg).2.2⟩

/-- Concrete family: `ω^ω * (k + 1) + ω + 3` is a `GoodCut` for every `k : ℕ`. -/
theorem goodCut_iter (k : ℕ) :
    GoodCut ((ω : O) ^ (ω : O) * ((k + 1 : ℕ) : O) + ω + 3) := by
  induction k with
  | zero => simpa using goodCut_omega_pow_omega_add_three
  | succ k ih =>
    have hstep := goodCut_add goodCut_omega_pow_omega_add_three ih
    have hEq : ((ω : O) ^ (ω : O) + ω + 3 + 1) +
        ((ω : O) ^ (ω : O) * ((k + 1 : ℕ) : O) + ω + 3) =
        (ω : O) ^ (ω : O) * ((k + 2 : ℕ) : O) + ω + 3 := by
      set A : O := (ω : O) ^ (ω : O)
      have hwa4 : (ω : O) + 4 < A := by
        have h1 : (ω : O) < A := by
          simpa [Ordinal.opow_one] using
            (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono Ordinal.one_lt_omega0
        exact Ordinal.isPrincipal_add_omega0_opow (ω : O) h1 ((Ordinal.natCast_lt_omega0 4).trans h1)
      have habs : ((ω : O) + 4) + A = A := by
        apply le_antisymm _ le_add_self
        refine le_of_forall_lt fun y hy => ?_
        by_cases hlt : y < (ω : O) + 4
        · exact hlt.trans hwa4
        · have hge : (ω : O) + 4 ≤ y := not_lt.mp hlt
          rw [← Ordinal.add_sub_cancel_of_le hge]
          exact Ordinal.isPrincipal_add_omega0_opow (ω : O) hwa4 (sub_lt_of_ge_of_lt_add hge hy)
      have hmul1 : A * ((k + 1 : ℕ) : O) = A + A * (k : O) := by
        calc A * ((k + 1 : ℕ) : O) = A * ((1 + k : ℕ) : O) := by rw [Nat.add_comm]
          _ = A * ((1 : O) + (k : O)) := by rw [Nat.cast_add, Nat.cast_one]
          _ = A + A * (k : O) := by rw [mul_add, mul_one]
      have hmul2 : A + A * ((k + 1 : ℕ) : O) = A * ((k + 2 : ℕ) : O) := by
        calc A + A * ((k + 1 : ℕ) : O) = A * ((1 : O) + ((k + 1 : ℕ) : O)) := by rw [mul_add, mul_one]
          _ = A * (((1 + (k + 1) : ℕ) : O)) := by simp [Nat.cast_add]
          _ = A * ((k + 2 : ℕ) : O) := by rw [show 1 + (k + 1) = k + 2 by omega]
      have h31 : (3 : O) + 1 = 4 := by norm_num
      calc (A + ω + 3 + 1) + (A * ((k + 1 : ℕ) : O) + ω + 3)
          = (A + (ω + 4)) + (A + A * (k : O) + ω + 3) := by
            rw [add_assoc (A + ω), h31, add_assoc A ω 4, hmul1]
        _ = A + (((ω + 4) + A) + A * (k : O) + ω + 3) := by simp only [add_assoc]
        _ = A + (A + A * (k : O) + ω + 3) := by rw [habs]
        _ = (A + A * ((k + 1 : ℕ) : O)) + ω + 3 := by rw [hmul1]; simp only [add_assoc]
        _ = A * ((k + 2 : ℕ) : O) + ω + 3 := by rw [hmul2]
    rwa [hEq] at hstep

end GoodCutAlgebra


/-! ### Section 3: Zero-Pinning-Block Stage-1 Closure, Unconditional Desert & Cofinal Criterion -/

section GoodCutStageOneClosure

private lemma countable_Iio_of_le_SI {x : O} (hx : x ≤ SI) : (Set.Iio x).Countable := by
  have hSI : (Set.Iio SI).Countable := by
    change (Set.Iio (ImageCore.next (botI reg_ordinal.{0}))).Countable
    exact (ImageCore.next_spec reg_ordinal.{0} (Iio_botI_countable reg_ordinal.{0})).2.2.1
  exact hSI.mono (Set.Iio_subset_Iio hx)

/-- `IsLeastTopType` is cofinal in `S_I`: every `b < S_I` is bounded above by some `t`
with `IsLeastTopType t`. -/
theorem exists_isLeastTopType_ge_of_lt_stageOneI {b : O} (hb : b < SI) :
    ∃ t : O, b ≤ t ∧ IsLeastTopType t := by
  obtain ⟨F, t, hFt, hbt⟩ := (Iio_stageOneI_eq_leastTopType reg_ordinal.{0} b).mp hb
  exact ⟨t, hbt, F, by simpa [botI_ordinal] using hFt⟩

/-- **Stage-1 strict closure under left-addition by any `GoodCut` successor:**
if `GoodCut D₀` and `b < S_I`, then `(D₀ + 1) + b < S_I`. -/
theorem add_lt_stageOneI_of_goodCut {D₀ b : O} (hD : GoodCut D₀) (hb : b < SI) :
    (D₀ + 1) + b < SI := by
  obtain ⟨t, hbt, ht⟩ := exists_isLeastTopType_ge_of_lt_stageOneI hb
  have hlt : (D₀ + 1) + t < SI := isLeastTopType_lt_stageOneI (isLeastTopType_add_of_goodCut hD ht)
  exact ((add_le_add_iff_left (D₀ + 1)).mpr hbt).trans_lt hlt

/-- **Exact left-absorption of `S_I` by any `GoodCut` successor (unconditional):**
`GoodCut D₀ → (D₀ + 1) + S_I = S_I`. -/
theorem add_stageOneI_eq_of_goodCut {D₀ : O} (hD : GoodCut D₀) :
    (D₀ + 1) + SI = SI := by
  apply le_antisymm _ le_add_self
  refine le_of_forall_lt fun y hy => ?_
  by_cases hlt : y < D₀ + 1
  · have hD_lt : D₀ < SI := isLeastTopType_lt_stageOneI hD.2
    have hD1_lt : D₀ + 1 < SI := by
      have hlim : Order.IsSuccLimit SI := stageOneI_isSuccLimit_ordinal
      simpa [Order.succ_eq_add_one] using hlim.succ_lt hD_lt
    exact hlt.trans hD1_lt
  · have hge : D₀ + 1 ≤ y := not_lt.mp hlt
    rw [← Ordinal.add_sub_cancel_of_le hge]
    exact add_lt_stageOneI_of_goodCut hD (sub_lt_of_ge_of_lt_add hge hy)

/-- **Zero-pinning-block stage-1 covering from `GoodCut`:**
`GoodCut D₀ → Covers (D₀ + 1) S_I`. -/
theorem covers_stageOneI_of_goodCut {D₀ : O} (hD : GoodCut D₀) :
    ImageCore.Covers (D₀ + 1) SI := by
  have hD_lt : D₀ < SI := isLeastTopType_lt_stageOneI hD.2
  have hD1_le : D₀ + 1 ≤ SI := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hD_lt
  obtain ⟨P₀, _, _, hpin⟩ := exists_bounded_pinning_of_isLeastTopType hD.2
  rw [SI_eq] at hD1_le ⊢
  exact covers_stageOneI_of_noCrossing_pinnedBlock hD1_le hD.1 P₀ hpin

/-- **Exact stage-1 `next` invariance at every `GoodCut` successor:**
`GoodCut D₀ → next (D₀ + 1) = S_I`. -/
theorem next_eq_stageOneI_of_goodCut {D₀ : O} (hD : GoodCut D₀) :
    ImageCore.next (D₀ + 1) = SI := by
  have hD_lt : D₀ < SI := isLeastTopType_lt_stageOneI hD.2
  have hD1_le : D₀ + 1 ≤ SI := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hD_lt
  have hcnt : (Set.Iio (D₀ + 1)).Countable := countable_Iio_of_le_SI hD1_le
  apply le_antisymm
  · exact (ImageCore.next_spec reg_ordinal.{0} hcnt).2.2.2 SI hD1_le
      (covers_stageOneI_of_goodCut hD)
  · have h0 : ImageCore.next (0 : O) = SI := by
      change ImageCore.next (0 : O) = stageOneI reg_ordinal.{0}
      simp [stageOneI, botI_ordinal]
    rw [← h0]
    exact next_mono reg_ordinal.{0} countable_Iio_zero_ord hcnt zero_le

/-- **`ω`-multiple `GoodCut` closure on stage 1:**
for every `GoodCut D₀`, the limit `(D₀ + 1) * ω` satisfies `NoCrossing ((D₀ + 1) * ω)`,
`(D₀ + 1) * ω ≤ S_I`, `Covers ((D₀ + 1) * ω) S_I`, and `next ((D₀ + 1) * ω) = S_I`. -/
theorem covers_mul_omega_stageOneI_of_goodCut {D₀ : O} (hD : GoodCut D₀) :
    NoCrossing ((D₀ + 1) * ω) ∧
    (D₀ + 1) * ω ≤ SI ∧
    ImageCore.Covers ((D₀ + 1) * ω) SI ∧
    ImageCore.next ((D₀ + 1) * ω) = SI := by
  let D : O := D₀ + 1
  have hD_pos : (0 : O) < D := lt_of_le_of_lt zero_le (lt_add_one D₀)
  have hmul_lt_omega : ∀ n : ℕ, D * ((n + 1 : ℕ) : O) < D * ω := fun n =>
    (Ordinal.isNormal_mul_right hD_pos).strictMono (Ordinal.natCast_lt_omega0 (n + 1))
  have hcof_step : ∀ x < D * ω, ∃ n : ℕ, x < D * ((n + 1 : ℕ) : O) := by
    intro x hx
    obtain ⟨c, hc_lt, hxc⟩ :=
      ((Ordinal.isNormal_mul_right hD_pos).lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hx
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hc_lt
    refine ⟨n, hxc.trans ?_⟩
    exact (Ordinal.isNormal_mul_right hD_pos).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  have hnc_mul : NoCrossing (D * ω) := by
    refine noCrossing_of_cofinal ?_
    intro x hx
    obtain ⟨n, hxn⟩ := hcof_step x hx
    obtain ⟨E, hEeq, hEgc⟩ := goodCut_mul_succ hD n
    exact ⟨D * ((n + 1 : ℕ) : O), hxn, (hmul_lt_omega n).le, hEeq ▸ hEgc.1⟩
  have hle_SI : D * ω ≤ SI := by
    refine le_of_forall_lt fun x hx => ?_
    obtain ⟨n, hxn⟩ := hcof_step x hx
    obtain ⟨E, hEeq, hEgc⟩ := goodCut_mul_succ hD n
    have hE_lt : E < SI := isLeastTopType_lt_stageOneI hEgc.2
    have hE1_lt : E + 1 < SI := by
      have hlim : Order.IsSuccLimit SI := stageOneI_isSuccLimit_ordinal
      simpa [Order.succ_eq_add_one] using hlim.succ_lt hE_lt
    exact hxn.trans (hEeq ▸ hE1_lt)
  have hcov_mul : ImageCore.Covers (D * ω) SI := by
    rw [SI_eq]
    refine covers_stageOneI_of_cofinal fun x hx => ?_
    obtain ⟨n, hxn⟩ := hcof_step x hx
    obtain ⟨E, hEeq, hEgc⟩ := goodCut_mul_succ hD n
    refine ⟨D * ((n + 1 : ℕ) : O), hxn, ?_⟩
    rw [← hEeq, ← SI_eq]
    exact covers_stageOneI_of_goodCut hEgc
  have hnext_mul : ImageCore.next (D * ω) = SI := by
    have hcnt : (Set.Iio (D * ω)).Countable := countable_Iio_of_le_SI hle_SI
    apply le_antisymm
    · exact (ImageCore.next_spec reg_ordinal.{0} hcnt).2.2.2 SI hle_SI hcov_mul
    · have h0 : ImageCore.next (0 : O) = SI := by
        change ImageCore.next (0 : O) = stageOneI reg_ordinal.{0}
        simp [stageOneI, botI_ordinal]
      rw [← h0]
      exact next_mono reg_ordinal.{0} countable_Iio_zero_ord hcnt zero_le
  exact ⟨hnc_mul, hle_SI, hcov_mul, hnext_mul⟩

/-- **Unconditional `GoodCut` bound below any failing successor threshold:**
if `q` satisfies `¬ Covers (q + 1) S_I`, then EVERY `GoodCut D₀` satisfies
`(D₀ + 1) * ω ≤ q` (and in particular `D₀ + 1 < q` and `D₀ < q`).
No additively principal assumption on `S_I` is needed. -/
theorem goodCut_mul_omega_le_failing_threshold {q D₀ : O}
    (hfail : ¬ ImageCore.Covers (q + 1) SI) (hD : GoodCut D₀) :
    (D₀ + 1) * ω ≤ q := by
  by_contra hlt
  have hq1_le : q + 1 ≤ (D₀ + 1) * ω := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (not_le.mp hlt)
  have hcov := (covers_mul_omega_stageOneI_of_goodCut hD).2.2.1
  exact hfail (ImageCore.Covers.mono_left hcov hq1_le)

/-- **Unconditional `GoodCut`-desert at or above any failing threshold:**
if `¬ Covers (q + 1) S_I`, then no `D₀ ≥ q` can be a `GoodCut`. -/
theorem no_goodCut_at_or_above_failing_threshold {q D₀ : O}
    (hfail : ¬ ImageCore.Covers (q + 1) SI) (hqD : q ≤ D₀) :
    ¬ GoodCut D₀ := by
  intro hD
  have hle := goodCut_mul_omega_le_failing_threshold hfail hD
  have hlt : D₀ < (D₀ + 1) * ω := by
    have hD_pos : (0 : O) < D₀ + 1 := lt_of_le_of_lt zero_le (lt_add_one D₀)
    calc D₀ < D₀ + 1 := lt_add_one D₀
      _ = (D₀ + 1) * 1 := (mul_one _).symm
      _ < (D₀ + 1) * ω := (Ordinal.isNormal_mul_right hD_pos).strictMono Ordinal.one_lt_omega0
  exact hlt.not_ge (hle.trans hqD)

/-- **Unconditional Cofinal-`GoodCut` Criterion for `S_I = C_I` and `IsPrincipal (+) S_I`:**
if `GoodCut` is cofinal in `S_I`, then BOTH `S_I = C_I` AND `Ordinal.IsPrincipal (· + ·) S_I`
hold unconditionally (with no side hypothesis on `S_I`). -/
theorem stageOneI_eq_leastCoreI_and_isPrincipal_of_cofinal_goodCut
    (hcof : ∀ a < SI, ∃ D₀ : O, a < D₀ ∧ GoodCut D₀) :
    SI = CI ∧ Ordinal.IsPrincipal (· + ·) SI := by
  have hcov_SI : ImageCore.Covers SI SI := by
    rw [SI_eq]
    refine covers_stageOneI_of_cofinal fun x hx => ?_
    obtain ⟨D₀, hxD, hDgc⟩ := hcof x (SI_eq ▸ hx)
    exact ⟨D₀ + 1, hxD.trans (lt_add_one D₀), SI_eq ▸ covers_stageOneI_of_goodCut hDgc⟩
  have heq : SI = CI := (stageOneI_eq_leastCoreI_iff reg_ordinal.{0}).mpr hcov_SI
  have hprin : Ordinal.IsPrincipal (· + ·) SI := by
    rw [Ordinal.isPrincipal_add_iff_add_left_eq_self]
    intro a ha
    obtain ⟨D₀, haD, hDgc⟩ := hcof a ha
    apply le_antisymm _ le_add_self
    calc a + SI ≤ (D₀ + 1) + SI :=
          add_le_add_left (haD.le.trans (lt_add_one D₀).le) SI
      _ = SI := add_stageOneI_eq_of_goodCut hDgc
  exact ⟨heq, hprin⟩

/-- **Unconditional `S_I < C_I` `GoodCut`-Desert Theorem:**
if `S_I < C_I`, then there is a failing successor-threshold `q` with `ω^(ω + 1) ≤ q < S_I`,
`Covers q S_I`, and `¬ Covers (q + 1) S_I`, such that EVERY `GoodCut D₀` satisfies
`(D₀ + 1) * ω ≤ q` (hence `GoodCut` is strictly bounded below `q` and `[q, ∞)` is a
complete `GoodCut`-desert, with no `IsPrincipal (+) S_I` assumption). -/
theorem stageOneI_lt_leastCoreI_goodCut_desert (hlt : SI < CI) :
    ∃ q : O, (ω : O) ^ ((ω : O) + 1) ≤ q ∧ q < SI ∧
      ImageCore.Covers q SI ∧ ¬ ImageCore.Covers (q + 1) SI ∧
      (∀ D₀ : O, GoodCut D₀ → (D₀ + 1) * ω ≤ q) ∧
      (∀ D₀ : O, q ≤ D₀ → ¬ GoodCut D₀) := by
  have hfail : ¬ ImageCore.Covers SI SI := by
    intro hcov
    exact hlt.ne ((stageOneI_eq_leastCoreI_iff reg_ordinal.{0}).mpr hcov)
  obtain ⟨q, hq_ge, hq_lt, hq_cov, hq_not⟩ :=
    exists_omega_pow_omega_add_one_le_failing_threshold_of_not_covers_stageOneI (SI_eq ▸ hfail)
  rw [← SI_eq] at hq_lt hq_cov hq_not
  exact ⟨q, hq_ge, hq_lt, hq_cov, hq_not,
    fun D₀ hD => goodCut_mul_omega_le_failing_threshold hq_not hD,
    fun D₀ hqD => no_goodCut_at_or_above_failing_threshold hq_not hqD⟩

end GoodCutStageOneClosure

/-! ### Section 4: `R1Calculator` Kernel Checks Below `ε₀` (`by decide`) -/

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
private def oOmegaPowOmegaAddOmegaAdd4 : ONote := ONote.oadd oOmega 1 oOmegaAdd4
private def oOmegaPowOmegaMul2AddOmegaAdd3 : ONote := ONote.oadd oOmega 2 oOmegaAdd3
private def oOmegaPowOmegaMul3AddOmegaAdd3 : ONote := ONote.oadd oOmega 3 oOmegaAdd3
private def oOmegaPowOmegaAddOmegaAdd3 : ONote := ONote.oadd oOmega 1 oOmegaAdd3
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaSuccAddOmegaAdd2 : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmegaPowOmegaSuccAddOmegaAdd3 : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3
private def oOmegaPowOmegaAdd2 : ONote := ONote.oadd oOmegaAdd2 1 ONote.zero
private def oOmegaPowOmegaAdd2End : ONote := ONote.oadd oOmegaAdd2 1 oOmegaAdd3
private def oOmegaPowOmegaAdd2Past : ONote := ONote.oadd oOmegaAdd2 1 oOmegaAdd4

/-- Kernel-checked `R1Calculator` verification of the `GoodCut` semigroup arithmetic
(`(ω^ω + ω + 4) + (ω^ω + ω + 3) = ω^ω · 2 + ω + 3`,
 `(ω^ω + ω + 4) + (ω^ω · 2 + ω + 3) = ω^ω · 3 + ω + 3`,
 `(ω^ω + ω + 4) + ω^(ω + 1) = ω^(ω + 1)`)
and pure-`R₁` `endpoint`/`intervalCheck` behavior at `ω^(ω + 1)` and `ω^(ω + 2)`. -/
theorem r1check_goodcut_closure_below_eps0 :
    ONote.add oOmegaPowOmegaAddOmegaAdd4 oOmegaPowOmegaAddOmegaAdd3 =
      oOmegaPowOmegaMul2AddOmegaAdd3 ∧
    ONote.add oOmegaPowOmegaAddOmegaAdd4 oOmegaPowOmegaMul2AddOmegaAdd3 =
      oOmegaPowOmegaMul3AddOmegaAdd3 ∧
    ONote.add oOmegaPowOmegaAddOmegaAdd4 oOmegaPowOmegaSucc = oOmegaPowOmegaSucc ∧
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccAddOmegaAdd2 ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd3, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaAdd2 = oOmegaPowOmegaAdd2End ∧
    intervalCheck ⟨oOmegaPowOmegaAdd2, by decide⟩ ⟨oOmegaPowOmegaAdd2End, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaAdd2, by decide⟩ ⟨oOmegaPowOmegaAdd2Past, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreGoodCutClosure

#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.noCrossing_succ_iff_no_nontrivial_head
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.noCrossing_succ_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.noCrossing_add_nat_of_succ
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.noCrossing_add_omega_of_succ
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.not_fact_triple_pin_le_prev_last_of_noCrossing
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.isLeastTopType_zero
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.isLeastTopType_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.exists_bounded_pinning_of_isLeastTopType
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.isLeastTopType_succ
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.isLeastTopType_add_nat
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.isLeastTopType_add_of_goodCut
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.goodCut_add
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.goodCut_succ
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.goodCut_add_nat
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.goodCut_mul_succ
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.goodCut_zero
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.goodCut_omega_pow_omega_add_three
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.goodCut_iter
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.exists_isLeastTopType_ge_of_lt_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.add_lt_stageOneI_of_goodCut
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.add_stageOneI_eq_of_goodCut
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.covers_stageOneI_of_goodCut
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.next_eq_stageOneI_of_goodCut
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.covers_mul_omega_stageOneI_of_goodCut
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.goodCut_mul_omega_le_failing_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.no_goodCut_at_or_above_failing_threshold
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.stageOneI_eq_leastCoreI_and_isPrincipal_of_cofinal_goodCut
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.stageOneI_lt_leastCoreI_goodCut_desert
#print axioms LogicUnity.CrossRepo.ImageCoreGoodCutClosure.r1check_goodcut_closure_below_eps0
