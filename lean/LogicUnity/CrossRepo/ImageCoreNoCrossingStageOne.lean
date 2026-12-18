import LogicUnity.CrossRepo.ImageCoreNoCrossingShift
import LogicUnity.CrossRepo.ImageCoreStageOne
import R1Calculator.Correctness

/-!
# Universal `NoCrossing`-Shift Commutation for `ImageCore`, Zero-Pinning-Block `Covers (D₀ + 1) S_I` Closure, and Additive-Principality Criterion for `S_I = C_I`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side):
general closure laws for `ImageCore` (`Covers`, `next`, `stageOneI`, `leastCoreI`, and the exact
stage-1 invariance threshold `T_I`) unconditionally in ZFC (no normal measure or large-cardinal
hypotheses).

## Main results

1. **Universal `NoCrossing`-Shift Commutation (`Section 1: ShiftCommutation`):**
   For EVERY ordinal `D₀ : Ordinal.{0}` with `NoCrossing (D₀ + 1)`:
   - `copy_shift_of_noCrossing_succ` & `copy_unshift_of_noCrossing_succ`: exact shift/unshift
     of `ImageCore.Copy` across `(D₀ + 1) + ·`.
   - `covers_add_iff_of_noCrossing_succ`:
     `Covers ((D₀ + 1) + a) ((D₀ + 1) + b) ↔ Covers a b`.
   - `next_add_of_noCrossing_succ`:
     `next ((D₀ + 1) + a) = (D₀ + 1) + next a` (for countable `(D₀ + 1) + a`).
   - `iterNext_add_of_noCrossing_succ`:
     `next^[n] ((D₀ + 1) + a) = (D₀ + 1) + next^[n] a`.
   - `coreI_add_iff_of_noCrossing_succ`:
     `CoreI ((D₀ + 1) + a) ↔ CoreI a`.

2. **Zero-Pinning-Block Equivalence & General Closure of `S_I` and `C_I` (`Section 2: ZeroPinningClosure`):**
   Writing `S_I := stageOneI reg_ordinal.{0}` and `C_I := leastCoreI reg_ordinal.{0}`:
   - `next_noCrossing_succ_eq_add_stageOneI`: `next (D₀ + 1) = (D₀ + 1) + S_I`.
   - `covers_stageOneI_iff_add_eq_of_noCrossing_succ`:
     `Covers (D₀ + 1) S_I ↔ (D₀ + 1) + S_I = S_I` (for `D₀ + 1 ≤ S_I`, with no pinning block needed).
   - `add_leastCoreI_eq_of_noCrossing_succ`: `D₀ + 1 < C_I → (D₀ + 1) + C_I = C_I`.
   - `covers_add_stageOneI_of_noCrossing_succ`, `covers_mul_nat_stageOneI_of_noCrossing_succ`,
     `covers_mul_omega_stageOneI_of_noCrossing_succ`: general additive and `· ω` closure of
     `Covers _ S_I` at every `NoCrossing` successor with `Covers (D₀ + 1) S_I`.

3. **Exact Stage-1 Invariance Threshold `T_I`, Additive Principality, and `NoCrossing`-Desert Dichotomy
   (`Section 3: ThresholdAndDichotomy`):**
   - `stageOneThresholdI` (`T_I`): the greatest ordinal `≤ S_I` with `Covers T_I S_I`.
   - `add_stageOneThresholdI_eq_of_noCrossing_succ` & `mul_omega_le_stageOneThresholdI_of_noCrossing_succ`:
     for every `NoCrossing (D₀ + 1)` with `D₀ + 1 ≤ T_I`, `(D₀ + 1) + T_I = T_I` and
     `(D₀ + 1) * ω ≤ T_I`.
   - `isPrincipal_add_stageOneThresholdI_of_cofinal_noCrossing`: if `NoCrossing` successors are
     cofinal in `T_I`, then `Ordinal.IsPrincipal (· + ·) T_I`.
   - `stageOneI_eq_leastCoreI_iff_isPrincipal_add_of_cofinal_noCrossing`:
     if `NoCrossing` successors are cofinal in `S_I`, then
     `S_I = C_I ↔ Ordinal.IsPrincipal (· + ·) S_I`.
   - `stageOneI_lt_leastCoreI_noCrossing_dichotomy`:
     if `S_I < C_I`, then either `S_I` fails additive principality at some `NoCrossing` successor
     `< S_I`, OR `Ordinal.IsPrincipal (· + ·) S_I` and `[T_I + 1, S_I)` contains NO `NoCrossing`
     successor at all (in particular `¬ NoCrossing (T_I + 1)`).

4. **`R1Calculator` kernel checks below `ε₀` (`Section 4: R1Checks`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne

open Ordinal Order
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers (NoCrossing fact_of_len_eq_succ)
open LogicUnity.CrossRepo.ImageCoreNoCrossingShift
open scoped Ordinal

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}
private noncomputable abbrev SI : O := stageOneI reg_ordinal.{0}
private noncomputable abbrev CI : O := leastCoreI reg_ordinal.{0}

/-! ### Helper lemmas -/

section Helpers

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

private lemma pairwise_lt_ge_head {xs : List O} (hpw : xs.Pairwise (· < ·))
    {x : O} (hx : xs[0]? = some x) : ∀ y ∈ xs, x ≤ y := by
  cases xs with
  | nil => simp at hx
  | cons a as =>
    simp at hx
    subst hx
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hpw).1 y hmem).le

private lemma map_sub_add_cancel {D : O} {xs : List O} (hge : ∀ x ∈ xs, D ≤ x) :
    (xs.map (· - D)).map (D + ·) = xs := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left fun x hx => by
    simp [Ordinal.add_sub_cancel_of_le (hge x hx)]

private lemma countable_Iio_add {a b : O}
    (ha : (Set.Iio a).Countable) (hb : (Set.Iio b).Countable) :
    (Set.Iio (a + b)).Countable := by
  have hsub : Set.Iio (a + b) ⊆ Set.Iio a ∪ (a + ·) '' Set.Iio b := by
    intro x hx
    rcases lt_or_ge x a with hxa | hax
    · exact Or.inl hxa
    · exact Or.inr ⟨x - a, sub_lt_of_ge_of_lt_add hax hx, Ordinal.add_sub_cancel_of_le hax⟩
  exact (ha.union (hb.image _)).mono hsub

private lemma countable_Iio_of_le {a b : O} (hab : a ≤ b) (hb : (Set.Iio b).Countable) :
    (Set.Iio a).Countable :=
  hb.mono fun _ hx => hx.trans_le hab

private lemma stageOneI_eq_next_zero : SI = next (0 : O) := by
  simp [SI, stageOneI, botI_ordinal]

private lemma stageOneI_countable : (Set.Iio SI).Countable := by
  rw [stageOneI_eq_next_zero]
  have h0 : (Set.Iio (0 : O)).Countable := by simp
  exact (next_spec reg_ordinal.{0} h0).2.2.1

private lemma covers_zero_stageOneI : Covers (0 : O) SI := by
  rw [stageOneI_eq_next_zero]
  have h0 : (Set.Iio (0 : O)).Countable := by simp
  exact (next_spec reg_ordinal.{0} h0).2.1

private lemma leastCoreI_countable : (Set.Iio CI).Countable :=
  (leastCoreI_spec reg_ordinal.{0}).2.2.2.1

end Helpers

/-! ### Section 1: Universal `NoCrossing`-Shift Commutation for `ImageCore` -/

section ShiftCommutation

/-- Shifting `Copy` upward across `(D₀ + 1) + ·` given `NoCrossing (D₀ + 1)`. -/
theorem copy_shift_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1))
    {F : Finset O} {h : O → O}
    (ch : Copy a ((F.filter ((D₀ + 1) ≤ ·)).image (· - (D₀ + 1))) h) :
    Copy ((D₀ + 1) + a) F (fun z => if z < D₀ + 1 then z else (D₀ + 1) + h (z - (D₀ + 1))) := by
  classical
  let D : O := D₀ + 1
  let Fhi : Finset O := (F.filter (D ≤ ·)).image (· - D)
  let f : O → O := fun z => if z < D then z else D + h (z - D)
  have hmem_Fhi : ∀ z ∈ F, D ≤ z → z - D ∈ Fhi := fun z hz hDz =>
    Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hDz⟩, rfl⟩
  have hf_mono : ∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q := by
    intro p hp q hq hpq
    by_cases hpD : p < D
    · by_cases hqD : q < D
      · simp [f, hpD, hqD, hpq]
      · simp only [f, hpD, hqD, ↓reduceIte]
        exact hpD.trans_le le_self_add
    · have hqD : ¬ q < D := fun hlt => hpD (hpq.trans hlt)
      simp only [f, hpD, hqD, ↓reduceIte]
      have hDp : D ≤ p := not_lt.mp hpD
      have hDq : D ≤ q := not_lt.mp hqD
      exact (add_lt_add_iff_left D).mpr
        (ch.1 _ (hmem_Fhi p hp hDp) _ (hmem_Fhi q hq hDq) (sub_lt_sub_of_ge_of_lt hDp hpq))
  refine ⟨hf_mono, ?_, ?_⟩
  · intro p hp hpa
    dsimp only
    by_cases hpD : p < D
    · simp only [show D = D₀ + 1 from rfl] at hpD
      simp only [hpD, ↓reduceIte]
    · have hDp : D ≤ p := not_lt.mp hpD
      have hpD' : ¬ p < D₀ + 1 := hpD
      simp only [hpD', ↓reduceIte]
      change D + h (p - D) = p
      rw [ch.2.1 (p - D) (hmem_Fhi p hp hDp) (sub_lt_of_ge_of_lt_add hDp hpa),
        Ordinal.add_sub_cancel_of_le hDp]
  · intro ys m hysF
    have hpw_iff : ys.Pairwise (· < ·) ↔ (ys.map f).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      constructor
      · exact fun hpw => hpw.imp_of_mem fun {u v} hu hv huv =>
          hf_mono u (hysF u hu) v (hysF v hv) huv
      · exact fun hpw => hpw.imp_of_mem fun {u v} hu hv huv => by
          rcases lt_trichotomy u v with hlt | rfl | hgt
          · exact hlt
          · exact False.elim (lt_irrefl _ huv)
          · exact False.elim (lt_asymm huv (hf_mono v (hysF v hv) u (hysF u hu) hgt))
    by_cases hpw : ys.Pairwise (· < ·)
    · have hpw_f : (ys.map f).Pairwise (· < ·) := hpw_iff.mp hpw
      by_cases hlt_len : ys.length < m + 1
      · constructor
        · intro hf; have := (fact_shape hf).2.2; omega
        · intro hf; have := (fact_shape hf).2.2; simp at this; omega
      · by_cases heq_len : ys.length = m + 1
        · constructor
          · intro hf
            exact fact_of_len_eq_succ hpw_f (fact_shape hf).2.1 (by simp [heq_len])
          · intro hf
            exact fact_of_len_eq_succ hpw (fact_shape hf).2.1 heq_len
        · have hlen2 : m + 2 ≤ ys.length := by omega
          have hne : ys ≠ [] := by intro h0; simp [h0] at hlen2
          by_cases h0D : ys[0]'(by omega) < D
          · constructor
            · intro hf
              have hall : ∀ y ∈ ys, y < D := hnc ys m hf hlen2 h0D
              have hmap : ys.map f = ys := by
                conv_rhs => rw [← List.map_id ys]
                exact List.map_congr_left fun y hy => by simp [f, hall y hy]
              rwa [hmap]
            · intro hf
              have h0D_f : (ys.map f)[0]'(by simp; omega) < D := by
                simp only [List.getElem_map, f, h0D, ↓reduceIte]
              have hall_f : ∀ z ∈ ys.map f, z < D :=
                hnc (ys.map f) m hf (by simp [hlen2]) h0D_f
              have hall : ∀ y ∈ ys, y < D := by
                intro y hy
                have hfy : f y < D := hall_f (f y) (List.mem_map_of_mem hy)
                by_contra! hDy
                have hnotlt : ¬ y < D := not_lt.mpr hDy
                simp only [f, hnotlt, ↓reduceIte] at hfy
                exact hfy.not_ge le_self_add
              have hmap : ys.map f = ys := by
                conv_rhs => rw [← List.map_id ys]
                exact List.map_congr_left fun y hy => by simp [f, hall y hy]
              rwa [hmap] at hf
          · have hD0 : D ≤ ys[0]'(by omega) := not_lt.mp h0D
            have hall_ge : ∀ y ∈ ys, D ≤ y := fun y hy =>
              hD0.trans (pairwise_lt_ge_head hpw (List.getElem?_eq_getElem (by omega)) y hy)
            let ys' : List O := ys.map (· - D)
            have hys_eq : ys'.map (D + ·) = ys := map_sub_add_cancel hall_ge
            have hys'_mem : ∀ x ∈ ys', x ∈ Fhi := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact hmem_Fhi y (hysF y hy) (hall_ge y hy)
            have hmap_eq : ys.map f = (ys'.map h).map (D + ·) := by
              simp only [ys', List.map_map]
              refine List.map_congr_left fun y hy => ?_
              have hnotlt : ¬ y < D := not_lt.mpr (hall_ge y hy)
              simp [f, hnotlt]
            rw [hmap_eq, fact_map_add_iff_of_noCrossing_succ hnc, ← ch.2.2 ys' m hys'_mem]
            conv_lhs => rw [← hys_eq]
            exact fact_map_add_iff_of_noCrossing_succ hnc ys' m
    · constructor
      · intro hf; exact False.elim (hpw (fact_shape hf).1)
      · intro hf; exact False.elim (hpw (hpw_iff.mpr (fact_shape hf).1))

/-- Unshifting `Copy` downward across `(D₀ + 1) + ·` given `NoCrossing (D₀ + 1)`. -/
theorem copy_unshift_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1))
    {G : Finset O} {f : O → O}
    (cf : Copy ((D₀ + 1) + a) (insert D₀ (G.image ((D₀ + 1) + ·))) f) :
    Copy a G (fun x => f ((D₀ + 1) + x) - (D₀ + 1)) ∧
      ∀ x ∈ G, (D₀ + 1) + (f ((D₀ + 1) + x) - (D₀ + 1)) = f ((D₀ + 1) + x) := by
  let D : O := D₀ + 1
  let F : Finset O := insert D₀ (G.image (D + ·))
  have hD₀_mem : D₀ ∈ F := Finset.mem_insert_self D₀ _
  have hD₀_lt : D₀ < D + a := (lt_add_one D₀).trans_le le_self_add
  have hfD₀ : f D₀ = D₀ := cf.2.1 D₀ hD₀_mem hD₀_lt
  have hge : ∀ x ∈ G, D ≤ f (D + x) := by
    intro x hx
    have hlt : D₀ < f (D + x) := by
      rw [← hfD₀]
      exact cf.1 D₀ hD₀_mem (D + x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
        ((lt_add_one D₀).trans_le le_self_add)
    rw [show D = Order.succ D₀ from (Order.succ_eq_add_one D₀).symm]
    exact Order.succ_le_of_lt hlt
  have hadd : ∀ x ∈ G, D + (f (D + x) - D) = f (D + x) := fun x hx =>
    Ordinal.add_sub_cancel_of_le (hge x hx)
  refine ⟨⟨?_, ?_, ?_⟩, hadd⟩
  · intro p hp q hq hpq
    have h1 : D + (f (D + p) - D) < D + (f (D + q) - D) := by
      rw [hadd p hp, hadd q hq]
      exact cf.1 (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
        (D + q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
        ((add_lt_add_iff_left D).mpr hpq)
    exact (add_lt_add_iff_left D).mp h1
  · intro p hp hpa
    have hfp : f (D + p) = D + p :=
      cf.2.1 (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
        ((add_lt_add_iff_left D).mpr hpa)
    change f (D + p) - D = p
    rw [hfp, Ordinal.add_sub_cancel]
  · intro ys m hysG
    have hsubF : ∀ z ∈ ys.map (D + ·), z ∈ F := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hysG x hx))
    have hmap_eq : (ys.map fun x => f (D + x) - D).map (D + ·) = (ys.map (D + ·)).map f := by
      simp only [List.map_map]
      exact List.map_congr_left fun x hx => hadd x (hysG x hx)
    rw [← fact_map_add_iff_of_noCrossing_succ hnc ys m,
      cf.2.2 (ys.map (D + ·)) m hsubF, ← hmap_eq,
      fact_map_add_iff_of_noCrossing_succ hnc]

/-- **Universal `NoCrossing`-Shift Law for `Covers`:**
For every `D₀` with `NoCrossing (D₀ + 1)` and all `a, b : Ordinal.{0}`,
`Covers ((D₀ + 1) + a) ((D₀ + 1) + b) ↔ Covers a b`. -/
theorem covers_add_iff_of_noCrossing_succ {D₀ a b : O} (hnc : NoCrossing (D₀ + 1)) :
    Covers ((D₀ + 1) + a) ((D₀ + 1) + b) ↔ Covers a b := by
  classical
  let D : O := D₀ + 1
  constructor
  · intro hcov G
    obtain ⟨f, cf, hlt⟩ := hcov (insert D₀ (G.image (D + ·)))
    obtain ⟨ch, hadd⟩ := copy_unshift_of_noCrossing_succ hnc cf
    refine ⟨fun x => f (D + x) - D, ch, fun x hx => ?_⟩
    have hfx : f (D + x) < D + b :=
      hlt (D + x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
    rw [← hadd x hx] at hfx
    exact (add_lt_add_iff_left D).mp hfx
  · intro hcov F
    let Fhi : Finset O := (F.filter (D ≤ ·)).image (· - D)
    obtain ⟨h, ch, hlt⟩ := hcov Fhi
    refine ⟨fun z => if z < D then z else D + h (z - D),
      copy_shift_of_noCrossing_succ hnc ch, fun z hz => ?_⟩
    by_cases hzD : z < D
    · simp only [hzD, ↓reduceIte]
      exact hzD.trans_le le_self_add
    · have hDz : D ≤ z := not_lt.mp hzD
      simp only [hzD, ↓reduceIte]
      have hz_mem : z - D ∈ Fhi :=
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hDz⟩, rfl⟩
      exact (add_lt_add_iff_left D).mpr (hlt (z - D) hz_mem)

/-- **Universal `NoCrossing`-Shift Commutation of `ImageCore.next`:**
For every `D₀` with `NoCrossing (D₀ + 1)` and every `a` with `(Set.Iio ((D₀ + 1) + a)).Countable`,
`next ((D₀ + 1) + a) = (D₀ + 1) + next a`. -/
theorem next_add_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1))
    (hca : (Set.Iio ((D₀ + 1) + a)).Countable) :
    next ((D₀ + 1) + a) = (D₀ + 1) + next a := by
  let D : O := D₀ + 1
  have ca : (Set.Iio a).Countable := countable_Iio_of_le le_add_self hca
  obtain ⟨hle_a, hcov_a, -, hleast_a⟩ := next_spec reg_ordinal.{0} ca
  obtain ⟨hle_Da, hcov_Da, -, hleast_Da⟩ := next_spec reg_ordinal.{0} hca
  apply le_antisymm
  · exact hleast_Da (D + next a) (add_le_add le_rfl hle_a)
      ((covers_add_iff_of_noCrossing_succ hnc).mpr hcov_a)
  · have hD_le : D ≤ next (D + a) := le_self_add.trans hle_Da
    let b : O := next (D + a) - D
    have hDb : D + b = next (D + a) := Ordinal.add_sub_cancel_of_le hD_le
    have hab : a ≤ b := (add_le_add_iff_left D).mp (hDb.symm ▸ hle_Da)
    have hcov_b : Covers a b :=
      (covers_add_iff_of_noCrossing_succ hnc).mp (hDb.symm ▸ hcov_Da)
    have hna : next a ≤ b := hleast_a b hab hcov_b
    calc D + next a ≤ D + b := add_le_add le_rfl hna
      _ = next (D + a) := hDb

/-- **Iterated `NoCrossing`-Shift Commutation of `ImageCore.next`:**
For every `n : ℕ`, `D₀` with `NoCrossing (D₀ + 1)` and `(Set.Iio (D₀ + 1)).Countable`,
and `a` with `(Set.Iio a).Countable`, `next^[n] ((D₀ + 1) + a) = (D₀ + 1) + next^[n] a`. -/
theorem iterNext_add_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1))
    (hcD : (Set.Iio (D₀ + 1)).Countable) (hca : (Set.Iio a).Countable) (n : ℕ) :
    next^[n] ((D₀ + 1) + a) = (D₀ + 1) + next^[n] a := by
  have hca_n : ∀ k : ℕ, (Set.Iio (next^[k] a)).Countable := by
    intro k
    induction k with
    | zero => exact hca
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (next_spec reg_ordinal.{0} ih).2.2.1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact next_add_of_noCrossing_succ hnc (countable_Iio_add hcD (hca_n n))

/-- **Universal `NoCrossing`-Shift Invariance of `CoreI`:**
For every `D₀` with `NoCrossing (D₀ + 1)` and every `a : Ordinal.{0}`,
`CoreI ((D₀ + 1) + a) ↔ CoreI a`. -/
theorem coreI_add_iff_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1)) :
    CoreI ((D₀ + 1) + a) ↔ CoreI a := by
  rw [coreI_iff_covers, coreI_iff_covers]
  exact covers_add_iff_of_noCrossing_succ hnc

end ShiftCommutation

/-! ### Section 2: Zero-Pinning-Block Equivalence & General Closure of `S_I` and `C_I` -/

section ZeroPinningClosure

/-- At any countable `NoCrossing` successor `D₀ + 1`, `next (D₀ + 1) = (D₀ + 1) + S_I`. -/
theorem next_noCrossing_succ_eq_add_stageOneI {D₀ : O} (hnc : NoCrossing (D₀ + 1))
    (hcD : (Set.Iio (D₀ + 1)).Countable) :
    next (D₀ + 1) = (D₀ + 1) + SI := by
  have h := next_add_of_noCrossing_succ hnc (a := (0 : O)) (by simpa using hcD)
  simpa [stageOneI_eq_next_zero] using h

/-- **Zero-Pinning-Block Characterization of `Covers (D₀ + 1) S_I`:**
For EVERY `D₀ : Ordinal.{0}` with `NoCrossing (D₀ + 1)` and `D₀ + 1 ≤ S_I`,
`Covers (D₀ + 1) S_I ↔ (D₀ + 1) + S_I = S_I`. -/
theorem covers_stageOneI_iff_add_eq_of_noCrossing_succ {D₀ : O}
    (hnc : NoCrossing (D₀ + 1)) (hle : D₀ + 1 ≤ SI) :
    Covers (D₀ + 1) SI ↔ (D₀ + 1) + SI = SI := by
  have hcD : (Set.Iio (D₀ + 1)).Countable := countable_Iio_of_le hle stageOneI_countable
  constructor
  · intro hcov
    have h1 : next (D₀ + 1) ≤ SI := (next_spec reg_ordinal.{0} hcD).2.2.2 SI hle hcov
    have h0 : (Set.Iio (0 : O)).Countable := by simp
    have h2 : SI ≤ next (D₀ + 1) := by
      rw [stageOneI_eq_next_zero]
      exact next_mono reg_ordinal.{0} h0 hcD zero_le
    rw [← next_noCrossing_succ_eq_add_stageOneI hnc hcD]
    exact le_antisymm h1 h2
  · intro heq
    have hcov0 : Covers ((D₀ + 1) + 0) ((D₀ + 1) + SI) :=
      (covers_add_iff_of_noCrossing_succ hnc).mpr covers_zero_stageOneI
    simpa [heq] using hcov0

/-- Every `NoCrossing` successor `D₀ + 1 < C_I` is absorbed on the left by `C_I`:
`(D₀ + 1) + C_I = C_I`. -/
theorem add_leastCoreI_eq_of_noCrossing_succ {D₀ : O}
    (hnc : NoCrossing (D₀ + 1)) (hlt : D₀ + 1 < CI) :
    (D₀ + 1) + CI = CI := by
  let D : O := D₀ + 1
  have hcD : (Set.Iio D).Countable := countable_Iio_of_le hlt.le leastCoreI_countable
  have h0 : (Set.Iio (0 : O)).Countable := by simp
  obtain ⟨hupper, hbelow, hcore, _, _⟩ := leastCoreI_spec reg_ordinal.{0}
  have hiter_le : ∀ n : ℕ, D + next^[n] (0 : O) ≤ CI := by
    intro n
    rw [← iterNext_add_of_noCrossing_succ hnc hcD h0 n, add_zero]
    induction n with
    | zero => exact hlt.le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hcn : (Set.Iio (next^[n] D)).Countable := countable_Iio_of_le ih leastCoreI_countable
      exact (next_spec reg_ordinal.{0} hcn).2.2.2 CI ih (Covers.mono_left hcore ih)
  apply le_antisymm _ le_add_self
  have hadd_lim : ∀ y < CI, D + y < CI := by
    intro y hy
    obtain ⟨n, hn⟩ := hbelow y hy
    rw [botI_ordinal] at hn
    exact ((add_lt_add_iff_left D).mpr hn).trans_le (hiter_le n)
  -- Since `∀ y < CI, D + y < CI`, every `z < D + CI` satisfies `z < CI`, so `D + CI ≤ CI`.
  have hle_sup : D + CI ≤ CI := by
    by_contra! hlt_CI
    have hsub_lt : CI - D < CI := by
      have h1 : D + (CI - D) = CI := Ordinal.add_sub_cancel_of_le hlt.le
      by_contra! hge
      exact (lt_of_lt_of_le hlt_CI (add_le_add le_rfl hge)).ne' h1
    have h2 : D + (CI - D) < CI := hadd_lim (CI - D) hsub_lt
    rw [Ordinal.add_sub_cancel_of_le hlt.le] at h2
    exact lt_irrefl CI h2
  exact hle_sup

/-- **General Additive Closure of `Covers _ S_I` at `NoCrossing` Successors:**
If `NoCrossing (D₀ + 1)`, `Covers (D₀ + 1) S_I`, and `Covers a S_I` (with `D₀ + 1 ≤ S_I`),
then `Covers ((D₀ + 1) + a) S_I`. -/
theorem covers_add_stageOneI_of_noCrossing_succ {D₀ a : O}
    (hnc : NoCrossing (D₀ + 1)) (hle : D₀ + 1 ≤ SI)
    (hcovD : Covers (D₀ + 1) SI) (hcova : Covers a SI) :
    Covers ((D₀ + 1) + a) SI := by
  have heq : (D₀ + 1) + SI = SI :=
    (covers_stageOneI_iff_add_eq_of_noCrossing_succ hnc hle).mp hcovD
  have hshift : Covers ((D₀ + 1) + a) ((D₀ + 1) + SI) :=
    (covers_add_iff_of_noCrossing_succ hnc).mpr hcova
  rwa [heq] at hshift

/-- **General Finite-Multiple Closure of `NoCrossing` and `Covers _ S_I`:**
If `NoCrossing (D₀ + 1)`, `D₀ + 1 ≤ S_I`, and `Covers (D₀ + 1) S_I`, then for EVERY `n : ℕ`:
`Covers ((D₀ + 1) * n) S_I`, `NoCrossing ((D₀ + 1) * (n + 1))`, and `(D₀ + 1) * (n + 1) ≤ S_I`. -/
theorem covers_mul_nat_stageOneI_of_noCrossing_succ {D₀ : O}
    (hnc : NoCrossing (D₀ + 1)) (hle : D₀ + 1 ≤ SI) (hcovD : Covers (D₀ + 1) SI) :
    ∀ n : ℕ, Covers ((D₀ + 1) * (n : O)) SI ∧
      NoCrossing ((D₀ + 1) * ((n + 1 : ℕ) : O)) ∧
      (D₀ + 1) * ((n + 1 : ℕ) : O) ≤ SI := by
  let D : O := D₀ + 1
  have heq : D + SI = SI := (covers_stageOneI_iff_add_eq_of_noCrossing_succ hnc hle).mp hcovD
  have hD_lt_SI : D < SI := by
    rcases hle.eq_or_lt with hEq | hLt
    · exfalso
      have hlim : Order.IsSuccLimit SI := stageOneI_isSuccLimit_ordinal
      exact hlim.2 D₀ (hEq ▸ by rw [← Order.succ_eq_add_one]; exact Order.covBy_succ D₀)
    · exact hLt
  intro n
  induction n with
  | zero =>
    refine ⟨by simpa using covers_zero_stageOneI, by simpa using hnc, by simpa using hle⟩
  | succ n ih =>
    obtain ⟨hcov_n, hnc_succ, hle_succ⟩ := ih
    have hcov_succ : Covers (D * ((n + 1 : ℕ) : O)) SI := by
      have hmul : D * ((n + 1 : ℕ) : O) = D + D * (n : O) := by
        have h1 : (1 : O) + (n : O) = ((n + 1 : ℕ) : O) := by
          norm_cast; omega
        rw [← h1, mul_add, mul_one]
      rw [hmul]
      exact covers_add_stageOneI_of_noCrossing_succ hnc hle hcovD hcov_n
    have hnc_next : NoCrossing (D * ((n + 2 : ℕ) : O)) := by
      have hmul : D * ((n + 2 : ℕ) : O) = D + D * ((n + 1 : ℕ) : O) := by
        have h1 : (1 : O) + ((n + 1 : ℕ) : O) = ((n + 2 : ℕ) : O) := by
          norm_cast; omega
        rw [← h1, mul_add, mul_one]
      rw [hmul]
      exact noCrossing_add_of_succ hnc hnc_succ
    have hle_next : D * ((n + 2 : ℕ) : O) ≤ SI := by
      have hmul : D * ((n + 2 : ℕ) : O) = D + D * ((n + 1 : ℕ) : O) := by
        have h1 : (1 : O) + ((n + 1 : ℕ) : O) = ((n + 2 : ℕ) : O) := by
          norm_cast; omega
        rw [← h1, mul_add, mul_one]
      rw [hmul, ← heq]
      exact add_le_add le_rfl hle_succ
    exact ⟨hcov_succ, hnc_next, hle_next⟩

/-- **General `· ω` Closure of `NoCrossing` and `Covers _ S_I`:**
If `NoCrossing (D₀ + 1)`, `D₀ + 1 ≤ S_I`, and `Covers (D₀ + 1) S_I`, then WITHOUT any pinning
block construction:
- `NoCrossing ((D₀ + 1) * ω)`,
- `(D₀ + 1) * ω ≤ S_I`,
- `Covers ((D₀ + 1) * ω) S_I`. -/
theorem covers_mul_omega_stageOneI_of_noCrossing_succ {D₀ : O}
    (hnc : NoCrossing (D₀ + 1)) (hle : D₀ + 1 ≤ SI) (hcovD : Covers (D₀ + 1) SI) :
    NoCrossing ((D₀ + 1) * ω) ∧ (D₀ + 1) * ω ≤ SI ∧ Covers ((D₀ + 1) * ω) SI := by
  let D : O := D₀ + 1
  have hD_pos : (0 : O) < D := by
    rw [show D = Order.succ D₀ from (Order.succ_eq_add_one D₀).symm]
    exact Order.bot_lt_succ D₀
  have hstep := covers_mul_nat_stageOneI_of_noCrossing_succ hnc hle hcovD
  have hcof_lt : ∀ y < D * ω, ∃ n : ℕ, y < D * ((n + 1 : ℕ) : O) := by
    intro y hy
    have hdiv : y / D < ω := (Ordinal.lt_mul_iff_div_lt hD_pos.ne').mp hy
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
    refine ⟨n, ?_⟩
    calc y = D * (y / D) + y % D := (Ordinal.div_add_mod y D).symm
      _ < D * (y / D) + D := (add_lt_add_iff_left (D * (y / D))).mpr (Ordinal.mod_lt y hD_pos.ne')
      _ = D * (y / D + 1) := by rw [mul_add, mul_one]
      _ = D * ((n + 1 : ℕ) : O) := by rw [hn, Nat.cast_succ]
  have hSI_eq : ImageCoreOmegaPowOmegaCovers.stageOneI = SI := by
    simp [ImageCoreOmegaPowOmegaCovers.stageOneI, SI, stageOneI, botI_ordinal]
  refine ⟨?_, ?_, ?_⟩
  · exact noCrossing_of_cofinal fun y hy => by
      obtain ⟨n, hn⟩ := hcof_lt y hy
      exact ⟨D * ((n + 1 : ℕ) : O), hn,
        mul_le_mul_right (Ordinal.natCast_lt_omega0 (n + 1)).le D, (hstep n).2.1⟩
  · by_contra! hgt
    obtain ⟨n, hn⟩ := hcof_lt SI hgt
    exact hn.not_ge (hstep n).2.2
  · rw [← hSI_eq]
    exact covers_stageOneI_of_cofinal fun y hy => by
      obtain ⟨n, hn⟩ := hcof_lt y hy
      exact ⟨D * ((n + 1 : ℕ) : O), hn, hSI_eq ▸ (hstep (n + 1)).1⟩

end ZeroPinningClosure

/-! ### Section 3: Exact Stage-1 Invariance Threshold `T_I`, Additive Principality, and `NoCrossing`-Desert Dichotomy -/

section ThresholdAndDichotomy

/-- The exact stage-1 invariance threshold `T_I`: the least upper bound of all `a ≤ S_I` with
`Covers a S_I`. By limit continuity of `Covers`, `T_I` is in fact the *greatest* ordinal `≤ S_I`
satisfying `Covers T_I S_I`. -/
noncomputable def stageOneThresholdI : O :=
  wellFounded_lt.min { b : O | ∀ a ≤ SI, Covers a SI → a ≤ b }
    ⟨SI, fun _ hle _ => hle⟩

private noncomputable abbrev TI : O := stageOneThresholdI

theorem stageOneThresholdI_le_stageOneI : TI ≤ SI :=
  not_lt.mp (wellFounded_lt.not_lt_min _ (show SI ∈ { b : O | ∀ a ≤ SI, Covers a SI → a ≤ b }
    from fun _ hle _ => hle))

theorem le_stageOneThresholdI_of_covers {a : O} (hle : a ≤ SI) (hcov : Covers a SI) :
    a ≤ TI :=
  wellFounded_lt.min_mem { b : O | ∀ a ≤ SI, Covers a SI → a ≤ b }
    ⟨SI, fun _ hle _ => hle⟩ a hle hcov

theorem lt_stageOneThresholdI_exists_covers {y : O} (hy : y < TI) :
    ∃ a ≤ SI, y < a ∧ Covers a SI := by
  have hnot : y ∉ { b : O | ∀ a ≤ SI, Covers a SI → a ≤ b } :=
    fun hm => wellFounded_lt.not_lt_min _ hm hy
  simp only [Set.mem_setOf_eq, not_forall, not_le] at hnot
  obtain ⟨a, haSI, hcov, hya⟩ := hnot
  exact ⟨a, haSI, hya, hcov⟩

/-- `T_I` itself satisfies `Covers T_I S_I`. -/
theorem covers_stageOneThresholdI : Covers TI SI := by
  rcases eq_or_lt_of_le (zero_le : (0 : O) ≤ TI) with h0 | hpos
  · rw [← h0]; exact covers_zero_stageOneI
  · by_cases hlim : ∀ x < TI, ∃ p, x < p ∧ p < TI
    · refine covers_of_forall_lt_covers ⟨0, hpos⟩ hlim ?_
      intro p hp
      obtain ⟨a, _, hpa, hcov⟩ := lt_stageOneThresholdI_exists_covers hp
      exact Covers.mono_left hcov hpa.le
    · push Not at hlim
      obtain ⟨x, hxTI, hmax⟩ := hlim
      obtain ⟨a, haSI, hxa, hcov⟩ := lt_stageOneThresholdI_exists_covers hxTI
      have ha_eq : a = TI := le_antisymm (le_stageOneThresholdI_of_covers haSI hcov) (hmax a hxa)
      rwa [ha_eq] at hcov

/-- Exact membership characterization of `Iic T_I`: `a ≤ T_I ↔ a ≤ S_I ∧ Covers a S_I`. -/
theorem le_stageOneThresholdI_iff {a : O} :
    a ≤ TI ↔ a ≤ SI ∧ Covers a SI := by
  constructor
  · intro ha
    exact ⟨ha.trans stageOneThresholdI_le_stageOneI, Covers.mono_left covers_stageOneThresholdI ha⟩
  · rintro ⟨hle, hcov⟩
    exact le_stageOneThresholdI_of_covers hle hcov

/-- `T_I = S_I ↔ S_I = C_I`. -/
theorem stageOneThresholdI_eq_stageOneI_iff : TI = SI ↔ SI = CI := by
  rw [stageOneI_eq_leastCoreI_iff_next_eq]
  constructor
  · intro heq
    have hcov : Covers SI SI := heq ▸ covers_stageOneThresholdI
    have hle : next SI ≤ SI := (next_spec reg_ordinal.{0} stageOneI_countable).2.2.2 SI le_rfl hcov
    exact le_antisymm hle (next_spec reg_ordinal.{0} stageOneI_countable).1
  · intro hnext
    have hcov : Covers SI SI := by
      have h := (next_spec reg_ordinal.{0} stageOneI_countable).2.1
      rwa [hnext] at h
    exact le_antisymm stageOneThresholdI_le_stageOneI (le_stageOneThresholdI_of_covers le_rfl hcov)

/-- **General Left-Additive Closure of `T_I` at `NoCrossing` Successors:**
For every `D₀ : Ordinal.{0}` with `NoCrossing (D₀ + 1)` and `D₀ + 1 ≤ T_I`:
`(D₀ + 1) + T_I = T_I` and `(D₀ + 1) * ω ≤ T_I`. -/
theorem add_stageOneThresholdI_eq_of_noCrossing_succ {D₀ : O}
    (hnc : NoCrossing (D₀ + 1)) (hle : D₀ + 1 ≤ TI) :
    (D₀ + 1) + TI = TI := by
  obtain ⟨hleSI, hcovD⟩ := le_stageOneThresholdI_iff.mp hle
  have hcov_add : Covers ((D₀ + 1) + TI) SI :=
    covers_add_stageOneI_of_noCrossing_succ hnc hleSI hcovD covers_stageOneThresholdI
  have heqSI : (D₀ + 1) + SI = SI :=
    (covers_stageOneI_iff_add_eq_of_noCrossing_succ hnc hleSI).mp hcovD
  have hle_add_SI : (D₀ + 1) + TI ≤ SI := by
    calc (D₀ + 1) + TI ≤ (D₀ + 1) + SI := add_le_add le_rfl stageOneThresholdI_le_stageOneI
      _ = SI := heqSI
  exact le_antisymm (le_stageOneThresholdI_of_covers hle_add_SI hcov_add) le_add_self

theorem mul_omega_le_stageOneThresholdI_of_noCrossing_succ {D₀ : O}
    (hnc : NoCrossing (D₀ + 1)) (hle : D₀ + 1 ≤ TI) :
    (D₀ + 1) * ω ≤ TI := by
  obtain ⟨hleSI, hcovD⟩ := le_stageOneThresholdI_iff.mp hle
  obtain ⟨_, hmul_le, hmul_cov⟩ := covers_mul_omega_stageOneI_of_noCrossing_succ hnc hleSI hcovD
  exact le_stageOneThresholdI_of_covers hmul_le hmul_cov

/-- If `NoCrossing` successors are cofinal in `T_I`, then `T_I` is additively principal
(`Ordinal.IsPrincipal (· + ·) T_I`). -/
theorem isPrincipal_add_stageOneThresholdI_of_cofinal_noCrossing
    (hcof : ∀ a < TI, ∃ D₀ : O, a ≤ D₀ + 1 ∧ D₀ + 1 ≤ TI ∧ NoCrossing (D₀ + 1)) :
    Ordinal.IsPrincipal (· + ·) TI := by
  intro a b ha hb
  obtain ⟨D₀, haD, hDTI, hnc⟩ := hcof a ha
  calc a + b ≤ (D₀ + 1) + b := add_le_add haD le_rfl
    _ < (D₀ + 1) + TI := (add_lt_add_iff_left (D₀ + 1)).mpr hb
    _ = TI := add_stageOneThresholdI_eq_of_noCrossing_succ hnc hDTI

/-- **Exact Additive-Principality Criterion for `S_I = C_I`:**
If `NoCrossing` successors are cofinal in `S_I`, then
`S_I = C_I ↔ Ordinal.IsPrincipal (· + ·) S_I`. -/
theorem stageOneI_eq_leastCoreI_iff_isPrincipal_add_of_cofinal_noCrossing
    (hcof : ∀ a < SI, ∃ D₀ : O, a ≤ D₀ + 1 ∧ D₀ + 1 < SI ∧ NoCrossing (D₀ + 1)) :
    SI = CI ↔ Ordinal.IsPrincipal (· + ·) SI := by
  constructor
  · intro heq
    have hTI_eq : TI = SI := stageOneThresholdI_eq_stageOneI_iff.mpr heq
    rw [← hTI_eq]
    refine isPrincipal_add_stageOneThresholdI_of_cofinal_noCrossing ?_
    intro a ha
    obtain ⟨D₀, haD, hDSI, hnc⟩ := hcof a (hTI_eq ▸ ha)
    exact ⟨D₀, haD, hTI_eq ▸ hDSI.le, hnc⟩
  · intro hprin
    rw [← stageOneThresholdI_eq_stageOneI_iff]
    apply le_antisymm stageOneThresholdI_le_stageOneI
    by_contra! hlt
    have hTI_succ_lt : TI + 1 < SI := by
      have hlim : Order.IsSuccLimit SI := stageOneI_isSuccLimit_ordinal
      simpa [Order.succ_eq_add_one] using hlim.succ_lt hlt
    obtain ⟨D₁, hTD₁, hD₁SI, hnc₁⟩ := hcof (TI + 1) hTI_succ_lt
    have hadd₁ : (D₁ + 1) + SI = SI :=
      Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hprin (D₁ + 1) hD₁SI
    have hcov₁ : Covers (D₁ + 1) SI :=
      (covers_stageOneI_iff_add_eq_of_noCrossing_succ hnc₁ hD₁SI.le).mpr hadd₁
    have hD₁leT : D₁ + 1 ≤ TI := le_stageOneThresholdI_of_covers hD₁SI.le hcov₁
    exact (lt_add_one TI).not_ge (hTD₁.trans hD₁leT)

/-- **Exact `S_I < C_I` Dichotomy and `NoCrossing`-Successor Desert:**
If `S_I < C_I`, then EITHER:
1. `¬ Ordinal.IsPrincipal (· + ·) S_I` (specifically, there exists a `NoCrossing` successor
   `D₀ + 1 < S_I` with `S_I < (D₀ + 1) + S_I`), OR
2. `Ordinal.IsPrincipal (· + ·) S_I` AND `[T_I + 1, S_I)` is a complete **`NoCrossing`-successor
   desert**: no `D₀` with `T_I ≤ D₀` and `D₀ + 1 < S_I` satisfies `NoCrossing (D₀ + 1)`.
   In particular, `¬ NoCrossing (T_I + 1)` (so a nontrivial `SubtleOmega.Fact` crosses `T_I`). -/
theorem stageOneI_lt_leastCoreI_noCrossing_dichotomy (hlt : SI < CI) :
    (¬ Ordinal.IsPrincipal (· + ·) SI) ∨
      (Ordinal.IsPrincipal (· + ·) SI ∧
        (∀ D₀ : O, TI ≤ D₀ → D₀ + 1 < SI → ¬ NoCrossing (D₀ + 1)) ∧
        ¬ NoCrossing (TI + 1)) := by
  by_cases hprin : Ordinal.IsPrincipal (· + ·) SI
  · right
    have hTI_lt_SI : TI < SI := by
      rcases stageOneThresholdI_le_stageOneI.eq_or_lt with heq | hlt'
      · exact False.elim (hlt.ne (stageOneThresholdI_eq_stageOneI_iff.mp heq))
      · exact hlt'
    have hdesert : ∀ D₀ : O, TI ≤ D₀ → D₀ + 1 < SI → ¬ NoCrossing (D₀ + 1) := by
      intro D₀ hTD hDSI hnc
      have hadd : (D₀ + 1) + SI = SI :=
        Ordinal.isPrincipal_add_iff_add_left_eq_self.mp hprin (D₀ + 1) hDSI
      have hcov : Covers (D₀ + 1) SI :=
        (covers_stageOneI_iff_add_eq_of_noCrossing_succ hnc hDSI.le).mpr hadd
      have hle : D₀ + 1 ≤ TI := le_stageOneThresholdI_of_covers hDSI.le hcov
      exact (lt_add_one D₀).not_ge (hle.trans hTD)
    have hTI_succ_lt : TI + 1 < SI := by
      have hlim : Order.IsSuccLimit SI := stageOneI_isSuccLimit_ordinal
      simpa [Order.succ_eq_add_one] using hlim.succ_lt hTI_lt_SI
    exact ⟨hprin, hdesert, hdesert TI le_rfl hTI_succ_lt⟩
  · exact Or.inl hprin

end ThresholdAndDichotomy

/-! ### Section 4: `R1Calculator` Kernel Checks (`by decide`) -/

section R1Checks

open R1Calculator

private def oOmegaAdd1 : ONote := ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1)
private def oOmegaPowOmegaAddOmegaAdd4 : ONote :=
  ONote.oadd ONote.omega 1 (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 4))
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 (ONote.ofNat 0)
private def oOmegaPowOmegaSuccAddOmegaAdd2 : ONote := ONote.oadd oOmegaAdd1 1 (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 2))
private def oOmegaPowOmegaSuccAddOmegaAdd3 : ONote := ONote.oadd oOmegaAdd1 1 (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 3))

/-- Kernel-checked `R1Calculator` verification of left-absorption `(ω^ω + ω + 4) + ω^(ω + 1) = ω^(ω + 1)`
and the `R₁` endpoint at `ω^(ω + 1)`. -/
theorem r1check_nocrossing_absorption_and_endpoint :
    ONote.add oOmegaPowOmegaAddOmegaAdd4 oOmegaPowOmegaSucc = oOmegaPowOmegaSucc ∧
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccAddOmegaAdd2 ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccAddOmegaAdd3, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne

#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.copy_shift_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.copy_unshift_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.covers_add_iff_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.next_add_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.iterNext_add_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.coreI_add_iff_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.next_noCrossing_succ_eq_add_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.covers_stageOneI_iff_add_eq_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.add_leastCoreI_eq_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.covers_add_stageOneI_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.covers_mul_nat_stageOneI_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.covers_mul_omega_stageOneI_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.covers_stageOneThresholdI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.stageOneThresholdI_eq_stageOneI_iff
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.add_stageOneThresholdI_eq_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.mul_omega_le_stageOneThresholdI_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.isPrincipal_add_stageOneThresholdI_of_cofinal_noCrossing
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.stageOneI_eq_leastCoreI_iff_isPrincipal_add_of_cofinal_noCrossing
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.stageOneI_lt_leastCoreI_noCrossing_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne.r1check_nocrossing_absorption_and_endpoint
