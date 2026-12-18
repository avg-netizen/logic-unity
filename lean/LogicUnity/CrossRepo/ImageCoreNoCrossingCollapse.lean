import LogicUnity.CrossRepo.ImageCoreStageOne
import LogicUnity.CrossRepo.ImageCoreNoCrossingShift
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Universal `NoCrossing`-Cofinality Collapse,
# All-Stage `NoCrossing`-Desert Theorem, and Positive Core `Refl`-Pivot Barrier

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side)
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses, and no ordinal-arithmetic
or `Ordinal.IsPrincipal` assumptions).

## Main results

1. **General trivial-length characterization (`fact_iff_shape_of_len_lt`):**
   On any `[LinearOrder Ω] [WellFoundedLT Ω]`, if `ys.length < l + 2` then
   `SubtleOmega.Fact ys l ↔ ReflectionCompletion.ShapedFacts.Shape ys l`.

2. **General `NoCrossingW` and `NoCrossingBelow` on arbitrary well-orders:**
   - `NoCrossingW α`: no nontrivial `SubtleOmega.Fact` (`l + 2 ≤ ys.length`) crosses `α`.
     Matches `ImageCoreOmegaSqCovers.NoCrossing` definitionally on `Ordinal.{0}`.
   - `NoCrossingBelow b α`: no nontrivial `SubtleOmega.Fact` lying strictly below `b` crosses `α`.
   - `noCrossingW_of_cofinal`: cofinal closure of `NoCrossingW` on any well-order.

3. **Universal `NoCrossing`-Cofinality Collapse at every advancing stage `next a`:**
   - `coreI_next_of_noCrossing_and_cofinal_below`: in ANY `Reg` well-order `Ω`, if
     `(Set.Iio a).Countable`, `NoCrossingW (next a)`, and `NoCrossingBelow (next a)` points are
     cofinal below `next a`, then `CoreI (next a)` (hence `next (next a) = next a`).
   - `coreI_next_of_cofinal_noCrossing`: if `NoCrossingW` points (limit OR successor) are cofinal
     below `next a`, then `CoreI (next a)`.
   - `stageOneI_eq_leastCoreI_of_cofinal_noCrossing`: if `NoCrossingW` points are cofinal below
     `S_I`, then `S_I = C_I` (removing both the successor-cut and `Ordinal.IsPrincipal (+)`
     hypotheses).
   - `iterNext_eq_leastCoreI_of_cofinal_noCrossing`: for every `n ≥ 1`, if `NoCrossingW` points
     are cofinal below `next^[n] botI`, then `next^[n] botI = C_I`.

4. **Unconditional All-Stage `NoCrossing`-Desert Theorem:**
   - `exists_noCrossing_desert_of_stageOneI_lt_leastCoreI`: if `S_I < C_I`, there is `B < S_I`
     such that NO `D ∈ (B, S_I)` (limit or successor) satisfies `NoCrossingW D`.
   - `exists_noCrossing_desert_of_iterNext_lt_leastCoreI`: same at every proper finite stage
     `next^[n] botI < C_I` (`n ≥ 1`).
   - `exists_below_straddling_desert_of_noCrossing_stageOneI`: if `S_I < C_I` and `NoCrossingW S_I`,
     then there is `B < S_I` such that every `D ∈ (B, S_I)` is straddled by a nontrivial `Fact`
     lying ENTIRELY below `S_I`.
   - `noCrossing_desert_ge_omega_pow_omega_add_one`: on `Ordinal.{0}`, any such bound `B`
     satisfies `ω^(ω + 1) ≤ B`.

5. **Positive Core (`PosCoreI`), Least Positive Core `C_I^+ ≤ C_I`, and `Refl`-Pivot Barrier:**
   - `PosCopy`, `PosCoreI`, `posCoreI_of_coreI`, `leastPosCoreI`, `leastPosCoreI_le_leastCoreI`.
   - `posCopy_Iio_of_fact`: any nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) reflects every finite
     subset of `Iio zs[l]` positively below `zs[0]`, fixing `Iio zs[0]`.
   - `fact_pivot_lt_posCoreI` & `fact_pivot_lt_leastPosCoreI`: no nontrivial `Fact zs l` starting
     below `C_I^+` can have its `l`-th pivot `zs[l] ≥ C_I^+`.

6. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. General trivial-length `Fact ↔ Shape` characterization -/

section TrivialLength

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- On any well-order, a list of length `< l + 2` is a `SubtleOmega.Fact` iff it has `Shape`. -/
theorem fact_iff_shape_of_len_lt {zs : List Ω} {l : ℕ} (hlen : zs.length < l + 2) :
    Fct zs l ↔ Shape zs l := by
  constructor
  · exact fact_shape
  · intro hsh
    have hlen_eq : zs.length = l + 1 := by
      have h1 := hsh.2.2
      omega
    have hne : zs ≠ [] := by intro h; simp [h] at hlen_eq
    let c := zs.getLast hne
    have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
    refine fact_of_basic hc ⟨hsh, ?_, ?_⟩ ?_
    · intro F _
      refine ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, ?_, fun ys m h _ => by simpa using h⟩
      intro i a b _ hb _
      have hbi := (List.getElem?_eq_some_iff.mp hb).1
      simp [hlen_eq] at hbi
    · intro hl3 hlen6
      omega
    · rintro ⟨hsuit, hl2⟩
      omega

/-- Strictly increasing maps preserve and reflect `Shape` on finite subsets. -/
theorem shape_map_iff_of_strictMonoOn {F : Finset Ω} {h : Ω → Ω}
    (hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    {ys : List Ω} {l : ℕ} (hys : ∀ y ∈ ys, y ∈ F) :
    Shape ys l ↔ Shape (ys.map h) l := by
  unfold ReflectionCompletion.ShapedFacts.Shape
  rw [List.length_map, List.pairwise_map]
  constructor
  · rintro ⟨hpw, hl, hlen⟩
    refine ⟨?_, hl, hlen⟩
    exact hpw.imp_of_mem fun {a b} ha hb hab => hmono a (hys a ha) b (hys b hb) hab
  · rintro ⟨hpw, hl, hlen⟩
    refine ⟨?_, hl, hlen⟩
    refine hpw.imp_of_mem fun {a b} ha hb hab => ?_
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hlt
    · exact absurd hab (lt_irrefl _)
    · exact absurd (hmono b (hys b hb) a (hys a ha) hgt) (not_lt_of_gt hab)

end TrivialLength

/-! ### 2. General `NoCrossingW` and `NoCrossingBelow` on arbitrary well-orders -/

section NoCrossingGeneral

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- No nontrivial `SubtleOmega.Fact` (`l + 2 ≤ ys.length`) crosses `α`. -/
def NoCrossingW (α : Ω) : Prop :=
  ∀ ys l, Fct ys l → l + 2 ≤ ys.length →
    (∀ y ∈ ys, y < α) ∨ (∀ y ∈ ys, α ≤ y)

/-- No nontrivial `SubtleOmega.Fact` whose elements all lie strictly below `b` crosses `α`. -/
def NoCrossingBelow (b α : Ω) : Prop :=
  ∀ ys l, Fct ys l → l + 2 ≤ ys.length → (∀ y ∈ ys, y < b) →
    (∀ y ∈ ys, y < α) ∨ (∀ y ∈ ys, α ≤ y)

theorem noCrossingBelow_of_noCrossingW (b : Ω) {α : Ω} (h : NoCrossingW α) :
    NoCrossingBelow b α :=
  fun ys l hf hlen _ => h ys l hf hlen

theorem noCrossingW_iff_noCrossing (α : Ordinal.{0}) :
    NoCrossingW α ↔ ImageCoreOmegaPowOmegaCovers.NoCrossing α := by
  constructor
  · intro h zs l hf hlen hz0
    rcases h zs l hf hlen with hlt | hge
    · exact hlt
    · exact absurd (hge _ (List.getElem_mem (by omega))) (not_le_of_gt hz0)
  · intro h zs l hf hlen
    by_cases hz0 : zs[0]'(by omega) < α
    · exact Or.inl (h zs l hf hlen hz0)
    · push Not at hz0
      right
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact hz0
      · exact hz0.trans (List.pairwise_iff_getElem.mp (fact_shape hf).1 0 i (by omega) hi hipos).le

/-- Cofinal closure of `NoCrossingW` on any well-order. -/
theorem noCrossingW_of_cofinal {α : Ω}
    (hcof : ∀ β < α, ∃ D, β < D ∧ D < α ∧ NoCrossingW D) :
    NoCrossingW α := by
  intro ys l hf hlen
  by_contra hmix
  push Not at hmix
  obtain ⟨⟨y₁, hy₁, hαy₁⟩, ⟨y₂, hy₂, hy₂α⟩⟩ := hmix
  obtain ⟨D, hy₂D, hDα, hncD⟩ := hcof y₂ hy₂α
  rcases hncD ys l hf hlen with hltD | hgeD
  · exact not_lt_of_ge (hDα.le.trans hαy₁) (hltD y₁ hy₁)
  · exact not_lt_of_ge (hgeD y₂ hy₂) hy₂D

/-- A nontrivial `Fact` cannot have an element `< α` and an element `≥ α` when `NoCrossingW α`. -/
theorem not_fact_crossing_of_noCrossingW {α : Ω} (hnc : NoCrossingW α)
    {ys : List Ω} {l : ℕ} (hlen : l + 2 ≤ ys.length)
    {y₁ y₂ : Ω} (hy₁ : y₁ ∈ ys) (hy₁lt : y₁ < α) (hy₂ : y₂ ∈ ys) (hy₂ge : α ≤ y₂) :
    ¬ Fct ys l := by
  intro hf
  rcases hnc ys l hf hlen with hlt | hge
  · exact not_lt_of_ge hy₂ge (hlt y₂ hy₂)
  · exact not_lt_of_ge (hge y₁ hy₁) hy₁lt

theorem not_fact_crossing_of_noCrossingBelow {b α : Ω} (hnc : NoCrossingBelow b α)
    {ys : List Ω} {l : ℕ} (hlen : l + 2 ≤ ys.length) (hltb : ∀ y ∈ ys, y < b)
    {y₁ y₂ : Ω} (hy₁ : y₁ ∈ ys) (hy₁lt : y₁ < α) (hy₂ : y₂ ∈ ys) (hy₂ge : α ≤ y₂) :
    ¬ Fct ys l := by
  intro hf
  rcases hnc ys l hf hlen hltb with hlt | hge
  · exact not_lt_of_ge hy₂ge (hlt y₂ hy₂)
  · exact not_lt_of_ge (hge y₁ hy₁) hy₁lt

end NoCrossingGeneral

/-! ### 3. Universal `NoCrossing`-Cofinality Collapse at every stage `next a` -/

section NoCrossingCollapse

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Universal `NoCrossing`-Cofinality Collapse (sharp below-stage form):**
In ANY `Reg` well-order `Ω` and at ANY `a` with `(Set.Iio a).Countable`, if `NoCrossingW (next a)`
holds and `NoCrossingBelow (next a)` points are cofinal below `next a`, then `next a` is ALREADY
a core point (`CoreI (next a)`). -/
theorem coreI_next_of_noCrossing_and_cofinal_below (reg : Reg Ω) {a : Ω}
    (ca : (Set.Iio a).Countable)
    (hnc_top : NoCrossingW (next a))
    (hcof : ∀ β < next a, ∃ D, β < D ∧ D < next a ∧ NoCrossingBelow (next a) D) :
    CoreI (next a) := by
  classical
  have hle_a : a ≤ next a := (next_spec reg ca).1
  rcases hle_a.eq_or_lt with heq | hlt_a
  · rw [← heq]
    exact (next_eq_iff reg ca).mp heq.symm
  intro F
  let S := next a
  let Flow := F.filter (· < S)
  let Fhigh := F.filter (S ≤ ·)
  rcases Fhigh.eq_empty_or_nonempty with hhigh_empty | hhigh_ne
  · refine ⟨id, copy_id S F, fun p hp => ?_⟩
    by_contra hge
    push Not at hge
    have hmem : p ∈ Fhigh := Finset.mem_filter.mpr ⟨hp, hge⟩
    rw [hhigh_empty] at hmem
    exact absurd hmem (Finset.notMem_empty p)
  rcases Flow.eq_empty_or_nonempty with hlow_empty | hlow_ne
  · obtain ⟨h, ch, hhlt⟩ := (next_spec reg ca).2.1 F
    refine ⟨h, ⟨ch.1, fun p hp hpS => ?_, ch.2.2⟩, hhlt⟩
    have hmem : p ∈ Flow := Finset.mem_filter.mpr ⟨hp, hpS⟩
    rw [hlow_empty] at hmem
    exact absurd hmem (Finset.notMem_empty p)
  let m := Flow.max' hlow_ne
  have hm_lt : m < S := (Finset.mem_filter.mp (Finset.max'_mem Flow hlow_ne)).2
  obtain ⟨D, hmD, hDS, hncD⟩ := hcof m hm_lt
  obtain ⟨h_hi, ch_hi, hbounds⟩ :=
    signed_serial_reflection_next reg ca hlt_a hDS Fhigh
      (fun q hq => (Finset.mem_filter.mp hq).2)
  let h : Ω → Ω := fun x => if x < S then x else h_hi x
  have hh_mono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
    intro p hp q hq pq
    by_cases hpS : p < S <;> by_cases hqS : q < S
    · simp only [h, if_pos hpS, if_pos hqS]; exact pq
    · simp only [h, if_pos hpS, if_neg hqS]
      have hpm : p ≤ m := Finset.le_max' Flow p (Finset.mem_filter.mpr ⟨hp, hpS⟩)
      have hqhi : q ∈ Fhigh := Finset.mem_filter.mpr ⟨hq, not_lt.mp hqS⟩
      exact (hpm.trans_lt hmD).trans (hbounds q hqhi).1
    · exact absurd (pq.trans hqS) hpS
    · simp only [h, if_neg hpS, if_neg hqS]
      exact ch_hi.1 p (Finset.mem_filter.mpr ⟨hp, not_lt.mp hpS⟩)
        q (Finset.mem_filter.mpr ⟨hq, not_lt.mp hqS⟩) pq
  have hh_fix : ∀ p ∈ F, p < S → h p = p := fun p _ hpS => if_pos hpS
  have hh_lt : ∀ p ∈ F, h p < S := by
    intro p hp
    by_cases hpS : p < S
    · simp only [h, if_pos hpS]; exact hpS
    · simp only [h, if_neg hpS]
      exact (hbounds p (Finset.mem_filter.mpr ⟨hp, not_lt.mp hpS⟩)).2
  refine ⟨h, ⟨hh_mono, hh_fix, fun ys l hysF => ?_⟩, hh_lt⟩
  by_cases hall_low : ∀ y ∈ ys, y < S
  · have hmap : ys.map h = ys := by
      have h1 : ys.map h = ys.map id :=
        List.map_congr_left fun y hy => if_pos (hall_low y hy)
      simpa using h1
    rw [hmap]
  by_cases hall_high : ∀ y ∈ ys, S ≤ y
  · have hmap : ys.map h = ys.map h_hi :=
      List.map_congr_left fun y hy => if_neg (not_lt.mpr (hall_high y hy))
    have hsub : ∀ y ∈ ys, y ∈ Fhigh := fun y hy =>
      Finset.mem_filter.mpr ⟨hysF y hy, hall_high y hy⟩
    rw [hmap]
    exact ch_hi.2.2 ys l hsub
  push Not at hall_low hall_high
  obtain ⟨y₂, hy₂, hSy₂⟩ := hall_low
  obtain ⟨y₁, hy₁, hy₁S⟩ := hall_high
  by_cases hlen : l + 2 ≤ ys.length
  · have hno1 : ¬ Fct ys l :=
      not_fact_crossing_of_noCrossingW hnc_top hlen hy₁ hy₁S hy₂ hSy₂
    have hlen_map : l + 2 ≤ (ys.map h).length := by simpa using hlen
    have hlt_map : ∀ z ∈ ys.map h, z < S := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hh_lt y (hysF y hy)
    have hy₁_map : h y₁ ∈ ys.map h := List.mem_map_of_mem hy₁
    have hy₁_ltD : h y₁ < D := by
      rw [show h y₁ = y₁ from if_pos hy₁S]
      have hy₁m : y₁ ≤ m := Finset.le_max' Flow y₁ (Finset.mem_filter.mpr ⟨hysF y₁ hy₁, hy₁S⟩)
      exact hy₁m.trans_lt hmD
    have hy₂_map : h y₂ ∈ ys.map h := List.mem_map_of_mem hy₂
    have hy₂_geD : D ≤ h y₂ := by
      rw [show h y₂ = h_hi y₂ from if_neg (not_lt.mpr hSy₂)]
      exact (hbounds y₂ (Finset.mem_filter.mpr ⟨hysF y₂ hy₂, hSy₂⟩)).1.le
    have hno2 : ¬ Fct (ys.map h) l :=
      not_fact_crossing_of_noCrossingBelow hncD hlen_map hlt_map hy₁_map hy₁_ltD hy₂_map hy₂_geD
    exact ⟨fun hf => absurd hf hno1, fun hf => absurd hf hno2⟩
  · push Not at hlen
    have hlen_map : (ys.map h).length < l + 2 := by simpa using hlen
    rw [fact_iff_shape_of_len_lt hlen, fact_iff_shape_of_len_lt hlen_map]
    exact shape_map_iff_of_strictMonoOn hh_mono hysF

/-- **Universal `NoCrossing`-Cofinality Collapse at any stage `next a`:**
if `NoCrossingW` points (limit or successor) are cofinal below `next a`, then `CoreI (next a)`. -/
theorem coreI_next_of_cofinal_noCrossing (reg : Reg Ω) {a : Ω}
    (ca : (Set.Iio a).Countable)
    (hcof : ∀ β < next a, ∃ D, β < D ∧ D < next a ∧ NoCrossingW D) :
    CoreI (next a) :=
  coreI_next_of_noCrossing_and_cofinal_below reg ca
    (noCrossingW_of_cofinal hcof)
    (fun β hβ => let ⟨D, h1, h2, h3⟩ := hcof β hβ; ⟨D, h1, h2, noCrossingBelow_of_noCrossingW _ h3⟩)

/-- **Stage-1 Collapse (`S_I = C_I`) from Cofinal `NoCrossingW` (sharp below-`S_I` form):**
if `NoCrossingW S_I` holds and `NoCrossingBelow S_I` points are cofinal below `S_I`, then
`S_I = C_I` (unconditionally in ZFC, on any `Reg` well-order). -/
theorem stageOneI_eq_leastCoreI_of_noCrossing_and_cofinal_below (reg : Reg Ω)
    (hnc_top : NoCrossingW (stageOneI reg))
    (hcof : ∀ β < stageOneI reg, ∃ D, β < D ∧ D < stageOneI reg ∧ NoCrossingBelow (stageOneI reg) D) :
    stageOneI reg = leastCoreI reg :=
  (stageOneI_eq_leastCoreI_iff reg).mpr
    (coreI_next_of_noCrossing_and_cofinal_below reg (Iio_botI_countable reg) hnc_top hcof)

/-- **Stage-1 Collapse (`S_I = C_I`) from Cofinal `NoCrossingW`:**
if `NoCrossingW` points (limit or successor) are cofinal below `S_I`, then `S_I = C_I`.
Requires neither successor cuts `D₀ + 1`, nor `IsLeastTopType`, nor `Ordinal.IsPrincipal (+)`. -/
theorem stageOneI_eq_leastCoreI_of_cofinal_noCrossing (reg : Reg Ω)
    (hcof : ∀ β < stageOneI reg, ∃ D, β < D ∧ D < stageOneI reg ∧ NoCrossingW D) :
    stageOneI reg = leastCoreI reg :=
  (stageOneI_eq_leastCoreI_iff reg).mpr
    (coreI_next_of_cofinal_noCrossing reg (Iio_botI_countable reg) hcof)

private theorem Iio_iterNext_countable (reg : Reg Ω) (n : ℕ) :
    (Set.Iio (next^[n] (botI reg))).Countable := by
  induction n with
  | zero => exact Iio_botI_countable reg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (next_spec reg ih).2.2.1

/-- **All-Stage Collapse (`next^[n + 1] botI = C_I`) from Cofinal `NoCrossingW`:**
for every `n : ℕ`, if `NoCrossingW` points are cofinal below `next^[n + 1] botI`, then
`next^[n + 1] botI = C_I`. -/
theorem iterNext_succ_eq_leastCoreI_of_cofinal_noCrossing (reg : Reg Ω) (n : ℕ)
    (hcof : ∀ β < next^[n + 1] (botI reg), ∃ D, β < D ∧ D < next^[n + 1] (botI reg) ∧ NoCrossingW D) :
    next^[n + 1] (botI reg) = leastCoreI reg := by
  rw [iterNext_eq_leastCoreI_iff_coreI reg (n + 1)]
  rw [Function.iterate_succ_apply'] at hcof ⊢
  exact coreI_next_of_cofinal_noCrossing reg (Iio_iterNext_countable reg n) hcof

/-! ### 4. Unconditional All-Stage `NoCrossing`-Desert Theorem -/

/-- **Unconditional Stage-1 `NoCrossing`-Desert Theorem:**
if `S_I < C_I`, then there is `B < S_I` such that NO point `D ∈ (B, S_I)` (limit or successor)
satisfies `NoCrossingW D` — i.e., every point in `(B, S_I)` is straddled by a nontrivial `Fact`. -/
theorem exists_noCrossing_desert_of_stageOneI_lt_leastCoreI (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) :
    ∃ B < stageOneI reg, ∀ D, B < D → D < stageOneI reg → ¬ NoCrossingW D := by
  by_contra hno
  push Not at hno
  exact (ne_of_lt hlt) (stageOneI_eq_leastCoreI_of_cofinal_noCrossing reg hno)

/-- **Unconditional All-Stage `NoCrossing`-Desert Theorem:**
for every `n : ℕ`, if `next^[n + 1] botI < C_I`, then there is a strict bound `B < next^[n + 1] botI`
above which NO `D < next^[n + 1] botI` satisfies `NoCrossingW D`. -/
theorem exists_noCrossing_desert_of_iterNext_lt_leastCoreI (reg : Reg Ω) (n : ℕ)
    (hlt : next^[n + 1] (botI reg) < leastCoreI reg) :
    ∃ B < next^[n + 1] (botI reg), ∀ D, B < D → D < next^[n + 1] (botI reg) → ¬ NoCrossingW D := by
  by_contra hno
  push Not at hno
  exact (ne_of_lt hlt) (iterNext_succ_eq_leastCoreI_of_cofinal_noCrossing reg n hno)

/-- **Below-`S_I` Straddling Strengthening:**
if `S_I < C_I` and `NoCrossingW S_I` holds, then there is `B < S_I` such that every `D ∈ (B, S_I)`
is straddled by a nontrivial `Fact` whose entire support lies strictly below `S_I`. -/
theorem exists_below_straddling_desert_of_noCrossing_stageOneI (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) (hnc_top : NoCrossingW (stageOneI reg)) :
    ∃ B < stageOneI reg, ∀ D, B < D → D < stageOneI reg → ¬ NoCrossingBelow (stageOneI reg) D := by
  by_contra hno
  push Not at hno
  exact (ne_of_lt hlt) (stageOneI_eq_leastCoreI_of_noCrossing_and_cofinal_below reg hnc_top hno)

/-- On `Ordinal.{0}`, any `NoCrossing`-desert bound `B < S_I` must satisfy `ω^(ω + 1) ≤ B`
(since `NoCrossing (ω^ω * (k + 1) + ω + 4)` holds cofinally below `ω^(ω + 1) ≤ S_I`). -/
theorem noCrossing_desert_ge_omega_pow_omega_add_one {B : Ordinal.{0}}
    (hdesert : ∀ D, B < D → D < stageOneI reg_ordinal.{0} → ¬ NoCrossingW D) :
    (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1) ≤ B := by
  by_contra hlt
  push Not at hlt
  have hpow : (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1) =
      ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * (ω : Ordinal.{0}) := by
    rw [Ordinal.opow_add, Ordinal.opow_one]
  rw [hpow] at hlt
  obtain ⟨c, hc_lt, hBc⟩ :=
    ((Ordinal.isNormal_mul_right (Ordinal.opow_pos (ω : Ordinal.{0}) Ordinal.omega0_pos)).lt_iff_exists_lt
      Ordinal.isSuccLimit_omega0).mp hlt
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hc_lt
  let D : Ordinal.{0} := ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * ((k + 1 : ℕ) : Ordinal.{0}) + ω + 4
  have hBD : B < D := by
    have h1 : ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * (k : Ordinal.{0}) <
        ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * ((k + 1 : ℕ) : Ordinal.{0}) :=
      (Ordinal.isNormal_mul_right (Ordinal.opow_pos (ω : Ordinal.{0}) Ordinal.omega0_pos)).strictMono
        (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    exact hBc.trans (h1.trans_le (le_self_add.trans le_self_add))
  have hD_lt_pow : D < (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1) := by
    have hA_pos : (0 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) :=
      Ordinal.opow_pos _ Ordinal.omega0_pos
    have hω4_lt_A : (ω : Ordinal.{0}) + 4 < (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
      have hω1 : (ω : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) := by
        simpa using (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
          (show (1 : Ordinal.{0}) < 2 by norm_num)
      have h4 : (4 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) :=
        (Ordinal.natCast_lt_omega0 4).trans hω1
      have hsum : (ω : Ordinal.{0}) + 4 < (ω : Ordinal.{0}) ^ (2 : Ordinal.{0}) :=
        Ordinal.isPrincipal_add_omega0_opow 2 hω1 h4
      exact hsum.trans ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
        (Ordinal.natCast_lt_omega0 2))
    have h1 : D < ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * ((k + 1 : ℕ) : Ordinal.{0}) +
        (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) := by
      simpa [D, add_assoc] using
        (add_lt_add_iff_left (((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * ((k + 1 : ℕ) : Ordinal.{0}))).mpr hω4_lt_A
    have h2 : ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * ((k + 1 : ℕ) : Ordinal.{0}) +
        (ω : Ordinal.{0}) ^ (ω : Ordinal.{0}) =
        ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * ((k + 2 : ℕ) : Ordinal.{0}) := by
      have hsucc : ((k + 2 : ℕ) : Ordinal.{0}) = ((k + 1 : ℕ) : Ordinal.{0}) + 1 := by
        rw [Nat.cast_succ]
      rw [hsucc, mul_add_one]
    have h3 : ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * ((k + 2 : ℕ) : Ordinal.{0}) <
        ((ω : Ordinal.{0}) ^ (ω : Ordinal.{0})) * (ω : Ordinal.{0}) :=
      (Ordinal.isNormal_mul_right hA_pos).strictMono (Ordinal.natCast_lt_omega0 (k + 2))
    rw [hpow]
    exact (h2 ▸ h1).trans h3
  have hleS : (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1) ≤ stageOneI reg_ordinal.{0} := by
    simpa [stageOneI, botI_ordinal] using ImageCoreNoCrossingShift.omega_pow_omega_add_one_le_stageOneI
  have hD_lt_S : D < stageOneI reg_ordinal.{0} := hD_lt_pow.trans_le hleS
  have hncD : NoCrossingW D :=
    (noCrossingW_iff_noCrossing D).mpr (ImageCoreNoCrossingShift.noCrossing_omega_pow_omega_mul_add_four k)
  exact hdesert D hBD hD_lt_S hncD

end NoCrossingCollapse

/-! ### 5. Positive Core `PosCoreI`, Least Positive Core `C_I^+ ≤ C_I`, and `Refl`-Pivot Barrier -/

section PositiveCore

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `h` positively copies the finite set `F` (preserving `Fact` forward), fixing points `< a`. -/
def PosCopy (a : Ω) (F : Finset Ω) (h : Ω → Ω) : Prop :=
  (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
  (∀ p ∈ F, p < a → h p = p) ∧
  ∀ ys m, (∀ y ∈ ys, y ∈ F) → Fct ys m → Fct (ys.map h) m

/-- Positive core point of the image system: every finite set has a forward-`Fact`-preserving copy
strictly below `a` fixing its points below `a`. -/
def PosCoreI (a : Ω) : Prop :=
  ∀ F : Finset Ω, ∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p < a

theorem posCopy_of_copy {a : Ω} {F : Finset Ω} {h : Ω → Ω} (ch : Copy a F h) :
    PosCopy a F h :=
  ⟨ch.1, ch.2.1, fun ys m hys hf => (ch.2.2 ys m hys).mp hf⟩

theorem posCoreI_of_coreI {a : Ω} (hc : CoreI a) : PosCoreI a := fun F =>
  let ⟨h, ch, hlt⟩ := hc F; ⟨h, posCopy_of_copy ch, hlt⟩

theorem posCopy_comp {a b : Ω} {F G : Finset Ω} {g h : Ω → Ω}
    (hab : a ≤ b) (cg : PosCopy b F g) (hsub : ∀ p ∈ F, g p ∈ G) (ch : PosCopy a G h) :
    PosCopy a F (h ∘ g) := by
  refine ⟨fun p hp q hq pq => ch.1 (g p) (hsub p hp) (g q) (hsub q hq) (cg.1 p hp q hq pq),
    fun p hp pa => ?_, fun ys m hys hf => ?_⟩
  · have hgp : g p = p := cg.2.1 p hp (pa.trans_le hab)
    simp only [Function.comp_apply, hgp]
    exact ch.2.1 p (hgp ▸ hsub p hp) pa
  · have hf1 : Fct (ys.map g) m := cg.2.2 ys m hys hf
    have hsub1 : ∀ z ∈ ys.map g, z ∈ G := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hsub y (hys y hy)
    simpa [List.map_map] using ch.2.2 (ys.map g) m hsub1 hf1

/-- Existence of the least positive core point `C_I^+` in any `Reg` well-order. -/
theorem exists_posCoreI (reg : Reg Ω) : ∃ c : Ω, PosCoreI c :=
  ⟨leastCoreI reg, posCoreI_of_coreI (leastCoreI_spec reg).2.2.1⟩

/-- The least positive core point `C_I^+` of `ImageCore` in a `Reg` well-order. -/
noncomputable def leastPosCoreI (reg : Reg Ω) : Ω :=
  wellFounded_lt.min {c : Ω | PosCoreI c} (exists_posCoreI reg)

theorem leastPosCoreI_posCoreI (reg : Reg Ω) : PosCoreI (leastPosCoreI reg) :=
  wellFounded_lt.min_mem {c : Ω | PosCoreI c} (exists_posCoreI reg)

theorem leastPosCoreI_le (reg : Reg Ω) {c : Ω} (hc : PosCoreI c) : leastPosCoreI reg ≤ c :=
  not_lt.mp (wellFounded_lt.not_lt_min {c : Ω | PosCoreI c} hc)

/-- Unconditional ZFC ordering `C_I^+ ≤ C_I`. -/
theorem leastPosCoreI_le_leastCoreI (reg : Reg Ω) : leastPosCoreI reg ≤ leastCoreI reg :=
  leastPosCoreI_le reg (posCoreI_of_coreI (leastCoreI_spec reg).2.2.1)

theorem Iio_leastPosCoreI_countable (reg : Reg Ω) : (Set.Iio (leastPosCoreI reg)).Countable :=
  (leastCoreI_spec reg).2.2.2.1.mono fun _ hy => hy.trans_le (leastPosCoreI_le_leastCoreI reg)

/-- **Unconditional `Refl` Positive-Copy Extraction:**
Every nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) reflects every finite subset `F ⊆ Iio zs[l]`
positively below `zs[0]`, fixing `F ∩ Iio zs[0]`. -/
theorem posCopy_Iio_of_fact {zs : List Ω} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (F : Finset Ω) (hFb : ∀ y ∈ F, y < zs[l]'(by omega)) :
    ∃ h : Ω → Ω, PosCopy (zs[0]'(by omega)) F h ∧ ∀ y ∈ F, h y < zs[0]'(by omega) := by
  classical
  have hsh := fact_shape hf
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  let c := zs.getLast hne
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have h0_lt : 0 < zs.length := by omega
  have hl_lt : l < zs.length := by omega
  have hlast_idx : zs.length - 1 < zs.length := by omega
  have hc_eq : zs[zs.length - 1]'hlast_idx = c := (List.getLast_eq_getElem hne).symm
  let a := zs[0]'h0_lt
  let b := zs[l]'hl_lt
  have hab : a < b := List.pairwise_iff_getElem.mp hsh.1 0 l h0_lt hl_lt hsh.2.1
  have hbc : b < c := by
    rw [← hc_eq]
    exact List.pairwise_iff_getElem.mp hsh.1 l (zs.length - 1) hl_lt hlast_idx (by omega)
  let F' : Finset Ω := insert b F
  have hF'_lt : ∀ y ∈ F', y < c := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyF
    · exact hbc
    · exact (hFb y hyF).trans hbc
  obtain ⟨h, hmono, hfix, hpin, hkeep⟩ := (fact_unfold hc hf).1.2.1 F' hF'_lt
  have hdrop0 : zs.dropLast[0]? = some a := by
    rw [List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem h0_lt]
  have hdropl : zs.dropLast[0 + l]? = some b := by
    rw [Nat.zero_add, List.getElem?_dropLast, if_pos (by omega), List.getElem?_eq_getElem hl_lt]
  have hhb : h b = a := hpin 0 a b hdrop0 hdropl (Finset.mem_insert_self b F)
  have hbelow_drop : ∀ y, y < a → ∀ z ∈ zs.dropLast, y < z := by
    intro y hya z hz
    have hmem : z ∈ zs := List.mem_of_mem_dropLast hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact hya
    · exact hya.trans (List.pairwise_iff_getElem.mp hsh.1 0 i h0_lt hi hipos)
  refine ⟨h, ⟨fun p hp q hq pq =>
      hmono p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) pq,
    fun p hp hpa => hfix p (Finset.mem_insert_of_mem hp) (hbelow_drop p hpa),
    fun ys m hys hfy => below_map hF'_lt hkeep ys m hfy
      (fun y hy => Finset.mem_insert_of_mem (hys y hy))⟩,
    fun y hy => ?_⟩
  calc h y < h b := hmono y (Finset.mem_insert_of_mem hy) b (Finset.mem_insert_self b F) (hFb y hy)
    _ = a := hhb

/-- **Unconditional `Refl`-Pivot Barrier at every `PosCoreI c`:**
no nontrivial `Fact zs l` whose head `zs[0] < c` is not a positive core point can have its
`l`-th pivot `zs[l] ≥ c`. -/
theorem fact_pivot_lt_posCoreI {c : Ω} (hc : PosCoreI c)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (hhead_lt : zs[0]'(by omega) < c) (hhead_not : ¬ PosCoreI (zs[0]'(by omega))) :
    zs[l]'(by omega) < c := by
  classical
  by_contra hge
  push Not at hge
  apply hhead_not
  intro F
  obtain ⟨g, cg, hglt⟩ := hc F
  let G : Finset Ω := F.image g
  have hGb : ∀ y ∈ G, y < zs[l]'(by omega) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (hglt p hp).trans_le hge
  obtain ⟨h, ch, hhlt⟩ := posCopy_Iio_of_fact hf hlen G hGb
  refine ⟨h ∘ g, posCopy_comp hhead_lt.le cg (fun p hp => Finset.mem_image_of_mem g hp) ch,
    fun p hp => hhlt (g p) (Finset.mem_image_of_mem g hp)⟩

/-- **Unconditional `Refl`-Pivot Barrier at `C_I^+`:**
every nontrivial `Fact zs l` starting strictly below `C_I^+` has its `l`-th pivot `zs[l] < C_I^+`. -/
theorem fact_pivot_lt_leastPosCoreI (reg : Reg Ω)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (hhead_lt : zs[0]'(by omega) < leastPosCoreI reg) :
    zs[l]'(by omega) < leastPosCoreI reg :=
  fact_pivot_lt_posCoreI (leastPosCoreI_posCoreI reg) hf hlen hhead_lt
    (fun hpos => not_lt_of_ge (leastPosCoreI_le reg hpos) hhead_lt)

end PositiveCore

/-! ### 6. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPowOmegaAdd1 : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaAdd1End : ONote :=
  ONote.oadd oOmegaAdd1 1 (ONote.oadd oOne 1 (ONote.oadd ONote.zero 2 ONote.zero))
private def oOmegaPowOmegaAdd1EndPlus : ONote :=
  ONote.oadd oOmegaAdd1 1 (ONote.oadd oOne 1 (ONote.oadd ONote.zero 3 ONote.zero))

theorem r1check_nocrossing_collapse_below_eps0 :
    endpoint oOmegaPowOmegaAdd1 = oOmegaPowOmegaAdd1End ∧
    intervalCheck ⟨oOmegaPowOmegaAdd1, by decide⟩ ⟨oOmegaPowOmegaAdd1End, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaAdd1, by decide⟩ ⟨oOmegaPowOmegaAdd1EndPlus, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse

#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.fact_iff_shape_of_len_lt
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.noCrossingW_of_cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.coreI_next_of_noCrossing_and_cofinal_below
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.coreI_next_of_cofinal_noCrossing
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.stageOneI_eq_leastCoreI_of_noCrossing_and_cofinal_below
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.stageOneI_eq_leastCoreI_of_cofinal_noCrossing
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.iterNext_succ_eq_leastCoreI_of_cofinal_noCrossing
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.exists_noCrossing_desert_of_stageOneI_lt_leastCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.exists_noCrossing_desert_of_iterNext_lt_leastCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.exists_below_straddling_desert_of_noCrossing_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.noCrossing_desert_ge_omega_pow_omega_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.leastPosCoreI_le_leastCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.posCopy_Iio_of_fact
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.fact_pivot_lt_posCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.fact_pivot_lt_leastPosCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse.r1check_nocrossing_collapse_below_eps0
