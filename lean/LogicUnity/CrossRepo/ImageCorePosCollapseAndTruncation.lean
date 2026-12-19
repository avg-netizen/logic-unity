import LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
import LogicUnity.CrossRepo.ImageCoreNoCrossingShift
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Positive `NoCrossingW` One-Sided Collapse,
# Non-Suitable `Fact` Truncation to `PosCoreI`/`PosCovers`, and `NoCrossing`-Shift Commutation

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side)
unconditionally in ZFC (no normal measure, no large-cardinal hypotheses).

## Main results

1. **Positive covering (`PosCovers`), `posNext`, `S_I^+`, `LeastTopPosParam`, and positive serial
   reflection (`pos_serial_reflection_posNext`):**
   - `PosCovers`, `posNext`, `posNext_spec`, `posNext_le_next`, `posNext_mono`, `posNext_eq_iff`,
     `posStageOneI` (`S_I^+ := posNext botI`), `posStageOneI_le_stageOneI`,
     `posStageOneI_le_leastPosCoreI`, `iterPosNext_le_leastPosCoreI`.
   - `posCovers_of_covBy`, `posNext_not_covBy`, `posCoreI_not_covBy`: every `posNext a` and every
     `PosCoreI c` has no immediate predecessor in any `Reg` well-order.
   - `LeastTopPosParam`, `exists_leastTopPosParam`, `Iio_posNext_eq_leastTopPosParam`, and
     unconditional positive serial reflection `pos_serial_reflection_posNext` into `(p, posNext a)`.

2. **One-sided `NoCrossingW` collapse for `PosCoreI` and sharp pivot-below/tail-crossing dichotomy:**
   - `posCoreI_posNext_of_noCrossingW`: in ANY `Reg` well-order `Ω`, if `(Set.Iio a).Countable`
     and `NoCrossingW (posNext a)`, then `PosCoreI (posNext a)` — NO cofinal-below hypothesis
     is needed (contrast signed `coreI_next_of_noCrossing_and_cofinal_below`).
   - `posStageOneI_eq_leastPosCoreI_of_noCrossingW`: `NoCrossingW S_I^+ → S_I^+ = C_I^+`.
   - `iterPosNext_succ_eq_leastPosCoreI_of_noCrossingW`: for all `n`,
     `NoCrossingW (posNext^[n + 1] botI) → posNext^[n + 1] botI = C_I^+`.
   - `fact_pivot_lt_posStageOneI` and `exists_pivot_below_tail_crossing_of_posStageOneI_lt_leastPosCoreI`:
     if `S_I^+ < C_I^+`, there exists a nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) with
     `zs[0] < zs[l] < S_I^+ ≤ zs.getLast`.

3. **Limit continuity of `PosCovers` and the Least Failing Positive Successor-Threshold Theorem:**
   - `posCovers_of_forall_lt_posCovers`, `posStageOneI_eq_leastPosCoreI_iff_forall_posCovers`,
     `posStageOneI_eq_leastPosCoreI_iff_forall_posNext_eq`.
   - `exists_least_failing_pos_param_covBy_of_posStageOneI_lt_leastPosCoreI` and on `Ordinal.{0}`
     `exists_least_failing_pos_param_succ_of_posStageOneI_lt_leastPosCoreI` plus
     `failing_pos_witness_mem_threshold_and_high`.

4. **Unconditional non-suitable `SubtleOmega.Fact` truncation to `PosCovers` / `PosCoreI` and
   triple reflection:**
   - `fact_truncate_of_posCovers`: if `PosCovers a b`, `Fact zs l`, `¬ Suitable zs l`,
     `∀ x ∈ zs.dropLast, x < a`, and `b ≤ zs.getLast hne`, then `Fact (zs.dropLast ++ [b]) l`.
   - `fact_truncate_to_posCoreI` and `fact_triple_truncate_to_posCoreI`: for ANY `PosCoreI C`
     (including `C_I^+` and `C_I`), `a < b < C ≤ c → Fact [a, b, c] 1 → Fact [a, b, C] 1`.
   - `posCoreI_of_fact_triple_to_posCoreI`: `PosCoreI C → a < C → Fact [a, C, c] 1 → PosCoreI a`
     (hence `Fact [S_I, C_I, c] 1 → PosCoreI S_I ∧ C_I^+ ≤ S_I`, and
     `Fact [S_I^+, C_I^+, c] 1 → S_I^+ = C_I^+`).

5. **`PosCoreI` limit-point status and `Ordinal.cof C_I^+ = ℵ₀` on `Ordinal.{0}`.**

6. **Universal `NoCrossing (D₀ + 1)` shift commutation for `PosCopy`, `PosCovers`, `posNext`,
   and `PosCoreI` on `Ordinal.{0}`:**
   - `posCopy_shift_iff`, `posCovers_shift_iff`, `posNext_shift`, `posCoreI_shift_iff`,
     `posCovers_shift_posStageOneI_iff`.

7. **`R1Calculator` kernel check below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Positive covering (`PosCovers`), `posNext`, `S_I^+`, `LeastTopPosParam`,
and positive serial reflection -/

section PosCovering

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `PosCovers a b`: every finite subset `F` has a positive (`Fact`-forward) copy strictly below `b`
fixing `F ∩ Iio a`. -/
def PosCovers (a b : Ω) : Prop :=
  ∀ F : Finset Ω, ∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p < b

theorem posCopy_mono_subset {a : Ω} {F G : Finset Ω} {h : Ω → Ω}
    (ch : PosCopy a G h) (hsub : F ⊆ G) : PosCopy a F h :=
  ⟨fun p hp q hq pq => ch.1 p (hsub hp) q (hsub hq) pq,
   fun p hp pa => ch.2.1 p (hsub hp) pa,
   fun ys m hys hf => ch.2.2 ys m (fun y hy => hsub (hys y hy)) hf⟩

theorem posCopy_id (a : Ω) (F : Finset Ω) : PosCopy a F id :=
  ⟨fun _ _ _ _ pq => pq, fun _ _ _ => rfl, fun ys m _ hf => by simpa using hf⟩

theorem posCopy_mono_param {a a' : Ω} {F : Finset Ω} {h : Ω → Ω}
    (haa' : a ≤ a') (ch : PosCopy a' F h) : PosCopy a F h :=
  ⟨ch.1, fun p hp pa => ch.2.1 p hp (pa.trans_le haa'), ch.2.2⟩

theorem posCovers_mono_left {a a' b : Ω} (haa' : a ≤ a') (h : PosCovers a' b) :
    PosCovers a b := fun F =>
  let ⟨f, cf, hlt⟩ := h F; ⟨f, posCopy_mono_param haa' cf, hlt⟩

theorem posCovers_mono_right {a b b' : Ω} (hbb' : b ≤ b') (h : PosCovers a b) :
    PosCovers a b' := fun F =>
  let ⟨f, cf, hlt⟩ := h F; ⟨f, cf, fun p hp => (hlt p hp).trans_le hbb'⟩

theorem posCovers_of_covers {a b : Ω} (h : Covers a b) : PosCovers a b := fun F =>
  let ⟨f, cf, hlt⟩ := h F; ⟨f, posCopy_of_copy cf, hlt⟩

theorem le_of_posCovers {a b : Ω} (h : PosCovers a b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  obtain ⟨f, cf, hfb⟩ := h {b}
  have hfix : f b = b := cf.2.1 b (Finset.mem_singleton_self b) hlt
  have h1 : f b < b := hfb b (Finset.mem_singleton_self b)
  rw [hfix] at h1
  exact lt_irrefl b h1

theorem not_posCoreI_botI (reg : Reg Ω) : ¬ PosCoreI (botI reg) := by
  intro hc
  obtain ⟨f, -, hlt⟩ := hc {botI reg}
  exact not_lt_of_ge (botI_le reg (f (botI reg))) (hlt (botI reg) (Finset.mem_singleton_self _))

theorem exists_posCovers (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    ∃ b, PosCovers a b :=
  ⟨next a, posCovers_of_covers (next_spec reg ca).2.1⟩

/-- The least ordinal `b` such that `PosCovers a b` (when one exists; else `a`). -/
noncomputable def posNext (a : Ω) : Ω := by
  classical
  exact if h : ∃ b, PosCovers a b then wellFounded_lt.min {b | PosCovers a b} h else a

theorem posNext_spec (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    a ≤ posNext a ∧ PosCovers a (posNext a) ∧
      (∀ b, PosCovers a b → posNext a ≤ b) ∧ (Set.Iio (posNext a)).Countable := by
  classical
  have hex : ∃ b, PosCovers a b := exists_posCovers reg ca
  have hcov : PosCovers a (posNext a) := by
    simp only [posNext, dif_pos hex]
    exact wellFounded_lt.min_mem {b | PosCovers a b} hex
  have hmin : ∀ b, PosCovers a b → posNext a ≤ b := by
    intro b hb
    simp only [posNext, dif_pos hex]
    exact not_lt.mp (wellFounded_lt.not_lt_min {b | PosCovers a b} hb)
  have hle_next : posNext a ≤ next a := hmin (next a) (posCovers_of_covers (next_spec reg ca).2.1)
  have hcnt : (Set.Iio (posNext a)).Countable :=
    (next_spec reg ca).2.2.1.mono fun _ hy => hy.trans_le hle_next
  exact ⟨le_of_posCovers hcov, hcov, hmin, hcnt⟩

theorem posNext_le_next (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    posNext a ≤ next a :=
  (posNext_spec reg ca).2.2.1 (next a) (posCovers_of_covers (next_spec reg ca).2.1)

theorem posNext_mono (reg : Reg Ω) {a b : Ω} (cb : (Set.Iio b).Countable) (hab : a ≤ b) :
    posNext a ≤ posNext b := by
  have ca : (Set.Iio a).Countable := cb.mono fun _ hy => hy.trans_le hab
  exact (posNext_spec reg ca).2.2.1 (posNext b)
    (posCovers_mono_left hab (posNext_spec reg cb).2.1)

theorem posNext_eq_iff (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    posNext a = a ↔ PosCoreI a := by
  constructor
  · intro heq
    have hcov : PosCovers a (posNext a) := (posNext_spec reg ca).2.1
    rw [heq] at hcov
    exact hcov
  · intro hc
    exact le_antisymm ((posNext_spec reg ca).2.2.1 a hc) (posNext_spec reg ca).1

/-- Positive stage 1 on `I`: `S_I^+ := posNext botI`. -/
noncomputable def posStageOneI (reg : Reg Ω) : Ω := posNext (botI reg)

theorem botI_lt_posStageOneI (reg : Reg Ω) : botI reg < posStageOneI reg := by
  rcases (posNext_spec reg (Iio_botI_countable reg)).1.eq_or_lt with heq | hlt
  · exact absurd ((posNext_eq_iff reg (Iio_botI_countable reg)).mp heq.symm) (not_posCoreI_botI reg)
  · exact hlt

theorem posStageOneI_le_stageOneI (reg : Reg Ω) : posStageOneI reg ≤ stageOneI reg :=
  posNext_le_next reg (Iio_botI_countable reg)

theorem posNext_le_leastPosCoreI (reg : Reg Ω) {a : Ω} (ha : a ≤ leastPosCoreI reg) :
    posNext a ≤ leastPosCoreI reg := by
  have ca : (Set.Iio a).Countable :=
    (Iio_leastPosCoreI_countable reg).mono fun _ hy => hy.trans_le ha
  exact (posNext_spec reg ca).2.2.1 (leastPosCoreI reg)
    (posCovers_mono_left ha (leastPosCoreI_posCoreI reg))

theorem posStageOneI_le_leastPosCoreI (reg : Reg Ω) : posStageOneI reg ≤ leastPosCoreI reg :=
  posNext_le_leastPosCoreI reg (botI_le reg _)

theorem iterPosNext_countable (reg : Reg Ω) (n : ℕ) :
    (Set.Iio (posNext^[n] (botI reg))).Countable := by
  induction n with
  | zero => exact Iio_botI_countable reg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (posNext_spec reg ih).2.2.2

theorem iterPosNext_le_leastPosCoreI (reg : Reg Ω) (n : ℕ) :
    posNext^[n] (botI reg) ≤ leastPosCoreI reg := by
  induction n with
  | zero => exact botI_le reg _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact posNext_le_leastPosCoreI reg ih

/-- If `c ⋖ b` in a `Reg` well-order and `PosCovers a b`, then `PosCovers a c`. -/
theorem posCovers_of_covBy (reg : Reg Ω) {a b c : Ω} (hcb : c ⋖ b) (hcov : PosCovers a b) :
    PosCovers a c := by
  classical
  intro F
  obtain ⟨u, hu⟩ := reg (F : Set Ω) F.countable_toSet
  obtain ⟨h, ch, hlt⟩ := hcov (insert u F)
  refine ⟨h, posCopy_mono_subset ch (Finset.subset_insert u F), fun p hp => ?_⟩
  have hpu : p < u := hu p hp
  have hhp_lt_hu : h p < h u :=
    ch.1 p (Finset.mem_insert_of_mem hp) u (Finset.mem_insert_self u F) hpu
  have hhu_le_c : h u ≤ c := hcb.le_of_lt (hlt u (Finset.mem_insert_self u F))
  exact hhp_lt_hu.trans_le hhu_le_c

theorem posNext_not_covBy (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) {c : Ω} :
    ¬ c ⋖ posNext a := by
  intro hcb
  have hcov : PosCovers a c := posCovers_of_covBy reg hcb (posNext_spec reg ca).2.1
  exact not_lt_of_ge ((posNext_spec reg ca).2.2.1 c hcov) hcb.lt

theorem posCoreI_not_covBy (reg : Reg Ω) {c d : Ω} (hc : PosCoreI c) : ¬ d ⋖ c := by
  intro hdc
  have hcov : PosCovers c d := posCovers_of_covBy reg hdc hc
  exact not_lt_of_ge (le_of_posCovers hcov) hdc.lt

/-- `t` is the least strict upper bound of a positive copy `PosCopy a F h` of `F` fixing `< a`. -/
def LeastTopPosParam (a : Ω) (F : Finset Ω) (t : Ω) : Prop :=
  (∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p < t) ∧
    ∀ b, (∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p < b) → t ≤ b

theorem exists_leastTopPosParam (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (F : Finset Ω) : ∃ t, LeastTopPosParam a F t := by
  classical
  let S : Set Ω := {b | ∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p < b}
  have hex : S.Nonempty := ⟨posNext a, (posNext_spec reg ca).2.1 F⟩
  refine ⟨wellFounded_lt.min S hex, wellFounded_lt.min_mem S hex,
    fun b hb => not_lt.mp (wellFounded_lt.not_lt_min S hb)⟩

theorem Iio_posNext_eq_leastTopPosParam (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (y : Ω) : y < posNext a ↔ ∃ F t, LeastTopPosParam a F t ∧ y < t := by
  constructor
  · intro hy
    have hnot : ¬ PosCovers a y := fun hcov =>
      not_lt_of_ge ((posNext_spec reg ca).2.2.1 y hcov) hy
    unfold PosCovers at hnot
    push Not at hnot
    obtain ⟨F, hF⟩ := hnot
    obtain ⟨t, ht⟩ := exists_leastTopPosParam reg ca F
    refine ⟨F, t, ht, ?_⟩
    by_contra hty
    push Not at hty
    obtain ⟨h, ch, hlt⟩ := ht.1
    obtain ⟨p, hp, hpy⟩ := hF h ch
    exact not_lt_of_ge (le_trans hty hpy) (hlt p hp)
  · rintro ⟨F, t, ht, hyt⟩
    have htle : t ≤ posNext a := ht.2 (posNext a) ((posNext_spec reg ca).2.1 F)
    exact hyt.trans_le htle

/-- **Unconditional positive serial reflection at every stage `posNext a`:**
for every `p < posNext a` and every finite `F ⊆ Ici (posNext a)`, there is a positive copy
`PosCopy a F h` strictly inside `(p, posNext a)`. -/
theorem pos_serial_reflection_posNext (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    {p : Ω} (hp : p < posNext a) (F : Finset Ω) (hF : ∀ q ∈ F, posNext a ≤ q) :
    ∃ h, PosCopy a F h ∧ ∀ q ∈ F, p < h q ∧ h q < posNext a := by
  classical
  have hnot_cov : ¬ p ⋖ posNext a := posNext_not_covBy reg ca
  have hex_mid : ∃ p', p < p' ∧ p' < posNext a := by
    by_contra h
    push Not at h
    exact hnot_cov ⟨hp, fun c hpc => not_lt.mpr (h c hpc)⟩
  obtain ⟨p', hpp', hp'S⟩ := hex_mid
  have hnot_p' : ¬ PosCovers a p' := fun hcov =>
    not_lt_of_ge ((posNext_spec reg ca).2.2.1 p' hcov) hp'S
  unfold PosCovers at hnot_p'
  push Not at hnot_p'
  obtain ⟨G, hG⟩ := hnot_p'
  obtain ⟨g, cg, hglt⟩ := (posNext_spec reg ca).2.1 G
  let G' : Finset Ω := G.image g
  have hG'_lt : ∀ x ∈ G', x < posNext a := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hglt y hy
  obtain ⟨h, ch, hhlt⟩ := (posNext_spec reg ca).2.1 (G' ∪ F)
  have hex_hi : ∃ x ∈ G', p' ≤ h x := by
    by_contra hall
    push Not at hall
    have hcomp : PosCopy a G (h ∘ g) :=
      posCopy_comp le_rfl cg (fun y hy => Finset.mem_union_left F (Finset.mem_image_of_mem g hy)) ch
    obtain ⟨y, hy, hge⟩ := hG (h ∘ g) hcomp
    exact not_lt_of_ge hge (hall (g y) (Finset.mem_image_of_mem g hy))
  obtain ⟨x, hxG', hpx⟩ := hex_hi
  refine ⟨h, posCopy_mono_subset ch Finset.subset_union_right, fun q hq => ?_⟩
  have hxq : x < q := (hG'_lt x hxG').trans_le (hF q hq)
  have hhxq : h x < h q :=
    ch.1 x (Finset.mem_union_left F hxG') q (Finset.mem_union_right G' hq) hxq
  exact ⟨hpp'.trans_le (hpx.trans hhxq.le), hhlt q (Finset.mem_union_right G' hq)⟩

end PosCovering

/-! ### 2. One-sided `NoCrossingW` collapse for `PosCoreI` and pivot-below/tail-crossing dichotomy -/

section PosNoCrossingCollapse

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **One-Sided `NoCrossingW` Collapse for `PosCoreI`:**
In ANY `Reg` well-order `Ω` and at ANY `a` with `(Set.Iio a).Countable`, `NoCrossingW (posNext a)`
ALONE implies `PosCoreI (posNext a)` (no cofinal-below `NoCrossingBelow` hypothesis needed). -/
theorem posCoreI_posNext_of_noCrossingW (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hnc : NoCrossingW (posNext a)) : PosCoreI (posNext a) := by
  classical
  let S := posNext a
  intro F
  let Flow := F.filter (· < S)
  let Fhigh := F.filter (S ≤ ·)
  rcases Fhigh.eq_empty_or_nonempty with hhigh_empty | hhigh_ne
  · refine ⟨id, posCopy_id S F, fun p hp => ?_⟩
    by_contra hge
    push Not at hge
    have hmem : p ∈ Fhigh := Finset.mem_filter.mpr ⟨hp, hge⟩
    rw [hhigh_empty] at hmem
    exact absurd hmem (Finset.notMem_empty p)
  rcases Flow.eq_empty_or_nonempty with hlow_empty | hlow_ne
  · obtain ⟨h, ch, hhlt⟩ := (posNext_spec reg ca).2.1 F
    refine ⟨h, ⟨ch.1, fun p hp hpS => ?_, ch.2.2⟩, hhlt⟩
    have hmem : p ∈ Flow := Finset.mem_filter.mpr ⟨hp, hpS⟩
    rw [hlow_empty] at hmem
    exact absurd hmem (Finset.notMem_empty p)
  let m := Flow.max' hlow_ne
  have hm_lt : m < S := (Finset.mem_filter.mp (Finset.max'_mem Flow hlow_ne)).2
  obtain ⟨h_hi, ch_hi, hbounds⟩ :=
    pos_serial_reflection_posNext reg ca hm_lt Fhigh
      (fun q hq => (Finset.mem_filter.mp hq).2)
  let h : Ω → Ω := fun x => if x < S then x else h_hi x
  have hh_mono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
    intro p hp q hq pq
    by_cases hpS : p < S <;> by_cases hqS : q < S
    · simp only [h, if_pos hpS, if_pos hqS]; exact pq
    · simp only [h, if_pos hpS, if_neg hqS]
      have hpm : p ≤ m := Finset.le_max' Flow p (Finset.mem_filter.mpr ⟨hp, hpS⟩)
      have hqhi : q ∈ Fhigh := Finset.mem_filter.mpr ⟨hq, not_lt.mp hqS⟩
      exact hpm.trans_lt (hbounds q hqhi).1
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
  refine ⟨h, ⟨hh_mono, hh_fix, fun ys l hysF hf => ?_⟩, hh_lt⟩
  by_cases hall_low : ∀ y ∈ ys, y < S
  · have hmap : ys.map h = ys := by
      have h1 : ys.map h = ys.map id :=
        List.map_congr_left fun y hy => if_pos (hall_low y hy)
      simpa using h1
    rwa [hmap]
  by_cases hall_high : ∀ y ∈ ys, S ≤ y
  · have hmap : ys.map h = ys.map h_hi :=
      List.map_congr_left fun y hy => if_neg (not_lt.mpr (hall_high y hy))
    have hsub : ∀ y ∈ ys, y ∈ Fhigh := fun y hy =>
      Finset.mem_filter.mpr ⟨hysF y hy, hall_high y hy⟩
    rw [hmap]
    exact ch_hi.2.2 ys l hsub hf
  push Not at hall_low hall_high
  obtain ⟨y₂, hy₂, hSy₂⟩ := hall_low
  obtain ⟨y₁, hy₁, hy₁S⟩ := hall_high
  by_cases hlen : l + 2 ≤ ys.length
  · exact absurd hf (not_fact_crossing_of_noCrossingW hnc hlen hy₁ hy₁S hy₂ hSy₂)
  · push Not at hlen
    have hlen_map : (ys.map h).length < l + 2 := by simpa using hlen
    rw [fact_iff_shape_of_len_lt hlen_map]
    exact (shape_map_iff_of_strictMonoOn hh_mono hysF).mp ((fact_iff_shape_of_len_lt hlen).mp hf)

theorem posStageOneI_eq_leastPosCoreI_of_noCrossingW (reg : Reg Ω)
    (hnc : NoCrossingW (posStageOneI reg)) :
    posStageOneI reg = leastPosCoreI reg :=
  le_antisymm (posStageOneI_le_leastPosCoreI reg)
    (leastPosCoreI_le reg (posCoreI_posNext_of_noCrossingW reg (Iio_botI_countable reg) hnc))

theorem iterPosNext_succ_eq_leastPosCoreI_of_noCrossingW (reg : Reg Ω) (n : ℕ)
    (hnc : NoCrossingW (posNext^[n + 1] (botI reg))) :
    posNext^[n + 1] (botI reg) = leastPosCoreI reg := by
  rw [Function.iterate_succ_apply'] at hnc ⊢
  exact le_antisymm
    (posNext_le_leastPosCoreI reg (iterPosNext_le_leastPosCoreI reg n))
    (leastPosCoreI_le reg (posCoreI_posNext_of_noCrossingW reg (iterPosNext_countable reg n) hnc))

/-- **Unconditional `Refl`-Pivot Barrier at `posNext a`:**
every nontrivial `Fact zs l` with `a ≤ zs[0] < posNext a` has its `l`-th pivot `zs[l] < posNext a`. -/
theorem fact_pivot_lt_posNext (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (ha_le : a ≤ zs[0]'(by omega)) (hhead_lt : zs[0]'(by omega) < posNext a) :
    zs[l]'(by omega) < posNext a := by
  classical
  by_contra hge
  push Not at hge
  have hcov : PosCovers a (zs[0]'(by omega)) := by
    intro F
    obtain ⟨g, cg, hglt⟩ := (posNext_spec reg ca).2.1 F
    let G : Finset Ω := F.image g
    have hGb : ∀ y ∈ G, y < zs[l]'(by omega) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (hglt p hp).trans_le hge
    obtain ⟨h, ch, hhlt⟩ := posCopy_Iio_of_fact hf hlen G hGb
    have hcomp : PosCopy a F (h ∘ g) := by
      refine ⟨fun p hp q hq pq =>
          ch.1 (g p) (Finset.mem_image_of_mem g hp) (g q) (Finset.mem_image_of_mem g hq)
            (cg.1 p hp q hq pq),
        fun p hp hpa => ?_, fun ys m hys hfy => ?_⟩
      · have hgp : g p = p := cg.2.1 p hp hpa
        simp only [Function.comp_apply, hgp]
        exact ch.2.1 p (hgp ▸ Finset.mem_image_of_mem g hp) (hpa.trans_le ha_le)
      · have hf1 : Fct (ys.map g) m := cg.2.2 ys m hys hfy
        have hsub1 : ∀ z ∈ ys.map g, z ∈ G := by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact Finset.mem_image_of_mem g (hys y hy)
        simpa [List.map_map] using ch.2.2 (ys.map g) m hsub1 hf1
    refine ⟨h ∘ g, hcomp, fun p hp => hhlt (g p) (Finset.mem_image_of_mem g hp)⟩
  exact not_lt_of_ge ((posNext_spec reg ca).2.2.1 _ hcov) hhead_lt

theorem fact_pivot_lt_posStageOneI (reg : Reg Ω)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (hhead_lt : zs[0]'(by omega) < posStageOneI reg) :
    zs[l]'(by omega) < posStageOneI reg :=
  fact_pivot_lt_posNext reg (Iio_botI_countable reg) hf hlen (botI_le reg _) hhead_lt

/-- **Sharp Pivot-Below / Tail-Crossing Dichotomy at `S_I^+ < C_I^+`:**
if `S_I^+ < C_I^+`, there is a nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) whose head AND `l`-th
pivot BOTH lie strictly below `S_I^+`, while its top element `zs.getLast` is `≥ S_I^+`. -/
theorem exists_pivot_below_tail_crossing_of_posStageOneI_lt_leastPosCoreI (reg : Reg Ω)
    (hlt : posStageOneI reg < leastPosCoreI reg) :
    ∃ (zs : List Ω) (l : ℕ) (hlen : l + 2 ≤ zs.length) (hne : zs ≠ []),
      Fct zs l ∧
      zs[0]'(by omega) < zs[l]'(by omega) ∧
      zs[l]'(by omega) < posStageOneI reg ∧
      posStageOneI reg ≤ zs.getLast hne := by
  have hnot_nc : ¬ NoCrossingW (posStageOneI reg) := fun hnc =>
    ne_of_lt hlt (posStageOneI_eq_leastPosCoreI_of_noCrossingW reg hnc)
  unfold NoCrossingW at hnot_nc
  push Not at hnot_nc
  obtain ⟨zs, l, hf, hlen, ⟨y₂, hy₂, hSy₂⟩, ⟨y₁, hy₁, hy₁S⟩⟩ := hnot_nc
  have hne : zs ≠ [] := by intro h; simp [h] at hlen
  have hsh := fact_shape hf
  have h0_lt : 0 < zs.length := by omega
  have hl_lt : l < zs.length := by omega
  have hz0_le_y₁ : zs[0]'h0_lt ≤ y₁ := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy₁
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsh.1 0 i h0_lt hi hipos).le
  have hhead_lt : zs[0]'h0_lt < posStageOneI reg := hz0_le_y₁.trans_lt hy₁S
  have hy₂_le_last : y₂ ≤ zs.getLast hne := by
    rw [List.getLast_eq_getElem hne]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy₂
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlti
    · simp [heq]
    · exact (List.pairwise_iff_getElem.mp hsh.1 i (zs.length - 1) hi (by omega) hlti).le
  exact ⟨zs, l, hlen, hne, hf,
    List.pairwise_iff_getElem.mp hsh.1 0 l h0_lt hl_lt hsh.2.1,
    fact_pivot_lt_posStageOneI reg hf hlen hhead_lt,
    hSy₂.trans hy₂_le_last⟩

end PosNoCrossingCollapse

/-! ### 3. Limit continuity of `PosCovers` and Least Failing Positive Successor-Threshold Theorem -/

section PosLimitContinuity

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `PosCovers` is continuous at limit parameters: if `a` has no immediate predecessor and is not
minimal, and `PosCovers p b` holds for all `p < a`, then `PosCovers a b`. -/
theorem posCovers_of_forall_lt_posCovers {a b : Ω}
    (hex : ∃ p, p < a) (hlim : ∀ d, ¬ d ⋖ a)
    (hcov : ∀ p < a, PosCovers p b) : PosCovers a b := by
  classical
  intro F
  let Flow := F.filter (· < a)
  rcases Flow.eq_empty_or_nonempty with hempty | hne
  · obtain ⟨p, hpa⟩ := hex
    obtain ⟨h, ch, hlt⟩ := hcov p hpa F
    refine ⟨h, ⟨ch.1, fun x hx hxa => ?_, ch.2.2⟩, hlt⟩
    have hmem : x ∈ Flow := Finset.mem_filter.mpr ⟨hx, hxa⟩
    rw [hempty] at hmem
    exact absurd hmem (Finset.notMem_empty x)
  · let m := Flow.max' hne
    have hm_lt : m < a := (Finset.mem_filter.mp (Finset.max'_mem Flow hne)).2
    have hnot_cov := hlim m
    have hex_mid : ∃ p, m < p ∧ p < a := by
      by_contra h
      push Not at h
      exact hnot_cov ⟨hm_lt, fun c hmc => not_lt.mpr (h c hmc)⟩
    obtain ⟨p, hmp, hpa⟩ := hex_mid
    obtain ⟨h, ch, hlt⟩ := hcov p hpa F
    refine ⟨h, ⟨ch.1, fun x hx hxa => ?_, ch.2.2⟩, hlt⟩
    have hxm : x ≤ m := Finset.le_max' Flow x (Finset.mem_filter.mpr ⟨hx, hxa⟩)
    exact ch.2.1 x hx (hxm.trans_lt hmp)

theorem posStageOneI_eq_leastPosCoreI_iff_forall_posCovers (reg : Reg Ω) :
    posStageOneI reg = leastPosCoreI reg ↔ ∀ p < posStageOneI reg, PosCovers p (posStageOneI reg) := by
  constructor
  · intro heq p hp
    have hc : PosCoreI (posStageOneI reg) := heq ▸ leastPosCoreI_posCoreI reg
    exact posCovers_mono_left hp.le hc
  · intro hall
    have hc : PosCoreI (posStageOneI reg) :=
      posCovers_of_forall_lt_posCovers ⟨botI reg, botI_lt_posStageOneI reg⟩
        (fun d => posNext_not_covBy reg (Iio_botI_countable reg)) hall
    exact le_antisymm (posStageOneI_le_leastPosCoreI reg) (leastPosCoreI_le reg hc)

theorem posStageOneI_eq_leastPosCoreI_iff_forall_posNext_eq (reg : Reg Ω) :
    posStageOneI reg = leastPosCoreI reg ↔ ∀ p < posStageOneI reg, posNext p = posStageOneI reg := by
  rw [posStageOneI_eq_leastPosCoreI_iff_forall_posCovers reg]
  constructor
  · intro hall p hp
    have cp : (Set.Iio p).Countable :=
      (posNext_spec reg (Iio_botI_countable reg)).2.2.2.mono fun _ hy => hy.trans hp
    exact le_antisymm
      ((posNext_spec reg cp).2.2.1 (posStageOneI reg) (hall p hp))
      (posNext_mono reg cp (botI_le reg p))
  · intro hall p hp
    have cp : (Set.Iio p).Countable :=
      (posNext_spec reg (Iio_botI_countable reg)).2.2.2.mono fun _ hy => hy.trans hp
    rw [← hall p hp]
    exact (posNext_spec reg cp).2.1

/-- **Least Failing Positive Successor-Threshold Theorem (general `Reg` well-order):**
if `S_I^+ < C_I^+`, the least parameter `p < S_I^+` with `¬ PosCovers p S_I^+` has an immediate
predecessor `q ⋖ p`, with `posNext q = S_I^+ < posNext p ≤ posNext S_I^+`. -/
theorem exists_least_failing_pos_param_covBy_of_posStageOneI_lt_leastPosCoreI (reg : Reg Ω)
    (hlt : posStageOneI reg < leastPosCoreI reg) :
    ∃ q p : Ω, q ⋖ p ∧ p < posStageOneI reg ∧
      (∀ r < p, PosCovers r (posStageOneI reg)) ∧
      ¬ PosCovers p (posStageOneI reg) ∧
      posNext q = posStageOneI reg ∧
      posStageOneI reg < posNext p ∧
      posNext p ≤ posNext (posStageOneI reg) := by
  classical
  have hnot_all : ¬ ∀ p < posStageOneI reg, PosCovers p (posStageOneI reg) := by
    intro hall
    exact ne_of_lt hlt ((posStageOneI_eq_leastPosCoreI_iff_forall_posCovers reg).mpr hall)
  push Not at hnot_all
  let Bad : Set Ω := {p | p < posStageOneI reg ∧ ¬ PosCovers p (posStageOneI reg)}
  have hBad_ne : Bad.Nonempty := hnot_all
  let p := wellFounded_lt.min Bad hBad_ne
  have hp_mem : p ∈ Bad := wellFounded_lt.min_mem Bad hBad_ne
  have hp_lt : p < posStageOneI reg := hp_mem.1
  have hp_not : ¬ PosCovers p (posStageOneI reg) := hp_mem.2
  have hp_min : ∀ r < p, PosCovers r (posStageOneI reg) := by
    intro r hr
    by_contra hnr
    exact wellFounded_lt.not_lt_min Bad (⟨hr.trans hp_lt, hnr⟩ : r ∈ Bad) hr
  have hp_gt_bot : botI reg < p := by
    rcases (botI_le reg p).eq_or_lt with heq | hgt
    · exact absurd (heq ▸ (posNext_spec reg (Iio_botI_countable reg)).2.1) hp_not
    · exact hgt
  have hex_cov : ∃ q, q ⋖ p := by
    by_contra hlim
    push Not at hlim
    exact hp_not (posCovers_of_forall_lt_posCovers ⟨botI reg, hp_gt_bot⟩ hlim hp_min)
  obtain ⟨q, hqp⟩ := hex_cov
  have hcnt_S : (Set.Iio (posStageOneI reg)).Countable :=
    (posNext_spec reg (Iio_botI_countable reg)).2.2.2
  have hcnt_p : (Set.Iio p).Countable := hcnt_S.mono fun _ hy => hy.trans hp_lt
  have hcnt_q : (Set.Iio q).Countable := hcnt_p.mono fun _ hy => hy.trans hqp.lt
  have hnext_q : posNext q = posStageOneI reg :=
    le_antisymm
      ((posNext_spec reg hcnt_q).2.2.1 (posStageOneI reg) (hp_min q hqp.lt))
      (posNext_mono reg hcnt_q (botI_le reg q))
  have hS_lt_nextp : posStageOneI reg < posNext p := by
    rcases (posNext_mono reg hcnt_p (botI_le reg p)).eq_or_lt with heq | hgt
    · have hcov : PosCovers p (posNext p) := (posNext_spec reg hcnt_p).2.1
      rw [← heq] at hcov
      exact absurd hcov hp_not
    · exact hgt
  have hnextp_le : posNext p ≤ posNext (posStageOneI reg) :=
    posNext_mono reg hcnt_S hp_lt.le
  exact ⟨q, p, hqp, hp_lt, hp_min, hp_not, hnext_q, hS_lt_nextp, hnextp_le⟩

theorem failing_pos_witness_mem_threshold_and_high (reg : Reg Ω)
    {q p : Ω} (hqp : q ⋖ p) (hq_cov : PosCovers q (posStageOneI reg))
    {F : Finset Ω} (hF : ∀ h, PosCopy p F h → ∃ x ∈ F, posStageOneI reg ≤ h x) :
    q ∈ F ∧ ∃ r ∈ F, posStageOneI reg ≤ r := by
  constructor
  · by_contra hq_not
    obtain ⟨h, ch, hlt⟩ := hq_cov F
    have chp : PosCopy p F h := by
      refine ⟨ch.1, fun x hx hxp => ?_, ch.2.2⟩
      have hxq : x ≤ q := hqp.le_of_lt hxp
      rcases hxq.eq_or_lt with rfl | hltq
      · exact absurd hx hq_not
      · exact ch.2.1 x hx hltq
    obtain ⟨x, hx, hge⟩ := hF h chp
    exact not_lt_of_ge hge (hlt x hx)
  · by_contra hno_high
    push Not at hno_high
    obtain ⟨x, hx, hge⟩ := hF id (posCopy_id p F)
    exact not_lt_of_ge hge (hno_high x hx)

end PosLimitContinuity

/-! ### 4. Unconditional Non-Suitable `Fact` Truncation to `PosCovers` / `PosCoreI`
and Triple Reflection -/

section NonSuitableTruncation

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Core helper: `Refl` relative to `BelowR Fact c` transfers down to `BelowR Fact b` whenever
`xs ≠ []`, `PosCovers a b`, all elements of `xs` are `< a`, and `b ≤ c`. -/
theorem refl_truncate_of_posCovers_ne {a b c : Ω} {xs : List Ω} {l : ℕ}
    (hne : xs ≠ []) (hcov : PosCovers a b) (hbc : b ≤ c) (hxs_lt : ∀ x ∈ xs, x < a)
    (hrefl : Refl (BelowR Fct c) xs c l) :
    Refl (BelowR Fct b) xs b l := by
  classical
  have hab : a ≤ b := le_of_posCovers hcov
  intro F hFb
  let F' : Finset Ω := F ∪ xs.toFinset
  have hF'_lt_c : ∀ x ∈ F', x < c := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxF | hxxs
    · exact (hFb x hxF).trans_le hbc
    · exact ((hxs_lt x (List.mem_toFinset.mp hxxs)).trans_le hab).trans_le hbc
  obtain ⟨h₁, h₁mono, h₁fix, h₁pin, h₁keep⟩ := hrefl F' hF'_lt_c
  let G : Finset Ω := F'.image h₁
  obtain ⟨h₂, ch₂, h₂lt⟩ := hcov G
  refine ⟨h₂ ∘ h₁, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq pq
    exact ch₂.1 (h₁ p) (Finset.mem_image_of_mem h₁ (Finset.mem_union_left _ hp))
      (h₁ q) (Finset.mem_image_of_mem h₁ (Finset.mem_union_left _ hq))
      (h₁mono p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq) pq)
  · intro x hx hxlt
    have hx1 : h₁ x = x := h₁fix x (Finset.mem_union_left _ hx) hxlt
    simp only [Function.comp_apply, hx1]
    rcases xs with _ | ⟨x0, xs'⟩
    · exact absurd rfl hne
    · have hx_lt_a : x < a := (hxlt x0 List.mem_cons_self).trans (hxs_lt x0 List.mem_cons_self)
      exact ch₂.2.1 x (hx1 ▸ Finset.mem_image_of_mem h₁ (Finset.mem_union_left _ hx)) hx_lt_a
  · intro i p q hp hq hqF
    have hq1 : h₁ q = p := h₁pin i p q hp hq (Finset.mem_union_left _ hqF)
    have hp_mem : p ∈ xs := List.mem_of_getElem? hp
    have hp_lt_a : p < a := hxs_lt p hp_mem
    simp only [Function.comp_apply, hq1]
    exact ch₂.2.1 p (hq1 ▸ Finset.mem_image_of_mem h₁ (Finset.mem_union_left _ hqF)) hp_lt_a
  · intro ys m hlow hysF
    have hlow_c : BelowR Fct c ys m :=
      ⟨hlow.1, fun d hd => (hlow.2 d hd).trans_le hbc⟩
    have hysF' : ∀ y ∈ ys, y ∈ F' := fun y hy => Finset.mem_union_left _ (hysF y hy)
    have h1_fact : Fct (ys.map h₁) m := (h₁keep ys m hlow_c hysF').1
    have hsubG : ∀ z ∈ ys.map h₁, z ∈ G := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact Finset.mem_image_of_mem h₁ (hysF' y hy)
    have h2_fact : Fct ((ys.map h₁).map h₂) m := ch₂.2.2 (ys.map h₁) m hsubG h1_fact
    rw [List.map_map] at h2_fact
    refine ⟨h2_fact, fun d hd => ?_⟩
    have hd_mem : d ∈ ys.map (h₂ ∘ h₁) := List.mem_of_getLast? hd
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd_mem
    exact h₂lt (h₁ y) (Finset.mem_image_of_mem h₁ (hysF' y hy))

/-- **Unconditional Non-Suitable `Fact` Truncation to `PosCovers a b`:**
for any non-suitable `Fact zs l` whose elements before the top lie `< a` and whose top is `≥ b`,
replacing the top by `b` yields a `Fact (zs.dropLast ++ [b]) l`. -/
theorem fact_truncate_of_posCovers {a b : Ω} (hcov : PosCovers a b)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hns : ¬ Suitable zs l)
    (hlt_drop : ∀ x ∈ zs.dropLast, x < a)
    (hne : zs ≠ []) (hge_last : b ≤ zs.getLast hne) :
    Fct (zs.dropLast ++ [b]) l := by
  have hab : a ≤ b := le_of_posCovers hcov
  have hsh := fact_shape hf
  let c := zs.getLast hne
  have hc : zs.getLast? = some c := List.getLast?_eq_some_getLast hne
  have hbasic := (fact_unfold hc hf).1
  let zs' := zs.dropLast ++ [b]
  have hlast' : zs'.getLast? = some b := by simp [zs']
  have hdrop' : zs'.dropLast = zs.dropLast := by simp [zs']
  have hlen' : zs'.length = zs.length := by
    simp only [zs', List.length_append, List.length_dropLast, List.length_singleton]
    have hpos : 0 < zs.length := List.length_pos_iff.mpr hne
    omega
  have hdrop_ne : zs.dropLast ≠ [] := by
    intro hemp
    have hlen1 : zs.length ≤ 1 := by
      have := congrArg List.length hemp
      simp at this
      omega
    have := hsh.2.1
    have := hsh.2.2
    omega
  have hpw_drop : zs.dropLast.Pairwise (· < ·) :=
    hsh.1.sublist (List.dropLast_sublist zs)
  have hsh' : Shape zs' l := by
    refine ⟨?_, hsh.2.1, hlen' ▸ hsh.2.2⟩
    rw [List.pairwise_append]
    refine ⟨hpw_drop, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]
    exact (hlt_drop x hx).trans_le hab
  have hrefl' : Refl (BelowR Fct b) zs'.dropLast b l := by
    rw [hdrop']
    exact refl_truncate_of_posCovers_ne hdrop_ne hcov hge_last hlt_drop hbasic.2.1
  have hptr' : l = 3 → zs'.length = 6 →
      Shape (zs'.drop 3) 1 ∧ Refl (BelowR Fct b) (zs'.drop 3).dropLast b 1 := by
    intro hl3 hlen6
    have hlen6_orig : zs.length = 6 := hlen' ▸ hlen6
    have hptr := hbasic.2.2 hl3 hlen6_orig
    have hdrop_comm : ∀ (w : List Ω) (n : ℕ), (w.drop n).dropLast = w.dropLast.drop n := by
      intro w n
      simp only [List.dropLast_eq_take, List.drop_take, List.length_drop]
      congr 1
      omega
    have hdrop3_eq : (zs'.drop 3).dropLast = (zs.drop 3).dropLast := by
      rw [hdrop_comm zs' 3, hdrop_comm zs 3, hdrop']
    have hzs'_drop3 : zs'.drop 3 = (zs.drop 3).dropLast ++ [b] := by
      have hlen_drop : zs.dropLast.length = 5 := by simp [hlen6_orig]
      rw [show zs'.drop 3 = zs.dropLast.drop 3 ++ [b] by
        simp [zs', List.drop_append_of_le_length (by omega : 3 ≤ zs.dropLast.length)]]
      rw [hdrop_comm zs 3]
    have hdrop3_ne : (zs.drop 3).dropLast ≠ [] := by
      intro hemp
      have := congrArg List.length hemp
      simp [hlen6_orig] at this
    have hdrop3_lt : ∀ x ∈ (zs.drop 3).dropLast, x < a := by
      intro x hx
      rw [hdrop_comm zs 3] at hx
      exact hlt_drop x (List.mem_of_mem_drop hx)
    refine ⟨?_, ?_⟩
    · rw [hzs'_drop3]
      refine ⟨?_, Nat.zero_lt_one, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hptr.1.1.sublist (List.dropLast_sublist _), List.pairwise_singleton _ _,
          fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        exact (hdrop3_lt x hx).trans_le hab
      · simp [hlen6_orig]
    · rw [hdrop3_eq]
      exact refl_truncate_of_posCovers_ne hdrop3_ne hcov hge_last hdrop3_lt hptr.2
  have hns' : ¬ Suitable zs' l := by
    unfold Suitable at hns ⊢
    rwa [hlen']
  exact fact_of_basic hlast' ⟨hsh', hrefl', hptr'⟩ hns'

/-- **Unconditional Non-Suitable `Fact` Truncation to any `PosCoreI C`** (including `C_I^+` and `C_I`). -/
theorem fact_truncate_to_posCoreI {C : Ω} (hC : PosCoreI C)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hns : ¬ Suitable zs l)
    (hlt_drop : ∀ x ∈ zs.dropLast, x < C)
    (hne : zs ≠ []) (hge_last : C ≤ zs.getLast hne) :
    Fct (zs.dropLast ++ [C]) l :=
  fact_truncate_of_posCovers hC hf hns hlt_drop hne hge_last

/-- **Unconditional `l = 1` Triple Truncation to any `PosCoreI C`:**
if `PosCoreI C`, `a < b < C ≤ c`, and `Fact [a, b, c] 1`, then `Fact [a, b, C] 1`. -/
theorem fact_triple_truncate_to_posCoreI {C a b c : Ω} (hC : PosCoreI C)
    (hab : a < b) (hbC : b < C) (hCc : C ≤ c) (hf : Fct [a, b, c] 1) :
    Fct [a, b, C] 1 := by
  have hns : ¬ Suitable [a, b, c] 1 := by simp [Suitable]
  have hlt : ∀ x ∈ ([a, b, c] : List Ω).dropLast, x < C := by
    intro x hx
    simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hab.trans hbC
    · exact hbC
  have h := fact_truncate_to_posCoreI hC hf hns hlt (by simp) (by simpa using hCc)
  simpa using h

/-- **Unconditional Triple Reflection into `PosCoreI`:**
if `PosCoreI C`, `a < C`, and `Fact [a, C, c] 1`, then `PosCoreI a`. -/
theorem posCoreI_of_fact_triple_to_posCoreI {C a c : Ω} (hC : PosCoreI C)
    (haC : a < C) (hf : Fct [a, C, c] 1) : PosCoreI a := by
  by_contra hnot
  have hpiv := fact_pivot_lt_posCoreI hC hf (by simp) (by simpa using haC) (by simpa using hnot)
  simp at hpiv

theorem posCoreI_stageOneI_of_fact_triple_to_leastCoreI (reg : Reg Ω) {c : Ω}
    (hlt : stageOneI reg < leastCoreI reg)
    (hf : Fct [stageOneI reg, leastCoreI reg, c] 1) :
    PosCoreI (stageOneI reg) ∧ leastPosCoreI reg ≤ stageOneI reg := by
  have hpos : PosCoreI (stageOneI reg) :=
    posCoreI_of_fact_triple_to_posCoreI
      (posCoreI_of_coreI (leastCoreI_spec reg).2.2.1) hlt hf
  exact ⟨hpos, leastPosCoreI_le reg hpos⟩

theorem posStageOneI_eq_leastPosCoreI_of_fact_triple (reg : Reg Ω) {c : Ω}
    (hf : Fct [posStageOneI reg, leastPosCoreI reg, c] 1) :
    posStageOneI reg = leastPosCoreI reg := by
  rcases (posStageOneI_le_leastPosCoreI reg).eq_or_lt with heq | hlt
  · exact heq
  · exact le_antisymm (posStageOneI_le_leastPosCoreI reg)
      (leastPosCoreI_le reg
        (posCoreI_of_fact_triple_to_posCoreI (leastPosCoreI_posCoreI reg) hlt hf))

end NonSuitableTruncation

/-! ### 5. `PosCoreI` limit-point status and `Ordinal.cof C_I^+ = ℵ₀` on `Ordinal.{0}` -/

section OrdinalPosLimits

theorem posCoreI_isSuccLimit_ordinal {c : Ordinal.{0}} (hc : PosCoreI c) :
    Order.IsSuccLimit c := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_iff.mpr ⟨0, ?_⟩, fun _ hxc => posCoreI_not_covBy reg_ordinal.{0} hc hxc⟩
  rcases (zero_le (a := c)).eq_or_lt with rfl | hpos
  · exact absurd hc (botI_ordinal.{0} ▸ not_posCoreI_botI reg_ordinal.{0})
  · exact hpos

theorem posStageOneI_isSuccLimit_ordinal :
    Order.IsSuccLimit (posStageOneI reg_ordinal.{0}) := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_iff.mpr ⟨0, ?_⟩,
    fun _ hxc => posNext_not_covBy reg_ordinal.{0} (Iio_botI_countable reg_ordinal.{0}) hxc⟩
  simpa [botI_ordinal.{0}] using botI_lt_posStageOneI reg_ordinal.{0}

/-- On `Ordinal.{0}`, the least positive core point `C_I^+` has cofinality `ℵ₀`. -/
theorem leastPosCoreI_cof_eq_aleph0 :
    Ordinal.cof (leastPosCoreI reg_ordinal.{0}) = Cardinal.aleph0 := by
  set c : Ordinal.{0} := leastPosCoreI reg_ordinal.{0}
  have hc_lim : Order.IsSuccLimit c :=
    posCoreI_isSuccLimit_ordinal (leastPosCoreI_posCoreI reg_ordinal.{0})
  have hge : Cardinal.aleph0 ≤ c.cof := (Cardinal.isRegular_cof hc_lim).1
  have hc_cnt : (Set.Iio c).Countable := Iio_leastPosCoreI_countable reg_ordinal.{0}
  have hcard : c.card ≤ Cardinal.aleph0 := by
    suffices ∀ x : Ordinal.{0}, (Set.Iio x).Countable → x.card ≤ Cardinal.aleph0 from this c hc_cnt
    intro x hx
    induction x using Ordinal.inductionOn with
    | type α r =>
      have hinj : Function.Injective
          (fun a : α => (⟨Ordinal.typein r a, Ordinal.typein_lt_type r a⟩ : Set.Iio (Ordinal.type r))) :=
        fun a b h => (Ordinal.typein_inj r).mp (congrArg Subtype.val h)
      haveI : Countable (Set.Iio (Ordinal.type r)) := hx.to_subtype
      haveI : Countable α := hinj.countable
      simp [Ordinal.card_type, Cardinal.mk_le_aleph0]
  exact le_antisymm ((Ordinal.cof_le_card c).trans hcard) hge

/-- On `Ordinal.{0}`, if `S_I^+ < C_I^+`, the least failing positive parameter is a successor `q + 1`. -/
theorem exists_least_failing_pos_param_succ_of_posStageOneI_lt_leastPosCoreI
    (hlt : posStageOneI reg_ordinal.{0} < leastPosCoreI reg_ordinal.{0}) :
    ∃ q : Ordinal.{0}, q + 1 < posStageOneI reg_ordinal.{0} ∧
      (∀ r ≤ q, PosCovers r (posStageOneI reg_ordinal.{0})) ∧
      ¬ PosCovers (q + 1) (posStageOneI reg_ordinal.{0}) ∧
      posNext q = posStageOneI reg_ordinal.{0} ∧
      posStageOneI reg_ordinal.{0} < posNext (q + 1) ∧
      posNext (q + 1) ≤ posNext (posStageOneI reg_ordinal.{0}) := by
  obtain ⟨q, p, hqp, hp_lt, hmin, hp_not, hnq, hS_lt, hnp_le⟩ :=
    exists_least_failing_pos_param_covBy_of_posStageOneI_lt_leastPosCoreI reg_ordinal.{0} hlt
  have hp_eq : p = q + 1 :=
    le_antisymm
      (by by_contra h; exact hqp.2 (Order.lt_succ q) (lt_of_not_ge h))
      (Order.succ_le_of_lt hqp.lt)
  subst hp_eq
  refine ⟨q, hp_lt, fun r hr => hmin r (Order.lt_succ_of_le hr), hp_not, hnq, hS_lt, hnp_le⟩

end OrdinalPosLimits

/-! ### 6. Universal `NoCrossing (D₀ + 1)` Shift Commutation for `PosCopy`, `PosCovers`,
`posNext`, and `PosCoreI` on `Ordinal.{0}` -/

section NoCrossingPosShift

private abbrev O := Ordinal.{0}

private lemma sub_lt_of_ge_of_lt_add' {D y top : O} (hD : D ≤ y) (hlt : y < D + top) :
    y - D < top := by
  have h1 : D + (y - D) < D + top := by rwa [Ordinal.add_sub_cancel_of_le hD]
  exact (add_lt_add_iff_left D).mp h1

private lemma sub_lt_sub_of_ge_of_lt' {D x y : O} (hD : D ≤ x) (hxy : x < y) :
    x - D < y - D := by
  have hDy : D ≤ y := hD.trans hxy.le
  have h1 : D + (x - D) < D + (y - D) := by
    rw [Ordinal.add_sub_cancel_of_le hD, Ordinal.add_sub_cancel_of_le hDy]
    exact hxy
  exact (add_lt_add_iff_left D).mp h1

/-- **Universal `NoCrossing`-Shift Commutation for `PosCopy`:**
if `NoCrossing (D₀ + 1)`, shifting a finite set by `(D₀ + 1) + ·` preserves and reflects `PosCopy`. -/
theorem posCopy_shift_iff {D₀ : O}
    (hnc : ImageCoreOmegaPowOmegaCovers.NoCrossing (D₀ + 1))
    (a : O) (F : Finset O) (h : O → O) :
    PosCopy ((D₀ + 1) + a) (F.image ((D₀ + 1) + ·)) (fun x => (D₀ + 1) + h (x - (D₀ + 1))) ↔
      PosCopy a F h := by
  have hfact := ImageCoreNoCrossingShift.fact_map_add_iff_of_noCrossing_succ hnc
  set D := D₀ + 1
  constructor
  · rintro ⟨hmono, hfix, hpres⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp q hq pq
      have h1 := hmono (D + p) (Finset.mem_image_of_mem _ hp)
        (D + q) (Finset.mem_image_of_mem _ hq) ((add_lt_add_iff_left D).mpr pq)
      simp only [Ordinal.add_sub_cancel] at h1
      exact (add_lt_add_iff_left D).mp h1
    · intro p hp hpa
      have h1 := hfix (D + p) (Finset.mem_image_of_mem _ hp) ((add_lt_add_iff_left D).mpr hpa)
      simp only [Ordinal.add_sub_cancel] at h1
      exact add_left_cancel h1
    · intro ys m hys hf
      have h1 : Fct (ys.map (D + ·)) m := (hfact ys m).mpr hf
      have hsub : ∀ z ∈ ys.map (D + ·), z ∈ F.image (D + ·) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact Finset.mem_image_of_mem _ (hys y hy)
      have h2 := hpres (ys.map (D + ·)) m hsub h1
      have hmap : (ys.map (D + ·)).map (fun x => D + h (x - D)) = (ys.map h).map (D + ·) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun y _ => by simp [Ordinal.add_sub_cancel]
      rw [hmap] at h2
      exact (hfact (ys.map h) m).mp h2
  · rintro ⟨hmono, hfix, hpres⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      simp only [Ordinal.add_sub_cancel]
      exact (add_lt_add_iff_left D).mpr (hmono p hp q hq ((add_lt_add_iff_left D).mp hxy))
    · intro x hx hxa
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [Ordinal.add_sub_cancel]
      rw [hfix p hp ((add_lt_add_iff_left D).mp hxa)]
    · intro ys m hys hf
      let zs := ys.map (· - D)
      have hys_eq : ys = zs.map (D + ·) := by
        simp only [zs, List.map_map]
        conv_lhs => rw [← List.map_id ys]
        refine List.map_congr_left fun y hy => ?_
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (hys y hy)
        simp [Ordinal.add_sub_cancel]
      have hzs_mem : ∀ z ∈ zs, z ∈ F := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hys y hy)
        simpa [Ordinal.add_sub_cancel] using hp
      have h1 : Fct zs m := (hfact zs m).mp (hys_eq ▸ hf)
      have h2 : Fct (zs.map h) m := hpres zs m hzs_mem h1
      have hmap : ys.map (fun x => D + h (x - D)) = (zs.map h).map (D + ·) := by
        simp only [zs, List.map_map]
        exact List.map_congr_left fun y _ => rfl
      rw [hmap]
      exact (hfact (zs.map h) m).mpr h2

/-- **Universal `NoCrossing`-Shift Commutation for `PosCovers`:**
if `NoCrossing (D₀ + 1)`, then `PosCovers ((D₀ + 1) + a) ((D₀ + 1) + b) ↔ PosCovers a b`. -/
theorem posCovers_shift_iff {D₀ : O}
    (hnc : ImageCoreOmegaPowOmegaCovers.NoCrossing (D₀ + 1)) (a b : O) :
    PosCovers ((D₀ + 1) + a) ((D₀ + 1) + b) ↔ PosCovers a b := by
  classical
  let D := D₀ + 1
  have hfact := ImageCoreNoCrossingShift.fact_map_add_iff_of_noCrossing_succ hnc
  have hncW : NoCrossingW D := (noCrossingW_iff_noCrossing D).mpr hnc
  constructor
  · intro hcov F
    let F' : Finset O := insert D₀ (F.image (D + ·))
    obtain ⟨h', ch', h'lt⟩ := hcov F'
    have hD₀_lt : D₀ < D + a :=
      (Order.lt_succ D₀).trans_le le_self_add
    have hh'D₀ : h' D₀ = D₀ := ch'.2.1 D₀ (Finset.mem_insert_self _ _) hD₀_lt
    have hh'_ge : ∀ p ∈ F, D ≤ h' (D + p) := by
      intro p hp
      have hlt : D₀ < h' (D + p) := by
        rw [← hh'D₀]
        exact ch'.1 D₀ (Finset.mem_insert_self _ _) (D + p)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
          ((Order.lt_succ D₀).trans_le le_self_add)
      exact Order.succ_le_of_lt hlt
    let h : O → O := fun p => h' (D + p) - D
    refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro p hp q hq pq
      exact sub_lt_sub_of_ge_of_lt' (hh'_ge p hp)
        (ch'.1 (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
          (D + q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
          ((add_lt_add_iff_left D).mpr pq))
    · intro p hp hpa
      have hfix := ch'.2.1 (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
        ((add_lt_add_iff_left D).mpr hpa)
      simp only [h, hfix, Ordinal.add_sub_cancel]
    · intro ys m hys hf
      have h1 : Fct (ys.map (D + ·)) m := (hfact ys m).mpr hf
      have hsub : ∀ z ∈ ys.map (D + ·), z ∈ F' := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hys y hy))
      have h2 : Fct ((ys.map (D + ·)).map h') m := ch'.2.2 (ys.map (D + ·)) m hsub h1
      have hmap : (ys.map (D + ·)).map h' = (ys.map h).map (D + ·) := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun y hy => ?_
        simp only [Function.comp_apply, h, Ordinal.add_sub_cancel_of_le (hh'_ge y (hys y hy))]
      rw [hmap] at h2
      exact (hfact (ys.map h) m).mp h2
    · intro p hp
      exact sub_lt_of_ge_of_lt_add' (hh'_ge p hp)
        (h'lt (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)))
  · intro hcov F
    let Fhigh := F.filter (D ≤ ·)
    let Fsub := Fhigh.image (· - D)
    obtain ⟨h₀, ch₀, h₀lt⟩ := hcov Fsub
    let h : O → O := fun x => if x < D then x else D + h₀ (x - D)
    have hh_mono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
      intro p hp q hq pq
      by_cases hpD : p < D <;> by_cases hqD : q < D
      · simp only [h, if_pos hpD, if_pos hqD]; exact pq
      · simp only [h, if_pos hpD, if_neg hqD]
        exact hpD.trans_le le_self_add
      · exact absurd (pq.trans hqD) hpD
      · simp only [h, if_neg hpD, if_neg hqD]
        have hp_ge : D ≤ p := not_lt.mp hpD
        have hq_ge : D ≤ q := not_lt.mp hqD
        have hp_mem : p - D ∈ Fsub :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp_ge⟩)
        have hq_mem : q - D ∈ Fsub :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, hq_ge⟩)
        exact (add_lt_add_iff_left D).mpr
          (ch₀.1 (p - D) hp_mem (q - D) hq_mem (sub_lt_sub_of_ge_of_lt' hp_ge pq))
    have hh_fix : ∀ p ∈ F, p < D + a → h p = p := by
      intro p hp hpa
      by_cases hpD : p < D
      · simp only [h, if_pos hpD]
      · simp only [h, if_neg hpD]
        have hp_ge : D ≤ p := not_lt.mp hpD
        have hp_mem : p - D ∈ Fsub :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp_ge⟩)
        rw [ch₀.2.1 (p - D) hp_mem (sub_lt_of_ge_of_lt_add' hp_ge hpa),
          Ordinal.add_sub_cancel_of_le hp_ge]
    have hh_lt : ∀ p ∈ F, h p < D + b := by
      intro p hp
      by_cases hpD : p < D
      · simp only [h, if_pos hpD]
        exact hpD.trans_le le_self_add
      · simp only [h, if_neg hpD]
        have hp_ge : D ≤ p := not_lt.mp hpD
        have hp_mem : p - D ∈ Fsub :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp_ge⟩)
        exact (add_lt_add_iff_left D).mpr (h₀lt (p - D) hp_mem)
    refine ⟨h, ⟨hh_mono, hh_fix, fun ys m hys hf => ?_⟩, hh_lt⟩
    by_cases hall_low : ∀ y ∈ ys, y < D
    · have hmap : ys.map h = ys := by
        have h1 : ys.map h = ys.map id :=
          List.map_congr_left fun y hy => if_pos (hall_low y hy)
        simpa using h1
      rwa [hmap]
    by_cases hall_high : ∀ y ∈ ys, D ≤ y
    · let zs := ys.map (· - D)
      have hys_eq : ys = zs.map (D + ·) := by
        simp only [zs, List.map_map]
        conv_lhs => rw [← List.map_id ys]
        exact List.map_congr_left fun y hy => by simp [Ordinal.add_sub_cancel_of_le (hall_high y hy)]
      have hzs_mem : ∀ z ∈ zs, z ∈ Fsub := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hys y hy, hall_high y hy⟩)
      have h1 : Fct zs m := (hfact zs m).mp (hys_eq ▸ hf)
      have h2 : Fct (zs.map h₀) m := ch₀.2.2 zs m hzs_mem h1
      have hmap : ys.map h = (zs.map h₀).map (D + ·) := by
        simp only [zs, List.map_map]
        refine List.map_congr_left fun y hy => ?_
        simp only [Function.comp_apply, h, if_neg (not_lt.mpr (hall_high y hy))]
      rw [hmap]
      exact (hfact (zs.map h₀) m).mpr h2
    push Not at hall_low hall_high
    obtain ⟨y₂, hy₂, hDy₂⟩ := hall_low
    obtain ⟨y₁, hy₁, hy₁D⟩ := hall_high
    by_cases hlen : m + 2 ≤ ys.length
    · exact absurd hf (not_fact_crossing_of_noCrossingW hncW hlen hy₁ hy₁D hy₂ hDy₂)
    · push Not at hlen
      have hlen_map : (ys.map h).length < m + 2 := by simpa using hlen
      rw [fact_iff_shape_of_len_lt hlen_map]
      exact (shape_map_iff_of_strictMonoOn hh_mono hys).mp ((fact_iff_shape_of_len_lt hlen).mp hf)

/-- **Universal `NoCrossing`-Shift Commutation for `posNext`:**
if `NoCrossing (D₀ + 1)` and `(Set.Iio (D₀ + 1 + a)).Countable`, then
`posNext ((D₀ + 1) + a) = (D₀ + 1) + posNext a`. -/
theorem posNext_shift {D₀ : O}
    (hnc : ImageCoreOmegaPowOmegaCovers.NoCrossing (D₀ + 1)) {a : O}
    (cDa : (Set.Iio ((D₀ + 1) + a)).Countable) :
    posNext ((D₀ + 1) + a) = (D₀ + 1) + posNext a := by
  let D := D₀ + 1
  have ca : (Set.Iio a).Countable := by
    have hinj : Function.Injective (fun x : Set.Iio a =>
        (⟨D + x.1, (add_lt_add_iff_left D).mpr x.2⟩ : Set.Iio (D + a))) := by
      intro x y h
      exact Subtype.ext (add_left_cancel (congrArg Subtype.val h))
    haveI : Countable (Set.Iio (D + a)) := cDa.to_subtype
    haveI : Countable (Set.Iio a) := hinj.countable
    exact Set.to_countable _
  have hle1 : posNext (D + a) ≤ D + posNext a :=
    (posNext_spec reg_ordinal.{0} cDa).2.2.1 (D + posNext a)
      ((posCovers_shift_iff hnc a (posNext a)).mpr (posNext_spec reg_ordinal.{0} ca).2.1)
  have hD_le : D ≤ posNext (D + a) :=
    le_self_add.trans (posNext_spec reg_ordinal.{0} cDa).1
  have hcov_sub : PosCovers a (posNext (D + a) - D) := by
    rw [← posCovers_shift_iff hnc a (posNext (D + a) - D),
      Ordinal.add_sub_cancel_of_le hD_le]
    exact (posNext_spec reg_ordinal.{0} cDa).2.1
  have hle2 : D + posNext a ≤ posNext (D + a) := by
    calc D + posNext a ≤ D + (posNext (D + a) - D) :=
          add_le_add_right ((posNext_spec reg_ordinal.{0} ca).2.2.1 _ hcov_sub) D
      _ = posNext (D + a) := Ordinal.add_sub_cancel_of_le hD_le
  exact le_antisymm hle1 hle2

/-- **Universal `NoCrossing`-Shift Commutation for `PosCoreI`:**
if `NoCrossing (D₀ + 1)`, then `PosCoreI ((D₀ + 1) + a) ↔ PosCoreI a`. -/
theorem posCoreI_shift_iff {D₀ : O}
    (hnc : ImageCoreOmegaPowOmegaCovers.NoCrossing (D₀ + 1)) (a : O) :
    PosCoreI ((D₀ + 1) + a) ↔ PosCoreI a :=
  posCovers_shift_iff hnc a a

/-- **Positive Stage-1 Shift-Absorption Criterion:**
for any countable `D₀` with `NoCrossing (D₀ + 1)`,
`PosCovers (D₀ + 1) S_I^+ ↔ (D₀ + 1) + S_I^+ = S_I^+`. -/
theorem posCovers_shift_posStageOneI_iff {D₀ : O}
    (hnc : ImageCoreOmegaPowOmegaCovers.NoCrossing (D₀ + 1))
    (cD : (Set.Iio (D₀ + 1)).Countable) :
    PosCovers (D₀ + 1) (posStageOneI reg_ordinal.{0}) ↔
      (D₀ + 1) + posStageOneI reg_ordinal.{0} = posStageOneI reg_ordinal.{0} := by
  have hshift : posNext (D₀ + 1) = (D₀ + 1) + posStageOneI reg_ordinal.{0} := by
    simpa [posStageOneI, botI_ordinal.{0}] using posNext_shift hnc (a := 0) (by simpa using cD)
  constructor
  · intro hcov
    have hle : posNext (D₀ + 1) ≤ posStageOneI reg_ordinal.{0} :=
      (posNext_spec reg_ordinal.{0} cD).2.2.1 _ hcov
    rw [hshift] at hle
    exact le_antisymm hle le_add_self
  · intro heq
    rw [← heq, ← hshift]
    exact (posNext_spec reg_ordinal.{0} cD).2.1

end NoCrossingPosShift

/-! ### 7. `R1Calculator` kernel check below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaPowOmegaAdd1 : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaAdd1End : ONote :=
  ONote.oadd oOmegaAdd1 1 (ONote.oadd oOne 1 (ONote.oadd ONote.zero 2 ONote.zero))

theorem r1check_pos_collapse_and_shift_below_eps0 :
    endpoint oOmegaPowOmegaAdd1 = oOmegaPowOmegaAdd1End ∧
    intervalCheck ⟨oOmegaPowOmegaAdd1, by decide⟩ ⟨oOmegaPowOmegaAdd1End, by decide⟩ = true := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation

#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.pos_serial_reflection_posNext
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCoreI_posNext_of_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posStageOneI_eq_leastPosCoreI_of_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.iterPosNext_succ_eq_leastPosCoreI_of_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.fact_pivot_lt_posNext
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.fact_pivot_lt_posStageOneI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.exists_pivot_below_tail_crossing_of_posStageOneI_lt_leastPosCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCovers_of_forall_lt_posCovers
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.exists_least_failing_pos_param_covBy_of_posStageOneI_lt_leastPosCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.exists_least_failing_pos_param_succ_of_posStageOneI_lt_leastPosCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.failing_pos_witness_mem_threshold_and_high
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.fact_truncate_of_posCovers
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.fact_truncate_to_posCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.fact_triple_truncate_to_posCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCoreI_of_fact_triple_to_posCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCoreI_stageOneI_of_fact_triple_to_leastCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posStageOneI_eq_leastPosCoreI_of_fact_triple
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCoreI_isSuccLimit_ordinal
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.leastPosCoreI_cof_eq_aleph0
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCopy_shift_iff
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCovers_shift_iff
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posNext_shift
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCoreI_shift_iff
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.posCovers_shift_posStageOneI_iff
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation.r1check_pos_collapse_and_shift_below_eps0
