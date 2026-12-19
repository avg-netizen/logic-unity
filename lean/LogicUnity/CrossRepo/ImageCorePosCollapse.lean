import LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
import LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne
import LogicUnity.CrossRepo.ImageCoreInvariant
import LogicUnity.CrossRepo.ImageCoreSeeds
import R1Calculator.Correctness

/-!
# `ImageCore` (`I`-Side): Positive Serial Reflection, Zero-Cofinality `RoofCrossFree` Collapse,
# `NoCrossingW S_I → C_I^+ ≤ S_I`, Positive Shift Commutation, and Absolute Invariance of `C_I^+`

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side — `ImageCore`).

## Main results

1. **Positive Stage Hierarchy & Positive Serial Reflection (ZFC, arbitrary `Reg Ω`):**
   - `PosCovers`, `posNext`, `posStageOneI` (`S_I^+`), `LeastPosTopTypeParam`,
     `Iio_posNext_eq_leastPosTopTypeParam`, `pos_serial_reflection_posNext`,
     `pos_serial_reflection_posStageOneI`, `posCovers_of_forall_lt_posCovers`,
     `exists_least_failing_pos_param_covBy`, `exists_least_failing_pos_param_succ`.

2. **Zero-Cofinality One-Sided `RoofCrossFree` / `NoCrossingW` Collapse (ZFC, arbitrary `Reg Ω`):**
   - `RoofCrossFree α`: no nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) has `zs[l] < α ≤ zs.getLast`.
   - `fact_pivot_lt_posNext`, `noCrossingW_iff_roofCrossFree_at_posNext`,
     `noCrossingW_iff_roofCrossFree_at_leastPosCoreI`.
   - `posCoreI_posNext_of_noCrossingW` & `posCoreI_posNext_of_roofCrossFree`:
     for ANY `a` with `(Set.Iio a).Countable`, `RoofCrossFree (posNext a) → PosCoreI (posNext a)`
     with **no** cofinality hypothesis below `posNext a`.
   - `posStageOneI_eq_leastPosCoreI_of_roofCrossFree`: `RoofCrossFree S_I^+ → S_I^+ = C_I^+`.
   - `exists_roof_crossing_fact_of_posStageOneI_lt_leastPosCoreI`: if `S_I^+ < C_I^+`, there is
     a nontrivial `Fact zs l` with `zs[0] < S_I^+`, `zs[l] < S_I^+`, and `S_I^+ ≤ zs.getLast`.

3. **Signed-vs-Positive Interaction & Positive `NoCrossing`-Shift Commutation (ZFC):**
   - `posCoreI_next_of_noCrossingW`, `posCoreI_stageOneI_of_noCrossingW`,
     `leastPosCoreI_le_stageOneI_of_noCrossingW`: `NoCrossingW S_I → PosCoreI S_I ∧ C_I^+ ≤ S_I`.
   - `posCovers_add_iff_of_noCrossing_succ`, `posNext_add_of_noCrossing_succ`,
     `posCoreI_add_iff_of_noCrossing_succ`, `posCovers_posStageOneI_iff_add_eq_of_noCrossing_succ`,
     `add_leastPosCoreI_eq_of_noCrossing_succ` on `Ordinal.{0}`.

4. **Absolute Countable Invariance of `PosCoreI` and `C_I^+` (ZFC + `NormalMeasure`):**
   - `posCore_fwd`, `posCore_bwd`, `leastPosCore_initial`, `leastPosCore_typein`,
     `posCore_of_cofinal` (ZFC), and `posCoreI_konst_iff` (normal measure).

5. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCorePosCollapse

open Ordinal Order
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCoreNoCrossingShift
open LogicUnity.CrossRepo.ImageCoreNoCrossingStageOne
open LogicUnity.CrossRepo.ImageInvariance
open LogicUnity.CrossRepo.CompletionLos
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u v

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### Section 1: Positive Stage Hierarchy & Positive Serial Reflection -/

section PositiveStages

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem posCopy_mono_subset {a : Ω} {F G : Finset Ω} {h : Ω → Ω}
    (ch : PosCopy a G h) (hsub : F ⊆ G) : PosCopy a F h :=
  ⟨fun p hp q hq pq => ch.1 p (hsub hp) q (hsub hq) pq,
   fun p hp pa => ch.2.1 p (hsub hp) pa,
   fun ys m hys hf => ch.2.2 ys m (fun y hy => hsub (hys y hy)) hf⟩

theorem posCopy_id (a : Ω) (F : Finset Ω) : PosCopy a F id :=
  ⟨fun _ _ _ _ pq => pq, fun _ _ _ => rfl, fun ys m _ hf => by simpa using hf⟩

/-- Every finite set has a positive copy strictly below `b`, fixing points below `a`. -/
def PosCovers (a b : Ω) : Prop :=
  ∀ F : Finset Ω, ∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p < b

theorem posCoreI_iff_posCovers (a : Ω) : PosCoreI a ↔ PosCovers a a := Iff.rfl

theorem posCovers_of_covers {a b : Ω} (h : Covers a b) : PosCovers a b := fun F =>
  let ⟨f, cf, hlt⟩ := h F; ⟨f, posCopy_of_copy cf, hlt⟩

theorem PosCovers.mono_left {a a' b : Ω} (h : PosCovers a b) (le : a' ≤ a) : PosCovers a' b := by
  intro F
  obtain ⟨f, cf, hlt⟩ := h F
  exact ⟨f, ⟨cf.1, fun p hp hpa' => cf.2.1 p hp (hpa'.trans_le le), cf.2.2⟩, hlt⟩

theorem PosCovers.mono_right {a b b' : Ω} (h : PosCovers a b) (le : b ≤ b') : PosCovers a b' := by
  intro F
  obtain ⟨f, cf, hlt⟩ := h F
  exact ⟨f, cf, fun p hp => (hlt p hp).trans_le le⟩

private theorem exists_posNext (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    ∃ b, a ≤ b ∧ PosCovers a b ∧ (Set.Iio b).Countable := by
  obtain ⟨hab, hcov, cb, -⟩ := next_spec reg ca
  exact ⟨next a, hab, posCovers_of_covers hcov, cb⟩

open Classical in
/-- The least `b ≥ a` such that `PosCovers a b`. -/
noncomputable def posNext (a : Ω) : Ω :=
  if h : ∃ b, a ≤ b ∧ PosCovers a b then wellFounded_lt.min {b | a ≤ b ∧ PosCovers a b} h else a

theorem posNext_spec (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    a ≤ posNext a ∧ PosCovers a (posNext a) ∧ (Set.Iio (posNext a)).Countable ∧
      ∀ b, a ≤ b → PosCovers a b → posNext a ≤ b := by
  classical
  obtain ⟨b₀, hb₀_le, hb₀_cov, hb₀_cnt⟩ := exists_posNext reg ca
  have hex : ∃ b, a ≤ b ∧ PosCovers a b := ⟨b₀, hb₀_le, hb₀_cov⟩
  have hdef : posNext a = wellFounded_lt.min {b | a ≤ b ∧ PosCovers a b} hex := dif_pos hex
  have hmem : a ≤ posNext a ∧ PosCovers a (posNext a) := hdef ▸ wellFounded_lt.min_mem _ hex
  have hmin : ∀ b, a ≤ b → PosCovers a b → posNext a ≤ b := fun b hab hcov =>
    hdef ▸ not_lt.mp (wellFounded_lt.not_lt_min {b | a ≤ b ∧ PosCovers a b} ⟨hab, hcov⟩)
  exact ⟨hmem.1, hmem.2, hb₀_cnt.mono fun _ hy => hy.trans_le (hmin b₀ hb₀_le hb₀_cov), hmin⟩

theorem posNext_eq_iff (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    posNext a = a ↔ PosCoreI a := by
  obtain ⟨hle, hcov, -, hmin⟩ := posNext_spec reg ca
  exact ⟨fun heq => by rw [posCoreI_iff_posCovers]; rwa [heq] at hcov,
    fun hc => le_antisymm (hmin a le_rfl hc) hle⟩

theorem posNext_le_next (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    posNext a ≤ next a := by
  obtain ⟨hle, hcov, -, -⟩ := next_spec reg ca
  exact (posNext_spec reg ca).2.2.2 (next a) hle (posCovers_of_covers hcov)

theorem posNext_mono (reg : Reg Ω) {a b : Ω} (ca : (Set.Iio a).Countable)
    (cb : (Set.Iio b).Countable) (hab : a ≤ b) : posNext a ≤ posNext b := by
  obtain ⟨hle, hcov, -, -⟩ := posNext_spec reg cb
  exact (posNext_spec reg ca).2.2.2 (posNext b) (hab.trans hle) (hcov.mono_left hab)

theorem posCovers_of_covBy (reg : Reg Ω) {a b c : Ω} (hcb : c ⋖ b) (hcov : PosCovers a b) :
    PosCovers a c := by
  classical
  intro F
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, posCopy_id a ∅, by simp⟩
  obtain ⟨d, hmd⟩ := reg_nomax reg (F.max' hne)
  obtain ⟨h, ch, hhlt⟩ := hcov (insert d F)
  refine ⟨h, posCopy_mono_subset ch (Finset.subset_insert d F), fun p hp => ?_⟩
  have hpd : p < d := (Finset.le_max' F p hp).trans_lt hmd
  have hhp_lt_hd : h p < h d :=
    ch.1 p (Finset.mem_insert_of_mem hp) d (Finset.mem_insert_self d F) hpd
  have hhd_lt_b : h d < b := hhlt d (Finset.mem_insert_self d F)
  have hhd_le_c : h d ≤ c := le_of_not_gt fun hgt => hcb.2 hgt hhd_lt_b
  exact hhp_lt_hd.trans_le hhd_le_c

theorem posNext_not_covBy_of_lt (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hlt : a < posNext a) {c : Ω} : ¬ c ⋖ posNext a := by
  intro hcb
  have hac : a ≤ c := le_of_not_gt fun hca => hcb.2 hca hlt
  have hcov : PosCovers a c := posCovers_of_covBy reg hcb (posNext_spec reg ca).2.1
  have hle : posNext a ≤ c := (posNext_spec reg ca).2.2.2 c hac hcov
  exact not_lt_of_ge hle hcb.lt

/-- Positive stage 1: `S_I^+ = posNext botI`. -/
noncomputable def posStageOneI (reg : Reg Ω) : Ω := posNext (botI reg)

theorem posStageOneI_le_stageOneI (reg : Reg Ω) : posStageOneI reg ≤ stageOneI reg :=
  posNext_le_next reg (Iio_botI_countable reg)

theorem posStageOneI_le_leastPosCoreI (reg : Reg Ω) : posStageOneI reg ≤ leastPosCoreI reg :=
  (posNext_spec reg (Iio_botI_countable reg)).2.2.2 (leastPosCoreI reg)
    (botI_le reg _) (PosCovers.mono_left (leastPosCoreI_posCoreI reg) (botI_le reg _))

theorem botI_lt_posStageOneI (reg : Reg Ω) : botI reg < posStageOneI reg := by
  rcases (posNext_spec reg (Iio_botI_countable reg)).1.eq_or_lt with heq | hlt
  · exfalso
    have hpc : PosCoreI (botI reg) := (posNext_eq_iff reg (Iio_botI_countable reg)).mp heq.symm
    obtain ⟨h, -, hlt'⟩ := hpc {botI reg}
    exact (not_lt.mpr (botI_le reg (h (botI reg)))) (hlt' (botI reg) (Finset.mem_singleton_self _))
  · exact hlt

theorem posStageOneI_not_covBy (reg : Reg Ω) {c : Ω} : ¬ c ⋖ posStageOneI reg :=
  posNext_not_covBy_of_lt reg (Iio_botI_countable reg) (botI_lt_posStageOneI reg)

theorem Iio_iterPosNext_countable (reg : Reg Ω) (n : ℕ) :
    (Set.Iio (posNext^[n] (botI reg))).Countable := by
  induction n with
  | zero => exact Iio_botI_countable reg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (posNext_spec reg ih).2.2.1

theorem iterPosNext_le_leastPosCoreI (reg : Reg Ω) (n : ℕ) :
    posNext^[n] (botI reg) ≤ leastPosCoreI reg := by
  induction n with
  | zero => exact botI_le reg _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (posNext_spec reg (Iio_iterPosNext_countable reg n)).2.2.2
      (leastPosCoreI reg) ih (PosCovers.mono_left (leastPosCoreI_posCoreI reg) ih)

theorem iterPosNext_eq_leastPosCoreI_iff_posCoreI (reg : Reg Ω) (n : ℕ) :
    posNext^[n] (botI reg) = leastPosCoreI reg ↔ PosCoreI (posNext^[n] (botI reg)) :=
  ⟨fun h => h ▸ leastPosCoreI_posCoreI reg,
   fun hc => le_antisymm (iterPosNext_le_leastPosCoreI reg n) (leastPosCoreI_le reg hc)⟩

theorem posStageOneI_eq_leastPosCoreI_iff (reg : Reg Ω) :
    posStageOneI reg = leastPosCoreI reg ↔ PosCoreI (posStageOneI reg) :=
  iterPosNext_eq_leastPosCoreI_iff_posCoreI reg 1

/-- `t` is the least upper bound of a positive copy `PosCopy a F h` of `F` fixing `F ∩ Iio a`. -/
def LeastPosTopTypeParam (a : Ω) (F : Finset Ω) (t : Ω) : Prop :=
  (∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p ≤ t) ∧
    ∀ h, PosCopy a F h → ∃ p ∈ F, t ≤ h p

theorem exists_leastPosTopTypeParam {a : Ω} {F : Finset Ω} (hne : F.Nonempty) :
    ∃ t : Ω, LeastPosTopTypeParam a F t := by
  classical
  let S : Set Ω := {t | ∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p ≤ t}
  have hS : S.Nonempty := ⟨F.max' hne, id, posCopy_id a F, fun p hp => Finset.le_max' F p hp⟩
  let t := wellFounded_lt.min S hS
  refine ⟨t, wellFounded_lt.min_mem S hS, fun h ch => ?_⟩
  let m := (F.image h).max' (hne.image h)
  have hmS : m ∈ S := ⟨h, ch, fun p hp => Finset.le_max' (F.image h) (h p) (Finset.mem_image_of_mem h hp)⟩
  have htm : t ≤ m := not_lt.mp (wellFounded_lt.not_lt_min S hmS)
  obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp (Finset.max'_mem (F.image h) (hne.image h))
  exact ⟨p, hp, hpm ▸ htm⟩

theorem leastPosTopTypeParam_lt_of_posCovers {a b : Ω} (hcov : PosCovers a b)
    {F : Finset Ω} {t : Ω} (ht : LeastPosTopTypeParam a F t) : t < b := by
  obtain ⟨h, ch, hlt⟩ := hcov F
  obtain ⟨p, hp, htp⟩ := ht.2 h ch
  exact htp.trans_lt (hlt p hp)

/-- Exact characterization of `Set.Iio (posNext a)` for any advancing positive stage. -/
theorem Iio_posNext_eq_leastPosTopTypeParam (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hlt : a < posNext a) (x : Ω) :
    x < posNext a ↔ ∃ (F : Finset Ω) (t : Ω), LeastPosTopTypeParam a F t ∧ x ≤ t := by
  constructor
  · intro hx
    let y := max a x
    have hay : a ≤ y := le_max_left a x
    have hy_lt : y < posNext a := max_lt hlt hx
    have hnot : ¬ PosCovers a y := fun hcov =>
      (not_lt_of_ge ((posNext_spec reg ca).2.2.2 y hay hcov)) hy_lt
    unfold PosCovers at hnot
    push Not at hnot
    obtain ⟨F, hF⟩ := hnot
    have hne : F.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      obtain ⟨p, hp, -⟩ := hF id (posCopy_id a ∅)
      exact (Finset.notMem_empty p) hp
    obtain ⟨t, ht⟩ := exists_leastPosTopTypeParam (a := a) hne
    obtain ⟨h, ch, hle⟩ := ht.1
    obtain ⟨p, hp, hyp⟩ := hF h ch
    exact ⟨F, t, ht, (le_max_right a x).trans (hyp.trans (hle p hp))⟩
  · rintro ⟨F, t, ht, hxt⟩
    exact hxt.trans_lt (leastPosTopTypeParam_lt_of_posCovers (posNext_spec reg ca).2.1 ht)

/-- **Positive serial reflection below any advancing stage `posNext a`:**
for every `p < posNext a` and every finite set `F` with `∀ q ∈ F, posNext a ≤ q`, there is a
positive copy `PosCopy a F h` strictly inside the open interval `(p, posNext a)`. -/
theorem pos_serial_reflection_posNext (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hlt : a < posNext a) {p : Ω} (hp : p < posNext a) (F : Finset Ω)
    (hF : ∀ q ∈ F, posNext a ≤ q) :
    ∃ h : Ω → Ω, PosCopy a F h ∧ ∀ q ∈ F, p < h q ∧ h q < posNext a := by
  classical
  have hncov : ¬ (p ⋖ posNext a) := posNext_not_covBy_of_lt reg ca hlt
  have hmid : ∃ p', p < p' ∧ p' < posNext a := by
    by_contra hno
    push Not at hno
    exact hncov ⟨hp, fun c hpc hcn => (not_lt_of_ge (hno c hpc)) hcn⟩
  obtain ⟨p', hpp', hp'lt⟩ := hmid
  obtain ⟨G, t, ht, hp't⟩ := (Iio_posNext_eq_leastPosTopTypeParam reg ca hlt p').mp hp'lt
  obtain ⟨g, cg, hgle⟩ := ht.1
  have htlt : t < posNext a := leastPosTopTypeParam_lt_of_posCovers (posNext_spec reg ca).2.1 ht
  let G₀ : Finset Ω := G.image g
  have hG₀_lt : ∀ y ∈ G₀, y < posNext a := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hgle x hx).trans_lt htlt
  let H : Finset Ω := G₀ ∪ F
  obtain ⟨h, ch, hhlt⟩ := (posNext_spec reg ca).2.1 H
  refine ⟨h, posCopy_mono_subset ch Finset.subset_union_right,
    fun q hq => ⟨?_, hhlt q (Finset.mem_union_right _ hq)⟩⟩
  have hcomp : PosCopy a G (h ∘ g) :=
    posCopy_comp le_rfl cg (fun x hx => Finset.mem_union_left F (Finset.mem_image_of_mem g hx)) ch
  obtain ⟨x, hx, htx⟩ := ht.2 (h ∘ g) hcomp
  have hgx_lt_q : g x < q := (hG₀_lt (g x) (Finset.mem_image_of_mem g hx)).trans_le (hF q hq)
  have hlt_hq : h (g x) < h q :=
    ch.1 (g x) (Finset.mem_union_left F (Finset.mem_image_of_mem g hx))
      q (Finset.mem_union_right G₀ hq) hgx_lt_q
  exact (hpp'.trans_le (hp't.trans htx)).trans hlt_hq

/-- **Positive serial reflection below `S_I^+`:** for every `p < S_I^+` and every finite set `F`
at/above `S_I^+`, `F` has a positive copy (`PosCopy botI F h`) strictly inside `(p, S_I^+)`. -/
theorem pos_serial_reflection_posStageOneI (reg : Reg Ω) {p : Ω} (hp : p < posStageOneI reg)
    (F : Finset Ω) (hF : ∀ q ∈ F, posStageOneI reg ≤ q) :
    ∃ h : Ω → Ω, PosCopy (botI reg) F h ∧ ∀ q ∈ F, p < h q ∧ h q < posStageOneI reg :=
  pos_serial_reflection_posNext reg (Iio_botI_countable reg) (botI_lt_posStageOneI reg) hp F hF

/-- Limit continuity of `PosCovers` in its parameter. -/
theorem posCovers_of_forall_lt_posCovers {a b : Ω} (hne : ∃ x, x < a)
    (hlim : ∀ x < a, ∃ p, x < p ∧ p < a) (h : ∀ p < a, PosCovers p b) :
    PosCovers a b := by
  classical
  intro F
  let Flow := F.filter (· < a)
  rcases Flow.eq_empty_or_nonempty with hempty | hne_low
  · obtain ⟨x, hxa⟩ := hne
    obtain ⟨f, cf, hlt⟩ := h x hxa F
    refine ⟨f, ⟨cf.1, fun p hp hpa => ?_, cf.2.2⟩, hlt⟩
    have hm : p ∈ Flow := Finset.mem_filter.mpr ⟨hp, hpa⟩
    rw [hempty] at hm
    exact absurd hm (Finset.notMem_empty p)
  · let m := Flow.max' hne_low
    have hma : m < a := (Finset.mem_filter.mp (Finset.max'_mem Flow hne_low)).2
    obtain ⟨p, hmp, hpa⟩ := hlim m hma
    obtain ⟨f, cf, hlt⟩ := h p hpa F
    refine ⟨f, ⟨cf.1, fun q hq hqa => cf.2.1 q hq ?_, cf.2.2⟩, hlt⟩
    exact (Finset.le_max' Flow q (Finset.mem_filter.mpr ⟨hq, hqa⟩)).trans_lt hmp

theorem posStageOneI_eq_leastPosCoreI_iff_forall_posCovers (reg : Reg Ω) :
    posStageOneI reg = leastPosCoreI reg ↔ ∀ p < posStageOneI reg, PosCovers p (posStageOneI reg) := by
  rw [posStageOneI_eq_leastPosCoreI_iff reg, posCoreI_iff_posCovers]
  constructor
  · exact fun hcov p hp => hcov.mono_left hp.le
  · intro hall
    refine posCovers_of_forall_lt_posCovers ⟨botI reg, botI_lt_posStageOneI reg⟩ (fun x hx => ?_) hall
    by_contra hno
    push Not at hno
    exact posStageOneI_not_covBy reg ⟨hx, fun c hxc hcS => (not_lt_of_ge (hno c hxc)) hcS⟩

/-- If `S_I^+ < C_I^+`, the least failing positive parameter below `S_I^+` is an immediate successor
`q ⋖ q' < S_I^+`. -/
theorem exists_least_failing_pos_param_covBy (reg : Reg Ω)
    (hlt : posStageOneI reg < leastPosCoreI reg) :
    ∃ q q' : Ω, q ⋖ q' ∧ q' < posStageOneI reg ∧
      PosCovers q (posStageOneI reg) ∧ ¬ PosCovers q' (posStageOneI reg) := by
  have hnot : ¬ ∀ p < posStageOneI reg, PosCovers p (posStageOneI reg) := by
    intro hall
    exact hlt.ne ((posStageOneI_eq_leastPosCoreI_iff_forall_posCovers reg).mpr hall)
  push Not at hnot
  let Bad : Set Ω := {p | p < posStageOneI reg ∧ ¬ PosCovers p (posStageOneI reg)}
  let q' := wellFounded_lt.min Bad hnot
  have hq'_mem : q' ∈ Bad := wellFounded_lt.min_mem Bad hnot
  have hq'_min : ∀ p < q', PosCovers p (posStageOneI reg) := fun p hp => by
    by_contra hncov
    exact wellFounded_lt.not_lt_min Bad ⟨hp.trans hq'_mem.1, hncov⟩ hp
  have hbot_lt : botI reg < q' := by
    rcases (botI_le reg q').eq_or_lt with heq | hlt'
    · exact absurd (heq ▸ (posNext_spec reg (Iio_botI_countable reg)).2.1) hq'_mem.2
    · exact hlt'
  have hnot_lim : ¬ (∀ x < q', ∃ p, x < p ∧ p < q') := fun hlim =>
    hq'_mem.2 (posCovers_of_forall_lt_posCovers ⟨botI reg, hbot_lt⟩ hlim hq'_min)
  push Not at hnot_lim
  obtain ⟨q, hqq', hmax⟩ := hnot_lim
  exact ⟨q, q', ⟨hqq', fun c hqc hcq' => (not_lt_of_ge (hmax c hqc)) hcq'⟩,
    hq'_mem.1, hq'_min q hqq', hq'_mem.2⟩

end PositiveStages


/-! ### Section 2: Zero-Cofinality One-Sided `RoofCrossFree` / `NoCrossingW` Collapse -/

section RoofCrossFreeCollapse

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- No nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) has its `l`-th pivot `zs[l] < α` while its
roof `zs.getLast` reaches `≥ α`. -/
def RoofCrossFree (α : Ω) : Prop :=
  ∀ zs l, Fct zs l → (hl : l + 2 ≤ zs.length) →
    zs[l]'(by omega) < α → zs.getLast (by intro h; simp [h] at hl) < α

theorem roofCrossFree_of_noCrossingW {α : Ω} (hnc : NoCrossingW α) : RoofCrossFree α := by
  intro zs l hf hl hzl
  rcases hnc zs l hf hl with hlt | hge
  · exact hlt _ (List.getLast_mem (by intro h; simp [h] at hl))
  · exact absurd (hge _ (List.getElem_mem (by omega))) (not_le_of_gt hzl)

/-- **Unconditional `Refl`-Pivot Barrier at `posNext a`:**
every nontrivial `Fact zs l` whose head lies in `[a, posNext a)` has its `l`-th pivot strictly
below `posNext a`. -/
theorem fact_pivot_lt_posNext (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (ha : a ≤ zs[0]'(by omega)) (hhead_lt : zs[0]'(by omega) < posNext a) :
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
    have ch_a : PosCopy a G h := ⟨ch.1, fun p hp hpa => ch.2.1 p hp (hpa.trans_le ha), ch.2.2⟩
    exact ⟨h ∘ g, posCopy_comp le_rfl cg (fun p hp => Finset.mem_image_of_mem g hp) ch_a,
      fun p hp => hhlt (g p) (Finset.mem_image_of_mem g hp)⟩
  have hle : posNext a ≤ zs[0]'(by omega) := (posNext_spec reg ca).2.2.2 _ ha hcov
  exact not_lt_of_ge hle hhead_lt

/-- **Unconditional `Refl`-Pivot Barrier at `S_I^+`:**
every nontrivial `Fact zs l` starting strictly below `S_I^+` has its `l`-th pivot `zs[l] < S_I^+`. -/
theorem fact_pivot_lt_posStageOneI (reg : Reg Ω)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (hhead_lt : zs[0]'(by omega) < posStageOneI reg) :
    zs[l]'(by omega) < posStageOneI reg :=
  fact_pivot_lt_posNext reg (Iio_botI_countable reg) hf hlen (botI_le reg _) hhead_lt

/-- At `S_I^+`, `NoCrossingW` and `RoofCrossFree` are unconditionally equivalent in ZFC. -/
theorem noCrossingW_iff_roofCrossFree_at_posStageOneI (reg : Reg Ω) :
    NoCrossingW (posStageOneI reg) ↔ RoofCrossFree (posStageOneI reg) := by
  constructor
  · exact roofCrossFree_of_noCrossingW
  · intro hrc zs l hf hlen
    by_cases h0 : zs[0]'(by omega) < posStageOneI reg
    · left
      have hne : zs ≠ [] := by intro h; simp [h] at hlen
      have hlast : zs.getLast hne < posStageOneI reg :=
        hrc zs l hf hlen (fact_pivot_lt_posStageOneI reg hf hlen h0)
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      have hsh := (fact_shape hf).1
      rcases (Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi)) with hilt | hieq
      · have hle : zs[i]'hi < zs[zs.length - 1]'(by omega) :=
          List.pairwise_iff_getElem.mp hsh i (zs.length - 1) hi (by omega) hilt
        rw [← List.getLast_eq_getElem hne] at hle
        exact hle.trans hlast
      · have hyeq : zs[i]'hi = zs.getLast hne := by
          rw [List.getLast_eq_getElem hne]
          congr 1
        exact hyeq ▸ hlast
    · push Not at h0
      right
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact h0
      · exact h0.trans (List.pairwise_iff_getElem.mp (fact_shape hf).1 0 i (by omega) hi hipos).le

/-- At `C_I^+`, `NoCrossingW` and `RoofCrossFree` are unconditionally equivalent in ZFC. -/
theorem noCrossingW_iff_roofCrossFree_at_leastPosCoreI (reg : Reg Ω) :
    NoCrossingW (leastPosCoreI reg) ↔ RoofCrossFree (leastPosCoreI reg) := by
  constructor
  · exact roofCrossFree_of_noCrossingW
  · intro hrc zs l hf hlen
    by_cases h0 : zs[0]'(by omega) < leastPosCoreI reg
    · left
      have hne : zs ≠ [] := by intro h; simp [h] at hlen
      have hlast : zs.getLast hne < leastPosCoreI reg :=
        hrc zs l hf hlen (fact_pivot_lt_leastPosCoreI reg hf hlen h0)
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      have hsh := (fact_shape hf).1
      rcases (Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hi)) with hilt | hieq
      · have hle : zs[i]'hi < zs[zs.length - 1]'(by omega) :=
          List.pairwise_iff_getElem.mp hsh i (zs.length - 1) hi (by omega) hilt
        rw [← List.getLast_eq_getElem hne] at hle
        exact hle.trans hlast
      · have hyeq : zs[i]'hi = zs.getLast hne := by
          rw [List.getLast_eq_getElem hne]
          congr 1
        exact hyeq ▸ hlast
    · push Not at h0
      right
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact h0
      · exact h0.trans (List.pairwise_iff_getElem.mp (fact_shape hf).1 0 i (by omega) hi hipos).le

/-- **One-Sided Pasting Lemma (Zero Cofinality):**
If `NoCrossingW b` holds, `Iio b` is nonempty, and every finite set `Fhigh ⊆ [b, ∞)` can be
positively reflected strictly into `(p, b)` for every `p < b` (with parameter `a`), then
`PosCoreI b`. -/
theorem posCoreI_of_noCrossingW_and_pos_serial_reflection {a b : Ω}
    (hne : ∃ x, x < b) (hnc : NoCrossingW b)
    (href : ∀ p < b, ∀ F : Finset Ω, (∀ q ∈ F, b ≤ q) →
      ∃ h : Ω → Ω, PosCopy a F h ∧ ∀ q ∈ F, p < h q ∧ h q < b) :
    PosCoreI b := by
  classical
  intro F
  let Flow : Finset Ω := F.filter (· < b)
  let Fhigh : Finset Ω := F.filter (b ≤ ·)
  have hFhigh : ∀ q ∈ Fhigh, b ≤ q := fun q hq => (Finset.mem_filter.mp hq).2
  have hp_exists : ∃ p < b, ∀ x ∈ Flow, x ≤ p := by
    rcases Flow.eq_empty_or_nonempty with hempty | hne_low
    · obtain ⟨x, hxb⟩ := hne
      exact ⟨x, hxb, fun y hy => by rw [hempty] at hy; exact absurd hy (Finset.notMem_empty y)⟩
    · exact ⟨Flow.max' hne_low, (Finset.mem_filter.mp (Finset.max'_mem Flow hne_low)).2,
        fun y hy => Finset.le_max' Flow y hy⟩
  obtain ⟨p, hpb, hFlow_le⟩ := hp_exists
  obtain ⟨h, ch, hh⟩ := href p hpb Fhigh hFhigh
  let g : Ω → Ω := fun x => if x < b then x else h x
  have hg_mono : ∀ u ∈ F, ∀ v ∈ F, u < v → g u < g v := by
    intro u hu v hv huv
    by_cases hub : u < b
    · by_cases hvb : v < b
      · simp [g, hub, hvb, huv]
      · simp only [g, hub, hvb, ↓reduceIte]
        have hv_mem : v ∈ Fhigh := Finset.mem_filter.mpr ⟨hv, not_lt.mp hvb⟩
        have hu_le : u ≤ p := hFlow_le u (Finset.mem_filter.mpr ⟨hu, hub⟩)
        exact hu_le.trans_lt (hh v hv_mem).1
    · have hvb : ¬ v < b := fun hlt => hub (huv.trans hlt)
      simp only [g, hub, hvb, ↓reduceIte]
      exact ch.1 u (Finset.mem_filter.mpr ⟨hu, not_lt.mp hub⟩)
        v (Finset.mem_filter.mpr ⟨hv, not_lt.mp hvb⟩) huv
  refine ⟨g, ⟨hg_mono, ?_, ?_⟩, ?_⟩
  · intro x _ hxb
    simp [g, hxb]
  · intro ys m hys hf
    by_cases hlen : ys.length < m + 2
    · exact (fact_iff_shape_of_len_lt (by simpa using hlen)).mpr
        ((shape_map_iff_of_strictMonoOn hg_mono hys).mp
          ((fact_iff_shape_of_len_lt hlen).mp hf))
    · push Not at hlen
      rcases hnc ys m hf hlen with hall_lt | hall_ge
      · have hmap : ys.map g = ys := by
          conv_rhs => rw [← List.map_id ys]
          exact List.map_congr_left fun y hy => by simp [g, hall_lt y hy]
        simpa [hmap] using hf
      · have hmap : ys.map g = ys.map h :=
          List.map_congr_left fun y hy => by simp [g, not_lt_of_ge (hall_ge y hy)]
        rw [hmap]
        exact ch.2.2 ys m (fun y hy => Finset.mem_filter.mpr ⟨hys y hy, hall_ge y hy⟩) hf
  · intro x hx
    by_cases hxb : x < b
    · simp [g, hxb]
    · simp only [g, hxb, ↓reduceIte]
      exact (hh x (Finset.mem_filter.mpr ⟨hx, not_lt.mp hxb⟩)).2

/-- **Zero-Cofinality Collapse at any stage `posNext a`:**
for every `a` with `(Set.Iio a).Countable`, `NoCrossingW (posNext a) → PosCoreI (posNext a)`
with NO cofinality hypothesis below `posNext a`. -/
theorem posCoreI_posNext_of_noCrossingW (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hnc : NoCrossingW (posNext a)) : PosCoreI (posNext a) := by
  rcases (posNext_spec reg ca).1.eq_or_lt with heq | hlt
  · exact heq ▸ (posNext_eq_iff reg ca).mp heq.symm
  · exact posCoreI_of_noCrossingW_and_pos_serial_reflection ⟨a, hlt⟩ hnc
      (fun p hp F hF => pos_serial_reflection_posNext reg ca hlt hp F hF)

/-- **Zero-Cofinality `RoofCrossFree` Collapse at `S_I^+`:**
`RoofCrossFree S_I^+ → S_I^+ = C_I^+` unconditionally in ZFC on any `Reg` well-order. -/
theorem posStageOneI_eq_leastPosCoreI_of_roofCrossFree (reg : Reg Ω)
    (hrc : RoofCrossFree (posStageOneI reg)) :
    posStageOneI reg = leastPosCoreI reg :=
  (posStageOneI_eq_leastPosCoreI_iff reg).mpr
    (posCoreI_posNext_of_noCrossingW reg (Iio_botI_countable reg)
      ((noCrossingW_iff_roofCrossFree_at_posStageOneI reg).mpr hrc))

theorem posStageOneI_eq_leastPosCoreI_of_noCrossingW (reg : Reg Ω)
    (hnc : NoCrossingW (posStageOneI reg)) :
    posStageOneI reg = leastPosCoreI reg :=
  posStageOneI_eq_leastPosCoreI_of_roofCrossFree reg (roofCrossFree_of_noCrossingW hnc)

/-- **All-Stage Zero-Cofinality Collapse (`posNext^[n + 1] botI = C_I^+`):**
for every `n : ℕ`, `NoCrossingW (posNext^[n + 1] botI) → posNext^[n + 1] botI = C_I^+`. -/
theorem iterPosNext_succ_eq_leastPosCoreI_of_noCrossingW (reg : Reg Ω) (n : ℕ)
    (hnc : NoCrossingW (posNext^[n + 1] (botI reg))) :
    posNext^[n + 1] (botI reg) = leastPosCoreI reg := by
  rw [iterPosNext_eq_leastPosCoreI_iff_posCoreI reg (n + 1)]
  rw [Function.iterate_succ_apply'] at hnc ⊢
  exact posCoreI_posNext_of_noCrossingW reg (Iio_iterPosNext_countable reg n) hnc

/-- **Unconditional Roof-Only Crossing Witness when `S_I^+ < C_I^+`:**
if `S_I^+ < C_I^+`, then there exists a nontrivial `Fact zs l` (`l + 2 ≤ zs.length`) with
`zs[0] < zs[l] < S_I^+ ≤ zs.getLast`. -/
theorem exists_roof_crossing_fact_of_posStageOneI_lt_leastPosCoreI (reg : Reg Ω)
    (hlt : posStageOneI reg < leastPosCoreI reg) :
    ∃ zs l, Fct zs l ∧ ∃ hl : l + 2 ≤ zs.length,
      zs[0]'(by omega) < posStageOneI reg ∧
      zs[l]'(by omega) < posStageOneI reg ∧
      posStageOneI reg ≤ zs.getLast (by intro h; simp [h] at hl) := by
  have hnot_rc : ¬ RoofCrossFree (posStageOneI reg) := fun hrc =>
    hlt.ne (posStageOneI_eq_leastPosCoreI_of_roofCrossFree reg hrc)
  unfold RoofCrossFree at hnot_rc
  push Not at hnot_rc
  obtain ⟨zs, l, hf, hl, hzl, hlast⟩ := hnot_rc
  have h0l : zs[0]'(by omega) < zs[l]'(by omega) :=
    List.pairwise_iff_getElem.mp (fact_shape hf).1 0 l (by omega) (by omega) (fact_shape hf).2.1
  exact ⟨zs, l, hf, hl, h0l.trans hzl, hzl, hlast⟩

end RoofCrossFreeCollapse


/-! ### Section 3: Signed-vs-Positive Interaction & Positive `NoCrossing`-Shift Commutation -/

section SignedPositiveInteraction

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **One-Sided Collapse at any signed stage `next a`:**
for every `a` with `(Set.Iio a).Countable`, `NoCrossingW (next a) → PosCoreI (next a)`
with NO cofinality hypothesis below `next a`. -/
theorem posCoreI_next_of_noCrossingW (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hnc : NoCrossingW (next a)) : PosCoreI (next a) := by
  rcases (next_spec reg ca).1.eq_or_lt with heq | hlt
  · exact heq ▸ posCoreI_of_coreI ((next_eq_iff reg ca).mp heq.symm)
  · exact posCoreI_of_noCrossingW_and_pos_serial_reflection ⟨a, hlt⟩ hnc
      (fun p hp F hF =>
        let ⟨h, ch, hh⟩ := signed_serial_reflection_next reg ca hlt hp F hF
        ⟨h, posCopy_of_copy ch, hh⟩)

/-- **Signed Stage-1 `NoCrossingW` forces `PosCoreI S_I`:**
unconditionally in ZFC, `NoCrossingW S_I → PosCoreI S_I` (with zero cofinality hypothesis). -/
theorem posCoreI_stageOneI_of_noCrossingW (reg : Reg Ω)
    (hnc : NoCrossingW (stageOneI reg)) : PosCoreI (stageOneI reg) :=
  posCoreI_next_of_noCrossingW reg (Iio_botI_countable reg) hnc

/-- **Signed Stage-1 `NoCrossingW` forces `C_I^+ ≤ S_I`:**
if `NoCrossingW S_I` holds, the least positive core point cannot exceed the signed stage-1 bound. -/
theorem leastPosCoreI_le_stageOneI_of_noCrossingW (reg : Reg Ω)
    (hnc : NoCrossingW (stageOneI reg)) : leastPosCoreI reg ≤ stageOneI reg :=
  leastPosCoreI_le reg (posCoreI_stageOneI_of_noCrossingW reg hnc)

/-- Contrapositively, if `S_I < C_I^+`, then `S_I` itself is crossed by a nontrivial `Fact`. -/
theorem not_noCrossingW_stageOneI_of_lt_leastPosCoreI (reg : Reg Ω)
    (hlt : stageOneI reg < leastPosCoreI reg) : ¬ NoCrossingW (stageOneI reg) :=
  fun hnc => not_lt_of_ge (leastPosCoreI_le_stageOneI_of_noCrossingW reg hnc) hlt

end SignedPositiveInteraction

section PositiveShiftCommutation

open LogicUnity.CrossRepo.ImageCoreOmegaPowOmegaCovers (NoCrossing)

private abbrev O := Ordinal.{0}
private noncomputable abbrev SIpos : O := posStageOneI reg_ordinal.{0}
private noncomputable abbrev CIpos : O := leastPosCoreI reg_ordinal.{0}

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

private lemma posStageOneI_eq_posNext_zero : SIpos = posNext (0 : O) := by
  simp [SIpos, posStageOneI, botI_ordinal]

private lemma posStageOneI_countable : (Set.Iio SIpos).Countable := by
  rw [posStageOneI_eq_posNext_zero]
  have h0 : (Set.Iio (0 : O)).Countable := by simp
  exact (posNext_spec reg_ordinal.{0} h0).2.2.1

/-- Shifting `PosCopy` upward across `(D₀ + 1) + ·` given `NoCrossing (D₀ + 1)`. -/
theorem posCopy_shift_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1))
    {F : Finset O} {h : O → O}
    (ch : PosCopy a ((F.filter ((D₀ + 1) ≤ ·)).image (· - (D₀ + 1))) h) :
    PosCopy ((D₀ + 1) + a) F (fun z => if z < D₀ + 1 then z else (D₀ + 1) + h (z - (D₀ + 1))) := by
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
  · intro ys m hysF hf
    by_cases hlen : ys.length < m + 2
    · exact (fact_iff_shape_of_len_lt (by simpa using hlen)).mpr
        ((shape_map_iff_of_strictMonoOn hf_mono hysF).mp
          ((fact_iff_shape_of_len_lt hlen).mp hf))
    · push Not at hlen
      rcases (noCrossingW_iff_noCrossing D).mpr hnc ys m hf hlen with hall_lt | hall_ge
      · have hmap : ys.map f = ys := by
          conv_rhs => rw [← List.map_id ys]
          exact List.map_congr_left fun y hy => by simp [f, hall_lt y hy]
        change Fct (ys.map f) m
        rw [hmap]
        exact hf
      · have hsub_Fhi : ∀ y ∈ ys.map (· - D), y ∈ Fhi := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact hmem_Fhi z (hysF z hz) (hall_ge z hz)
        have hfact_sub : Fct (ys.map (· - D)) m := by
          have h1 : Fct ((ys.map (· - D)).map (D + ·)) m := by
            rwa [map_sub_add_cancel hall_ge]
          exact (fact_map_add_iff_of_noCrossing_succ hnc (ys.map (· - D)) m).mp h1
        have hfact_h : Fct ((ys.map (· - D)).map h) m := ch.2.2 _ m hsub_Fhi hfact_sub
        have hmap_f : ys.map f = ((ys.map (· - D)).map h).map (D + ·) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun z hz => by
            simp [f, not_lt_of_ge (hall_ge z hz)]
        rw [hmap_f]
        exact (fact_map_add_iff_of_noCrossing_succ hnc ((ys.map (· - D)).map h) m).mpr hfact_h

/-- Unshifting `PosCopy` downward across `(D₀ + 1) + ·` given `NoCrossing (D₀ + 1)`. -/
theorem posCopy_unshift_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1))
    {F : Finset O} {h : O → O}
    (ch : PosCopy ((D₀ + 1) + a) (insert D₀ (F.image ((D₀ + 1) + ·))) h) :
    PosCopy a F (fun x => h ((D₀ + 1) + x) - (D₀ + 1)) ∧
      ∀ x ∈ F, D₀ + 1 ≤ h ((D₀ + 1) + x) := by
  classical
  let D : O := D₀ + 1
  let G : Finset O := insert D₀ (F.image (D + ·))
  have hD₀_lt : D₀ < D + a := (lt_add_one D₀).trans_le le_self_add
  have hD₀_fix : h D₀ = D₀ := ch.2.1 D₀ (Finset.mem_insert_self D₀ _) hD₀_lt
  have hge : ∀ x ∈ F, D ≤ h (D + x) := by
    intro x hx
    have hlt : D₀ < D + x := (lt_add_one D₀).trans_le le_self_add
    have hlt_h : D₀ < h (D + x) := by
      rw [← hD₀_fix]
      exact ch.1 D₀ (Finset.mem_insert_self D₀ _) (D + x)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)) hlt
    exact Order.succ_le_of_lt hlt_h
  refine ⟨⟨?_, ?_, ?_⟩, hge⟩
  · intro p hp q hq hpq
    exact sub_lt_sub_of_ge_of_lt (hge p hp)
      (ch.1 (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
        (D + q) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))
        ((add_lt_add_iff_left D).mpr hpq))
  · intro p hp hpa
    have hfix : h (D + p) = D + p :=
      ch.2.1 (D + p) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
        ((add_lt_add_iff_left D).mpr hpa)
    change h (D + p) - D = p
    rw [hfix, Ordinal.add_sub_cancel]
  · intro ys m hysF hf
    have h1 : Fct (ys.map (D + ·)) m :=
      (fact_map_add_iff_of_noCrossing_succ hnc ys m).mpr hf
    have h2 : Fct ((ys.map (D + ·)).map h) m :=
      ch.2.2 (ys.map (D + ·)) m (fun z hz => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hysF x hx))) h1
    have hmap : (ys.map (fun x => h (D + x) - D)).map (D + ·) = (ys.map (D + ·)).map h := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun x hx => by
        simp [Ordinal.add_sub_cancel_of_le (hge x (hysF x hx))]
    exact (fact_map_add_iff_of_noCrossing_succ hnc _ m).mp (hmap.symm ▸ h2)

/-- Exact shift equivalence for `PosCovers` across `(D₀ + 1) + ·`. -/
theorem posCovers_add_iff_of_noCrossing_succ {D₀ a b : O} (hnc : NoCrossing (D₀ + 1)) :
    PosCovers ((D₀ + 1) + a) ((D₀ + 1) + b) ↔ PosCovers a b := by
  classical
  let D : O := D₀ + 1
  constructor
  · intro hcov F
    obtain ⟨h, ch, hhlt⟩ := hcov (insert D₀ (F.image (D + ·)))
    obtain ⟨ch', hge⟩ := posCopy_unshift_of_noCrossing_succ hnc ch
    refine ⟨fun x => h (D + x) - D, ch', fun x hx => ?_⟩
    exact sub_lt_of_ge_of_lt_add (hge x hx)
      (hhlt (D + x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)))
  · intro hcov F
    let Fhi : Finset O := (F.filter (D ≤ ·)).image (· - D)
    obtain ⟨h, ch, hhlt⟩ := hcov Fhi
    refine ⟨fun z => if z < D then z else D + h (z - D),
      posCopy_shift_of_noCrossing_succ hnc ch, fun z hz => ?_⟩
    by_cases hzD : z < D
    · simp only [hzD, ↓reduceIte]
      exact hzD.trans_le le_self_add
    · simp only [hzD, ↓reduceIte]
      have hDz : D ≤ z := not_lt.mp hzD
      exact (add_lt_add_iff_left D).mpr
        (hhlt (z - D) (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hDz⟩, rfl⟩))

/-- `posNext` commutes with `(D₀ + 1) + ·` for every `NoCrossing` successor `D₀ + 1`. -/
theorem posNext_add_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1))
    (hcnt : (Set.Iio ((D₀ + 1) + a)).Countable) :
    posNext ((D₀ + 1) + a) = (D₀ + 1) + posNext a := by
  let D : O := D₀ + 1
  have hca : (Set.Iio a).Countable := by
    have hsub : (D + ·) '' Set.Iio a ⊆ Set.Iio (D + a) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (add_lt_add_iff_left D).mpr hx
    have hinj : Function.Injective (D + ·) := fun _ _ h => (add_right_inj D).mp h
    exact Set.countable_of_injective_of_countable_image hinj.injOn (hcnt.mono hsub)
  have hspec_a := posNext_spec reg_ordinal.{0} hca
  have hspec_Da := posNext_spec reg_ordinal.{0} hcnt
  apply le_antisymm
  · exact hspec_Da.2.2.2 (D + posNext a)
      ((add_le_add_iff_left D).mpr hspec_a.1)
      ((posCovers_add_iff_of_noCrossing_succ hnc).mpr hspec_a.2.1)
  · have hDle : D ≤ posNext (D + a) := le_self_add.trans hspec_Da.1
    have heq : D + (posNext (D + a) - D) = posNext (D + a) :=
      Ordinal.add_sub_cancel_of_le hDle
    have hale : a ≤ posNext (D + a) - D :=
      (add_le_add_iff_left D).mp (heq.symm ▸ hspec_Da.1)
    have hcov : PosCovers a (posNext (D + a) - D) :=
      (posCovers_add_iff_of_noCrossing_succ hnc).mp (heq.symm ▸ hspec_Da.2.1)
    have hle_sub : posNext a ≤ posNext (D + a) - D := hspec_a.2.2.2 _ hale hcov
    calc D + posNext a ≤ D + (posNext (D + a) - D) := (add_le_add_iff_left D).mpr hle_sub
      _ = posNext (D + a) := heq

/-- `PosCoreI` is shift-invariant under `(D₀ + 1) + ·` for every `NoCrossing` successor `D₀ + 1`. -/
theorem posCoreI_add_iff_of_noCrossing_succ {D₀ a : O} (hnc : NoCrossing (D₀ + 1)) :
    PosCoreI ((D₀ + 1) + a) ↔ PosCoreI a := by
  rw [posCoreI_iff_posCovers, posCoreI_iff_posCovers]
  exact posCovers_add_iff_of_noCrossing_succ hnc

/-- Zero-pinning-block equivalence at `S_I^+`: for `D₀ + 1 ≤ S_I^+` with `NoCrossing (D₀ + 1)`,
`PosCovers (D₀ + 1) S_I^+ ↔ (D₀ + 1) + S_I^+ = S_I^+`. -/
theorem posCovers_posStageOneI_iff_add_eq_of_noCrossing_succ {D₀ : O}
    (hnc : NoCrossing (D₀ + 1)) (hle : D₀ + 1 ≤ SIpos) :
    PosCovers (D₀ + 1) SIpos ↔ (D₀ + 1) + SIpos = SIpos := by
  have hcnt : (Set.Iio (D₀ + 1)).Countable :=
    countable_Iio_of_le hle posStageOneI_countable
  have hnext : posNext (D₀ + 1) = (D₀ + 1) + SIpos := by
    have h1 := posNext_add_of_noCrossing_succ hnc (a := (0 : O)) (by simpa using hcnt)
    simpa [posStageOneI_eq_posNext_zero] using h1
  constructor
  · intro hcov
    have hle1 : (D₀ + 1) + SIpos ≤ SIpos := by
      rw [← hnext]
      exact (posNext_spec reg_ordinal.{0} hcnt).2.2.2 SIpos hle hcov
    exact le_antisymm hle1 le_add_self
  · intro heq
    have hcov_next : PosCovers (D₀ + 1) (posNext (D₀ + 1)) :=
      (posNext_spec reg_ordinal.{0} hcnt).2.1
    rwa [hnext, heq] at hcov_next

/-- Left absorption of `C_I^+`: every `NoCrossing` successor `D₀ + 1 < C_I^+` satisfies
`(D₀ + 1) + C_I^+ = C_I^+`. -/
theorem add_leastPosCoreI_eq_of_noCrossing_succ {D₀ : O}
    (hnc : NoCrossing (D₀ + 1)) (hlt : D₀ + 1 < CIpos) :
    (D₀ + 1) + CIpos = CIpos := by
  have hpos : PosCoreI (CIpos - (D₀ + 1)) :=
    (posCoreI_add_iff_of_noCrossing_succ hnc).mp
      (by rw [Ordinal.add_sub_cancel_of_le hlt.le]; exact leastPosCoreI_posCoreI reg_ordinal.{0})
  have hle : CIpos ≤ CIpos - (D₀ + 1) := leastPosCoreI_le reg_ordinal.{0} hpos
  have h1 : (D₀ + 1) + CIpos ≤ CIpos := by
    calc (D₀ + 1) + CIpos ≤ (D₀ + 1) + (CIpos - (D₀ + 1)) := (add_le_add_iff_left _).mpr hle
      _ = CIpos := Ordinal.add_sub_cancel_of_le hlt.le
  exact le_antisymm h1 le_add_self

end PositiveShiftCommutation


/-! ### Section 4: Absolute Countable Invariance of `PosCoreI` and `C_I^+` -/

section PositiveCoreInvariance

section InitialSegment

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {Λ : Type v} [LinearOrder Λ] [WellFoundedLT Λ]
variable {f : Ω → Λ}

/-- **A positive core point with countably many predecessors goes to a positive core point
under any initial-segment embedding between `Reg` well-orders.** -/
theorem posCore_fwd (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) {a : Ω} (ca : (Set.Iio a).Countable) (core : PosCoreI a) :
    PosCoreI (f a) := by
  classical
  intro F'
  have fi := fun zs l => fact_initial mono init (reg_nomax regΩ) zs l
  obtain ⟨h₁, c₁, cnt⟩ := reflect regΛ (iio_countable mono init ca) F'
  have r₁ : ∀ p ∈ F', h₁ p ∈ Set.range f := fun p hp =>
    countable_mem_range mono init regΩ (cnt p hp)
  let k : Λ → Ω := fun p => inv f a (h₁ p)
  have fk : ∀ p ∈ F', f (k p) = h₁ p := fun p hp => f_inv a (r₁ p hp)
  let F : Finset Ω := F'.image k
  obtain ⟨h₂, c₂, lt₂⟩ := core F
  refine ⟨fun p => f (h₂ (k p)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono
    apply c₂.1 _ (Finset.mem_image_of_mem k hp) _ (Finset.mem_image_of_mem k hq)
    apply mono.lt_iff_lt.mp
    rw [fk p hp, fk q hq]
    exact c₁.1 p hp q hq pq
  · intro p hp pa
    have e₁ := c₁.2.1 p hp pa
    obtain ⟨x, rfl⟩ := init a p pa
    have xa : x < a := mono.lt_iff_lt.mp pa
    have kx : k (f x) = x := by
      change inv f a (h₁ (f x)) = x
      rw [e₁, inv_f mono]
    have xm : x ∈ F := Finset.mem_image.mpr ⟨f x, hp, kx⟩
    change f (h₂ (k (f x))) = f x
    rw [kx, c₂.2.1 x xm xa]
  · intro ys m sub hf
    have e1 : (ys.map k).map f = ys.map h₁ := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => fk p (sub p hp)
    have e2 : ys.map (fun p => f (h₂ (k p))) = ((ys.map k).map h₂).map f := by
      rw [List.map_map, List.map_map]
      rfl
    have hf1 : Fct (ys.map h₁) m := (c₁.2.2 ys m sub).mp hf
    have hf2 : Fct (ys.map k) m := (fi (ys.map k) m).mpr (e1.symm ▸ hf1)
    have hf3 : Fct ((ys.map k).map h₂) m := c₂.2.2 (ys.map k) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem k (sub p hp)) hf2
    rw [e2]
    exact (fi _ m).mp hf3
  · intro p hp
    exact mono (lt₂ _ (Finset.mem_image_of_mem k hp))

/-- **A point whose image under an initial-segment embedding is a positive core point is itself
a positive core point.** -/
theorem posCore_bwd (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (nomax : ∀ x : Ω, ∃ y, x < y) {a : Ω} (core : PosCoreI (f a)) : PosCoreI a := by
  classical
  intro F
  have fi := fun zs l => fact_initial mono init nomax zs l
  obtain ⟨h', c', lt'⟩ := core (F.image f)
  have r : ∀ p ∈ F, h' (f p) ∈ Set.range f := fun p hp =>
    init a _ (lt' _ (Finset.mem_image_of_mem f hp))
  let h : Ω → Ω := fun p => inv f a (h' (f p))
  have fh : ∀ p ∈ F, f (h p) = h' (f p) := fun p hp => f_inv a (r p hp)
  refine ⟨h, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp q hq pq
    apply mono.lt_iff_lt.mp
    rw [fh p hp, fh q hq]
    exact c'.1 _ (Finset.mem_image_of_mem f hp) _ (Finset.mem_image_of_mem f hq) (mono pq)
  · intro p hp pa
    apply mono.injective
    rw [fh p hp]
    exact c'.2.1 _ (Finset.mem_image_of_mem f hp) (mono pa)
  · intro ys m sub hf
    have e : (ys.map f).map h' = (ys.map h).map f := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p hp => (fh p (sub p hp)).symm
    have hf1 : Fct (ys.map f) m := (fi ys m).mp hf
    have hf2 : Fct ((ys.map f).map h') m := c'.2.2 (ys.map f) m (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_image_of_mem f (sub p hp)) hf1
    exact (fi (ys.map h) m).mpr (e ▸ hf2)
  · intro p hp
    apply mono.lt_iff_lt.mp
    rw [fh p hp]
    exact lt' _ (Finset.mem_image_of_mem f hp)

/-- **The least positive core point `C_I^+` is preserved by every initial-segment embedding
between `Reg` well-orders.** -/
theorem leastPosCore_initial (mono : StrictMono f) (init : ∀ a p, p < f a → p ∈ Set.range f)
    (regΩ : Reg Ω) (regΛ : Reg Λ) :
    f (leastPosCoreI regΩ) = leastPosCoreI regΛ := by
  have hfwd : PosCoreI (f (leastPosCoreI regΩ)) :=
    posCore_fwd mono init regΩ regΛ (Iio_leastPosCoreI_countable regΩ) (leastPosCoreI_posCoreI regΩ)
  apply le_antisymm
  · by_contra nle
    have lt : leastPosCoreI regΛ < f (leastPosCoreI regΩ) := not_le.mp nle
    obtain ⟨x, hx⟩ := init (leastPosCoreI regΩ) (leastPosCoreI regΛ) lt
    have hpos_x : PosCoreI x := posCore_bwd mono init (reg_nomax regΩ) (hx ▸ leastPosCoreI_posCoreI regΛ)
    have xlt : x < leastPosCoreI regΩ := mono.lt_iff_lt.mp (hx.symm ▸ lt)
    exact absurd (leastPosCoreI_le regΩ hpos_x) (not_le.mpr xlt)
  · exact leastPosCoreI_le regΛ hfwd

end InitialSegment

section AbsoluteAndSeeds

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **A point below which positive core points are cofinal is a positive core point.** -/
theorem posCore_of_cofinal {a : Ω} (one : ∃ c, PosCoreI c ∧ c ≤ a)
    (cof : ∀ p < a, ∃ c, PosCoreI c ∧ p < c ∧ c ≤ a) : PosCoreI a := by
  intro F
  have key : ∃ c, PosCoreI c ∧ c ≤ a ∧ ∀ p ∈ F, p < a → p < c := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨c, k, le⟩ := one
      exact ⟨c, k, le, by simp⟩
    | insert q F _ ih =>
      obtain ⟨c, k, le, hc⟩ := ih
      by_cases qa : q < a
      · obtain ⟨c', k', qc, le'⟩ := cof q qa
        rcases le_total c c' with h | h
        · refine ⟨c', k', le', fun p hp pa => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact qc
          · exact (hc p hp pa).trans_le h
        · refine ⟨c, k, le, fun p hp pa => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact qc.trans_le h
          · exact hc p hp pa
      · refine ⟨c, k, le, fun p hp pa => ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact absurd pa qa
        · exact hc p hp pa
  obtain ⟨c, k, le, hc⟩ := key
  obtain ⟨h, ch, lt⟩ := k F
  exact ⟨h, ⟨ch.1, fun p hp pa => ch.2.1 p hp (hc p hp pa), ch.2.2⟩,
    fun p hp => (lt p hp).trans_le le⟩

/-- **Absolute ZFC Ordinal Invariance of `C_I^+`:**
in every `Reg` well-order `Ω`, the order-type of `leastPosCoreI reg` equals
`leastPosCoreI reg_ordinal.{u}`. -/
theorem leastPosCore_typein (reg : Reg Ω) :
    Ordinal.typein (α := Ω) (· < ·) (leastPosCoreI reg) = leastPosCoreI reg_ordinal.{u} := by
  haveI : IsWellOrder Ω (· < ·) := {}
  have gmono : StrictMono fun x : Ω => (Ordinal.typein (α := Ω) (· < ·) x : Ordinal.{u}) :=
    fun a b h => (Ordinal.typein_lt_typein (· < ·)).mpr h
  have ginit : ∀ a p, p < (Ordinal.typein (α := Ω) (· < ·) a : Ordinal.{u}) →
      p ∈ Set.range fun x : Ω => (Ordinal.typein (α := Ω) (· < ·) x : Ordinal.{u}) :=
    fun a p h => Ordinal.typein_surj (· < ·) (h.trans (Ordinal.typein_lt_type (· < ·) a))
  exact leastPosCore_initial gmono ginit reg reg_ordinal

/-- **Normal-Measure Ultrapower Invariance of `PosCoreI`:**
a point is a positive core point iff its constant image `konst M a` in `IterUlt M` is. -/
theorem posCoreI_konst_iff {M : NormalMeasure Ω} (a : Ω) :
    PosCoreI a ↔ PosCoreI (konst M a) := by
  classical
  constructor
  · intro core F
    obtain ⟨g, gm, gc, gf⟩ := seed_copy (M := M) F
    obtain ⟨h, ch, lt⟩ := core (F.image g)
    refine ⟨fun p => konst M (h (g p)), ⟨fun p hp q hq pq => ?_, fun p hp pa => ?_,
      fun ys m sub hf => ?_⟩, fun p hp => (konst_lt _ _).mpr (lt _ (Finset.mem_image_of_mem g hp))⟩
    · exact (konst_lt _ _).mpr (ch.1 _ (Finset.mem_image_of_mem g hp) _
        (Finset.mem_image_of_mem g hq) (gm p hp q hq pq))
    · obtain ⟨b, rfl⟩ := const_of_lt_seed (pa.trans (konst_lt_seed a 0))
      have gb : g (konst M b) = b := gc _ hp b rfl
      have ba : b < a := (konst_lt _ _).mp pa
      change konst M (h (g (konst M b))) = konst M b
      rw [gb, ch.2.1 b (by rw [← gb]; exact Finset.mem_image_of_mem g hp) ba]
    · have e : ys.map (fun p => konst M (h (g p))) = (((ys.map g).map h).map (konst M)) := by
        rw [List.map_map, List.map_map]
        rfl
      rw [e, fact_konst]
      exact ch.2.2 (ys.map g) m (fun y hy => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_image_of_mem g (sub p hp)) ((gf ys m sub).mp hf)
  · intro core G
    obtain ⟨h', ch, lt⟩ := core (G.image (konst M))
    have cst : ∀ b ∈ G, ∃ c, h' (konst M b) = konst M c := fun b hb =>
      const_of_lt_seed ((lt _ (Finset.mem_image_of_mem _ hb)).trans (konst_lt_seed a 0))
    let h : Ω → Ω := fun b => if hb : b ∈ G then (cst b hb).choose else b
    have hh : ∀ b ∈ G, konst M (h b) = h' (konst M b) := fun b hb => by
      simp only [h, dif_pos hb]
      exact (cst b hb).choose_spec.symm
    refine ⟨h, ⟨fun p hp q hq pq => ?_, fun p hp pa => ?_, fun ys m sub hf => ?_⟩, fun p hp => ?_⟩
    · apply (konst_lt (M := M) _ _).mp
      rw [hh p hp, hh q hq]
      exact ch.1 _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
        ((konst_lt _ _).mpr pq)
    · apply konst_inj (M := M)
      rw [hh p hp]
      exact ch.2.1 _ (Finset.mem_image_of_mem _ hp) ((konst_lt _ _).mpr pa)
    · have e : (ys.map (konst M)).map h' = (ys.map h).map (konst M) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun b hb => (hh b (sub b hb)).symm
      have hf1 : Fct (ys.map (konst M)) m := (fact_konst (M := M) ys m).mpr hf
      have hf2 : Fct ((ys.map (konst M)).map h') m := ch.2.2 (ys.map (konst M)) m (fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact Finset.mem_image_of_mem _ (sub b hb)) hf1
      exact (fact_konst (M := M) (ys.map h) m).mp (e ▸ hf2)
    · apply (konst_lt (M := M) _ _).mp
      rw [hh p hp]
      exact lt _ (Finset.mem_image_of_mem _ hp)

/-- **The least positive core point of `IterUlt M` is `konst M C_I^+`.** -/
theorem leastPosCore_konst {M : NormalMeasure Ω} (reg : Reg Ω) :
    PosCoreI (konst M (leastPosCoreI reg)) ∧
      ∀ c : IterUlt M, PosCoreI c → konst M (leastPosCoreI reg) ≤ c := by
  refine ⟨(posCoreI_konst_iff (M := M) (leastPosCoreI reg)).mp (leastPosCoreI_posCoreI reg),
    fun c cc => ?_⟩
  by_contra nle
  have lt : c < konst M (leastPosCoreI reg) := not_le.mp nle
  obtain ⟨b, rfl⟩ := const_of_lt_seed (lt.trans (konst_lt_seed (leastPosCoreI reg) 0))
  exact absurd (leastPosCoreI_le reg ((posCoreI_konst_iff (M := M) b).mpr cc))
    (not_le.mpr ((konst_lt _ _).mp lt))

end AbsoluteAndSeeds

end PositiveCoreInvariance

/-! ### Section 5: `R1Calculator` Kernel Checks (`by decide`) -/

section R1Checks

open R1Calculator

private def oOmegaSq : ONote := ONote.oadd (ONote.ofNat 2) 1 (ONote.ofNat 0)
private def oOmegaSqAdd2 : ONote := ONote.oadd (ONote.ofNat 2) 1 (ONote.ofNat 2)
private def oOmegaSqAdd3 : ONote := ONote.oadd (ONote.ofNat 2) 1 (ONote.ofNat 3)
private def oOmegaPowOmega : ONote := ONote.oadd ONote.omega 1 (ONote.ofNat 0)
private def oOmegaPowOmegaAddOmegaAdd1 : ONote :=
  ONote.oadd ONote.omega 1 (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1))
private def oOmegaPowOmegaAddOmegaAdd2 : ONote :=
  ONote.oadd ONote.omega 1 (ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 2))

/-- Kernel-checked `R1Calculator` checks below `ε₀`: `endpoint` and `intervalCheck` at `ω²`
(`endpoint = ω² + 2`) and `ω^ω` (`endpoint = ω^ω + ω + 1`), corroborating the `R₁` crossing
roofs at those thresholds. -/
theorem r1check_positive_thresholds :
    endpoint oOmegaSq = oOmegaSqAdd2 ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd3, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaAddOmegaAdd1 ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaAddOmegaAdd2, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCorePosCollapse

#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.pos_serial_reflection_posNext
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.pos_serial_reflection_posStageOneI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.exists_least_failing_pos_param_covBy
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.fact_pivot_lt_posNext
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.fact_pivot_lt_posStageOneI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.noCrossingW_iff_roofCrossFree_at_posStageOneI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.noCrossingW_iff_roofCrossFree_at_leastPosCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCoreI_posNext_of_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posStageOneI_eq_leastPosCoreI_of_roofCrossFree
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.iterPosNext_succ_eq_leastPosCoreI_of_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.exists_roof_crossing_fact_of_posStageOneI_lt_leastPosCoreI
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCoreI_next_of_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCoreI_stageOneI_of_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.leastPosCoreI_le_stageOneI_of_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCovers_add_iff_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posNext_add_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCoreI_add_iff_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCovers_posStageOneI_iff_add_eq_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.add_leastPosCoreI_eq_of_noCrossing_succ
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCore_fwd
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCore_bwd
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.leastPosCore_initial
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCore_of_cofinal
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.leastPosCore_typein
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.posCoreI_konst_iff
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.leastPosCore_konst
#print axioms LogicUnity.CrossRepo.ImageCorePosCollapse.r1check_positive_thresholds
