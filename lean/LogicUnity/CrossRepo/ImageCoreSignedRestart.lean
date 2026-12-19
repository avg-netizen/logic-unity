import LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
import LogicUnity.CrossRepo.ImageCoreCoordMinClosure
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Signed Restart Law (`SignedRelCutAt`),
# Pinning-Free Collapse `S_I = C_I`, Exact Stand-In Splice Equivalence,
# All-Stage Generalization, and Unconditional `NoCrossing` / `Ordinal.{0}` Landmarks

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, signed `I`-side
`S_I = C_I` / `Covers S_I S_I` in `ImageCore`), porting and sharpening the `A-R1604`
(`JointPinsOpusRestart`) restart-law architecture to the **signed** `SubtleOmega.Fact` setting.

All results are unconditional in ZFC (no normal measure, no large-cardinal hypothesis, and no
`PLAllI` or `PinnedDownI` hypothesis) and hold in any `Reg` well-order `(Ω, <)` (with concrete
`Ordinal.{0}` specializations and `R1Calculator` kernel checks below `ε₀`).

## Main results

1. **`LimitOfTopsNext` / `LimitOfTopsI` and Pinning-Free Signed Stand-In Pullback:**
   - `LimitOfTopsNext a D` (and `LimitOfTopsI reg D := LimitOfTopsNext (botI reg) D`):
     `LeastTopTypeParam a` values are cofinal below `D` with room above them.
   - `limitOfTopsNext_next`, `limitOfTopsI_stageOneI`: holds unconditionally at every advancing
     stage `next a` (and at `S_I`).
   - `le_next_of_limitOfTopsNext`, `le_stageOneI_of_limitOfTopsI`, `limitOfTopsNext_not_covBy`.
   - `exists_standIn_copy_below_next` & `exists_standIn_copy_below_stageOneI`: given
     `LimitOfTopsNext a D`, any `b < D`, and any finite `R ⊆ Ici D`, there exist a stand-in
     `w ∈ (b, D)` and a signed copy `Copy a (insert w R) g` strictly below `next a` with `b < g w`.
     Uses `LeastTopTypeParam` directly — **no pinning hypothesis**.

2. **Signed Restart Laws (`SignedRelCutNext`, `SignedRelCutAtNext`, `SignedRelCutI`, `SignedRelCutAt`)
   and Pinning-Free Collapse:**
   - `MixedFactPreserved D g L R`: the spliced map `φ x := if x < D then x else g x` preserves
     and reflects all nontrivial (`m + 2 ≤ ys.length`) strictly increasing mixed `Fact`s on `L ∪ R`.
   - `SignedRelCutAtNext a B D` (with `SignedRelCutAt reg D := SignedRelCutAtNext (botI reg) (stageOneI reg) D`):
     for every finite `L ⊆ Iio D`, there is a guard `b < D` above `L` such that for every stand-in
     `w ∈ (b, D)`, every finite `R ⊆ Ici D`, and every `Copy a (insert w R) g` strictly below `B`
     with `b < g w`, `MixedFactPreserved D g L R` holds.
   - `SignedRelCutI reg D`: stronger unguarded version (`b = max L` works directly).
   - `covers_next_of_signedRelCutAtNext`: `SignedRelCutAtNext a (next a) D ∧ LimitOfTopsNext a D → Covers D (next a)`.
   - **`stageOneI_eq_leastCoreI_of_signedRelCutAt`:** `SignedRelCutAt reg S_I → S_I = C_I` (and
     `S_I = S_min^I = C_I`, **no pinning, no `PLAllI`, no `NoCrossingW`**).
   - **`coreI_next_of_signedRelCutAtNext` & `iterNext_succ_eq_leastCoreI_of_signedRelCutAtNext`:**
     all-stage collapse at every `next^[n + 1] botI`.
   - **`stageOneI_eq_leastCoreI_of_cofinal_signedRelCutAt`:** cofinal closure of signed restart cuts
     below `S_I` implies `S_I = C_I`.
   - **`exists_signedRelCutAt_desert_of_stageOneI_lt_leastCoreI`:** unconditional restart-desert
     theorem when `S_I < C_I`.

3. **Exact (`↔`) Characterizations of `S_I = C_I` and Stand-In Sharpness:**
   - `SignedSpliceExists reg D`: existential signed stand-in splice law at `D`.
   - **`stageOneI_eq_leastCoreI_iff_signedSpliceExists`:** `S_I = C_I ↔ SignedSpliceExists reg S_I`.
   - `SuccParamLiftI reg`: one-step `CovBy` parameter-lifting below `S_I`.
   - **`stageOneI_eq_leastCoreI_iff_succParamLiftI`:** `S_I = C_I ↔ SuccParamLiftI reg`.
   - **`standIn_at_cut_fails_on_I`:** exact `I`-side analogue of `relativize_at_reach_source_fails`:
     a stand-in `w ≥ S_I` cannot simultaneously be pushed `≥ S_I` and mapped strictly below `S_I`,
     and at any `CoreI B` with `B ⋖ b`, `Covers B B` holds while `Covers b B` fails (`F = {B}`).

4. **Strict Generalization of `NoCrossingW`-Collapse and Concrete `Ordinal.{0}` Landmarks:**
   - `signedRelCutAtNext_of_noCrossing_and_cofinal_below`: `NoCrossingW D` + cofinal
     `NoCrossingBelow B` below `D` implies `SignedRelCutAtNext a B D` — so
     `ImageCoreNoCrossingCollapse` is a strict special case of the signed restart theorem.
   - `omega_le_head_of_fact_nontrivial`: on `Ordinal.{0}`, no nontrivial `Fact ys l` starts below `ω`.
   - `noCrossingW_of_le_omega`, `limitOfTopsI_omega`, `signedRelCutAt_omega`,
     `covers_omega_stageOneI`, `signedRelCutAt_omega_pow_omega`,
     `signedRelCutAt_omega_pow_omega_add_one`:
     unconditional ZFC verification of `SignedRelCutAt` at `ω`, `ω^ω`, and `ω^(ω + 1)`.

5. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCoreSignedRestart

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCoreCoordMinClosure
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact

/-! ### 1. `LimitOfTopsNext` / `LimitOfTopsI` and Pinning-Free Signed Stand-In Pullback -/

section LimitOfTops

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- `LeastTopTypeParam a` values are cofinal below `D`, each with a stand-in strictly between
it and `D`. -/
def LimitOfTopsNext (a D : Ω) : Prop :=
  ∀ x < D, ∃ (G : Finset Ω) (t w : Ω),
    LeastTopTypeParam a G t ∧ x ≤ t ∧ t < w ∧ w < D

/-- Stage-1 (`a = botI reg`) specialization of `LimitOfTopsNext`. -/
def LimitOfTopsI (reg : Reg Ω) (D : Ω) : Prop :=
  LimitOfTopsNext (botI reg) D

/-- Every advancing stage `next a` (`a < next a`) unconditionally satisfies `LimitOfTopsNext a`. -/
theorem limitOfTopsNext_next (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hlt : a < next a) : LimitOfTopsNext a (next a) := by
  intro x hx
  obtain ⟨G, t, ht, hxt⟩ := (Iio_next_eq_leastTopTypeParam reg ca hlt x).mp hx
  have ht_lt : t < next a := leastTopTypeParam_lt_of_covers (next_spec reg ca).2.1 ht
  have hnc : ¬ (t ⋖ next a) := next_not_covBy_of_lt reg ca hlt
  have hex : ∃ w, t < w ∧ w < next a := by
    by_contra hno
    push Not at hno
    exact hnc ⟨ht_lt, fun c htc hcS => (not_lt_of_ge (hno c htc)) hcS⟩
  obtain ⟨w, htw, hwS⟩ := hex
  exact ⟨G, t, w, ht, hxt, htw, hwS⟩

/-- Stage 1 (`S_I`) unconditionally satisfies `LimitOfTopsI`. -/
theorem limitOfTopsI_stageOneI (reg : Reg Ω) : LimitOfTopsI reg (stageOneI reg) :=
  limitOfTopsNext_next reg (Iio_botI_countable reg) (botI_lt_stageOneI reg)

/-- Any cut satisfying `LimitOfTopsNext a D` lies `≤ next a`. -/
theorem le_next_of_limitOfTopsNext (reg : Reg Ω) {a D : Ω} (ca : (Set.Iio a).Countable)
    (hlim : LimitOfTopsNext a D) : D ≤ next a := by
  by_contra hlt
  obtain ⟨G, t, -, ht, hle, -, -⟩ := hlim (next a) (not_le.mp hlt)
  exact not_lt_of_ge hle (leastTopTypeParam_lt_of_covers (next_spec reg ca).2.1 ht)

/-- Any cut satisfying `LimitOfTopsI reg D` lies `≤ S_I`. -/
theorem le_stageOneI_of_limitOfTopsI (reg : Reg Ω) {D : Ω} (hlim : LimitOfTopsI reg D) :
    D ≤ stageOneI reg :=
  le_next_of_limitOfTopsNext reg (Iio_botI_countable reg) hlim

/-- A cut satisfying `LimitOfTopsNext a D` has no immediate predecessor. -/
theorem limitOfTopsNext_not_covBy {a D : Ω} (hlim : LimitOfTopsNext a D) (x : Ω) :
    ¬ (x ⋖ D) := by
  intro hcov
  obtain ⟨-, t, w, -, hxt, htw, hwD⟩ := hlim x hcov.1
  exact hcov.2 (hxt.trans_lt htw) hwD

/-- **Pinning-Free Signed Stand-In Pullback below `next a`:**
given `LimitOfTopsNext a D`, any guard `b < D`, and any finite `R`, there exist a
stand-in `w ∈ (b, D)` and a signed copy `Copy a (insert w R) g` strictly below `next a` with
`b < g w`. No pinning hypothesis is used. -/
theorem exists_standIn_copy_below_next (reg : Reg Ω) {a D : Ω}
    (ca : (Set.Iio a).Countable)
    (hlim : LimitOfTopsNext a D)
    {b : Ω} (hbD : b < D)
    (R : Finset Ω) :
    ∃ (w : Ω) (g : Ω → Ω),
      b < w ∧ w < D ∧
      Copy a (insert w R) g ∧
      b < g w ∧
      ∀ p ∈ insert w R, g p < next a := by
  classical
  obtain ⟨G, t, w, ht, hbt, htw, hwD⟩ := hlim b hbD
  obtain ⟨g₀, cg₀, hg₀le⟩ := ht.1
  obtain ⟨x₀, hx₀, htx₀⟩ := ht.2 g₀ cg₀
  have hg₀x₀ : g₀ x₀ = t := le_antisymm (hg₀le x₀ hx₀) htx₀
  let G₀ : Finset Ω := G.image g₀
  have htG₀ : t ∈ G₀ := hg₀x₀ ▸ Finset.mem_image_of_mem g₀ hx₀
  let H : Finset Ω := insert w (G₀ ∪ R)
  obtain ⟨g, cg, hglt⟩ := (next_spec reg ca).2.1 H
  have hcomp : Copy a G (g ∘ g₀) :=
    cg₀.comp (fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left R (Finset.mem_image_of_mem g₀ hx))) cg
  obtain ⟨x, hx, htx⟩ := ht.2 (g ∘ g₀) hcomp
  have hg_le_gt : g (g₀ x) ≤ g t := by
    rcases (hg₀le x hx).eq_or_lt with heq | hlt
    · rw [heq]
    · exact (cg.1 (g₀ x) (Finset.mem_insert_of_mem (Finset.mem_union_left R (Finset.mem_image_of_mem g₀ hx)))
        t (Finset.mem_insert_of_mem (Finset.mem_union_left R htG₀)) hlt).le
  have hgt_lt_gw : g t < g w :=
    cg.1 t (Finset.mem_insert_of_mem (Finset.mem_union_left R htG₀))
      w (Finset.mem_insert_self w _) htw
  have hbgw : b < g w := (hbt.trans (htx.trans hg_le_gt)).trans_lt hgt_lt_gw
  have hsub : insert w R ⊆ H := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpR
    · exact Finset.mem_insert_self p _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right G₀ hpR)
  exact ⟨w, g, hbt.trans_lt htw, hwD, copy_mono_subset cg hsub, hbgw, fun p hp => hglt p (hsub hp)⟩

/-- Stage-1 (`a = botI reg`) specialization of `exists_standIn_copy_below_next`. -/
theorem exists_standIn_copy_below_stageOneI (reg : Reg Ω) {D : Ω}
    (hlim : LimitOfTopsI reg D) {b : Ω} (hbD : b < D)
    (R : Finset Ω) :
    ∃ (w : Ω) (g : Ω → Ω),
      b < w ∧ w < D ∧
      Copy (botI reg) (insert w R) g ∧
      b < g w ∧
      ∀ p ∈ insert w R, g p < stageOneI reg :=
  exists_standIn_copy_below_next reg (Iio_botI_countable reg) hlim hbD R

end LimitOfTops

/-! ### 2. Signed Restart Laws (`SignedRelCutAtNext`, `SignedRelCutI`) and Pinning-Free Collapse -/

section SignedRestart

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The spliced map `φ x := if x < D then x else g x` preserves and reflects all nontrivial
(`m + 2 ≤ ys.length`) strictly increasing mixed `SubtleOmega.Fact`s straddling `D` inside `L ∪ R`. -/
def MixedFactPreserved (D : Ω) (g : Ω → Ω) (L R : Finset Ω) : Prop :=
  let φ : Ω → Ω := fun x => if x < D then x else g x
  ∀ (ys : List Ω) (m : ℕ),
    (∀ y ∈ ys, y ∈ L ∪ R) →
    ys.Pairwise (· < ·) →
    m + 2 ≤ ys.length →
    (∃ y ∈ ys, y < D) →
    (∃ y ∈ ys, D ≤ y) →
    (Fct ys m ↔ Fct (ys.map φ) m)

/-- **Splice Assembly Lemma (signed `I`-side):**
if `L ⊆ Iio D`, `R ⊆ Ici D`, `g` is a `Copy a R g` (with `a ≤ D` or even any `a`) satisfying
`∀ x ∈ L, ∀ y ∈ R, x < g y`, and `MixedFactPreserved D g L R` holds, then the spliced map
`φ x := if x < D then x else g x` is a complete signed copy `Copy D (L ∪ R) φ`. -/
theorem copy_splice_of_mixedFactPreserved {a D : Ω} {L R : Finset Ω} {g : Ω → Ω}
    (hL : ∀ x ∈ L, x < D)
    (hR : ∀ y ∈ R, D ≤ y)
    (hg : Copy a R g)
    (hsep : ∀ x ∈ L, ∀ y ∈ R, x < g y)
    (hmix : MixedFactPreserved D g L R) :
    Copy D (L ∪ R) (fun x => if x < D then x else g x) := by
  classical
  let φ : Ω → Ω := fun x => if x < D then x else g x
  have hmono : ∀ p ∈ L ∪ R, ∀ q ∈ L ∪ R, p < q → φ p < φ q := by
    intro p hp q hq pq
    by_cases hpD : p < D <;> by_cases hqD : q < D
    · simp only [φ, if_pos hpD, if_pos hqD]; exact pq
    · simp only [φ, if_pos hpD, if_neg hqD]
      have hpL : p ∈ L := by
        rcases Finset.mem_union.mp hp with h | h
        · exact h
        · exact absurd hpD (not_lt.mpr (hR p h))
      have hqR : q ∈ R := by
        rcases Finset.mem_union.mp hq with h | h
        · exact absurd (hL q h) hqD
        · exact h
      exact hsep p hpL q hqR
    · exact absurd (pq.trans hqD) hpD
    · simp only [φ, if_neg hpD, if_neg hqD]
      have hpR : p ∈ R := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd (hL p h) hpD
        · exact h
      have hqR : q ∈ R := by
        rcases Finset.mem_union.mp hq with h | h
        · exact absurd (hL q h) hqD
        · exact h
      exact hg.1 p hpR q hqR pq
  have hfix : ∀ p ∈ L ∪ R, p < D → φ p = p := fun p _ hpD => if_pos hpD
  refine ⟨hmono, hfix, fun ys m hys => ?_⟩
  by_cases hall_low : ∀ y ∈ ys, y < D
  · have hmap : ys.map φ = ys := by
      have h1 : ys.map φ = ys.map id := List.map_congr_left fun y hy => if_pos (hall_low y hy)
      simpa using h1
    rw [hmap]
  by_cases hall_high : ∀ y ∈ ys, D ≤ y
  · have hmap : ys.map φ = ys.map g :=
      List.map_congr_left fun y hy => if_neg (not_lt.mpr (hall_high y hy))
    have hysR : ∀ y ∈ ys, y ∈ R := by
      intro y hy
      rcases Finset.mem_union.mp (hys y hy) with h | h
      · exact absurd (hL y h) (not_lt.mpr (hall_high y hy))
      · exact h
    rw [hmap]
    exact hg.2.2 ys m hysR
  push Not at hall_low hall_high
  obtain ⟨y₂, hy₂, hDy₂⟩ := hall_low
  obtain ⟨y₁, hy₁, hy₁D⟩ := hall_high
  by_cases hpw : ys.Pairwise (· < ·)
  · by_cases hlen : m + 2 ≤ ys.length
    · exact hmix ys m hys hpw hlen ⟨y₁, hy₁, hy₁D⟩ ⟨y₂, hy₂, hDy₂⟩
    · push Not at hlen
      have hlen_map : (ys.map φ).length < m + 2 := by simpa using hlen
      rw [fact_iff_shape_of_len_lt hlen, fact_iff_shape_of_len_lt hlen_map]
      exact shape_map_iff_of_strictMonoOn hmono hys
  · constructor
    · intro hf
      exact absurd (fact_shape hf).1 hpw
    · intro hf
      have hpw_map := (fact_shape hf).1
      rw [List.pairwise_map] at hpw_map
      have hpw' : ys.Pairwise (· < ·) := by
        refine hpw_map.imp_of_mem fun {p q} hp hq hlt => ?_
        rcases lt_trichotomy p q with h | rfl | h
        · exact h
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (hmono q (hys q hq) p (hys p hp) h) (not_lt_of_gt hlt)
      exact absurd hpw' hpw

/-- **Guarded Signed Restart Law (`SignedRelCutAtNext a B D`):**
for every finite `L ⊆ Iio D`, there is a guard `b < D` above `L` such that for every stand-in
`w ∈ (b, D)`, every finite `R ⊆ Ici D`, and every signed copy `Copy a (insert w R) g` strictly
below `B` with `b < g w`, the spliced map `id ∪ g` preserves and reflects all nontrivial mixed
`Fact`s on `L ∪ R`. -/
def SignedRelCutAtNext (a B D : Ω) : Prop :=
  ∀ L : Finset Ω, (∀ x ∈ L, x < D) →
    ∃ b < D, (∀ x ∈ L, x ≤ b) ∧
      ∀ (w : Ω) (R : Finset Ω) (g : Ω → Ω),
        b < w → w < D →
        (∀ y ∈ R, D ≤ y) →
        Copy a (insert w R) g →
        b < g w →
        (∀ p ∈ insert w R, g p < B) →
        MixedFactPreserved D g L R

/-- Stage-1 (`a = botI reg`, `B = S_I`) guarded signed restart law at cut `D`. -/
def SignedRelCutAt (reg : Reg Ω) (D : Ω) : Prop :=
  SignedRelCutAtNext (botI reg) (stageOneI reg) D

/-- **Unguarded Signed Restart Law (`SignedRelCutI reg D`):**
every stand-in `w < D` strictly above `L` and every `Copy botI (insert w R) g` below `S_I`
with `∀ x ∈ L, x < g w` splices cleanly with `id` on `L`. -/
def SignedRelCutI (reg : Reg Ω) (D : Ω) : Prop :=
  ∀ (L R : Finset Ω) (w : Ω) (g : Ω → Ω),
    (∀ x ∈ L, x < w) → w < D →
    (∀ y ∈ R, D ≤ y) →
    Copy (botI reg) (insert w R) g →
    (∀ x ∈ L, x < g w) →
    (∀ p ∈ insert w R, g p < stageOneI reg) →
    MixedFactPreserved D g L R

/-- Unguarded `SignedRelCutI` implies guarded `SignedRelCutAt` (provided `botI reg < D`). -/
theorem signedRelCutAt_of_signedRelCutI (reg : Reg Ω) {D : Ω}
    (hD : botI reg < D) (hrel : SignedRelCutI reg D) : SignedRelCutAt reg D := by
  classical
  intro L hL
  let L' : Finset Ω := insert (botI reg) L
  let b : Ω := L'.max' ⟨botI reg, Finset.mem_insert_self _ _⟩
  have hbD : b < D := by
    have hmem := L'.max'_mem ⟨botI reg, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.mp hmem with h | h
    · show L'.max' _ < D; rw [h]; exact hD
    · exact hL _ h
  have hLb : ∀ x ∈ L, x ≤ b := fun x hx =>
    L'.le_max' x (Finset.mem_insert_of_mem hx)
  refine ⟨b, hbD, hLb, fun w R g hbw hwD hR cg hbgw hglt => ?_⟩
  exact hrel L R w g (fun x hx => (hLb x hx).trans_lt hbw) hwD hR cg
    (fun x hx => (hLb x hx).trans_lt hbgw) hglt

/-- **Pinning-Free Signed Restart Coverage Theorem (at any advancing stage `next a`):**
if `SignedRelCutAtNext a (next a) D` and `LimitOfTopsNext a D` hold, then `Covers D (next a)`.
Uses NO pinning hypothesis and NO `NoCrossingW` hypothesis. -/
theorem covers_next_of_signedRelCutAtNext (reg : Reg Ω) {a D : Ω}
    (ca : (Set.Iio a).Countable)
    (hrel : SignedRelCutAtNext a (next a) D)
    (hlim : LimitOfTopsNext a D) :
    Covers D (next a) := by
  classical
  have hDle : D ≤ next a := le_next_of_limitOfTopsNext reg ca hlim
  intro F
  let L : Finset Ω := F.filter (· < D)
  let R : Finset Ω := F.filter (D ≤ ·)
  have hLR_eq : L ∪ R = F := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases lt_or_ge x D with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hL : ∀ x ∈ L, x < D := fun _ hx => (Finset.mem_filter.mp hx).2
  have hR : ∀ y ∈ R, D ≤ y := fun _ hy => (Finset.mem_filter.mp hy).2
  obtain ⟨b, hbD, hLb, hsplice⟩ := hrel L hL
  obtain ⟨w, g, hbw, hwD, cg, hbgw, hglt⟩ :=
    exists_standIn_copy_below_next reg ca hlim hbD R
  have hmix : MixedFactPreserved D g L R := hsplice w R g hbw hwD hR cg hbgw hglt
  have hsep : ∀ x ∈ L, ∀ y ∈ R, x < g y := by
    intro x hx y hy
    have hgw_lt_gy : g w < g y :=
      cg.1 w (Finset.mem_insert_self w R) y (Finset.mem_insert_of_mem hy) (hwD.trans_le (hR y hy))
    exact ((hLb x hx).trans_lt hbgw).trans hgw_lt_gy
  have hcopy_LR : Copy D (L ∪ R) (fun x => if x < D then x else g x) :=
    copy_splice_of_mixedFactPreserved hL hR (copy_mono_subset cg (Finset.subset_insert w R)) hsep hmix
  rw [hLR_eq] at hcopy_LR
  refine ⟨fun x => if x < D then x else g x, hcopy_LR, fun p hp => ?_⟩
  by_cases hpD : p < D
  · simp only [if_pos hpD]; exact hpD.trans_le hDle
  · simp only [if_neg hpD]
    exact hglt p (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, not_lt.mp hpD⟩))

/-- **Stage-1 Coverage from Signed Restart at `D`:**
`SignedRelCutAt reg D ∧ LimitOfTopsI reg D → Covers D S_I`. -/
theorem covers_stageOneI_of_signedRelCutAt (reg : Reg Ω) {D : Ω}
    (hrel : SignedRelCutAt reg D) (hlim : LimitOfTopsI reg D) :
    Covers D (stageOneI reg) :=
  covers_next_of_signedRelCutAtNext reg (Iio_botI_countable reg) hrel hlim

/-- **All-Stage Collapse (`CoreI (next a)`):**
at any advancing stage `a < next a`, `SignedRelCutAtNext a (next a) (next a)` implies
`CoreI (next a)` (hence `next (next a) = next a`). -/
theorem coreI_next_of_signedRelCutAtNext (reg : Reg Ω) {a : Ω}
    (ca : (Set.Iio a).Countable) (hlt : a < next a)
    (hrel : SignedRelCutAtNext a (next a) (next a)) :
    CoreI (next a) :=
  (coreI_iff_covers (next a)).mpr
    (covers_next_of_signedRelCutAtNext reg ca hrel (limitOfTopsNext_next reg ca hlt))

/-- **Signed `I`-Side Restart Law at `S_I` (ZFC, arbitrary `Reg` well-order):**
if `SignedRelCutAt reg S_I` holds, then **`S_I = C_I`** (and hence `S_I = S_min^I = C_I`).
Requires no pinning hypothesis, no `PLAllI`, and no `NoCrossingW`. -/
theorem stageOneI_eq_leastCoreI_of_signedRelCutAt (reg : Reg Ω)
    (hrel : SignedRelCutAt reg (stageOneI reg)) :
    stageOneI reg = leastCoreI reg :=
  (stageOneI_eq_leastCoreI_iff reg).mpr
    (covers_stageOneI_of_signedRelCutAt reg hrel (limitOfTopsI_stageOneI reg))

/-- Corollary for unguarded `SignedRelCutI`: `SignedRelCutI reg S_I → S_I = C_I`. -/
theorem stageOneI_eq_leastCoreI_of_signedRelCutI (reg : Reg Ω)
    (hrel : SignedRelCutI reg (stageOneI reg)) :
    stageOneI reg = leastCoreI reg :=
  stageOneI_eq_leastCoreI_of_signedRelCutAt reg
    (signedRelCutAt_of_signedRelCutI reg (botI_lt_stageOneI reg) hrel)

/-- Simultaneous `S_I = S_min^I = C_I` collapse from `SignedRelCutAt reg S_I`. -/
theorem stageOneI_eq_coordMinBoundI_and_leastCoreI_of_signedRelCutAt (reg : Reg Ω)
    (hrel : SignedRelCutAt reg (stageOneI reg)) :
    stageOneI reg = coordMinBoundI reg ∧ coordMinBoundI reg = leastCoreI reg :=
  (stageOneI_eq_leastCoreI_iff_split reg).mp (stageOneI_eq_leastCoreI_of_signedRelCutAt reg hrel)

/-- **All-Stage Collapse at `next^[n + 1] botI`:**
if `SignedRelCutAtNext (next^[n] botI) (next^[n + 1] botI) (next^[n + 1] botI)` holds, then
`next^[n + 1] botI = C_I`. -/
theorem iterNext_succ_eq_leastCoreI_of_signedRelCutAtNext (reg : Reg Ω) (n : ℕ)
    (hrel : SignedRelCutAtNext (next^[n] (botI reg)) (next^[n + 1] (botI reg)) (next^[n + 1] (botI reg))) :
    next^[n + 1] (botI reg) = leastCoreI reg := by
  rw [iterNext_eq_leastCoreI_iff_coreI reg (n + 1)]
  have hcnt := iterNext_countable reg n
  rw [Function.iterate_succ_apply'] at hrel ⊢
  rcases (next_spec reg hcnt).1.eq_or_lt with heq | hlt
  · rw [← heq]; exact (next_eq_iff reg hcnt).mp heq.symm
  · exact coreI_next_of_signedRelCutAtNext reg hcnt hlt hrel

/-- **Cofinal Signed-Restart Closure:**
if cuts `D < S_I` satisfying `SignedRelCutAt reg D ∧ LimitOfTopsI reg D` are cofinal below `S_I`,
then `S_I = C_I`. -/
theorem stageOneI_eq_leastCoreI_of_cofinal_signedRelCutAt (reg : Reg Ω)
    (hcof : ∀ β < stageOneI reg,
      ∃ D, β < D ∧ D < stageOneI reg ∧ SignedRelCutAt reg D ∧ LimitOfTopsI reg D) :
    stageOneI reg = leastCoreI reg := by
  refine (stageOneI_eq_leastCoreI_iff_forall_covers reg).mpr fun p hp => ?_
  obtain ⟨D, hpD, -, hrel, hlim⟩ := hcof p hp
  exact (covers_stageOneI_of_signedRelCutAt reg hrel hlim).mono_left hpD.le

/-- **Unconditional Signed-Restart Desert Theorem:**
if `S_I < C_I`, then `¬ SignedRelCutAt reg S_I`, and there exists `B < S_I` such that NO
`D ∈ (B, S_I)` satisfies `SignedRelCutAt reg D ∧ LimitOfTopsI reg D`. -/
theorem exists_signedRelCutAt_desert_of_stageOneI_lt_leastCoreI (reg : Reg Ω)
    (hlt : stageOneI reg < leastCoreI reg) :
    ¬ SignedRelCutAt reg (stageOneI reg) ∧
    ∃ B < stageOneI reg, ∀ D, B < D → D < stageOneI reg →
      ¬ (SignedRelCutAt reg D ∧ LimitOfTopsI reg D) := by
  refine ⟨fun hrel => ne_of_lt hlt (stageOneI_eq_leastCoreI_of_signedRelCutAt reg hrel), ?_⟩
  by_contra hno
  push Not at hno
  exact ne_of_lt hlt (stageOneI_eq_leastCoreI_of_cofinal_signedRelCutAt reg hno)

end SignedRestart

/-! ### 3. Exact (`↔`) Characterizations of `S_I = C_I` and Stand-In Sharpness -/

section ExactAndSharp

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Existential Signed Stand-In Splice Law (`SignedSpliceExists reg D`):**
for every finite `L ⊆ Iio D` and `R ⊆ Ici D`, there exists a signed copy `Copy botI R g`
strictly below `S_I` lying strictly above `L` whose splice `id ∪ g` preserves and reflects
all nontrivial mixed `Fact`s on `L ∪ R`. -/
def SignedSpliceExists (reg : Reg Ω) (D : Ω) : Prop :=
  ∀ L R : Finset Ω,
    (∀ x ∈ L, x < D) →
    (∀ y ∈ R, D ≤ y) →
    ∃ g : Ω → Ω,
      Copy (botI reg) R g ∧
      (∀ x ∈ L, ∀ y ∈ R, x < g y) ∧
      (∀ y ∈ R, g y < stageOneI reg) ∧
      MixedFactPreserved D g L R

/-- **Exact (`↔`) Characterization of `S_I = C_I` via Signed Stand-In Splice:**
`S_I = C_I ↔ SignedSpliceExists reg S_I`. -/
theorem stageOneI_eq_leastCoreI_iff_signedSpliceExists (reg : Reg Ω) :
    stageOneI reg = leastCoreI reg ↔ SignedSpliceExists reg (stageOneI reg) := by
  rw [stageOneI_eq_leastCoreI_iff reg]
  constructor
  · intro hcov L R hL hR
    obtain ⟨h, ch, hhlt⟩ := hcov (L ∪ R)
    refine ⟨h, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun p hp q hq pq => ch.1 p (Finset.mem_union_right L hp) q (Finset.mem_union_right L hq) pq,
        fun p hp hpbot => absurd hpbot (not_lt.mpr (botI_le reg p)),
        fun ys m hys => ch.2.2 ys m (fun y hy => Finset.mem_union_right L (hys y hy))⟩
    · intro x hx y hy
      have hfx : h x = x := ch.2.1 x (Finset.mem_union_left R hx) (hL x hx)
      rw [← hfx]
      exact ch.1 x (Finset.mem_union_left R hx) y (Finset.mem_union_right L hy)
        ((hL x hx).trans_le (hR y hy))
    · intro y hy
      exact hhlt y (Finset.mem_union_right L hy)
    · intro ys m hys _ _ _ _
      have hmap : ys.map (fun x => if x < stageOneI reg then x else h x) = ys.map h := by
        refine List.map_congr_left fun y hy => ?_
        by_cases hyS : y < stageOneI reg
        · simp only [if_pos hyS]
          exact (ch.2.1 y (hys y hy) hyS).symm
        · simp only [if_neg hyS]
      rw [hmap]
      exact ch.2.2 ys m hys
  · intro hsp F
    classical
    let L : Finset Ω := F.filter (· < stageOneI reg)
    let R : Finset Ω := F.filter (stageOneI reg ≤ ·)
    have hLR_eq : L ∪ R = F := by
      ext x
      simp only [L, R, Finset.mem_union, Finset.mem_filter]
      exact ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx,
        fun hx => (lt_or_ge x (stageOneI reg)).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)⟩
    have hL : ∀ x ∈ L, x < stageOneI reg := fun _ hx => (Finset.mem_filter.mp hx).2
    have hR : ∀ y ∈ R, stageOneI reg ≤ y := fun _ hy => (Finset.mem_filter.mp hy).2
    obtain ⟨g, cg, hsep, hglt, hmix⟩ := hsp L R hL hR
    have hcopy := copy_splice_of_mixedFactPreserved hL hR cg hsep hmix
    rw [hLR_eq] at hcopy
    refine ⟨fun x => if x < stageOneI reg then x else g x, hcopy, fun p hp => ?_⟩
    by_cases hpS : p < stageOneI reg
    · simp only [if_pos hpS]; exact hpS
    · simp only [if_neg hpS]
      exact hglt p (Finset.mem_filter.mpr ⟨hp, not_lt.mp hpS⟩)

/-- **One-step `CovBy` parameter-lifting below `S_I` (`SuccParamLiftI`):**
whenever `q ⋖ p < S_I` and `Covers q S_I`, we also have `Covers p S_I`. -/
def SuccParamLiftI (reg : Reg Ω) : Prop :=
  ∀ q p : Ω, q ⋖ p → p < stageOneI reg → Covers q (stageOneI reg) → Covers p (stageOneI reg)

/-- **Exact (`↔`) Characterization of `S_I = C_I` via One-Step Parameter Lifting:**
`S_I = C_I ↔ SuccParamLiftI reg`. -/
theorem stageOneI_eq_leastCoreI_iff_succParamLiftI (reg : Reg Ω) :
    stageOneI reg = leastCoreI reg ↔ SuccParamLiftI reg := by
  constructor
  · intro heq q p _ hp _
    exact ((stageOneI_eq_leastCoreI_iff_forall_covers reg).mp heq) p hp
  · intro hlift
    by_contra hne
    have hlt : stageOneI reg < leastCoreI reg :=
      lt_of_le_of_ne (stageOneI_le_leastCoreI reg) hne
    obtain ⟨q, p, hqp, hpS, hqcov, hpncov, -, -, -⟩ :=
      exists_least_failing_param_covBy_of_stageOneI_lt_leastCoreI reg hlt
    exact hpncov (hlift q p hqp hpS hqcov)

/-- **Stand-In Boundary Sharpness (`I`-side analogue of `relativize_at_reach_source_fails`):**
1. At any `CoreI B` with `B ⋖ b`, `Covers B B` holds while `Covers b B` fails (witnessed by `{B}`).
2. At `S_I`, for any stand-in `w ≥ S_I`, no `Copy botI (insert w R) g` can simultaneously keep
   `S_I ≤ g w` (above `Iio S_I`) and map `insert w R` strictly below `S_I`. Thus a stand-in
   `w` used to separate `Iio S_I` from `g '' R` below `S_I` **must** lie strictly below `S_I`. -/
theorem standIn_at_cut_fails_on_I (reg : Reg Ω) :
    (∀ {B b : Ω}, CoreI B → B ⋖ b → Covers B B ∧ ¬ Covers b B) ∧
    (∀ {w : Ω} {R : Finset Ω} {g : Ω → Ω},
      stageOneI reg ≤ g w → ¬ (∀ p ∈ insert w R, g p < stageOneI reg)) := by
  refine ⟨fun {B b} hcore hBb => ⟨hcore, fun hcov => ?_⟩, fun {w R g} hge hlt => ?_⟩
  · obtain ⟨h, ch, hhlt⟩ := hcov {B}
    have hfix : h B = B := ch.2.1 B (Finset.mem_singleton_self B) hBb.1
    have hlt' : h B < B := hhlt B (Finset.mem_singleton_self B)
    rw [hfix] at hlt'
    exact lt_irrefl B hlt'
  · exact not_lt_of_ge hge (hlt w (Finset.mem_insert_self w R))

end ExactAndSharp

/-! ### 4. Strict Generalization of `NoCrossingW`-Collapse and `Ordinal.{0}` Landmarks -/

section NoCrossingAndLandmarks

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **`NoCrossingW` + Cofinal `NoCrossingBelow` implies `SignedRelCutAtNext`:**
hence `ImageCoreNoCrossingCollapse.coreI_next_of_noCrossing_and_cofinal_below` and
`stageOneI_eq_leastCoreI_of_cofinal_noCrossing` are strict special cases of the signed restart
law (`SignedRelCutAtNext`). -/
theorem signedRelCutAtNext_of_noCrossing_and_cofinal_below (a B D : Ω)
    (hD_ne : ∃ x₀ : Ω, x₀ < D)
    (hnc_top : NoCrossingW D)
    (hcof : ∀ β < D, ∃ b, β < b ∧ b < D ∧ NoCrossingBelow B b) :
    SignedRelCutAtNext a B D := by
  classical
  intro L hL
  obtain ⟨x₀, hx₀⟩ := hD_ne
  let L' : Finset Ω := insert x₀ L
  let m : Ω := L'.max' ⟨x₀, Finset.mem_insert_self x₀ L⟩
  have hmD : m < D := by
    have hmem := L'.max'_mem ⟨x₀, Finset.mem_insert_self x₀ L⟩
    rcases Finset.mem_insert.mp hmem with h | h
    · show L'.max' _ < D; rw [h]; exact hx₀
    · exact hL _ h
  obtain ⟨b, hmb, hbD, hnc_b⟩ := hcof m hmD
  have hLb : ∀ x ∈ L, x < b := fun x hx =>
    (L'.le_max' x (Finset.mem_insert_of_mem hx)).trans_lt hmb
  refine ⟨b, hbD, fun x hx => (hLb x hx).le, fun w R g hbw hwD hR cg hbgw hglt => ?_⟩
  intro ys k hys _ hlen ⟨y₁, hy₁, hy₁D⟩ ⟨y₂, hy₂, hDy₂⟩
  have hno1 : ¬ Fct ys k :=
    not_fact_crossing_of_noCrossingW hnc_top hlen hy₁ hy₁D hy₂ hDy₂
  let φ : Ω → Ω := fun x => if x < D then x else g x
  have hlen_map : k + 2 ≤ (ys.map φ).length := by simpa using hlen
  have hlt_B : ∀ z ∈ ys.map φ, z < B := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    by_cases hyD : y < D
    · simp only [φ, if_pos hyD]
      have hyL : y ∈ L := by
        rcases Finset.mem_union.mp (hys y hy) with h | h
        · exact h
        · exact absurd hyD (not_lt.mpr (hR y h))
      exact (hLb y hyL).trans (hbgw.trans (hglt w (Finset.mem_insert_self w R)))
    · simp only [φ, if_neg hyD]
      have hyR : y ∈ R := by
        rcases Finset.mem_union.mp (hys y hy) with h | h
        · exact absurd (hL y h) hyD
        · exact h
      exact hglt y (Finset.mem_insert_of_mem hyR)
  have hy₁L : y₁ ∈ L := by
    rcases Finset.mem_union.mp (hys y₁ hy₁) with h | h
    · exact h
    · exact absurd hy₁D (not_lt.mpr (hR y₁ h))
  have hy₂R : y₂ ∈ R := by
    rcases Finset.mem_union.mp (hys y₂ hy₂) with h | h
    · exact absurd (hL y₂ h) (not_lt.mpr hDy₂)
    · exact h
  have hφy₁_lt : φ y₁ < b := by
    simp only [φ, if_pos hy₁D]
    exact hLb y₁ hy₁L
  have hφy₂_ge : b ≤ φ y₂ := by
    simp only [φ, if_neg (not_lt.mpr hDy₂)]
    have hgw_lt : g w < g y₂ :=
      cg.1 w (Finset.mem_insert_self w R) y₂ (Finset.mem_insert_of_mem hy₂R) (hwD.trans_le hDy₂)
    exact (hbgw.trans hgw_lt).le
  have hno2 : ¬ Fct (ys.map φ) k :=
    not_fact_crossing_of_noCrossingBelow hnc_b hlen_map hlt_B
      (List.mem_map_of_mem hy₁) hφy₁_lt (List.mem_map_of_mem hy₂) hφy₂_ge
  exact ⟨fun hf => absurd hf hno1, fun hf => absurd hf hno2⟩

/-- Cofinal `NoCrossingW` points below `D` imply `SignedRelCutAt reg D`. -/
theorem signedRelCutAt_of_cofinal_noCrossing (reg : Reg Ω) {D : Ω}
    (hD : botI reg < D)
    (hcof : ∀ β < D, ∃ b, β < b ∧ b < D ∧ NoCrossingW b) :
    SignedRelCutAt reg D :=
  signedRelCutAtNext_of_noCrossing_and_cofinal_below (botI reg) (stageOneI reg) D
    ⟨botI reg, hD⟩
    (noCrossingW_of_cofinal hcof)
    (fun β hβ => let ⟨b, h1, h2, h3⟩ := hcof β hβ; ⟨b, h1, h2, noCrossingBelow_of_noCrossingW _ h3⟩)

/-! #### Concrete `Ordinal.{0}` Landmarks (`ω`, `ω^ω`, `ω^(ω + 1)`) -/

private abbrev O := Ordinal.{0}

/-- Helper: any strictly increasing map `h : O → O` on `{0, 1, ..., n}` satisfies `n ≤ h n`. -/
private lemma nat_le_of_strictMono_finset {n : ℕ} {h : O → O}
    (hmono : ∀ p ∈ (Finset.range (n + 1)).image (Nat.cast : ℕ → O),
             ∀ q ∈ (Finset.range (n + 1)).image (Nat.cast : ℕ → O), p < q → h p < h q) :
    ∀ k ≤ n, (k : O) ≤ h (k : O) := by
  intro k hk
  induction k with
  | zero => exact zero_le
  | succ k ih =>
    have hlt : h (k : O) < h ((k + 1 : ℕ) : O) :=
      hmono (k : O) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
            ((k + 1 : ℕ) : O) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
            (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    have hk_lt : (k : O) < h ((k + 1 : ℕ) : O) := (ih (by omega)).trans_lt hlt
    have hsucc : ((k + 1 : ℕ) : O) = Order.succ (k : O) := by
      rw [Nat.cast_succ, Order.succ_eq_add_one]
    rw [hsucc]
    exact Order.succ_le_of_lt hk_lt

/-- **No nontrivial `SubtleOmega.Fact` starts below `ω` (unconditional in ZFC on `Ordinal.{0}`):**
if `Fct ys l` and `l + 2 ≤ ys.length`, then `ω ≤ ys[0]`. -/
theorem omega_le_head_of_fact_nontrivial {ys : List O} {l : ℕ}
    (hf : Fct ys l) (hlen : l + 2 ≤ ys.length) :
    (ω : O) ≤ ys[0]'(by omega) := by
  classical
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt
  have hsh := fact_shape hf
  have h0l : ys[0]'(by omega) < ys[l]'(by omega) :=
    List.pairwise_iff_getElem.mp hsh.1 0 l (by omega) (by omega) hsh.2.1
  let F : Finset O := (Finset.range (k + 1)).image (Nat.cast : ℕ → O)
  have hFb : ∀ y ∈ F, y < ys[l]'(by omega) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hjk : (j : O) ≤ (k : O) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact hjk.trans_lt (hk ▸ h0l)
  obtain ⟨h, ch, hhlt⟩ := posCopy_Iio_of_fact hf hlen F hFb
  have hk_le : (k : O) ≤ h (k : O) := nat_le_of_strictMono_finset ch.1 k le_rfl
  have hk_lt : h (k : O) < ys[0]'(by omega) :=
    hhlt (k : O) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  rw [hk] at hk_lt
  exact not_lt_of_ge hk_le hk_lt

/-- On `Ordinal.{0}`, every `α ≤ ω` satisfies `NoCrossingW α` unconditionally in ZFC. -/
theorem noCrossingW_of_le_omega {α : O} (hα : α ≤ (ω : O)) : NoCrossingW α := by
  intro ys l hf hlen
  right
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hhead : α ≤ ys[0]'(by omega) := hα.trans (omega_le_head_of_fact_nontrivial hf hlen)
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact hhead
  · exact hhead.trans (List.pairwise_iff_getElem.mp (fact_shape hf).1 0 i (by omega) hi hipos).le

/-- On `Ordinal.{0}`, every finite ordinal `n` is a `LeastTopTypeParam (botI reg_ordinal)` value. -/
theorem leastTopTypeParam_nat (n : ℕ) :
    LeastTopTypeParam (botI reg_ordinal.{0})
      ((Finset.range (n + 1)).image (Nat.cast : ℕ → O)) (n : O) := by
  refine ⟨⟨id, copy_id _ _, fun p hp => ?_⟩, fun h ch => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  · exact ⟨(n : O), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n)),
      nat_le_of_strictMono_finset ch.1 n le_rfl⟩

/-- On `Ordinal.{0}`, `ω` satisfies `LimitOfTopsI` unconditionally in ZFC. -/
theorem limitOfTopsI_omega : LimitOfTopsI reg_ordinal.{0} (ω : O) := by
  intro x hx
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hx
  exact ⟨(Finset.range (n + 1)).image (Nat.cast : ℕ → O), (n : O), ((n + 1 : ℕ) : O),
    leastTopTypeParam_nat n, le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self n),
    Ordinal.natCast_lt_omega0 (n + 1)⟩

/-- On `Ordinal.{0}`, `ω` satisfies `SignedRelCutAt` unconditionally in ZFC. -/
theorem signedRelCutAt_omega : SignedRelCutAt reg_ordinal.{0} (ω : O) := by
  refine signedRelCutAt_of_cofinal_noCrossing reg_ordinal.{0}
    (by rw [botI_ordinal]; exact Ordinal.omega0_pos) fun β hβ => ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
  exact ⟨((n + 1 : ℕ) : O), Nat.cast_lt.mpr (Nat.lt_succ_self n),
    Ordinal.natCast_lt_omega0 (n + 1),
    noCrossingW_of_le_omega (Ordinal.natCast_lt_omega0 (n + 1)).le⟩

/-- Immediate pinning-free coverage at `ω`: `Covers ω S_I` via `SignedRelCutAt` + `LimitOfTopsI`. -/
theorem covers_omega_stageOneI : Covers (ω : O) (stageOneI reg_ordinal.{0}) :=
  covers_stageOneI_of_signedRelCutAt reg_ordinal.{0} signedRelCutAt_omega limitOfTopsI_omega

/-- On `Ordinal.{0}`, `ω^ω` satisfies `SignedRelCutAt` unconditionally in ZFC. -/
theorem signedRelCutAt_omega_pow_omega :
    SignedRelCutAt reg_ordinal.{0} ((ω : O) ^ (ω : O)) := by
  refine signedRelCutAt_of_cofinal_noCrossing reg_ordinal.{0}
    (by rw [botI_ordinal]; exact Ordinal.opow_pos _ Ordinal.omega0_pos) fun β hβ => ?_
  obtain ⟨b, hb_lt, hβb⟩ :=
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).lt_iff_exists_lt Ordinal.isSuccLimit_omega0).mp hβ
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb_lt
  let D : O := (ω : O) ^ ((n + 1 : ℕ) : O) + ((2 * (n + 1) + 1 : ℕ) : O)
  have hβD : β < D := by
    have h1 : (ω : O) ^ (n : O) < (ω : O) ^ ((n + 1 : ℕ) : O) :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    exact hβb.trans (h1.trans_le le_self_add)
  have hDlt : D < (ω : O) ^ (ω : O) := by
    have hfin : ((2 * (n + 1) + 1 : ℕ) : O) < (ω : O) ^ ((n + 2 : ℕ) : O) := by
      have h1 : (1 : O) < ((n + 2 : ℕ) : O) := by norm_cast; omega
      have hωlt : (ω : O) < (ω : O) ^ ((n + 2 : ℕ) : O) := by
        simpa using (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h1
      exact (Ordinal.natCast_lt_omega0 _).trans hωlt
    have hpow1 : (ω : O) ^ ((n + 1 : ℕ) : O) < (ω : O) ^ ((n + 2 : ℕ) : O) :=
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self (n + 1)))
    have hsum : D < (ω : O) ^ ((n + 2 : ℕ) : O) :=
      Ordinal.isPrincipal_add_omega0_opow ((n + 2 : ℕ) : O) hpow1 hfin
    exact hsum.trans
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 (n + 2)))
  have hncD : NoCrossingW D :=
    (noCrossingW_iff_noCrossing D).mpr (ImageCoreOmegaPowOmegaCovers.noCrossing_omega_pow_add (by omega))
  exact ⟨D, hβD, hDlt, hncD⟩

/-- On `Ordinal.{0}`, `ω^(ω + 1)` satisfies `SignedRelCutAt` unconditionally in ZFC. -/
theorem signedRelCutAt_omega_pow_omega_add_one :
    SignedRelCutAt reg_ordinal.{0} ((ω : O) ^ ((ω : O) + 1)) := by
  refine signedRelCutAt_of_cofinal_noCrossing reg_ordinal.{0}
    (by rw [botI_ordinal]; exact Ordinal.opow_pos _ Ordinal.omega0_pos) fun β hβ => ?_
  have hpow : (ω : O) ^ ((ω : O) + 1) = ((ω : O) ^ (ω : O)) * (ω : O) := by
    rw [Ordinal.opow_add, Ordinal.opow_one]
  rw [hpow] at hβ
  obtain ⟨c, hc_lt, hβc⟩ :=
    ((Ordinal.isNormal_mul_right (Ordinal.opow_pos (ω : O) Ordinal.omega0_pos)).lt_iff_exists_lt
      Ordinal.isSuccLimit_omega0).mp hβ
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hc_lt
  let D : O := ((ω : O) ^ (ω : O)) * ((k + 1 : ℕ) : O) + ω + 4
  have hβD : β < D := by
    have h1 : ((ω : O) ^ (ω : O)) * (k : O) < ((ω : O) ^ (ω : O)) * ((k + 1 : ℕ) : O) :=
      (Ordinal.isNormal_mul_right (Ordinal.opow_pos (ω : O) Ordinal.omega0_pos)).strictMono
        (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    exact hβc.trans (h1.trans_le (le_self_add.trans le_self_add))
  have hDlt : D < (ω : O) ^ ((ω : O) + 1) := by
    have hA_pos : (0 : O) < (ω : O) ^ (ω : O) := Ordinal.opow_pos _ Ordinal.omega0_pos
    have hω4_lt_A : (ω : O) + 4 < (ω : O) ^ (ω : O) := by
      have hω1 : (ω : O) < (ω : O) ^ (2 : O) := by
        simpa using (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
          (show (1 : O) < 2 by norm_num)
      have h4 : (4 : O) < (ω : O) ^ (2 : O) := (Ordinal.natCast_lt_omega0 4).trans hω1
      exact (Ordinal.isPrincipal_add_omega0_opow 2 hω1 h4).trans
        ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 2))
    have h1 : D < ((ω : O) ^ (ω : O)) * ((k + 1 : ℕ) : O) + (ω : O) ^ (ω : O) := by
      simpa [D, add_assoc] using
        (add_lt_add_iff_left (((ω : O) ^ (ω : O)) * ((k + 1 : ℕ) : O))).mpr hω4_lt_A
    have h2 : ((ω : O) ^ (ω : O)) * ((k + 1 : ℕ) : O) + (ω : O) ^ (ω : O) =
        ((ω : O) ^ (ω : O)) * ((k + 2 : ℕ) : O) := by
      have hsucc : ((k + 2 : ℕ) : O) = ((k + 1 : ℕ) : O) + 1 := by rw [Nat.cast_succ]
      rw [hsucc, mul_add_one]
    have h3 : ((ω : O) ^ (ω : O)) * ((k + 2 : ℕ) : O) < ((ω : O) ^ (ω : O)) * (ω : O) :=
      (Ordinal.isNormal_mul_right hA_pos).strictMono (Ordinal.natCast_lt_omega0 (k + 2))
    rw [hpow]
    exact (h2 ▸ h1).trans h3
  have hncD : NoCrossingW D :=
    (noCrossingW_iff_noCrossing D).mpr (ImageCoreNoCrossingShift.noCrossing_omega_pow_omega_mul_add_four k)
  exact ⟨D, hβD, hDlt, hncD⟩

end NoCrossingAndLandmarks

/-! ### 5. `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oThree : ONote := ONote.oadd ONote.zero 3 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaAdd3 : ONote := ONote.oadd oOne 1 oThree
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaEnd : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaEndPlus : ONote := ONote.oadd oOmega 1 oOmegaAdd2
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaSuccEnd : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2
private def oOmegaPowOmegaSuccEndPlus : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd3

/-- Kernel-verified `R1Calculator` checks at the three `SignedRelCutAt` landmarks
`ω`, `ω^ω`, and `ω^(ω + 1)`:
- `endpoint (ω) = ω + 1` (`intervalCheck` true at `+1`, false at `+2`);
- `endpoint (ω^ω) = ω^ω + ω + 1` (`intervalCheck` true at `+ω+1`, false at `+ω+2`);
- `endpoint (ω^(ω+1)) = ω^(ω+1) + ω + 2` (`intervalCheck` true at `+ω+2`, false at `+ω+3`). -/
theorem r1check_signed_restart_landmarks :
    endpoint oOmega = oOmegaAdd1 ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd2, by decide⟩ = false ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaEnd ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEndPlus, by decide⟩ = false ∧
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccEnd ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEndPlus, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCoreSignedRestart

#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.limitOfTopsNext_next
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.limitOfTopsI_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.le_next_of_limitOfTopsNext
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.le_stageOneI_of_limitOfTopsI
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.limitOfTopsNext_not_covBy
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.exists_standIn_copy_below_next
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.exists_standIn_copy_below_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.copy_splice_of_mixedFactPreserved
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.signedRelCutAt_of_signedRelCutI
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.covers_next_of_signedRelCutAtNext
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.covers_stageOneI_of_signedRelCutAt
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.coreI_next_of_signedRelCutAtNext
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.stageOneI_eq_leastCoreI_of_signedRelCutAt
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.stageOneI_eq_leastCoreI_of_signedRelCutI
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.stageOneI_eq_coordMinBoundI_and_leastCoreI_of_signedRelCutAt
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.iterNext_succ_eq_leastCoreI_of_signedRelCutAtNext
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.stageOneI_eq_leastCoreI_of_cofinal_signedRelCutAt
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.exists_signedRelCutAt_desert_of_stageOneI_lt_leastCoreI
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.stageOneI_eq_leastCoreI_iff_signedSpliceExists
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.stageOneI_eq_leastCoreI_iff_succParamLiftI
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.standIn_at_cut_fails_on_I
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.signedRelCutAtNext_of_noCrossing_and_cofinal_below
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.signedRelCutAt_of_cofinal_noCrossing
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.omega_le_head_of_fact_nontrivial
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.noCrossingW_of_le_omega
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.leastTopTypeParam_nat
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.limitOfTopsI_omega
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.signedRelCutAt_omega
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.covers_omega_stageOneI
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.signedRelCutAt_omega_pow_omega
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.signedRelCutAt_omega_pow_omega_add_one
#print axioms LogicUnity.CrossRepo.ImageCoreSignedRestart.r1check_signed_restart_landmarks
