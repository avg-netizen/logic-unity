import LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
import LogicUnity.CrossRepo.ImageCoreCoordMinClosure
import LogicUnity.CrossRepo.FactLogicCore
import R1Calculator.Correctness

/-!
# JOINTPINS + Stage-1 INVARIANCE (`I`-Side): Positive Stage-1 Hierarchy (`S_I^+`),
# Universal `Refl`-Pivot Barrier, Sharpened `A-R1565` Rank Chain, Finite `Fact`-Clique
# Calibration, and `CoreI` vs `NoCrossingW` Separation

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side —
`ImageCore`: `S_I = C_I` vs `S_I < C_I`, i.e., `Covers S_I S_I`).

## Main results

1. **Positive stage hierarchy (`PosCovers`, `posNext`, `posStageOneI = S_I^+`) — ZFC, any `Reg Ω`:**
   - `posNext_spec`, `posNext_le_next`, `posNext_eq_iff`, `posNext_mono`.
   - `posCovers_of_covBy`, `posNext_not_covBy_of_lt`, `posStageOneI_not_covBy`,
     `posStageOneI_isSuccLimit_ordinal`.
   - `posStageOneI_le_stageOneI` (`S_I^+ ≤ S_I`), `posStageOneI_le_leastPosCoreI` (`S_I^+ ≤ C_I^+`),
     `posStage_core`, `posStageOneI_eq_leastPosCoreI_iff`.

2. **Universal `Refl`-pivot barrier at every positive stage — ZFC, any `Reg Ω`:**
   - `fact_pivot_lt_posNext`: for any `(Set.Iio a).Countable` and any nontrivial `SubtleOmega.Fact zs l`
     (`l + 2 ≤ zs.length`), `a ≤ zs[0] → zs[0] < posNext a → zs[l] < posNext a`.
   - `fact_pivot_lt_posStageOneI`: `zs[0] < S_I^+ → zs[l] < S_I^+`.
   - `fact_crossing_stageOneI_ge_posStageOneI`: any nontrivial `Fact zs l` with `zs[0] < S_I ≤ zs[l]`
     must satisfy `S_I^+ ≤ zs[0] < S_I` (hence forces a strict gap `S_I^+ < S_I`).

3. **Sharpening the `A-R1565` rank chain (`R_all ≤ S_I^+ ≤ S_I ≤ S_min^I ≤ C_I`) — ZFC + NormalMeasure:**
   - `cert_below_of_posCovers` & `rank_lt_posStageOneI` (ZFC): any certified valid pattern
     (completion included) has `HasRankRaw P α → α < S_I^+`.
   - `ranks_below_posStageOneI` (conditional on `NormalMeasure`): every valid pattern has rank
     `< S_I^+`.
   - `imageCore_stage_chain` (ZFC): `S_I^+ ≤ S_I ≤ S_min^I ≤ C_I` and `S_I^+ ≤ C_I^+ ≤ C_I`.

4. **Exact calibration of `S_I^+` as the finite `Fact`-clique supremum — ZFC + NormalMeasure:**
   - `FactClique k v`, `HasCliqueBelow k b`, `posCopy_factClique`.
   - `hasCliqueBelow_posStageOneI_of_exists` (ZFC): every realizable `k`-clique has a copy `< S_I^+`.
   - `posCovers_botI_iff_forall_hasCliqueBelow` & `posStageOneI_eq_cliqueSup` (ZFC): assuming
     arbitrary finite `FactClique`s exist, `PosCovers botI b ↔ ∀ k, HasCliqueBelow k b`, so `S_I^+`
     is the exact least strict upper bound of finite `Fact`-cliques.
   - `exists_factClique_of_normalMeasure` & `posStageOneI_eq_cliqueSup_of_normalMeasure`
     (conditional on `NormalMeasure`): arbitrary finite `FactClique`s exist in every `Reg` well-order
     (via `CompletionLos.seed_fact`, `ImageCore.seed_copy`, and `pos`/`inv` transfer), calibrating
     `S_I^+` exactly.

5. **`CoreI` does not imply `NoCrossingW` — conditional on `NormalMeasure`:**
   - `seed_one_coreI_and_not_noCrossingW`: in `IterUlt M`, `CoreI (seed 1) ∧ ¬ NoCrossingW (seed 1)`.
   - `exists_coreI_and_not_noCrossingW_of_normalMeasure`: in the ground measured well-order `Ω`,
     `∃ c : Ω, CoreI c ∧ ¬ NoCrossingW c` (witnessed on a measure-1 core point above `C_I`;
     `NoCrossingW C_I` and `NoCrossingW S_I` remain open).

6. **`R1Calculator` kernel checks below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.ImageCorePosStageOne

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageInvariance
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCoreCoordMinClosure
open LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos
open LogicUnity.CrossRepo.FactLogic
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

local notation "Fct" => SubtleOmega.Fact
local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape

/-! ### 1. Positive Stage Hierarchy (`PosCovers`, `posNext`, `S_I^+`) -/

section PositiveStages

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

theorem posCopy_mono_subset {a : Ω} {F G : Finset Ω} {h : Ω → Ω}
    (ch : PosCopy a G h) (hsub : F ⊆ G) : PosCopy a F h :=
  ⟨fun p hp q hq pq => ch.1 p (hsub hp) q (hsub hq) pq,
   fun p hp pa => ch.2.1 p (hsub hp) pa,
   fun ys m hys hf => ch.2.2 ys m (fun y hy => hsub (hys y hy)) hf⟩

theorem posCopy_id (a : Ω) (F : Finset Ω) : PosCopy a F id :=
  ⟨fun _ _ _ _ pq => pq, fun _ _ _ => rfl, fun ys m _ hf => by simpa using hf⟩

/-- Every finite set has a positive (`Fact`-forward) copy strictly below `b`, fixing points `< a`. -/
def PosCovers (a b : Ω) : Prop :=
  ∀ F : Finset Ω, ∃ h, PosCopy a F h ∧ ∀ p ∈ F, h p < b

theorem posCoreI_iff_posCovers (a : Ω) : PosCoreI a ↔ PosCovers a a := Iff.rfl

theorem posCovers_of_covers {a b : Ω} (h : Covers a b) : PosCovers a b := fun F =>
  let ⟨g, cg, lt⟩ := h F
  ⟨g, posCopy_of_copy cg, lt⟩

theorem PosCovers.mono_left {a a' b : Ω} (h : PosCovers a b) (le : a' ≤ a) : PosCovers a' b := by
  intro F
  obtain ⟨g, cg, lt⟩ := h F
  exact ⟨g, ⟨cg.1, fun p hp pa => cg.2.1 p hp (pa.trans_le le), cg.2.2⟩, lt⟩

theorem PosCovers.mono_right {a b b' : Ω} (h : PosCovers a b) (le : b ≤ b') : PosCovers a b' := by
  intro F
  obtain ⟨g, cg, lt⟩ := h F
  exact ⟨g, cg, fun p hp => (lt p hp).trans_le le⟩

open Classical in
/-- The next positive stage: the least `b ≥ a` with `PosCovers a b`. -/
noncomputable def posNext (a : Ω) : Ω :=
  if h : ∃ b, a ≤ b ∧ PosCovers a b then
    wellFounded_lt.min {b | a ≤ b ∧ PosCovers a b} h
  else a

theorem posNext_spec (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    a ≤ posNext a ∧ PosCovers a (posNext a) ∧ (Set.Iio (posNext a)).Countable ∧
      ∀ b, a ≤ b → PosCovers a b → posNext a ≤ b := by
  obtain ⟨leN, covN, cntN, -⟩ := next_spec reg ca
  have hex : ∃ b, a ≤ b ∧ PosCovers a b := ⟨next a, leN, posCovers_of_covers covN⟩
  have e : posNext a = wellFounded_lt.min {b | a ≤ b ∧ PosCovers a b} hex := by
    unfold posNext
    rw [dif_pos hex]
  have mem := wellFounded_lt.min_mem {b | a ≤ b ∧ PosCovers a b} hex
  rw [← e] at mem
  have least : ∀ b', a ≤ b' → PosCovers a b' → posNext a ≤ b' := fun b' h1 h2 => by
    rw [e]
    exact not_lt.mp (wellFounded_lt.not_lt_min {b | a ≤ b ∧ PosCovers a b}
      (show b' ∈ {b | a ≤ b ∧ PosCovers a b} from ⟨h1, h2⟩))
  exact ⟨mem.1, mem.2, cntN.mono fun y hy => lt_of_lt_of_le hy (least (next a) leN (posCovers_of_covers covN)), least⟩

theorem posNext_le_next (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    posNext a ≤ next a := by
  obtain ⟨leN, covN, -, -⟩ := next_spec reg ca
  exact (posNext_spec reg ca).2.2.2 (next a) leN (posCovers_of_covers covN)

theorem posNext_eq_iff (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable) :
    posNext a = a ↔ PosCoreI a := by
  obtain ⟨le, cov, -, least⟩ := posNext_spec reg ca
  constructor
  · intro e
    rw [e] at cov
    exact cov
  · intro core
    exact le_antisymm (least a le_rfl core) le

theorem posNext_mono (reg : Reg Ω) {a b : Ω} (cb : (Set.Iio b).Countable) (hab : a ≤ b) :
    posNext a ≤ posNext b := by
  have ca : (Set.Iio a).Countable := cb.mono fun y hy => hy.trans_le hab
  obtain ⟨leb, covb, -, -⟩ := posNext_spec reg cb
  exact (posNext_spec reg ca).2.2.2 (posNext b) (hab.trans leb) (covb.mono_left hab)

/-- `PosCovers` drops across any immediate-predecessor step `c ⋖ b` in a `Reg` well-order. -/
theorem posCovers_of_covBy (reg : Reg Ω) {a b c : Ω} (hcb : c ⋖ b) (hcov : PosCovers a b) :
    PosCovers a c := by
  classical
  intro F
  obtain ⟨d, hd⟩ := reg (F : Set Ω) F.countable_toSet
  let F' : Finset Ω := insert d F
  obtain ⟨h, ch, hlt⟩ := hcov F'
  refine ⟨h, posCopy_mono_subset ch (Finset.subset_insert d F), fun p hp => ?_⟩
  have hpd : h p < h d :=
    ch.1 p (Finset.mem_insert_of_mem hp) d (Finset.mem_insert_self d F) (hd p hp)
  have hdb : h d < b := hlt d (Finset.mem_insert_self d F)
  have hdc : h d ≤ c := not_lt.mp fun hcd => hcb.2 hcd hdb
  exact hpd.trans_le hdc

theorem posNext_not_covBy_of_lt (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    (hlt : a < posNext a) {c : Ω} : ¬ c ⋖ posNext a := by
  intro hcb
  have hac : a ≤ c := not_lt.mp fun hca => hcb.2 hca hlt
  have hcov : PosCovers a c := posCovers_of_covBy reg hcb (posNext_spec reg ca).2.1
  have hle : posNext a ≤ c := (posNext_spec reg ca).2.2.2 c hac hcov
  exact not_lt_of_ge hle hcb.1

/-- Positive stage 1: `S_I^+ := posNext (botI reg)`. -/
noncomputable def posStageOneI (reg : Reg Ω) : Ω :=
  posNext (botI reg)

theorem posStageOneI_le_stageOneI (reg : Reg Ω) :
    posStageOneI reg ≤ stageOneI reg :=
  posNext_le_next reg (Iio_botI_countable reg)

theorem posStageOneI_le_leastPosCoreI (reg : Reg Ω) :
    posStageOneI reg ≤ leastPosCoreI reg :=
  (posNext_spec reg (Iio_botI_countable reg)).2.2.2 (leastPosCoreI reg)
    (botI_le reg _) (PosCovers.mono_left (leastPosCoreI_posCoreI reg) (botI_le reg _))

theorem botI_lt_posStageOneI (reg : Reg Ω) : botI reg < posStageOneI reg := by
  obtain ⟨h, -, hlt⟩ := (posNext_spec reg (Iio_botI_countable reg)).2.1 ({botI reg} : Finset Ω)
  have hb : h (botI reg) < posStageOneI reg := hlt (botI reg) (Finset.mem_singleton_self _)
  exact (botI_le reg (h (botI reg))).trans_lt hb

theorem posStageOneI_not_covBy (reg : Reg Ω) {c : Ω} : ¬ c ⋖ posStageOneI reg :=
  posNext_not_covBy_of_lt reg (Iio_botI_countable reg) (botI_lt_posStageOneI reg)

theorem posStageOneI_isSuccLimit_ordinal :
    Order.IsSuccLimit (posStageOneI reg_ordinal.{0}) := by
  have h0 : (0 : Ordinal.{0}) < posStageOneI reg_ordinal.{0} := by
    simpa [botI_ordinal] using botI_lt_posStageOneI reg_ordinal.{0}
  refine ⟨not_isMin_of_lt h0, fun b hb => posStageOneI_not_covBy reg_ordinal.{0} hb⟩

/-- **Positive stage convergence:** the least positive core point above `z` is the least upper
bound of the iterates `posNext^[n] z`. -/
theorem posStage_core (reg : Reg Ω) {z : Ω} (cz : (Set.Iio z).Countable) :
    ∃ c : Ω, (∀ n, posNext^[n] z ≤ c) ∧ (∀ y < c, ∃ n, y < posNext^[n] z) ∧ PosCoreI c ∧
      (Set.Iio c).Countable ∧ ∀ c', z ≤ c' → PosCoreI c' → c ≤ c' := by
  classical
  have cA : ∀ n, (Set.Iio (posNext^[n] z)).Countable := by
    intro n
    induction n with
    | zero => exact cz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (posNext_spec reg ih).2.2.1
  have leA : ∀ n, posNext^[n] z ≤ posNext^[n + 1] z := fun n => by
    rw [Function.iterate_succ_apply']
    exact (posNext_spec reg (cA n)).1
  have cov : ∀ n, PosCovers (posNext^[n] z) (posNext^[n + 1] z) := fun n => by
    rw [Function.iterate_succ_apply']
    exact (posNext_spec reg (cA n)).2.1
  have Amono : Monotone fun n => posNext^[n] z := monotone_nat_of_le_succ leA
  let U : Set Ω := {b | ∀ n, posNext^[n] z ≤ b}
  have ne : U.Nonempty := by
    obtain ⟨b, hb⟩ := reg (Set.range fun n => posNext^[n] z) (Set.countable_range _)
    exact ⟨b, fun n => (hb _ ⟨n, rfl⟩).le⟩
  have below : ∀ y < wellFounded_lt.min U ne, ∃ n, y < posNext^[n] z := by
    intro y hy
    have nu : y ∉ U := fun hU => wellFounded_lt.not_lt_min U hU hy
    simp only [U, Set.mem_setOf_eq, not_forall, not_le] at nu
    exact nu
  have upper : ∀ n, posNext^[n] z ≤ wellFounded_lt.min U ne := wellFounded_lt.min_mem U ne
  refine ⟨wellFounded_lt.min U ne, upper, below, fun F => ?_, ?_, fun c' zc core => ?_⟩
  · have bound : ∃ N, ∀ p ∈ F, p < wellFounded_lt.min U ne → p < posNext^[N] z := by
      induction F using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert q F _ ih =>
        obtain ⟨N, hN⟩ := ih
        by_cases qc : q < wellFounded_lt.min U ne
        · obtain ⟨n, hn⟩ := below q qc
          refine ⟨max N n, fun p hp pc => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact hn.trans_le (Amono (le_max_right N n))
          · exact (hN p hp pc).trans_le (Amono (le_max_left N n))
        · refine ⟨N, fun p hp pc => ?_⟩
          rcases Finset.mem_insert.mp hp with rfl | hp
          · exact absurd pc qc
          · exact hN p hp pc
    obtain ⟨N, hN⟩ := bound
    obtain ⟨h, ch, lt⟩ := cov N F
    exact ⟨h, ⟨ch.1, fun p hp pc => ch.2.1 p hp (hN p hp pc), ch.2.2⟩,
      fun p hp => (lt p hp).trans_le (upper (N + 1))⟩
  · refine (Set.countable_iUnion fun n => cA n).mono fun y hy => ?_
    obtain ⟨n, hn⟩ := below y hy
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  · have all : ∀ n, posNext^[n] z ≤ c' := by
      intro n
      induction n with
      | zero => exact zc
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (posNext_spec reg (cA n)).2.2.2 c' ih (PosCovers.mono_left core ih)
    exact not_lt.mp (wellFounded_lt.not_lt_min U (show c' ∈ U from all))

theorem posStageOneI_eq_leastPosCoreI_iff (reg : Reg Ω) :
    posStageOneI reg = leastPosCoreI reg ↔ PosCoreI (posStageOneI reg) := by
  constructor
  · intro e
    rw [e]
    exact leastPosCoreI_posCoreI reg
  · intro hc
    exact le_antisymm (posStageOneI_le_leastPosCoreI reg) (leastPosCoreI_le reg hc)

end PositiveStages

/-! ### 2. Universal `Refl`-Pivot Barrier at Every Positive Stage -/

section ReflPivotBarrier

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Composing `PosCopy a F g` with `PosCopy b G h` when `a ≤ b` and `g '' F ⊆ G`. -/
theorem posCopy_comp_le {a b : Ω} {F G : Finset Ω} {g h : Ω → Ω}
    (hab : a ≤ b) (cg : PosCopy a F g) (hsub : ∀ p ∈ F, g p ∈ G) (ch : PosCopy b G h) :
    PosCopy a F (h ∘ g) := by
  refine ⟨fun p hp q hq pq => ch.1 (g p) (hsub p hp) (g q) (hsub q hq) (cg.1 p hp q hq pq),
    fun p hp pa => ?_, fun ys m hys hf => ?_⟩
  · have hgp : g p = p := cg.2.1 p hp pa
    simp only [Function.comp_apply, hgp]
    exact ch.2.1 p (hgp ▸ hsub p hp) (pa.trans_le hab)
  · have hf1 : Fct (ys.map g) m := cg.2.2 ys m hys hf
    have hsub1 : ∀ z ∈ ys.map g, z ∈ G := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact hsub y (hys y hy)
    simpa [List.map_map] using ch.2.2 (ys.map g) m hsub1 hf1

/-- **Universal `Refl`-Pivot Barrier at every positive stage `posNext a` (ZFC):**
For any `a` with `(Set.Iio a).Countable` and any nontrivial `Fact zs l` (`l + 2 ≤ zs.length`),
if `a ≤ zs[0] < posNext a`, then `zs[l] < posNext a`. -/
theorem fact_pivot_lt_posNext (reg : Reg Ω) {a : Ω} (ca : (Set.Iio a).Countable)
    {zs : List Ω} {l : ℕ} (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (ha : a ≤ zs[0]'(by omega)) (h0 : zs[0]'(by omega) < posNext a) :
    zs[l]'(by omega) < posNext a := by
  classical
  by_contra hge
  have hle : posNext a ≤ zs[l]'(by omega) := not_lt.mp hge
  have hcov : PosCovers a (zs[0]'(by omega)) := by
    intro F
    obtain ⟨g, cg, hltg⟩ := (posNext_spec reg ca).2.1 F
    let G : Finset Ω := F.image g
    have hGb : ∀ y ∈ G, y < zs[l]'(by omega) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact (hltg p hp).trans_le hle
    obtain ⟨h, ch, hlth⟩ := posCopy_Iio_of_fact hf hlen G hGb
    refine ⟨h ∘ g, posCopy_comp_le ha cg (fun p hp => Finset.mem_image_of_mem g hp) ch,
      fun p hp => hlth (g p) (Finset.mem_image_of_mem g hp)⟩
  have hmin : posNext a ≤ zs[0]'(by omega) := (posNext_spec reg ca).2.2.2 _ ha hcov
  exact not_lt_of_ge hmin h0

/-- **Unconditional `Refl`-Pivot Barrier at `S_I^+` (ZFC):**
No nontrivial `Fact zs l` starting below `S_I^+` can have its `l`-th pivot `≥ S_I^+`. -/
theorem fact_pivot_lt_posStageOneI (reg : Reg Ω) {zs : List Ω} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) < posStageOneI reg) :
    zs[l]'(by omega) < posStageOneI reg :=
  fact_pivot_lt_posNext reg (Iio_botI_countable reg) hf hlen (botI_le reg _) h0

/-- **Signed-vs-Positive Stage-1 Crossing Obstruction (ZFC):**
Any nontrivial `Fact zs l` with `zs[0] < S_I ≤ zs[l]` must have its base in `[S_I^+, S_I)`,
and in particular witnesses a strict separation `S_I^+ < S_I`. -/
theorem fact_crossing_stageOneI_ge_posStageOneI (reg : Reg Ω) {zs : List Ω} {l : ℕ}
    (hf : Fct zs l) (hlen : l + 2 ≤ zs.length)
    (h0 : zs[0]'(by omega) < stageOneI reg) (hl : stageOneI reg ≤ zs[l]'(by omega)) :
    posStageOneI reg ≤ zs[0]'(by omega) ∧ posStageOneI reg < stageOneI reg := by
  have hge : posStageOneI reg ≤ zs[0]'(by omega) := by
    by_contra hlt
    have hlt' : zs[0]'(by omega) < posStageOneI reg := not_le.mp hlt
    have hpiv : zs[l]'(by omega) < posStageOneI reg :=
      fact_pivot_lt_posStageOneI reg hf hlen hlt'
    exact not_lt_of_ge hl (hpiv.trans_le (posStageOneI_le_stageOneI reg))
  exact ⟨hge, hge.trans_lt h0⟩

end ReflPivotBarrier

/-! ### 3. Sharpening the `A-R1565` Rank Chain (`R_all ≤ S_I^+ ≤ S_I ≤ S_min^I ≤ C_I`) -/

section RankChain

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Certificates reflect below any `PosCovers` target (ZFC).**
`Cert` only needs order-preservation and forward `Fact`-preservation, i.e., `PosCopy`. -/
theorem cert_below_of_posCovers {a b : Ω} (cov : PosCovers a b) {P : Pat} {θ : ℕ → Ω}
    (c : Cert (imageSystem Ω).toSys P θ) :
    ∃ θ' : ℕ → Ω, Cert (imageSystem Ω).toSys P θ' ∧ ∀ i, θ' i < b := by
  classical
  let I : List ℕ := List.range (P.length + 2) ++ P.flatMap (·.1)
  let F : Finset Ω := (I.map θ).toFinset
  obtain ⟨h, ch, lt⟩ := cov F
  have mem : ∀ i ∈ I, θ i ∈ F := fun i hi => List.mem_toFinset.mpr (List.mem_map_of_mem hi)
  have inI : ∀ i, i ≤ P.length + 1 → i ∈ I := fun i hi =>
    List.mem_append_left _ (List.mem_range.mpr (by omega))
  refine ⟨fun i => if i ∈ I then h (θ i) else h (θ 0), ⟨?_, ?_⟩, ?_⟩
  · intro i j ij jtop
    have hi : i ∈ I := inI i (by omega)
    have hj : j ∈ I := inI j jtop
    simp only [if_pos hi, if_pos hj]
    exact ch.1 _ (mem i hi) _ (mem j hj) (c.mono i j ij jtop)
  · intro r hr
    have sub : ∀ i ∈ r.1, i ∈ I := fun i hi =>
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hi⟩)
    have e : r.1.map (fun i => if i ∈ I then h (θ i) else h (θ 0)) = (r.1.map θ).map h := by
      rw [List.map_map]
      exact List.map_congr_left fun i hi => by simp only [if_pos (sub i hi), Function.comp]
    change Fct (r.1.map fun i => if i ∈ I then h (θ i) else h (θ 0)) r.2
    rw [e]
    exact ch.2.2 (r.1.map θ) r.2 (fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
      exact mem i (sub i hi)) (c.rows r hr)
  · intro i
    by_cases hi : i ∈ I
    · simp only [if_pos hi]
      exact lt _ (mem i hi)
    · simp only [if_neg hi]
      exact lt _ (mem 0 (inI 0 (by omega)))

/-- Every certified valid pattern (completion included) has rank strictly below `S_I^+` (ZFC). -/
theorem rank_lt_posStageOneI {P : Pat} {θ : ℕ → Ordinal.{0}}
    (v : Valid P) (c : Cert (imageSystem Ordinal.{0}).toSys P θ) {α : Ordinal.{0}}
    (hr : HasRankRaw P α) : α < posStageOneI reg_ordinal.{0} := by
  obtain ⟨θ', c', lt⟩ :=
    cert_below_of_posCovers (posNext_spec reg_ordinal.{0} (Iio_botI_countable reg_ordinal.{0})).2.1 c
  exact (hasRankRaw_le_top _ (imageSystem Ordinal.{0}).chainImage hr v c').trans_lt (lt _)

/-- **Sharpened `ranks_below_core` (conditional on `NormalMeasure`):**
Under a normal measure on any well-order, every valid pattern (completion included) has a rank
strictly below `S_I^+ = posStageOneI reg_ordinal.{0}`. -/
theorem ranks_below_posStageOneI {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ]
    (M : NormalMeasure Λ) (P : Pat) (v : Valid P) :
    ∃ α : Ordinal.{0}, HasRankRaw P α ∧ α < posStageOneI reg_ordinal.{0} := by
  obtain ⟨_, _, _, _, cert⟩ := ordinal_core.{0}
  obtain ⟨θ, cθ, -⟩ := cert M P v
  obtain ⟨α, hr⟩ := ranked_of_imageCert (imageSystem Ordinal.{0}) v cθ
  exact ⟨α, hr, rank_lt_posStageOneI v cθ hr⟩

/-- **Unified ZFC stage chain in any `Reg` well-order:**
`S_I^+ ≤ S_I ≤ S_min^I ≤ C_I` and `S_I^+ ≤ C_I^+ ≤ C_I`. -/
theorem imageCore_stage_chain (reg : Reg Ω) :
    posStageOneI reg ≤ stageOneI reg ∧
    stageOneI reg ≤ coordMinBoundI reg ∧
    coordMinBoundI reg ≤ leastCoreI reg ∧
    posStageOneI reg ≤ leastPosCoreI reg ∧
    leastPosCoreI reg ≤ leastCoreI reg :=
  ⟨posStageOneI_le_stageOneI reg,
   stageOneI_le_coordMinBoundI reg,
   coordMinBoundI_le_leastCoreI reg,
   posStageOneI_le_leastPosCoreI reg,
   leastPosCoreI_le_leastCoreI reg⟩

end RankChain

/-! ### 4. Exact Calibration of `S_I^+` as the Finite `Fact`-Clique Supremum -/

section FactCliqueCalibration

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- A `k`-element strictly increasing tuple in `Ω` such that EVERY shaped sublist drawn from its
range is a `SubtleOmega.Fact`. -/
def FactClique (k : ℕ) (v : Fin k → Ω) : Prop :=
  StrictMono v ∧ ∀ ys m, (∀ y ∈ ys, y ∈ Set.range v) → Shape ys m → Fct ys m

/-- There exists a `k`-element `FactClique` lying strictly below `b`. -/
def HasCliqueBelow (k : ℕ) (b : Ω) : Prop :=
  ∃ v : Fin k → Ω, FactClique k v ∧ ∀ i, v i < b

private theorem list_lift_range {α β : Type*} (f : α → β) :
    ∀ (ys : List β), (∀ y ∈ ys, y ∈ Set.range f) → ∃ xs : List α, xs.map f = ys
  | [], _ => ⟨[], rfl⟩
  | y :: rest, hys => by
    obtain ⟨a, ha⟩ := hys y List.mem_cons_self
    obtain ⟨xs, hxs⟩ := list_lift_range f rest (fun z hz => hys z (List.mem_cons_of_mem y hz))
    exact ⟨a :: xs, by simp [ha, hxs]⟩

/-- Every `PosCopy` preserves `FactClique k`. -/
theorem posCopy_factClique {a : Ω} {k : ℕ} {v : Fin k → Ω} {F : Finset Ω} {h : Ω → Ω}
    (hv : FactClique k v) (hsub : ∀ i, v i ∈ F) (ch : PosCopy a F h) :
    FactClique k (h ∘ v) := by
  refine ⟨fun i j hij => ch.1 (v i) (hsub i) (v j) (hsub j) (hv.1 hij), ?_⟩
  intro ys m hys hsh
  obtain ⟨is, rfl⟩ := list_lift_range (h ∘ v) ys hys
  let xs : List Ω := is.map v
  have hmap : xs.map h = is.map (h ∘ v) := by rw [List.map_map]
  have hxs : ∀ x ∈ xs, x ∈ Set.range v := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, rfl⟩
  have hxsF : ∀ x ∈ xs, x ∈ F := by
    intro x hx
    obtain ⟨i, rfl⟩ := hxs x hx
    exact hsub i
  have hsh_xs : Shape xs m := by
    refine ⟨?_, hsh.2.1, by simpa [xs] using hsh.2.2⟩
    have hpw_map : (xs.map h).Pairwise (· < ·) := hmap.symm ▸ hsh.1
    rw [List.pairwise_map] at hpw_map
    refine hpw_map.imp_of_mem fun {x y} hx hy hlt => ?_
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hxy
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (ch.1 y (hxsF y hy) x (hxsF x hx) hyx) (lt_asymm hlt)
  have hf_xs : Fct xs m := hv.2 xs m hxs hsh_xs
  rw [← hmap]
  exact ch.2.2 xs m hxsF hf_xs

/-- Every realizable `k`-element `FactClique` has a copy strictly below `S_I^+` (ZFC). -/
theorem hasCliqueBelow_posStageOneI_of_exists (reg : Reg Ω) {k : ℕ}
    (hk : ∃ v : Fin k → Ω, FactClique k v) :
    HasCliqueBelow k (posStageOneI reg) := by
  classical
  obtain ⟨v, hv⟩ := hk
  let F : Finset Ω := Finset.univ.image v
  obtain ⟨h, ch, hlt⟩ := (posNext_spec reg (Iio_botI_countable reg)).2.1 F
  refine ⟨h ∘ v, posCopy_factClique hv (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) ch,
    fun i => hlt (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩

/-- If every finite size `k` has a `FactClique` below `b`, then `PosCovers (botI reg) b` (ZFC). -/
theorem posCovers_botI_of_forall_hasCliqueBelow (reg : Reg Ω) {b : Ω}
    (hall : ∀ k : ℕ, HasCliqueBelow k b) :
    PosCovers (botI reg) b := by
  classical
  intro F
  let L : List Ω := F.sort (· ≤ ·)
  have hpw : L.Pairwise (· < ·) := F.sortedLT_sort.pairwise
  have hmem : ∀ p, p ∈ L ↔ p ∈ F := fun p => Finset.mem_sort _
  obtain ⟨v, hv, hvb⟩ := hall L.length
  let h : Ω → Ω := fun p =>
    if hp : L.idxOf p < L.length then v ⟨L.idxOf p, hp⟩ else botI reg
  have hidx_lt : ∀ p ∈ F, L.idxOf p < L.length := fun p hp =>
    List.idxOf_lt_length_of_mem ((hmem p).mpr hp)
  have h_eq : ∀ p (hp : p ∈ F), h p = v ⟨L.idxOf p, hidx_lt p hp⟩ := fun p hp => by
    simp only [h, dif_pos (hidx_lt p hp)]
  have hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q := by
    intro p hp q hq pq
    rw [h_eq p hp, h_eq q hq]
    apply hv.1
    change L.idxOf p < L.idxOf q
    by_contra hge
    rcases (not_lt.mp hge).lt_or_eq with hlt | heq
    · have hst := List.pairwise_iff_getElem.mp hpw _ _ (hidx_lt q hq) (hidx_lt p hp) hlt
      rw [List.getElem_idxOf (hidx_lt q hq), List.getElem_idxOf (hidx_lt p hp)] at hst
      exact lt_asymm pq hst
    · have e1 := List.getElem_idxOf (hidx_lt p hp)
      have e2 := List.getElem_idxOf (hidx_lt q hq)
      have : p = q := by rw [← e1, ← e2]; congr 1; exact heq.symm
      exact pq.ne this
  refine ⟨h, ⟨hmono, fun p _ plt => absurd plt (not_lt_of_ge (botI_le reg p)), ?_⟩, ?_⟩
  · intro ys m hys hf
    have hsh : Shape ys m := fact_shape hf
    have hsh_map : Shape (ys.map h) m := by
      refine ⟨?_, hsh.2.1, by simpa using hsh.2.2⟩
      rw [List.pairwise_map]
      exact hsh.1.imp_of_mem fun {x y} hx hy hxy => hmono x (hys x hx) y (hys y hy) hxy
    have hrng : ∀ y ∈ ys.map h, y ∈ Set.range v := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ⟨⟨L.idxOf x, hidx_lt x (hys x hx)⟩, (h_eq x (hys x hx)).symm⟩
    exact hv.2 (ys.map h) m hrng hsh_map
  · intro p hp
    rw [h_eq p hp]
    exact hvb _

/-- **ZFC Equivalence:** If arbitrarily large finite `FactClique`s exist in `Ω`, then for every `b`,
`PosCovers (botI reg) b ↔ ∀ k, HasCliqueBelow k b`. -/
theorem posCovers_botI_iff_forall_hasCliqueBelow (reg : Reg Ω)
    (hex : ∀ k : ℕ, ∃ v : Fin k → Ω, FactClique k v) (b : Ω) :
    PosCovers (botI reg) b ↔ ∀ k : ℕ, HasCliqueBelow k b := by
  constructor
  · intro hcov k
    classical
    obtain ⟨v, hv⟩ := hex k
    let F : Finset Ω := Finset.univ.image v
    obtain ⟨h, ch, hlt⟩ := hcov F
    exact ⟨h ∘ v, posCopy_factClique hv (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) ch,
      fun i => hlt (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
  · exact posCovers_botI_of_forall_hasCliqueBelow reg

/-- **Exact `Fact`-Clique Supremum Calibration of `S_I^+` (ZFC under clique existence):**
`S_I^+` is the unique least `b` such that every `k : ℕ` admits a `k`-element `FactClique` below `b`. -/
theorem posStageOneI_eq_cliqueSup (reg : Reg Ω)
    (hex : ∀ k : ℕ, ∃ v : Fin k → Ω, FactClique k v) :
    (∀ k : ℕ, HasCliqueBelow k (posStageOneI reg)) ∧
    (∀ b : Ω, (∀ k : ℕ, HasCliqueBelow k b) → posStageOneI reg ≤ b) := by
  refine ⟨fun k => hasCliqueBelow_posStageOneI_of_exists reg (hex k), fun b hb => ?_⟩
  exact (posNext_spec reg (Iio_botI_countable reg)).2.2.2 b (botI_le reg b)
    (posCovers_botI_of_forall_hasCliqueBelow reg hb)

/-- In `IterUlt M`, the first `k` seeds form a `FactClique k` (from `CompletionLos.seed_fact`). -/
theorem seed_factClique (M : NormalMeasure Ω) (k : ℕ) :
    FactClique k (fun i : Fin k => seed (M := M) i.val) := by
  refine ⟨fun i j hij => seed_strictMono M hij, ?_⟩
  intro ys m hys hsh
  obtain ⟨is, rfl⟩ := list_lift_range (fun i : Fin k => seed (M := M) i.val) ys hys
  let L : List ℕ := is.map Fin.val
  have hmap : L.map (seed (M := M)) = is.map (fun i : Fin k => seed (M := M) i.val) := by
    rw [List.map_map]; rfl
  have hpw : L.Pairwise (· < ·) := by
    have h1 := hsh.1
    rw [← hmap, List.pairwise_map] at h1
    exact h1.imp fun h => (seed_strictMono M).lt_iff_lt.mp h
  have hlen : m < L.length := by simpa [L] using hsh.2.2
  rw [← hmap]
  exact seed_fact (M := M) hpw hsh.2.1 hlen

/-- Transferring a `FactClique k` from `IterUlt M` down to the measured well-order `Ω`. -/
theorem exists_factClique_in_measured (M : NormalMeasure Ω) (k : ℕ) :
    ∃ v : Fin k → Ω, FactClique k v := by
  classical
  let v₀ : Fin k → IterUlt M := fun i => seed (M := M) i.val
  have hv₀ : FactClique k v₀ := seed_factClique M k
  let F : Finset (IterUlt M) := Finset.univ.image v₀
  obtain ⟨g, gm, -, gf⟩ := seed_copy F
  refine ⟨g ∘ v₀, fun i j hij => gm _ (Finset.mem_image_of_mem v₀ (Finset.mem_univ i))
      _ (Finset.mem_image_of_mem v₀ (Finset.mem_univ j)) (hv₀.1 hij), ?_⟩
  intro ys m hys hsh
  obtain ⟨is, rfl⟩ := list_lift_range (g ∘ v₀) ys hys
  let xs : List (IterUlt M) := is.map v₀
  have hmap : xs.map g = is.map (g ∘ v₀) := by rw [List.map_map]
  have hxs : ∀ x ∈ xs, x ∈ Set.range v₀ := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, rfl⟩
  have hxsF : ∀ x ∈ xs, x ∈ F := fun x hx => by
    obtain ⟨i, rfl⟩ := hxs x hx
    exact Finset.mem_image_of_mem v₀ (Finset.mem_univ i)
  have hsh_xs : Shape xs m := by
    refine ⟨?_, hsh.2.1, by simpa [xs] using hsh.2.2⟩
    have hpw_map : (xs.map g).Pairwise (· < ·) := hmap.symm ▸ hsh.1
    rw [List.pairwise_map] at hpw_map
    refine hpw_map.imp_of_mem fun {x y} hx hy hlt => ?_
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hxy
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (gm y (hxsF y hy) x (hxsF x hx) hyx) (lt_asymm hlt)
  rw [← hmap]
  exact (gf xs m hxsF).mp (hv₀.2 xs m hxs hsh_xs)

/-- A normal measure on `Ω` implies `Ω` has no maximum element. -/
theorem nomax_of_normalMeasure (M : NormalMeasure Ω) (x : Ω) : ∃ y : Ω, x < y := by
  have htail : Set.Ioi x ∈ M.U := M.tail x
  have hne : (Set.Ioi x).Nonempty := M.U.nonempty_of_mem htail
  exact hne

/-- Transferring a `FactClique k` from any `Ω` with no max element to `Ordinal.{u}`,
and thence to ANY `Reg Λ`. -/
theorem factClique_pos (nomax : ∀ x : Ω, ∃ y, x < y) {k : ℕ} {v : Fin k → Ω}
    (hv : FactClique k v) : FactClique k (fun i => pos (v i)) := by
  refine ⟨fun i j hij => pos_mono (hv.1 hij), ?_⟩
  intro ys m hys hsh
  obtain ⟨is, rfl⟩ := list_lift_range (fun i => pos (v i)) ys hys
  let xs : List Ω := is.map v
  have hmap : xs.map pos = is.map (fun i => pos (v i)) := by rw [List.map_map]; rfl
  have hxs : ∀ x ∈ xs, x ∈ Set.range v := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, rfl⟩
  have hsh_xs : Shape xs m := by
    refine ⟨?_, hsh.2.1, by simpa [xs] using hsh.2.2⟩
    have h1 := hsh.1
    rw [← hmap, List.pairwise_map] at h1
    exact h1.imp fun h => pos_mono.lt_iff_lt.mp h
  rw [← hmap]
  exact (fact_initial pos_mono pos_init nomax xs m).mp (hv.2 xs m hxs hsh_xs)

theorem exists_factClique_of_ordinal {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (regΛ : Reg Λ) {k : ℕ} (hk : ∃ v : Fin k → Ordinal.{u}, FactClique k v) :
    ∃ w : Fin k → Λ, FactClique k w := by
  classical
  obtain ⟨v, hv, hlt⟩ := hasCliqueBelow_posStageOneI_of_exists reg_ordinal.{u} hk
  have hcnt_S : (Set.Iio (posStageOneI reg_ordinal.{u})).Countable :=
    (posNext_spec reg_ordinal.{u} (Iio_botI_countable reg_ordinal.{u})).2.2.1
  have hrng : ∀ i, v i ∈ Set.range (pos : Λ → Ordinal.{u}) := fun i =>
    countable_mem_range pos_mono pos_init regΛ
      (hcnt_S.mono fun y hy => hy.trans (hlt i))
  let w : Fin k → Λ := fun i => inv pos (botI regΛ) (v i)
  have hw : ∀ i, pos (w i) = v i := fun i => f_inv (botI regΛ) (hrng i)
  refine ⟨w, fun i j hij => pos_mono.lt_iff_lt.mp (by rw [hw i, hw j]; exact hv.1 hij), ?_⟩
  intro ys m hys hsh
  obtain ⟨xs, rfl⟩ := list_lift_range w ys hys
  have hmap : (xs.map w).map pos = xs.map v := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => hw i
  refine (fact_initial pos_mono pos_init (reg_nomax regΛ) (xs.map w) m).mpr ?_
  rw [hmap]
  have hsh_v : Shape (xs.map v) m := by
    refine ⟨?_, hsh.2.1, by simpa using hsh.2.2⟩
    have h1 : (xs.map w).Pairwise (· < ·) := hsh.1
    rw [List.pairwise_map] at h1 ⊢
    exact h1.imp fun hij => by
      have := pos_mono hij
      rwa [hw, hw] at this
  exact hv.2 (xs.map v) m (fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨i, rfl⟩) hsh_v

/-- **Normal-measure calibration of `S_I^+` in EVERY `Reg` well-order `Λ`:**
If a normal measure exists on some well-order `Ω : Type u`, then every `Reg Λ` (`Λ : Type u`)
admits finite `FactClique`s of every size `k`, and `S_I^+ = posStageOneI regΛ` is the exact
least strict upper bound of all finite `FactClique`s in `Λ`. -/
theorem exists_factClique_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (regΛ : Reg Λ) (M : NormalMeasure Ω) (k : ℕ) :
    ∃ w : Fin k → Λ, FactClique k w := by
  obtain ⟨v, hv⟩ := exists_factClique_in_measured M k
  exact exists_factClique_of_ordinal regΛ ⟨fun i => pos (v i), factClique_pos (nomax_of_normalMeasure M) hv⟩

theorem posStageOneI_eq_cliqueSup_of_normalMeasure {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ]
    (regΛ : Reg Λ) (M : NormalMeasure Ω) :
    (∀ k : ℕ, HasCliqueBelow k (posStageOneI regΛ)) ∧
    (∀ b : Λ, (∀ k : ℕ, HasCliqueBelow k b) → posStageOneI regΛ ≤ b) :=
  posStageOneI_eq_cliqueSup regΛ (exists_factClique_of_normalMeasure regΛ M)

end FactCliqueCalibration

/-! ### 5. `CoreI` Does Not Imply `NoCrossingW` (Conditional on `NormalMeasure`) -/

section CoreVsNoCrossing

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **Ultrapower separation (`CoreI` does not imply `NoCrossingW`):**
In `IterUlt M`, `seed 1` is a core point (`FactLogic.seed_core_all`) yet fails `NoCrossingW`,
witnessed by the nontrivial `Fact [seed 0, seed 1, seed 2] 1`. -/
theorem seed_one_coreI_and_not_noCrossingW (M : NormalMeasure Ω) :
    CoreI (seed (M := M) 1) ∧ ¬ NoCrossingW (seed (M := M) 1) := by
  refine ⟨seed_core_all M 1, ?_⟩
  intro hnc
  have hpw : ([0, 1, 2] : List ℕ).Pairwise (· < ·) := by decide
  have hf : Fct ([0, 1, 2].map (seed (M := M))) 1 :=
    seed_fact (M := M) hpw (by decide) (by decide)
  have hlen : 1 + 2 ≤ ([0, 1, 2].map (seed (M := M))).length := by simp
  rcases hnc ([0, 1, 2].map (seed (M := M))) 1 hf hlen with hlt | hge
  · exact lt_irrefl (seed (M := M) 1) (hlt (seed (M := M) 1) (by simp))
  · exact not_lt_of_ge (hge (seed (M := M) 0) (by simp))
      (seed_strictMono M (show 0 < 1 by omega))

/-- **Ground well-order separation (`CoreI` does not imply `NoCrossingW` in `Ω`):**
Under a normal measure `M` on `Ω`, there exists `c : Ω` (in a measure-1 set of `M`, above `C_I`)
with `CoreI c` and `¬ NoCrossingW c`. (Note: this does NOT settle `NoCrossingW C_I` or
`NoCrossingW S_I`, which remain open.) -/
theorem exists_coreI_and_not_noCrossingW_of_normalMeasure (M : NormalMeasure Ω) :
    ∃ c : Ω, CoreI c ∧ ¬ NoCrossingW c := by
  have hpw : ([0, 1, 2] : List ℕ).Pairwise (· < ·) := by decide
  have hf_seed : Fct ([seed (M := M) 0, seed (M := M) 1, seed (M := M) 2]) 1 := by
    simpa using seed_fact (M := M) hpw (by decide) (by decide)
  have h_ae_fact : AE M {s : ℕ → Ω | Fct ([seed (M := M) 0, seed (M := M) 1, seed (M := M) 2].map (val · s)) 1} :=
    (los' [seed (M := M) 0, seed (M := M) 1, seed (M := M) 2] 1).mp hf_seed
  have h_ae_val0 : AE M {s : ℕ → Ω | val (seed (M := M) 0) s = s 0} := val_seed (M := M) 0
  have h_ae_val1 : AE M {s : ℕ → Ω | val (seed (M := M) 1) s = s 1} := val_seed (M := M) 1
  have h_ae_val2 : AE M {s : ℕ → Ω | val (seed (M := M) 2) s = s 2} := val_seed (M := M) 2
  have h_ae_core1 : AE M {s : ℕ → Ω | CoreI (s 1)} := by
    refine ⟨2, ?_⟩
    change {x : Ω | prodMem M 1 {ys : Fin 1 → Ω | ∀ s : ℕ → Ω,
      (∀ i : Fin 2, s i = Fin.cons (α := fun _ => Ω) x ys i) → CoreI (s 1)}} ∈ M.U
    refine Filter.mem_of_superset Filter.univ_mem fun x _ => ?_
    change {y : Ω | prodMem M 0 {zs : Fin 0 → Ω | ∀ s : ℕ → Ω,
      (∀ i : Fin 2, s i = Fin.cons (α := fun _ => Ω) x (Fin.cons (α := fun _ => Ω) y zs) i) → CoreI (s 1)}} ∈ M.U
    refine Filter.mem_of_superset (core_measure_one M) fun y hy => ?_
    intro s hs
    have h1 : s 1 = y := hs 1
    rw [h1]
    exact hy
  have h_all : AE M ({s : ℕ → Ω | Fct ([seed (M := M) 0, seed (M := M) 1, seed (M := M) 2].map (val · s)) 1} ∩
      ({s : ℕ → Ω | val (seed (M := M) 0) s = s 0} ∩
      ({s : ℕ → Ω | val (seed (M := M) 1) s = s 1} ∩
      ({s : ℕ → Ω | val (seed (M := M) 2) s = s 2} ∩
       {s : ℕ → Ω | CoreI (s 1)})))) :=
    h_ae_fact.inter (h_ae_val0.inter (h_ae_val1.inter (h_ae_val2.inter h_ae_core1)))
  obtain ⟨s, hs_fact, hs0, hs1, hs2, hcore⟩ := h_all.nonempty
  have hf : Fct [s 0, s 1, s 2] 1 := by
    simp only [Set.mem_setOf_eq, List.map_cons, List.map_nil] at hs_fact
    rw [hs0, hs1, hs2] at hs_fact
    exact hs_fact
  have hsh : Shape [s 0, s 1, s 2] 1 := fact_shape hf
  have h01 : s 0 < s 1 := by
    have h := (List.pairwise_cons.mp hsh.1).1 (s 1) (by simp)
    exact h
  refine ⟨s 1, hcore, fun hnc => ?_⟩
  rcases hnc [s 0, s 1, s 2] 1 hf (by simp) with hlt | hge
  · exact lt_irrefl (s 1) (hlt (s 1) (by simp))
  · exact not_lt_of_ge (hge (s 0) (by simp)) h01

end CoreVsNoCrossing

/-! ### 6. `R1Calculator` Kernel Checks Below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaEnd : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaAdd1 : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaAdd1End : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2

theorem r1check_pos_stage_one_below_eps0 :
    endpoint oOmega = oOmegaAdd1 ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaEnd ∧
    endpoint oOmegaPowOmegaAdd1 = oOmegaPowOmegaAdd1End ∧
    intervalCheck ⟨oOmega, by decide⟩ ⟨oOmegaAdd1, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaAdd1, by decide⟩ ⟨oOmegaPowOmegaAdd1End, by decide⟩ = true := by
  decide

end R1Checks

end LogicUnity.CrossRepo.ImageCorePosStageOne

#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posNext_spec
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posNext_le_next
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posNext_eq_iff
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posNext_mono
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posCovers_of_covBy
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posStageOneI_not_covBy
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posStageOneI_isSuccLimit_ordinal
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posStage_core
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posStageOneI_eq_leastPosCoreI_iff
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.fact_pivot_lt_posNext
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.fact_pivot_lt_posStageOneI
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.fact_crossing_stageOneI_ge_posStageOneI
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.cert_below_of_posCovers
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.rank_lt_posStageOneI
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.ranks_below_posStageOneI
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.imageCore_stage_chain
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posCopy_factClique
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.hasCliqueBelow_posStageOneI_of_exists
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posCovers_botI_iff_forall_hasCliqueBelow
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posStageOneI_eq_cliqueSup
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.seed_factClique
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.exists_factClique_of_normalMeasure
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.posStageOneI_eq_cliqueSup_of_normalMeasure
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.seed_one_coreI_and_not_noCrossingW
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.exists_coreI_and_not_noCrossingW_of_normalMeasure
#print axioms LogicUnity.CrossRepo.ImageCorePosStageOne.r1check_pos_stage_one_below_eps0
