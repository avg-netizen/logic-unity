import LogicUnity.CrossRepo.ImageCoreExchangeCriterion
import R1Calculator.Correctness

/-!
# CLOSURE on I (`S_I = C_I`): Localization of `InteriorObstruction` to `leastFailParamI`,
# Single-External-Point Reduction under `CutLimit S_I`, and `LastObstruction` Anatomy

Advances `ROADMAP.md` Active 1 (`CLOSURE on I`, `S_I = C_I` vs `S_I < C_I`, item #4 of
`lanes/main/BLOCKED-OPUS56.md`), building directly on `ImageCoreExchangeCriterion`,
`ImageCoreCrossingClosureCases`, `ImageCoreCrossingFullStep`, and `ImageCoreLeastFailParamBounds`.

All results are unconditional in ZFC (valid in any `Reg` well-order `(Ω, <)`, with specialized
`Ordinal.{0}` corollaries). This file does **not** settle `S_I = C_I` or refute it; it proves
new exact structural reductions and bounds on both branches of `signed_gap_exact` /
`signed_gap_tested`.

## Main results

### Part 1 — Branch 1 (`CutLimit S_I` / `InteriorObstruction` / `ReplyMatrix`)
1. `InteriorRequest.covers_le_cut`: every `InteriorRequest reg S p xs l x q` without a
   `BestReply` satisfies `∀ c, Covers c S → c ≤ q`.
2. `ReplyMatrix.pred_leastFailParamI_le_cut`: every `ReplyMatrix reg S p xs l x q b Y B`
   satisfies `q* ≤ q`, where `q* ⋖ leastFailParamI reg (m.gap reg)` is the unique immediate
   predecessor of `p_I*` (and on `Ordinal.{0}`, `ω^(ω + 1) ≤ q* ≤ q`).
3. `EscapeAt.no_cut_between_and_covers`: if `EscapeAt S p` and `Covers c S`, then there is
   no `Cut q` strictly between `p` and `c`.
4. `not_escapeAt_below_cut_of_covers` & `not_escapeAt_below_of_cutLimit_covers`:
   below any cut `q < c` with `Covers c S` (and below any `c` with `CutLimit c ∧ Covers c S`),
   `¬ EscapeAt S p` holds for all `p`.
5. `CutLimit.exact_tail_below_cut_of_covers`: under `CutLimit S`, every finite set `F ⊆ Iio q`
   below a cut `q < c` with `Covers c S` has stable `TerminalType` at `S`.
6. `InteriorRequest.leastTopTypeParam_stageOneI` & `InteriorRequest.leastTopTypeParam_stepUp`:
   for any `InteriorRequest reg S p xs l x q` without a `BestReply`, the finite witness
   `F := insert S (insert q xs.toFinset)` has `F.filter (S ≤ ·) = {S}`,
   `LeastTopTypeParam S F S`, and `LeastTopTypeParam (stepUp reg q) F S`.
7. `CutLimit.stageOneI_eq_leastCoreI_iff_Iic_covers`: **exact single-external-point reduction**
   under `CutLimit S`: `S = K` iff every finite subset `F ⊆ Iic S` (no points above `S`) has a
   signed `S`-copy strictly below `S`.
8. `InteriorRequest.at_covers_drops_below`: at the boundary `q = q*` (`Covers q S`), every
   signed `q`-copy `f` of `insert S (insert q xs.toFinset)` below `S` must satisfy `f q < f S < q`.

### Part 2 — Branch 2 (`LastCut a S` / `LastObstruction` / `RowArrays` / `EdgeArrays`)
9. `LastCut.least_step_eq_pred_leastFailParamI`: in `LastCut a S` with `S < K`, the parameter `b`
   of `LastCut.least_step` is unique and satisfies `b ⋖ leastFailParamI reg hlt` and
   `∀ x, Covers x S ↔ x ≤ b`.
10. `RowArrays.single_point_flip_of_up`: in `LastObstruction` with `up = true` (`c = stepUp reg b`,
    covering `b = a` and all successor `b > a`), `b ∈ xs`, and for every `i < j < n` the spliced
    row `xs.map (spliceAt (stepUp reg b) (W i) (W j))` agrees with `xs.map (W j)` on every entry
    `z ≠ b` (fixing `z < b`, mapping `z > b` to `W j z`), moves only the single entry `b` from
    `W j b` down to `W i b`, and flips `SubtleOmega.Fact · l`.
11. `RowArrays.strictAnti_at_b_of_not_up`: in `LastObstruction` with `up = false`, the column
    values `i ↦ W i b` are strictly decreasing on `0..n-1`.
12. `EdgeArrays.roof_height_true` & `EdgeArrays.roof_height_false`: unconditional ordinal lower
    bounds on the `EdgeArrays` roof `r` in `LastCut a S`:
    - when `link = true`, `position a + ω^2 < position r` (with `Double (W i a) (W i y)` and
      `position a + ω^2 ≤ position (W i a)` for every column `i < m`);
    - when `link = false`, `position a + ω^ω < position r` (with
      `position a + ω^ω < position (W i a)` for every column `i < m`).

### Part 3 — `R1Calculator` kernel verification below `ε₀` (`by decide`).
-/

namespace LogicUnity.CrossRepo.GeminiClosureIRound2

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreLeastFailParamBounds ImageCoreCofinalLift
open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
open Ordinal
open scoped Ordinal

set_option linter.unusedSectionVars false

universe u

section BranchOne

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e p q r x y : Ω} {xs : List Ω} {l : ℕ}
variable {Y B : ℕ → Ω}
variable (reg : Reg Ω)

local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg

/-- **1. `Covers`-cut barrier for `InteriorRequest`:**
if `v : InteriorRequest reg S p xs l x q` has no `BestReply`, then every `c` with `Covers c S`
must satisfy `c ≤ q`. -/
theorem InteriorRequest.covers_le_cut (v : InteriorRequest reg S p xs l x q)
    (n : ∀ a, ¬ BestReply reg q S xs l x a) (hc : Covers c S) : c ≤ q := by
  by_contra! hqc
  let F : Finset Ω := insert S (insert q xs.toFinset)
  obtain ⟨f, hf, hlt⟩ := hc F
  have hmem_xs : ∀ z ∈ xs, z ∈ F := fun z hz =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz))
  have hmem_q : q ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
  have hmem_S : S ∈ F := Finset.mem_insert_self S _
  have hfix_q : f q = q := hf.2.1 q hmem_q hqc
  have hmap_xs : xs.map f = xs := by
    refine (List.map_congr_left (g := id) fun z hz => ?_).trans (List.map_id _)
    exact hf.2.1 z (hmem_xs z hz) ((v.low reg z hz).trans hqc)
  have hiff := hf.2.2 (xs ++ [S]) l (fun z hz => by
    rcases List.mem_append.mp hz with h | h
    · exact hmem_xs z h
    · exact (List.mem_singleton.mp h) ▸ hmem_S)
  rw [List.map_append, List.map_singleton, hmap_xs] at hiff
  have hqfS : q < f S := hfix_q ▸ hf.1 q hmem_q S hmem_S v.room
  have hfSS : f S < S := hlt S hmem_S
  exact v.top_fails reg n (hiff.mpr (v.parent reg hqfS.le hfSS))

/-- **2. `ReplyMatrix` cut lies at or above the immediate predecessor `q*` of `leastFailParamI`:** -/
theorem ReplyMatrix.pred_leastFailParamI_le_cut (m : ReplyMatrix reg S p xs l x q b Y B) :
    ∀ qstar, qstar ⋖ leastFailParamI reg (m.gap reg) → qstar ≤ q := by
  intro qstar hcovBy
  have hcov : Covers qstar S := covers_of_lt_leastFailParamI reg (m.gap reg) hcovBy.1
  exact InteriorRequest.covers_le_cut reg m.test (m.no_best reg) hcov

/-- **`Ordinal.{0}` specialization of `ReplyMatrix.pred_leastFailParamI_le_cut`:**
every `ReplyMatrix` cut `q` satisfies `ω^(ω + 1) ≤ q* ≤ q < S`. -/
theorem ReplyMatrix.omega_pow_omega_add_one_le_cut_ordinal
    {p q b : Ordinal.{0}} {xs : List Ordinal.{0}} {l : ℕ} {x : Ordinal.{0}}
    {Y B : ℕ → Ordinal.{0}}
    (m : ReplyMatrix reg_ordinal.{0} (stageOneI reg_ordinal.{0}) p xs l x q b Y B) :
    (ω : Ordinal.{0}) ^ ((ω : Ordinal.{0}) + 1) ≤ q := by
  obtain ⟨qstar, _, hpow, _, hcov, _, _, _⟩ :=
    exists_succ_eq_leastFailParamI_ordinal (m.gap reg_ordinal.{0})
  exact hpow.trans (InteriorRequest.covers_le_cut reg_ordinal.{0} m.test (m.no_best reg_ordinal.{0}) hcov)

/-- Helper: if `Covers c S`, then `c ≤ S`. -/
theorem covers_stageOneI_le (hc : Covers c S) : c ≤ S := by
  by_contra! hSc
  obtain ⟨f, hf, hlt⟩ := hc {S}
  have hfix : f S = S := hf.2.1 S (Finset.mem_singleton_self S) hSc
  have hltS : f S < S := hlt S (Finset.mem_singleton_self S)
  rw [hfix] at hltS
  exact lt_irrefl S hltS

/-- **3. No cut lies strictly between an escaping head `p` and any `c` with `Covers c S`:** -/
theorem EscapeAt.no_cut_between_and_covers (he : EscapeAt S p) (hc : Covers c S)
    (hq : Cut q) (hpq : p < q) (hqc : q < c) : False := by
  obtain ⟨xs, l, x, u⟩ := escape_iff_single.mp he
  have hqS : q < S := hqc.trans_le (covers_stageOneI_le reg hc)
  have v := u.interior reg hq hpq hqS
  exact hqc.not_ge (InteriorRequest.covers_le_cut reg v ((v.no_best reg).mpr u) hc)

/-- **4a. No escape below any cut strictly below a covered parameter `c`:** -/
theorem not_escapeAt_below_cut_of_covers (hc : Covers c S) (hq : Cut q) (hqc : q < c)
    (hpq : p < q) : ¬ EscapeAt S p :=
  fun he => EscapeAt.no_cut_between_and_covers reg he hc hq hpq hqc

/-- **4b. No escape below any `CutLimit` parameter `c` with `Covers c S`:** -/
theorem not_escapeAt_below_of_cutLimit_covers (hc : Covers c S) (hlim : CutLimit c)
    (hpc : p < c) : ¬ EscapeAt S p := by
  intro he
  obtain ⟨q, hqc, hmem, hcut⟩ := hlim {p} (by simpa using hpc)
  exact EscapeAt.no_cut_between_and_covers reg he hc hcut (hmem p (Finset.mem_singleton_self p)) hqc

/-- **5. Stability of `TerminalType` at `S` for all finite sets below any cut `q < c`
with `Covers c S` (under `CutLimit S`):** -/
theorem CutLimit.exact_tail_below_cut_of_covers (hlimS : CutLimit S) (hc : Covers c S)
    (hq : Cut q) (hqc : q < c) {F : Finset Ω} (hFq : ∀ z ∈ F, z < q) :
    ∃ r < S, Cut r ∧ (∀ z ∈ F, z < r) ∧
      ∀ z, S ≤ z → ∀ y, r < y → y < S → TerminalType F z = TerminalType F y := by
  have hqS : q < S := hqc.trans_le (covers_stageOneI_le reg hc)
  exact hlimS.exact_tail reg (hlimS.positive reg (signed_stage_cofinal reg))
    (fun z hz => (hFq z hz).trans hqS)
    (fun z hz => not_escapeAt_below_cut_of_covers reg hc hq hqc (hFq z hz))

/-- **6a. Exact `LeastTopTypeParam S F S` for the single-external-point witness of
`InteriorRequest`:** -/
theorem InteriorRequest.leastTopTypeParam_stageOneI (v : InteriorRequest reg S p xs l x q)
    (n : ∀ a, ¬ BestReply reg q S xs l x a) :
    let F : Finset Ω := insert S (insert q xs.toFinset)
    (∀ z ∈ F, z ≤ S) ∧
    F.filter (S ≤ ·) = {S} ∧
    LeastTopTypeParam S F S := by
  classical
  dsimp only
  set F : Finset Ω := insert S (insert q xs.toFinset)
  have hle : ∀ z ∈ F, z ≤ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact v.room.le
      · exact ((v.low reg z (List.mem_toFinset.mp hz)).trans v.room).le
  have hfilt : F.filter (S ≤ ·) = {S} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, hSz⟩
      exact le_antisymm (hle z hz) hSz
    · rintro rfl
      exact ⟨Finset.mem_insert_self S _, le_rfl⟩
  refine ⟨hle, hfilt, ⟨id, copy_id S F, hle⟩, fun f hf => ?_⟩
  exact ⟨S, Finset.mem_insert_self S _, v.finite_obstruction reg n f hf⟩

/-- **6b. Exact `LeastTopTypeParam (stepUp reg q) F S`:** -/
theorem InteriorRequest.leastTopTypeParam_stepUp (v : InteriorRequest reg S p xs l x q)
    (n : ∀ a, ¬ BestReply reg q S xs l x a) :
    LeastTopTypeParam (stepUp reg q) (insert S (insert q xs.toFinset)) S := by
  set F : Finset Ω := insert S (insert q xs.toFinset)
  have hle : ∀ z ∈ F, z ≤ S := (InteriorRequest.leastTopTypeParam_stageOneI reg v n).1
  refine ⟨⟨id, copy_id (stepUp reg q) F, hle⟩, fun f hf => ?_⟩
  refine ⟨S, Finset.mem_insert_self S _, ?_⟩
  have hmem_xs : ∀ z ∈ xs, z ∈ F := fun z hz =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz))
  have hmem_q : q ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
  have hmem_S : S ∈ F := Finset.mem_insert_self S _
  have hqs : q < stepUp reg q := (cov_step reg q).1
  have hfix_q : f q = q := hf.2.1 q hmem_q hqs
  have hmap_xs : xs.map f = xs := by
    refine (List.map_congr_left (g := id) fun z hz => ?_).trans (List.map_id _)
    exact hf.2.1 z (hmem_xs z hz) ((v.low reg z hz).trans hqs)
  have hiff := hf.2.2 (xs ++ [S]) l (fun z hz => by
    rcases List.mem_append.mp hz with h | h
    · exact hmem_xs z h
    · exact (List.mem_singleton.mp h) ▸ hmem_S)
  rw [List.map_append, List.map_singleton, hmap_xs] at hiff
  have hqfS : q < f S := hfix_q ▸ hf.1 q hmem_q S hmem_S v.room
  exact le_of_not_gt fun hfSS => v.top_fails reg n (hiff.mpr (v.parent reg hqfS.le hfSS))

/-- **7. Exact single-external-point reduction under `CutLimit S`:**
when `CutLimit S` holds, `S = K` iff every finite subset `F ⊆ Iic S` (containing no points
strictly above `S`) has a signed `S`-copy strictly below `S`. -/
theorem CutLimit.stageOneI_eq_leastCoreI_iff_Iic_covers (hlim : CutLimit S) :
    S = K ↔ ∀ F : Finset Ω, (∀ z ∈ F, z ≤ S) → ∃ f, Copy S F f ∧ ∀ z ∈ F, f z < S := by
  constructor
  · intro hSK F _
    exact ((stageOneI_eq_leastCoreI_iff reg).mp hSK) F
  · intro hIic
    by_contra hne
    have hlt : S < K := (stageOneI_le_leastCoreI reg).lt_of_ne hne
    obtain ⟨p, xs, l, x, hmat⟩ := (hlim.matrix_iff reg).mp hlt
    obtain ⟨q, _, b, Y, B, m⟩ := hmat O (botI_lt_stageOneI reg)
    let F : Finset Ω := insert S (insert q xs.toFinset)
    have hle : ∀ z ∈ F, z ≤ S := (InteriorRequest.leastTopTypeParam_stageOneI reg m.test (m.no_best reg)).1
    obtain ⟨f, hf, hflt⟩ := hIic F hle
    have hge : S ≤ f S := m.test.finite_obstruction reg (m.no_best reg) f hf
    exact hge.not_gt (hflt S (Finset.mem_insert_self S _))

/-- **8. Boundary drop at `q = q*`:**
if `v : InteriorRequest reg S p xs l x q` has no `BestReply` and `Covers q S` holds, then
every signed `q`-copy `f` of `insert S (insert q xs.toFinset)` below `S` drops both `q` and `S`
strictly below `q`: `f q < f S < q`. -/
theorem InteriorRequest.at_covers_drops_below (v : InteriorRequest reg S p xs l x q)
    (n : ∀ a, ¬ BestReply reg q S xs l x a)
    {f : Ω → Ω} (hf : Copy q (insert S (insert q xs.toFinset)) f)
    (hflt : ∀ z ∈ insert S (insert q xs.toFinset), f z < S) :
    f q < f S ∧ f S < q := by
  let F : Finset Ω := insert S (insert q xs.toFinset)
  have hmem_xs : ∀ z ∈ xs, z ∈ F := fun z hz =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hz))
  have hmem_q : q ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self q _)
  have hmem_S : S ∈ F := Finset.mem_insert_self S _
  have hfqfS : f q < f S := hf.1 q hmem_q S hmem_S v.room
  have hfSS : f S < S := hflt S (Finset.mem_insert_self S _)
  refine ⟨hfqfS, ?_⟩
  by_contra! hqfS
  have hmap_xs : xs.map f = xs := by
    refine (List.map_congr_left (g := id) fun z hz => ?_).trans (List.map_id _)
    exact hf.2.1 z (hmem_xs z hz) (v.low reg z hz)
  have hiff := hf.2.2 (xs ++ [S]) l (fun z hz => by
    rcases List.mem_append.mp hz with h | h
    · exact hmem_xs z h
    · rw [List.mem_singleton.mp h]; exact hmem_S)
  rw [List.map_append, List.map_singleton, hmap_xs] at hiff
  exact v.top_fails reg n (hiff.mpr (v.parent reg hqfS hfSS))

end BranchOne

section BranchTwo

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d r t y z : Ω} {xs : List Ω} {l n m : ℕ}
variable {F H : Finset Ω} {f g : Ω → Ω}
variable (reg : Reg Ω)

local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg

/-- **9. Uniqueness of the least failing step in `LastCut a S`:**
any `b` with `Covers b S` and `¬ Covers (stepUp reg b) S` satisfies
`b ⋖ leastFailParamI reg hlt` and `∀ x, Covers x S ↔ x ≤ b`. -/
theorem LastCut.least_step_eq_pred_leastFailParamI (hlt : S < K)
    (hcov : Covers b S) (hncov : ¬ Covers (stepUp reg b) S) :
    b ⋖ leastFailParamI reg hlt ∧
    stepUp reg b = leastFailParamI reg hlt ∧
    ∀ x, Covers x S ↔ x ≤ b := by
  have hb_lt : b < leastFailParamI reg hlt := lt_leastFailParamI_of_covers reg hlt hcov
  have hstep_ge : leastFailParamI reg hlt ≤ stepUp reg b := by
    by_contra! hlt'
    exact hncov (covers_of_lt_leastFailParamI reg hlt hlt')
  have hstep_le : stepUp reg b ≤ leastFailParamI reg hlt :=
    le_of_not_gt fun hgt => (cov_step reg b).2 hb_lt hgt
  have hstep_eq : stepUp reg b = leastFailParamI reg hlt := le_antisymm hstep_le hstep_ge
  have hcb : b ⋖ leastFailParamI reg hlt := hstep_eq ▸ cov_step reg b
  refine ⟨hcb, hstep_eq, fun x => ?_⟩
  rw [covers_stageOneI_iff_lt_leastFailParamI reg hlt x]
  constructor
  · intro hxp
    by_contra! hbx
    exact hcb.2 hbx hxp
  · intro hxb
    exact hxb.trans_lt hb_lt

/-- **10. Single-point flip anatomy for `RowArrays` with `up = true` (`c = stepUp reg b`):**
`b ∈ xs`, and for every `i < j < n`, the spliced row `xs.map (spliceAt (stepUp reg b) (W i) (W j))`
agrees with `xs.map (W j)` at every entry `z ≠ b`, moves only the single entry `b` from `W j b`
down to `W i b` (with `W i b < W j b`), fixes every `z ∈ xs` with `z < b`, and flips
`SubtleOmega.Fact · l`. -/
theorem RowArrays.single_point_flip_of_up
    (hs : SplitRow F b (stepUp reg b) xs l)
    (harr : RowArrays reg a b (stepUp reg b) F xs l true) :
    b ∈ xs ∧
    ∀ t < S, ∀ n : ℕ, ∃ W : ℕ → Ω → Ω,
      (∀ i < n, InternalDiagram reg a b (stepUp reg b) t F (W i)) ∧
      ∀ i j, i < j → j < n →
        W i b < W j b ∧
        (∀ z ∈ xs, z < b → spliceAt (stepUp reg b) (W i) (W j) z = z ∧ W j z = z) ∧
        spliceAt (stepUp reg b) (W i) (W j) b = W i b ∧
        (∀ z ∈ xs, b < z → spliceAt (stepUp reg b) (W i) (W j) z = W j z) ∧
        ¬ (Fact (xs.map (W j)) l ↔
           Fact (xs.map (spliceAt (stepUp reg b) (W i) (W j))) l) := by
  have hb_mem : b ∈ xs := by
    obtain ⟨z, hzx, hbz, hzc⟩ := hs.low
    have hzb : z = b := le_antisymm (le_of_not_gt fun h => (cov_step reg b).2 h hzc) hbz
    exact hzb ▸ hzx
  refine ⟨hb_mem, fun t ht n => ?_⟩
  obtain ⟨W, hdiag, hpair⟩ := harr t ht n
  refine ⟨W, hdiag, fun i j hij hjn => ?_⟩
  obtain ⟨hlow, _, hchg⟩ := hpair i j hij hjn
  have hin : i < n := hij.trans hjn
  have hWi : Copy b F (W i) := (hdiag i hin).1
  have hWj : Copy b F (W j) := (hdiag j hjn).1
  refine ⟨hlow, ?_, ?_, ?_, ?_⟩
  · intro z hzx hzb
    have hzc : z < stepUp reg b := hzb.trans (cov_step reg b).1
    simp only [spliceAt, if_pos hzc]
    exact ⟨hWi.2.1 z (hs.mem z hzx) hzb, hWj.2.1 z (hs.mem z hzx) hzb⟩
  · simp only [spliceAt, if_pos (cov_step reg b).1]
  · intro z _ hbz
    have hnot : ¬ z < stepUp reg b := fun hzc => (cov_step reg b).2 hbz hzc
    simp only [spliceAt, if_neg hnot]
  · intro hiff
    exact hchg ((hWj.2.2 xs l hs.mem).trans hiff)

/-- **11. Strictly decreasing column values at `b` in `RowArrays` with `up = false`:** -/
theorem RowArrays.strictAnti_at_b_of_not_up
    (hbF : b ∈ F) (hbc : b < c)
    (harr : RowArrays reg a b c F xs l false) :
    ∀ t < S, ∀ n : ℕ, ∃ W : ℕ → Ω → Ω,
      (∀ i < n, InternalDiagram reg a b c t F (W i)) ∧
      ∀ i j, i < j → j < n → W j b < W i b := by
  intro t ht n
  obtain ⟨W, hdiag, hpair⟩ := harr t ht n
  exact ⟨W, hdiag, fun i j hij hjn => (hpair i j hij hjn).1 b hbF hbc⟩

/-- **12a. Unconditional ordinal height bound on `EdgeArrays` when `link = true`:**
every column `W i` satisfies `Double (W i a) (W i y)` and `position a + ω^2 ≤ position (W i a)`,
hence `position a + ω^2 < position r`. -/
theorem EdgeArrays.roof_height_true
    {r y z : Ω} (har : a < r) (_hrS : r ≤ S)
    (hcol : ∀ t < r, ∃ f, EdgeColumn reg true a y z r t f) :
    (∀ t < r, ∀ f, EdgeColumn reg true a y z r t f →
      Double (f a) (f y) ∧
      position a + ω ^ (2 : Ordinal.{u}) ≤ position (f a)) ∧
    position a + ω ^ (2 : Ordinal.{u}) < position r := by
  have hstep : ∀ t < r, ∀ f, EdgeColumn reg true a y z r t f →
      Double (f a) (f y) ∧
      position a + ω ^ (2 : Ordinal.{u}) ≤ position (f a) := by
    intro t _ f hf
    have hstr : ¬ f y ⋖ f z := hf.stretched reg
    have hdbl : Double (f a) (f y) := ⟨f z, hf.edge, hstr⟩
    have hrad := (double_iff_width reg).mp hdbl
    have hht : position a + ω ^ (2 : Ordinal.{u}) ≤ position (f a) := by
      simpa only [Nat.cast_one, one_add_one_eq_two] using hrad.height reg hf.above
    exact ⟨hdbl, hht⟩
  refine ⟨hstep, ?_⟩
  obtain ⟨f, hf⟩ := hcol a har
  exact (hstep a har f hf).2.trans_lt (position_strict hf.low)

/-- **12b. Unconditional ordinal height bound on `EdgeArrays` when `link = false`:**
every column `W i` satisfies `position a + ω^ω < position (W i a)`, hence
`position a + ω^ω < position r`. -/
theorem EdgeArrays.roof_height_false (s : LastCut a S)
    {r y z : Ω} (har : a < r) (hrS : r ≤ S)
    (hcol : ∀ t < r, ∃ f, EdgeColumn reg false a y z r t f) :
    (∀ t < r, ∀ f, EdgeColumn reg false a y z r t f →
      position a + ω ^ (ω : Ordinal.{u}) < position (f a)) ∧
    position a + ω ^ (ω : Ordinal.{u}) < position r := by
  have hstep : ∀ t < r, ∀ f, EdgeColumn reg false a y z r t f →
      position a + ω ^ (ω : Ordinal.{u}) < position (f a) := by
    intro t _ f hf
    have hnot_pin : ¬ Pin a (f a) := fun h => by
      have := hf.pinned.mp h
      contradiction
    have hpin_fy : Pin (f a) (f y) := ⟨f z, hf.edge⟩
    have hreach : Reach a (f a) := (s.reach reg).trim hf.above.le (hf.low.le.trans hrS)
    exact lt_of_not_ge fun hle =>
      hnot_pin (Cut.early_limit_pin reg s.cut hreach hf.above hpin_fy.no_prev hle)
  refine ⟨hstep, ?_⟩
  obtain ⟨f, hf⟩ := hcol a har
  exact (hstep a har f hf).trans (position_strict hf.low)

end BranchTwo

/-! ### Part 3 — `R1Calculator` kernel checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def oOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def oTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def oOmega : ONote := ONote.oadd oOne 1 ONote.zero
private def oOmegaAdd1 : ONote := ONote.oadd oOne 1 oOne
private def oOmegaAdd2 : ONote := ONote.oadd oOne 1 oTwo
private def oOmegaSq : ONote := ONote.oadd oTwo 1 ONote.zero
private def oOmegaSqAdd2 : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaPowOmega : ONote := ONote.oadd oOmega 1 ONote.zero
private def oOmegaPowOmegaEnd : ONote := ONote.oadd oOmega 1 oOmegaAdd1
private def oOmegaPowOmegaSucc : ONote := ONote.oadd oOmegaAdd1 1 ONote.zero
private def oOmegaPowOmegaSuccEnd : ONote := ONote.oadd oOmegaAdd1 1 oOmegaAdd2

/-- Kernel-checked `R1Calculator` verification of the three ordinal thresholds appearing in
this file (`ω²`, `ω^ω`, and `ω^(ω + 1)`). -/
theorem r1check_closure_i_thresholds :
    endpoint oOmegaSq = oOmegaSqAdd2 ∧
    endpoint oOmegaPowOmega = oOmegaPowOmegaEnd ∧
    endpoint oOmegaPowOmegaSucc = oOmegaPowOmegaSuccEnd ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqAdd2, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmega, by decide⟩ ⟨oOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaPowOmegaSucc, by decide⟩ ⟨oOmegaPowOmegaSuccEnd, by decide⟩ = true := by
  decide

end R1Checks

end LogicUnity.CrossRepo.GeminiClosureIRound2

#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.InteriorRequest.covers_le_cut
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.ReplyMatrix.pred_leastFailParamI_le_cut
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.ReplyMatrix.omega_pow_omega_add_one_le_cut_ordinal
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.covers_stageOneI_le
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.EscapeAt.no_cut_between_and_covers
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.not_escapeAt_below_cut_of_covers
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.not_escapeAt_below_of_cutLimit_covers
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.CutLimit.exact_tail_below_cut_of_covers
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.InteriorRequest.leastTopTypeParam_stageOneI
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.InteriorRequest.leastTopTypeParam_stepUp
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.CutLimit.stageOneI_eq_leastCoreI_iff_Iic_covers
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.InteriorRequest.at_covers_drops_below
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.LastCut.least_step_eq_pred_leastFailParamI
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.RowArrays.single_point_flip_of_up
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.RowArrays.strictAnti_at_b_of_not_up
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.EdgeArrays.roof_height_true
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.EdgeArrays.roof_height_false
#print axioms LogicUnity.CrossRepo.GeminiClosureIRound2.r1check_closure_i_thresholds
