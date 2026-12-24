import LogicUnity.CrossRepo.ImageCoreCrossingClosureCases
import LogicUnity.CrossRepo.ImageCoreCrossingGreatestCut

/-!
# CLOSURE on I (`S = K`): `PosCoreI S` Equivalence, Class III `posFailParam` Anatomy,
# `LastCut` Jump Bounds, and Unconditional Non-Core `ClosedHead` / `ReplyMatrix` Head Pinning

This file advances `BLOCKED-OPUS56.md` item #4 (`CLOSURE on I`, `S = K`, components 3, 6, 9).
It is completely self-contained against the repository (no inbox imports, no `sorry`, no
`native_decide`, only `[propext, Classical.choice, Quot.sound]`).

**Scope note:** This file does **not** settle `S = K`. It establishes exact structural
equivalences and obstructions across the positive-stage regime (`PosCoreI S`, `stageJump reg`,
`posFailParam reg`, `LastCut`, `ClosedHead`, `EscapeAt`, and `ReplyMatrix`).

## Main results

1. **Exact `PosCoreI S` equivalence & limit continuity of `PosCovers`:**
   - `posCovers_of_forall_lt_posCovers`: if `z` is a limit (`∀ x < z, ∃ y, x < y ∧ y < z`)
     and `∀ y < z, PosCovers y d`, then `PosCovers z d`.
   - `posCoreI_stageOneI_iff_forall_posCovers`: `PosCoreI S ↔ ∀ z < S, PosCovers z S`.
   - `posCoreI_stageOneI_iff_forall_posNext_le`: `PosCoreI S ↔ ∀ z < S, posNext z ≤ S`.
   - `not_posCoreI_stageOneI_iff`: `¬PosCoreI S ↔ ∃ z < S, S < posNext z`.

2. **Class III anatomy (`¬PosCoreI S`) — least positive failing parameter `posFailParam`:**
   - `posFailParam`: when `¬PosCoreI S`, the unique least `p < S` with `¬PosCovers p S`
     (equivalently `S < posNext p`).
   - `exists_covBy_posFailParam`: `posFailParam` is a successor (`∃ b₊, b₊ ⋖ posFailParam`)
     with `PosCovers b₊ S`, `posNext b₊ ≤ S`, and `S < posNext (stepUp reg b₊)`.
   - `posFailParam_witness_mem_pred_and_high`: every finite witness `F` to
     `¬PosCovers (posFailParam) S` contains the predecessor `b₊` and some `x ≥ S`.
   - `leastFailParamI_le_posFailParam`: in Class III, `LastCut a S` holds with
     `D ≤ a < leastFailParamI reg hSK ≤ posFailParam reg hnp < S`.
   - `posFailParam_pred_stageJump_dichotomy`: sharp dichotomy on `b₊` relative to `stageJump reg`.
   - `not_posCoreI_greatestCut_ne_stageOneI`: in Class III, the unique `GreatestCut g` satisfies
     `g ≠ S` (either `g < S ∧ LastCut g S` or `S < g`).

3. **`Covers` vs `posNext`, `LastCut` jump bounds, and Class I purely negative failure:**
   - `posNext_le_of_covers_stageOneI` and `posNext_eq_of_stageJump_le_covers`.
   - `lastCut_lt_stageJump`: every `LastCut a S` satisfies `a < stageJump reg` (and every cut
     `c < S` has `c ≤ a < stageJump reg` and `posNext c ≤ a < S`).
   - `classI_leastFailParam_purely_negative`: in Class I (`stageJump reg = S`), if `S < K`,
     then `p* = leastFailParamI reg hSK` is a purely negative failure (`PosCovers p* S`,
     `posNext p* < S`, `posNext (posNext p*) < S`, `¬Covers p* S`), and `∃ a, LastCut a S ∧ a < p*`.

4. **Unconditional non-core `ClosedHead`, `EscapeAt`/`ReplyMatrix` head pinning, and `S = D`:**
   - `closedHead_of_noncore_posNext_two_lt`: for any `p < d` with `(Set.Iio p).Countable`,
     `¬PosCoreI p`, and `posNext (posNext p) < d`, `ClosedHead d p` holds unconditionally
     (and `¬EscapeAt d p` whenever `PosCoreI d`).
   - `escapeAt_head_dichotomy` and `replyMatrix_head_dichotomy`: under `CutLimit S`, every
     escaping head `p < S` is either a positive core `< stageJump reg` or a top non-core with
     `posNext (posNext p) = S`, `stageJump reg ≤ posNext p`, and `c < posNext p` for all
     positive cores `c < S` (and `c < p` for all positive-core cuts `c < S`).
   - `replyMatrix_roofs_posNext_eq`: every roof `Y n` of a `ReplyMatrix` at `S` satisfies
     `stageJump reg < Y n ∧ Y n < S ∧ Cut (Y n) ∧ posNext (Y n) = S ∧ ¬PosCoreI (Y n)`.
   - `cutLimit_stageOneI_eq_leastCoreI_iff_active_heads` and `cutLimit_eq_leastPosCoreI_iff`:
     exact `S = K` reduction to active heads (and to `posNext (posNext p) = S` when `S = D`).
-/

namespace LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.ImageCoreBlocks
open LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds
open LogicUnity.CrossRepo.ImageCoreCofinalLift
open LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut

set_option linter.unusedSectionVars false

universe u

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)

local notation "O" => botI reg
local notation "D" => leastPosCoreI reg
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg

/-! ### Local countability and `stageJump` helpers -/

section Helpers

private theorem posCovers_of_covers {a b : Ω} (h : Covers a b) : PosCovers a b := fun F =>
  let ⟨f, hf, hlt⟩ := h F
  ⟨f, posCopy_of_copy hf, hlt⟩

include reg

private theorem Iio_stageOneI_countable : (Set.Iio S).Countable :=
  (next_spec reg (Iio_botI_countable reg)).2.2.1

private theorem Iio_countable_of_le_S {x : Ω} (hx : x ≤ S) : (Set.Iio x).Countable :=
  (Iio_stageOneI_countable reg).mono fun _ h => lt_of_lt_of_le h hx

private theorem posNext_le_of_posCoreI {c z : Ω} (hc : PosCoreI c)
    (cz : (Set.Iio z).Countable) (hzc : z ≤ c) : posNext z ≤ c :=
  (posNext_spec reg cz).2.2.1 c (posCovers_mono_left hzc hc)

private theorem posNext_lt_of_lt_posCoreI {c z : Ω} (hc : PosCoreI c)
    (cz : (Set.Iio z).Countable) (hzc : z ≤ c) (hcS : c < S) : posNext z < S :=
  (posNext_le_of_posCoreI reg hc cz hzc).trans_lt hcS

private theorem stageOneI_le_posNext_self : S ≤ posNext S :=
  (posNext_spec reg (Iio_stageOneI_countable reg)).1

/-- The least ordinal `z` with `S ≤ posNext z` (exists since `S ≤ posNext S`). -/
noncomputable def stageJump : Ω :=
  WellFounded.min wellFounded_lt {z : Ω | S ≤ posNext z}
    ⟨S, stageOneI_le_posNext_self reg⟩

theorem stageJump_le_stageOneI : stageJump reg ≤ S :=
  WellFounded.min_le wellFounded_lt (show S ∈ {z : Ω | S ≤ posNext z} from stageOneI_le_posNext_self reg)

theorem stageOneI_le_posNext_stageJump : S ≤ posNext (stageJump reg) :=
  WellFounded.min_mem wellFounded_lt {z : Ω | S ≤ posNext z}
    ⟨S, stageOneI_le_posNext_self reg⟩

theorem posNext_lt_of_lt_stageJump {z : Ω} (hz : z < stageJump reg) : posNext z < S := by
  by_contra! hge
  exact WellFounded.not_lt_min wellFounded_lt {w : Ω | S ≤ posNext w} hge hz

theorem stageJump_le_of_le_posNext {z : Ω} (hz : S ≤ posNext z) : stageJump reg ≤ z :=
  WellFounded.min_le wellFounded_lt (show z ∈ {w : Ω | S ≤ posNext w} from hz)

theorem stageJump_eq_stageOneI_iff : stageJump reg = S ↔ ∀ z < S, posNext z < S := by
  constructor
  · intro heq z hz
    exact posNext_lt_of_lt_stageJump reg (heq ▸ hz)
  · intro hall
    refine le_antisymm (stageJump_le_stageOneI reg) ?_
    by_contra! hlt
    exact (hall _ hlt).not_ge (stageOneI_le_posNext_stageJump reg)

theorem posCoreI_lt_stageJump {c : Ω} (hcS : c < S) (hc : PosCoreI c) : c < stageJump reg := by
  by_contra! hge
  have h1 : S ≤ posNext c :=
    (stageOneI_le_posNext_stageJump reg).trans
      (posNext_mono reg (Iio_countable_of_le_S reg hcS.le) hge)
  have h2 : posNext c = c := (posNext_eq_iff reg (Iio_countable_of_le_S reg hcS.le)).mpr hc
  exact hcS.not_ge (h2 ▸ h1)

theorem not_posCoreI_of_stageJump_le_lt {c : Ω} (hj : stageJump reg ≤ c) (hcS : c < S) :
    ¬PosCoreI c := fun hc => (posCoreI_lt_stageJump reg hcS hc).not_ge hj

theorem leastPosCoreI_le_stageOneI : D ≤ S := by
  rcases stages_cases reg with ⟨_, hpos, _⟩ | ⟨a, ha, hDa, _, _, _⟩
  · exact leastPosCoreI_le reg hpos
  · exact hDa.trans ha.lt.le

private theorem noncore_terminal_stable {p q r : Ω} {W : List Ω} {l : ℕ}
    (cp : (Set.Iio p).Countable) (hnp : ¬PosCoreI p)
    (hd : W.head? = some p) (hlen : l + 1 ≤ W.length)
    (hq : posNext (posNext p) ≤ q) (hr : posNext (posNext p) ≤ r) :
    Fact (W ++ [q]) l ↔ Fact (W ++ [r]) l := by
  have hp_lt : p < posNext p :=
    (posNext_spec reg cp).1.lt_of_ne (fun e => hnp ((posNext_eq_iff reg cp).mp e.symm))
  have cnp : (Set.Iio (posNext p)).Countable := (posNext_spec reg cp).2.2.2
  have hcov_base : PosCovers (posNext p) (posNext (posNext p)) := (posNext_spec reg cnp).2.1
  have hcov_q : PosCovers (posNext p) q := posCovers_mono_right hq hcov_base
  have hcov_r : PosCovers (posNext p) r := posCovers_mono_right hr hcov_base
  have hsafe : Safe p (posNext p) := safe_next reg cp le_rfl hp_lt
  have hbound : ∀ {u : Ω}, Fact (W ++ [u]) l → ∀ x ∈ W, x < posNext p := by
    intro u hu
    obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp hd
    have hlen' : l + 1 < ((p :: w) ++ [u]).length := by simp at hlen ⊢; omega
    have hbelow := below_all reg cp hu hlen' le_rfl hp_lt
    simpa only [List.dropLast_concat] using hbelow
  exact ⟨fun hu => ImageCoreBlocks.change hcov_r hcov_q hsafe hd (hbound hu) hu,
         fun hu => ImageCoreBlocks.change hcov_q hcov_r hsafe hd (hbound hu) hu⟩

end Helpers

/-! ### 1. Exact `PosCoreI S` Equivalence & Limit Continuity of `PosCovers` -/

section PosCoreEquivalence

/-- **Limit continuity of `PosCovers`:** if `z` is a limit (`∀ x < z, ∃ y, x < y ∧ y < z`)
with at least one element below it, and `PosCovers y d` holds for every `y < z`,
then `PosCovers z d`. -/
theorem posCovers_of_forall_lt_posCovers {z d : Ω}
    (hbot : ∃ y, y < z)
    (hlim : ∀ x < z, ∃ y, x < y ∧ y < z)
    (hcov : ∀ y < z, PosCovers y d) :
    PosCovers z d := by
  classical
  intro F
  let Flo := F.filter (· < z)
  obtain ⟨y, hyz, hFlo⟩ : ∃ y < z, ∀ x ∈ Flo, x < y := by
    by_cases hne : Flo.Nonempty
    · obtain ⟨y, hmy, hyz⟩ := hlim (Flo.max' hne) (Finset.mem_filter.mp (Finset.max'_mem Flo hne)).2
      exact ⟨y, hyz, fun x hx => lt_of_le_of_lt (Finset.le_max' Flo x hx) hmy⟩
    · obtain ⟨y, hyz⟩ := hbot
      exact ⟨y, hyz, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨f, hf, hlt⟩ := hcov y hyz F
  refine ⟨f, ⟨hf.1, ?_, hf.2.2⟩, hlt⟩
  intro x hxF hxz
  exact hf.2.1 x hxF (hFlo x (Finset.mem_filter.mpr ⟨hxF, hxz⟩))

include reg

/-- `S` is a limit (`∀ x < S, ∃ y, x < y ∧ y < S`), since `stageOneI_not_covBy` rules out
a `CovBy` predecessor. -/
theorem stageOneI_is_limit : ∀ x < S, ∃ y, x < y ∧ y < S := by
  intro x hxS
  by_contra hno
  push Not at hno
  have hcov : x ⋖ S := ⟨hxS, fun y hxy hyS => (hno y hxy).not_gt hyS⟩
  exact stageOneI_not_covBy reg hcov

/-- **Exact `PosCoreI S` equivalence (via `PosCovers`):**
`PosCoreI S ↔ ∀ z < S, PosCovers z S`. -/
theorem posCoreI_stageOneI_iff_forall_posCovers :
    PosCoreI S ↔ ∀ z < S, PosCovers z S := by
  constructor
  · intro hpos z hzS
    exact posCovers_mono_left hzS.le hpos
  · intro hall
    exact posCovers_of_forall_lt_posCovers ⟨O, botI_lt_stageOneI reg⟩
      (stageOneI_is_limit reg) hall

/-- **Exact `PosCoreI S` equivalence (via `posNext`):**
`PosCoreI S ↔ ∀ z < S, posNext z ≤ S`. -/
theorem posCoreI_stageOneI_iff_forall_posNext_le :
    PosCoreI S ↔ ∀ z < S, posNext z ≤ S := by
  rw [posCoreI_stageOneI_iff_forall_posCovers]
  constructor
  · intro hall z hzS
    exact (posNext_spec reg (Iio_countable_of_le_S reg hzS.le)).2.2.1 S (hall z hzS)
  · intro hall z hzS
    exact posCovers_mono_right (hall z hzS)
      (posNext_spec reg (Iio_countable_of_le_S reg hzS.le)).2.1

/-- **Exact Class III characterization:**
`¬PosCoreI S ↔ ∃ z < S, S < posNext z`. -/
theorem not_posCoreI_stageOneI_iff :
    ¬PosCoreI S ↔ ∃ z < S, S < posNext z := by
  rw [posCoreI_stageOneI_iff_forall_posNext_le]
  push Not
  rfl

/-- If `PosCoreI S`, then `posNext (stageJump reg) = S`. -/
theorem posNext_stageJump_eq_of_posCoreI (hpos : PosCoreI S) :
    posNext (stageJump reg) = S :=
  le_antisymm
    (posNext_le_of_posCoreI reg hpos
      (Iio_countable_of_le_S reg (stageJump_le_stageOneI reg)) (stageJump_le_stageOneI reg))
    (stageOneI_le_posNext_stageJump reg)

end PosCoreEquivalence

/-! ### 2. Class III Anatomy (`¬PosCoreI S`): Least Positive Failing Parameter `posFailParam` -/

section ClassIIIAnatomy

include reg

/-- When `¬PosCoreI S`, the unique least parameter `p` failing `PosCovers p S`
(equivalently `S < posNext p`). -/
noncomputable def posFailParam (hnp : ¬PosCoreI S) : Ω :=
  WellFounded.min wellFounded_lt {p : Ω | ¬PosCovers p S}
    (by
      obtain ⟨z, hzS, hgt⟩ := (not_posCoreI_stageOneI_iff reg).mp hnp
      refine ⟨z, fun hcov => hgt.not_ge ?_⟩
      exact (posNext_spec reg (Iio_countable_of_le_S reg hzS.le)).2.2.1 S hcov)

theorem not_posCovers_posFailParam (hnp : ¬PosCoreI S) :
    ¬PosCovers (posFailParam reg hnp) S :=
  WellFounded.min_mem wellFounded_lt {p : Ω | ¬PosCovers p S} _

theorem posCovers_of_lt_posFailParam (hnp : ¬PosCoreI S) {q : Ω}
    (hq : q < posFailParam reg hnp) : PosCovers q S := by
  by_contra hncov
  exact WellFounded.not_lt_min wellFounded_lt {p : Ω | ¬PosCovers p S} hncov hq

theorem posFailParam_lt_stageOneI (hnp : ¬PosCoreI S) :
    posFailParam reg hnp < S := by
  obtain ⟨z, hzS, hgt⟩ := (not_posCoreI_stageOneI_iff reg).mp hnp
  have hncov : ¬PosCovers z S := fun hcov =>
    hgt.not_ge ((posNext_spec reg (Iio_countable_of_le_S reg hzS.le)).2.2.1 S hcov)
  exact lt_of_le_of_lt (WellFounded.min_le wellFounded_lt hncov) hzS

theorem posCovers_stageOneI_iff_lt_posFailParam (hnp : ¬PosCoreI S) (q : Ω) :
    PosCovers q S ↔ q < posFailParam reg hnp := by
  constructor
  · intro hcov
    by_contra! hge
    exact not_posCovers_posFailParam reg hnp (posCovers_mono_left hge hcov)
  · exact posCovers_of_lt_posFailParam reg hnp

theorem stageOneI_lt_posNext_posFailParam (hnp : ¬PosCoreI S) :
    S < posNext (posFailParam reg hnp) := by
  by_contra! hle
  have hlt := posFailParam_lt_stageOneI reg hnp
  have hcov : PosCovers (posFailParam reg hnp) S :=
    posCovers_mono_right hle (posNext_spec reg (Iio_countable_of_le_S reg hlt.le)).2.1
  exact not_posCovers_posFailParam reg hnp hcov

theorem posNext_le_of_lt_posFailParam (hnp : ¬PosCoreI S) {q : Ω}
    (hq : q < posFailParam reg hnp) : posNext q ≤ S := by
  have hqS : q < S := hq.trans (posFailParam_lt_stageOneI reg hnp)
  exact (posNext_spec reg (Iio_countable_of_le_S reg hqS.le)).2.2.1 S
    (posCovers_of_lt_posFailParam reg hnp hq)

theorem stageJump_le_posFailParam (hnp : ¬PosCoreI S) :
    stageJump reg ≤ posFailParam reg hnp :=
  stageJump_le_of_le_posNext reg (stageOneI_lt_posNext_posFailParam reg hnp).le

theorem leastPosCoreI_lt_posFailParam (hnp : ¬PosCoreI S) :
    D < posFailParam reg hnp := by
  rw [← posCovers_stageOneI_iff_lt_posFailParam reg hnp]
  exact posCovers_mono_right (leastPosCoreI_le_stageOneI reg) (leastPosCoreI_posCoreI reg)

/-- **Successor anatomy of `posFailParam`:** in Class III (`¬PosCoreI S`), `posFailParam`
has a unique `CovBy` predecessor `b₊ ⋖ posFailParam` with `PosCovers b₊ S`, `posNext b₊ ≤ S`,
and `S < posNext (posFailParam)`. -/
theorem exists_covBy_posFailParam (hnp : ¬PosCoreI S) :
    ∃ b : Ω, b ⋖ posFailParam reg hnp ∧ PosCovers b S ∧ posNext b ≤ S ∧
      S < posNext (posFailParam reg hnp) := by
  have hbot : ∃ y, y < posFailParam reg hnp := ⟨D, leastPosCoreI_lt_posFailParam reg hnp⟩
  have hnotlim : ¬∀ x < posFailParam reg hnp, ∃ y, x < y ∧ y < posFailParam reg hnp := by
    intro hlim
    exact not_posCovers_posFailParam reg hnp
      (posCovers_of_forall_lt_posCovers hbot hlim (fun y hy => posCovers_of_lt_posFailParam reg hnp hy))
  push Not at hnotlim
  obtain ⟨b, hb_lt, hb_max⟩ := hnotlim
  have hcovby : b ⋖ posFailParam reg hnp :=
    ⟨hb_lt, fun y hby hy => (hb_max y hby).not_gt hy⟩
  exact ⟨b, hcovby, posCovers_of_lt_posFailParam reg hnp hb_lt,
    posNext_le_of_lt_posFailParam reg hnp hb_lt, stageOneI_lt_posNext_posFailParam reg hnp⟩

/-- **Witness anatomy for `posFailParam`:** if `b ⋖ posFailParam` and `F : Finset Ω` is any
finite set witnessing `¬PosCovers (posFailParam) S` (no `PosCopy` of `F` below `S` fixing
`< posFailParam`), then `b ∈ F` and `F` contains an element `≥ S`. -/
theorem posFailParam_witness_mem_pred_and_high (hnp : ¬PosCoreI S) {b : Ω}
    (hcovby : b ⋖ posFailParam reg hnp) {F : Finset Ω}
    (hwit : ∀ f : Ω → Ω, PosCopy (posFailParam reg hnp) F f → ∃ x ∈ F, S ≤ f x) :
    b ∈ F ∧ ∃ x ∈ F, S ≤ x := by
  constructor
  · by_contra hbF
    obtain ⟨f, hf, hlt⟩ := posCovers_of_lt_posFailParam reg hnp hcovby.lt F
    have hf' : PosCopy (posFailParam reg hnp) F f := by
      refine ⟨hf.1, ?_, hf.2.2⟩
      intro x hxF hxlt
      have hxle : x ≤ b := le_of_not_gt fun hbx => hcovby.2 hbx hxlt
      have hxne : x ≠ b := fun heq => hbF (heq ▸ hxF)
      exact hf.2.1 x hxF (lt_of_le_of_ne hxle hxne)
    obtain ⟨x, hxF, hxge⟩ := hwit f hf'
    exact hxge.not_gt (hlt x hxF)
  · have hid : PosCopy (posFailParam reg hnp) F id :=
      ⟨fun _ _ _ _ h => h, fun _ _ _ => rfl, fun xs _ _ h => by simpa using h⟩
    exact hwit id hid

/-- In Class III (`¬PosCoreI S`), `S < K` and `LastCut a S` holds with
`D ≤ a < leastFailParamI reg hSK ≤ posFailParam reg hnp < S`. -/
theorem classIII_lastCut_and_failParam_order (hnp : ¬PosCoreI S) :
    ∃ (hSK : S < K) (a : Ω), LastCut a S ∧ D ≤ a ∧ a < leastFailParamI reg hSK ∧
      leastFailParamI reg hSK ≤ posFailParam reg hnp ∧ posFailParam reg hnp < S := by
  have hSK : S < K := by
    refine lt_of_le_of_ne (stageOneI_le_leastCoreI reg) fun heq => ?_
    exact hnp (posCoreI_of_coreI ((stageOneI_eq_leastCoreI_iff reg).mp heq))
  rcases stages_cases reg with ⟨_, hpos, _⟩ | ⟨a, ha, hDa, _, _, hcov⟩
  · exact False.elim (hnp hpos)
  · have ha_lt : a < leastFailParamI reg hSK :=
      (covers_stageOneI_iff_lt_leastFailParamI reg hSK a).mp hcov
    have hle : leastFailParamI reg hSK ≤ posFailParam reg hnp := by
      by_contra! hlt
      exact not_posCovers_posFailParam reg hnp
        (posCovers_of_covers (covers_of_lt_leastFailParamI reg hSK hlt))
    exact ⟨hSK, a, ha, hDa, ha_lt, hle, posFailParam_lt_stageOneI reg hnp⟩

/-- **Predecessor dichotomy relative to `stageJump reg`:** for `b ⋖ posFailParam`, either
(1) `stageJump reg = posFailParam` and `posNext b < S < posNext (posFailParam)`, or
(2) `stageJump reg ≤ b`, `posNext b = S < posNext (posFailParam)`, and `¬PosCoreI b`. -/
theorem posFailParam_pred_stageJump_dichotomy (hnp : ¬PosCoreI S) {b : Ω}
    (hcovby : b ⋖ posFailParam reg hnp) :
    (b < stageJump reg ∧ stageJump reg = posFailParam reg hnp ∧
      posNext b < S ∧ S < posNext (posFailParam reg hnp)) ∨
    (stageJump reg ≤ b ∧ posNext b = S ∧ S < posNext (posFailParam reg hnp) ∧ ¬PosCoreI b) := by
  have hgt := stageOneI_lt_posNext_posFailParam reg hnp
  have hbS : b < S := hcovby.lt.trans (posFailParam_lt_stageOneI reg hnp)
  rcases lt_or_ge b (stageJump reg) with hlt | hge
  · left
    have heq : stageJump reg = posFailParam reg hnp :=
      le_antisymm (stageJump_le_posFailParam reg hnp)
        (le_of_not_gt fun hlt2 => hcovby.2 hlt hlt2)
    exact ⟨hlt, heq, posNext_lt_of_lt_stageJump reg hlt, hgt⟩
  · right
    have hposb_le : posNext b ≤ S := posNext_le_of_lt_posFailParam reg hnp hcovby.lt
    have hposb_ge : S ≤ posNext b :=
      (stageOneI_le_posNext_stageJump reg).trans
        (posNext_mono reg (Iio_countable_of_le_S reg hbS.le) hge)
    exact ⟨hge, le_antisymm hposb_le hposb_ge, hgt, not_posCoreI_of_stageJump_le_lt reg hge hbS⟩

/-- In Class III (`¬PosCoreI S`), the unique `GreatestCut g` cannot equal `S`:
either `g < S ∧ LastCut g S` or `S < g`. -/
theorem not_posCoreI_greatestCut_ne_stageOneI (hnp : ¬PosCoreI S) {g : Ω}
    (hg : GreatestCut g) :
    (g < S ∧ LastCut g S) ∨ S < g := by
  rcases lt_trichotomy g S with hlt | rfl | hgt
  · exact .inl ⟨hlt, hg.last reg hlt⟩
  · exact False.elim (hnp (hg.positive reg))
  · exact .inr hgt

end ClassIIIAnatomy

/-! ### 3. `Covers` vs `posNext`, `LastCut` Jump Bounds, and Class I Purely Negative Failure -/

section LastCutAndClassI

include reg

/-- Any parameter `b < S` with `Covers b S` satisfies `posNext b ≤ S`. -/
theorem posNext_le_of_covers_stageOneI {b : Ω} (hbS : b < S) (hcov : Covers b S) :
    posNext b ≤ S :=
  (posNext_spec reg (Iio_countable_of_le_S reg hbS.le)).2.2.1 S (posCovers_of_covers hcov)

/-- Any parameter `b ∈ [stageJump reg, S)` with `Covers b S` satisfies `posNext b = S`. -/
theorem posNext_eq_of_stageJump_le_covers {b : Ω} (hj : stageJump reg ≤ b) (hbS : b < S)
    (hcov : Covers b S) : posNext b = S :=
  le_antisymm (posNext_le_of_covers_stageOneI reg hbS hcov)
    ((stageOneI_le_posNext_stageJump reg).trans
      (posNext_mono reg (Iio_countable_of_le_S reg hbS.le) hj))

/-- **Exact `LastCut` jump bound:** if `LastCut a S`, then `a < stageJump reg`, and every
cut `c < S` satisfies `c ≤ a < stageJump reg` and `posNext c ≤ a < S`. -/
theorem lastCut_lt_stageJump {a : Ω} (ha : LastCut a S) :
    a < stageJump reg ∧ ∀ c < S, Cut c → c ≤ a ∧ c < stageJump reg ∧ posNext c ≤ a := by
  have ha_pos : PosCoreI a := ha.positive reg
  have ha_lt_j : a < stageJump reg := posCoreI_lt_stageJump reg ha.lt ha_pos
  refine ⟨ha_lt_j, fun c hcS hc => ?_⟩
  have hca : c ≤ a := ha.greatest c hc hcS
  exact ⟨hca, lt_of_le_of_lt hca ha_lt_j,
    posNext_le_of_posCoreI reg ha_pos (Iio_countable_of_le_S reg hcS.le) hca⟩

/-- **Class I purely negative failure:** if `stageJump reg = S` (i.e. `∀ z < S, posNext z < S`)
and `S < K`, then:
1. `PosCoreI S` holds and `¬CutLimit S`, so there exists `a` with `LastCut a S`;
2. the least failing parameter `p* = leastFailParamI reg hSK` satisfies `a < p* < S`,
   `¬Covers p* S`, yet `PosCovers p* S`, `posNext p* < S`, and `posNext (posNext p*) < S`. -/
theorem classI_leastFailParam_purely_negative (hj : stageJump reg = S) (hSK : S < K) :
    PosCoreI S ∧
    (∃ a, LastCut a S ∧ a < leastFailParamI reg hSK) ∧
    PosCovers (leastFailParamI reg hSK) S ∧
    posNext (leastFailParamI reg hSK) < S ∧
    posNext (posNext (leastFailParamI reg hSK)) < S ∧
    ¬Covers (leastFailParamI reg hSK) S := by
  have hlt_all : ∀ z < S, posNext z < S := (stageJump_eq_stageOneI_iff reg).mp hj
  have hposS : PosCoreI S :=
    (posCoreI_stageOneI_iff_forall_posNext_le reg).mpr (fun z hz => (hlt_all z hz).le)
  have hlast : ∃ a, LastCut a S ∧ a < leastFailParamI reg hSK := by
    rcases stages_cases reg with ⟨hlim, _, _⟩ | ⟨a, ha, _, _, _, hcov⟩
    · have hEq : S = K := signed_of_posNext_cofinal reg hlim (fun p hp => by
        obtain ⟨q, hpq, hqS⟩ := stageOneI_is_limit reg p hp
        exact ⟨q, hpq, hqS, hlt_all q hqS⟩)
      exact False.elim (hSK.ne hEq)
    · exact ⟨a, ha, (covers_stageOneI_iff_lt_leastFailParamI reg hSK a).mp hcov⟩
  have hpS : leastFailParamI reg hSK < S := leastFailParamI_lt_stageOneI reg hSK
  have hnp1 : posNext (leastFailParamI reg hSK) < S := hlt_all _ hpS
  have hnp2 : posNext (posNext (leastFailParamI reg hSK)) < S := hlt_all _ hnp1
  have hpcov : PosCovers (leastFailParamI reg hSK) S :=
    posCovers_mono_right hnp1.le
      (posNext_spec reg (Iio_countable_of_le_S reg hpS.le)).2.1
  exact ⟨hposS, hlast, hpcov, hnp1, hnp2, not_covers_leastFailParamI reg hSK⟩

end LastCutAndClassI

/-! ### 4. Unconditional Non-Core `ClosedHead`, `EscapeAt`/`ReplyMatrix` Head Pinning, and `S = D` -/

section NonCoreClosedHeadAndPinning

include reg

/-- **Unconditional non-core `ClosedHead` criterion:** for any `p < d` with
`(Set.Iio p).Countable`, `¬PosCoreI p`, and `posNext (posNext p) < d`,
every recurring row with head `p` holds at `d` (`ClosedHead d p`). -/
theorem closedHead_of_noncore_posNext_two_lt {d p : Ω}
    (cp : (Set.Iio p).Countable) (hnp : ¬PosCoreI p)
    (h2 : posNext (posNext p) < d) :
    ClosedHead d p := by
  intro xs l hd hrec
  by_cases hlen : xs.length < l + 1
  · exact (fact_iff_shape_of_len_lt (by simp; omega)).mpr hrec.shape
  · push Not at hlen
    obtain ⟨y, _, hgt, hfy⟩ := hrec.above h2
    exact (noncore_terminal_stable reg cp hnp hd hlen hgt.le h2.le).mp hfy

/-- Corollary: if additionally `PosCoreI d` and `p < d`, then `¬EscapeAt d p`. -/
theorem not_escapeAt_of_noncore_posNext_two_lt {d p : Ω}
    (hd_pos : PosCoreI d) (hpd : p < d)
    (cp : (Set.Iio p).Countable) (hnp : ¬PosCoreI p)
    (h2 : posNext (posNext p) < d) :
    ¬EscapeAt d p :=
  fun hesc => (escape_iff hd_pos hpd).mp hesc
    (closedHead_of_noncore_posNext_two_lt reg cp hnp h2)

/-- **`EscapeAt` head dichotomy under `CutLimit S`:** every escaping head `p < S` is either:
(1) a positive core strictly below `stageJump reg`, OR
(2) a top non-core head with `posNext (posNext p) = S`, `stageJump reg ≤ posNext p`,
    strictly above every positive core in one `posNext` step (`∀ c < S, PosCoreI c → c < posNext p`),
    and strictly above every positive-core cut (`∀ c < S, Cut c → PosCoreI c → c < p`). -/
theorem escapeAt_head_dichotomy (hlim : CutLimit S) {p : Ω} (hpS : p < S)
    (hesc : EscapeAt S p) :
    (PosCoreI p ∧ p < stageJump reg) ∨
    (¬PosCoreI p ∧ posNext (posNext p) = S ∧ stageJump reg ≤ posNext p ∧
      (∀ c < S, PosCoreI c → c < posNext p) ∧
      (∀ c < S, Cut c → PosCoreI c → c < p)) := by
  have hposS : PosCoreI S := hlim.positive reg (signed_stage_cofinal reg)
  by_cases hpc : PosCoreI p
  · exact .inl ⟨hpc, posCoreI_lt_stageJump reg hpS hpc⟩
  · right
    have cp : (Set.Iio p).Countable := Iio_countable_of_le_S reg hpS.le
    have h2ge : S ≤ posNext (posNext p) := by
      by_contra! h2lt
      exact not_escapeAt_of_noncore_posNext_two_lt reg hposS hpS cp hpc h2lt hesc
    have hp1le : posNext p ≤ S := posNext_le_of_posCoreI reg hposS cp hpS.le
    have h2le : posNext (posNext p) ≤ S :=
      posNext_le_of_posCoreI reg hposS (Iio_countable_of_le_S reg hp1le) hp1le
    have h2eq : posNext (posNext p) = S := le_antisymm h2le h2ge
    have hjle : stageJump reg ≤ posNext p := stageJump_le_of_le_posNext reg h2ge
    refine ⟨hpc, h2eq, hjle, ?_, ?_⟩
    · intro c hcS hcpos
      exact lt_of_lt_of_le (posCoreI_lt_stageJump reg hcS hcpos) hjle
    · intro c hcS hccut hcpos
      have hle : c ≤ p := escape_after_positive reg hesc hccut hcS hcpos
      exact lt_of_le_of_ne hle (fun heq => hpc (heq ▸ hcpos))

/-- **`ReplyMatrix` roof pinning:** every roof `Y n` of a `ReplyMatrix` at `S` satisfies
`stageJump reg < Y n`, `Y n < S`, `Cut (Y n)`, `posNext (Y n) = S`, and `¬PosCoreI (Y n)`. -/
theorem replyMatrix_roofs_posNext_eq {p : Ω} {xs : List Ω} {l : ℕ} {x q b : Ω}
    {Y B : ℕ → Ω} (m : ReplyMatrix reg S p xs l x q b Y B) (n : ℕ) :
    stageJump reg < Y n ∧ Y n < S ∧ Cut (Y n) ∧ posNext (Y n) = S ∧ ¬PosCoreI (Y n) := by
  have hlim : CutLimit S := m.test.cofinal.limit reg m.test.room
  have hposS : PosCoreI S := hlim.positive reg (signed_stage_cofinal reg)
  have hqn : q < Y n := (m.levels n).1
  have hnS : Y n < S := (m.levels n).2.1
  have hncut : Cut (Y n) := (m.levels n).2.2.2
  have hcq : (Set.Iio q).Countable := Iio_countable_of_le_S reg m.test.room.le
  have hcn : (Set.Iio (Y n)).Countable := Iio_countable_of_le_S reg hnS.le
  -- First show `S ≤ posNext q` via `InteriorRequest` (no best reply at `q`).
  have hq_ge : S ≤ posNext q := by
    by_contra! hlt
    have hspec := posNext_spec reg hcq
    have hcov_S : PosCovers q S := posCovers_mono_right hlt.le hspec.2.1
    have hsafe : Safe p q := Cut.safe m.test.cut m.test.above
    have hfact_y : Fact (xs ++ [posNext q]) l := m.test.parent reg hspec.1 hlt
    have hfact_S : Fact (xs ++ [S]) l :=
      ImageCoreBlocks.change hcov_S hspec.2.1 hsafe m.test.head (m.test.low reg) hfact_y
    exact m.test.top_fails reg (m.no_best reg) hfact_S
  have hjq : stageJump reg ≤ q := stageJump_le_of_le_posNext reg hq_ge
  have hjn : stageJump reg < Y n := lt_of_le_of_lt hjq hqn
  have hn_ge : S ≤ posNext (Y n) := hq_ge.trans (posNext_mono reg hcn hqn.le)
  have hn_le : posNext (Y n) ≤ S := posNext_le_of_posCoreI reg hposS hcn hnS.le
  exact ⟨hjn, hnS, hncut, le_antisymm hn_le hn_ge,
    not_posCoreI_of_stageJump_le_lt reg hjn.le hnS⟩

/-- **`ReplyMatrix` head dichotomy:** the head `p` of any `ReplyMatrix` at `S` obeys the
exact same head dichotomy (either a positive core `< stageJump reg`, or a top non-core with
`posNext (posNext p) = S` and `stageJump reg ≤ posNext p`). -/
theorem replyMatrix_head_dichotomy {p : Ω} {xs : List Ω} {l : ℕ} {x q b : Ω}
    {Y B : ℕ → Ω} (m : ReplyMatrix reg S p xs l x q b Y B) :
    (PosCoreI p ∧ p < stageJump reg) ∨
    (¬PosCoreI p ∧ posNext (posNext p) = S ∧ stageJump reg ≤ posNext p ∧
      (∀ c < S, PosCoreI c → c < posNext p) ∧
      (∀ c < S, Cut c → PosCoreI c → c < p)) := by
  have hlim : CutLimit S := m.test.cofinal.limit reg m.test.room
  have hposS : PosCoreI S := hlim.positive reg (signed_stage_cofinal reg)
  have hpS : p < S := m.test.above.trans m.test.room
  have hesc : EscapeAt S p := by
    rw [escape_iff hposS hpS]
    intro hcl
    have hrec : Recurs S xs l := fun F hF => by
      obtain ⟨y, hyS, hFy, hcuty⟩ := hlim (insert q F) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzF
        · exact m.test.room
        · exact hF z hzF)
      have hqy : q < y := hFy q (Finset.mem_insert_self q F)
      exact ⟨y, hyS, fun z hz => hFy z (Finset.mem_insert_of_mem hz),
        m.test.parent reg hqy.le hyS⟩
    exact m.test.top_fails reg (m.no_best reg) (hcl xs l m.test.head hrec)
  exact escapeAt_head_dichotomy reg hlim hpS hesc

/-- **Active-head reduction of `S = K` under `CutLimit S`:**
`S = K` holds iff no positive core `< stageJump reg` and no top non-core head with
`posNext (posNext p) = S` escapes at `S`. -/
theorem cutLimit_stageOneI_eq_leastCoreI_iff_active_heads (hlim : CutLimit S) :
    S = K ↔
      (∀ p < stageJump reg, PosCoreI p → ¬EscapeAt S p) ∧
      (∀ p < S, ¬PosCoreI p → posNext (posNext p) = S → ¬EscapeAt S p) := by
  rw [hlim.signed_stage reg]
  constructor
  · intro hall
    exact ⟨fun p hp _ => hall p (lt_of_lt_of_le hp (stageJump_le_stageOneI reg)),
           fun p hp _ _ => hall p hp⟩
  · rintro ⟨hcore, htop⟩ p hpS hesc
    rcases escapeAt_head_dichotomy reg hlim hpS hesc with ⟨hpc, hpj⟩ | ⟨hnp, h2eq, _, _, _⟩
    · exact hcore p hpj hpc hesc
    · exact htop p hpS hnp h2eq hesc

/-- **Exact `S = D` reduction under `CutLimit S`:** when `S = D` (no positive cores below `S`),
every escaping head `p < S` unconditionally satisfies `posNext (posNext p) = S` and
`stageJump reg ≤ posNext p`, and `S = K ↔ ∀ p < S, posNext (posNext p) = S → ¬EscapeAt S p`. -/
theorem cutLimit_eq_leastPosCoreI_iff (hlim : CutLimit S) (hSD : S = D) :
    (∀ p < S, EscapeAt S p → posNext (posNext p) = S ∧ stageJump reg ≤ posNext p) ∧
    (S = K ↔ ∀ p < S, posNext (posNext p) = S → ¬EscapeAt S p) := by
  have hno_core : ∀ p < S, ¬PosCoreI p := fun p hpS hpc =>
    (hSD ▸ hpS).not_ge (leastPosCoreI_le reg hpc)
  constructor
  · intro p hpS hesc
    rcases escapeAt_head_dichotomy reg hlim hpS hesc with ⟨hpc, _⟩ | ⟨_, h2eq, hjle, _, _⟩
    · exact False.elim (hno_core p hpS hpc)
    · exact ⟨h2eq, hjle⟩
  · rw [cutLimit_stageOneI_eq_leastCoreI_iff_active_heads reg hlim]
    constructor
    · intro ⟨_, htop⟩ p hpS h2eq
      exact htop p hpS (hno_core p hpS) h2eq
    · intro htop
      exact ⟨fun p hpj hpc =>
        False.elim (hno_core p (lt_of_lt_of_le hpj (stageJump_le_stageOneI reg)) hpc),
        fun p hpS _ h2eq => htop p hpS h2eq⟩

end NonCoreClosedHeadAndPinning

#print axioms posCovers_of_forall_lt_posCovers
#print axioms posCoreI_stageOneI_iff_forall_posCovers
#print axioms posCoreI_stageOneI_iff_forall_posNext_le
#print axioms not_posCoreI_stageOneI_iff
#print axioms exists_covBy_posFailParam
#print axioms posFailParam_witness_mem_pred_and_high
#print axioms classIII_lastCut_and_failParam_order
#print axioms posFailParam_pred_stageJump_dichotomy
#print axioms not_posCoreI_greatestCut_ne_stageOneI
#print axioms posNext_le_of_covers_stageOneI
#print axioms posNext_eq_of_stageJump_le_covers
#print axioms lastCut_lt_stageJump
#print axioms classI_leastFailParam_purely_negative
#print axioms closedHead_of_noncore_posNext_two_lt
#print axioms not_escapeAt_of_noncore_posNext_two_lt
#print axioms escapeAt_head_dichotomy
#print axioms replyMatrix_roofs_posNext_eq
#print axioms replyMatrix_head_dichotomy
#print axioms cutLimit_stageOneI_eq_leastCoreI_iff_active_heads
#print axioms cutLimit_eq_leastPosCoreI_iff

end LogicUnity.CrossRepo.GeminiClosureIPosCoreLastCut
