import LogicUnity.CrossRepo.ImageCoreCrossingClosureCases
import LogicUnity.CrossRepo.ImageCoreCrossingGreatestCut

/-!
# CLOSURE on I (`S = K`): `ReplyMatrix` Truth-Segment Cutoffs, Non-Core Ceilings,
# `Local`/`Reach` Separation, `GreatestCut` Partition, and `LastCut`/`posFailParam` Collapse

This file advances `BLOCKED-OPUS56.md` item #4 (`CLOSURE on I`, `S = K`, components 3, 6, 9).
It is completely self-contained against the repository (no inbox imports, no `sorry`, no
`native_decide`, only `[propext, Classical.choice, Quot.sound]`).

**Scope note:** This file does **not** settle `S = K`. It establishes unconditional ZFC
structural laws sharpening both `InteriorObstruction` (`ReplyMatrix`) and `LastObstruction`
(`LastCut`, `EdgeArrays`, `GreatestCut`, and Class III `posFailParam`).
-/

namespace LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds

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

/-! ### Local Helpers -/

section Helpers

private theorem posCovers_of_covers {a b : Ω} (h : Covers a b) : PosCovers a b := fun F =>
  let ⟨f, hf, hlt⟩ := h F
  ⟨f, posCopy_of_copy hf, hlt⟩

private theorem posCovers_of_forall_lt_posCovers {z d : Ω}
    (hbot : ∃ y, y < z) (hlim : ∀ x < z, ∃ y, x < y ∧ y < z)
    (hcov : ∀ y < z, PosCovers y d) : PosCovers z d := by
  classical
  intro F
  let Flo := F.filter (· < z)
  obtain ⟨y, hyz, hFlo⟩ : ∃ y < z, ∀ x ∈ Flo, x < y := by
    by_cases hne : Flo.Nonempty
    · obtain ⟨y, hmy, hyz⟩ :=
        hlim (Flo.max' hne) (Finset.mem_filter.mp (Finset.max'_mem Flo hne)).2
      exact ⟨y, hyz, fun x hx => lt_of_le_of_lt (Finset.le_max' Flo x hx) hmy⟩
    · obtain ⟨y, hyz⟩ := hbot
      exact ⟨y, hyz, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  obtain ⟨f, hf, hlt⟩ := hcov y hyz F
  refine ⟨f, ⟨hf.1, ?_, hf.2.2⟩, hlt⟩
  intro x hxF hxz
  exact hf.2.1 x hxF (hFlo x (Finset.mem_filter.mpr ⟨hxF, hxz⟩))

include reg

private theorem Iio_stageOneI_countable : (Set.Iio S).Countable :=
  (next_spec reg (Iio_botI_countable reg)).2.2.1

private theorem Iio_countable_of_le_S {x : Ω} (hx : x ≤ S) : (Set.Iio x).Countable :=
  (Iio_stageOneI_countable reg).mono fun _ h => lt_of_lt_of_le h hx

private theorem posNext_le_of_posCoreI {c z : Ω} (hc : PosCoreI c)
    (cz : (Set.Iio z).Countable) (hzc : z ≤ c) : posNext z ≤ c :=
  (posNext_spec reg cz).2.2.1 c (posCovers_mono_left hzc hc)

private theorem stageOneI_le_posNext_self : S ≤ posNext S :=
  (posNext_spec reg (Iio_stageOneI_countable reg)).1

/-- The least ordinal `z` with `S ≤ posNext z`. -/
noncomputable def stageJump : Ω :=
  WellFounded.min wellFounded_lt {z : Ω | S ≤ posNext z}
    ⟨S, stageOneI_le_posNext_self reg⟩

theorem stageJump_le_stageOneI : stageJump reg ≤ S :=
  WellFounded.min_le wellFounded_lt
    (show S ∈ {z : Ω | S ≤ posNext z} from stageOneI_le_posNext_self reg)

theorem stageOneI_le_posNext_stageJump : S ≤ posNext (stageJump reg) :=
  WellFounded.min_mem wellFounded_lt {z : Ω | S ≤ posNext z}
    ⟨S, stageOneI_le_posNext_self reg⟩

theorem stageJump_le_of_le_posNext {z : Ω} (hz : S ≤ posNext z) : stageJump reg ≤ z :=
  WellFounded.min_le wellFounded_lt (show z ∈ {w : Ω | S ≤ posNext w} from hz)

theorem posCoreI_lt_stageJump {c : Ω} (hcS : c < S) (hc : PosCoreI c) : c < stageJump reg := by
  by_contra! hge
  have h1 : S ≤ posNext c :=
    (stageOneI_le_posNext_stageJump reg).trans
      (posNext_mono reg (Iio_countable_of_le_S reg hcS.le) hge)
  have h2 : posNext c = c := (posNext_eq_iff reg (Iio_countable_of_le_S reg hcS.le)).mpr hc
  exact hcS.not_ge (h2 ▸ h1)

private theorem stageOneI_is_limit : ∀ x < S, ∃ y, x < y ∧ y < S := by
  intro x hxS
  by_contra hno
  push Not at hno
  exact stageOneI_not_covBy reg ⟨hxS, fun y hxy hyS => (hno y hxy).not_gt hyS⟩

/-- When `¬PosCoreI S`, the least parameter `p` failing `PosCovers p S`. -/
noncomputable def posFailParam (hnp : ¬PosCoreI S) : Ω :=
  WellFounded.min wellFounded_lt {p : Ω | ¬PosCovers p S}
    (by
      by_contra hnone
      have hall : ∀ p, PosCovers p S := fun p => by
        by_contra hncov
        exact hnone ⟨p, hncov⟩
      exact hnp (posCovers_of_forall_lt_posCovers ⟨O, botI_lt_stageOneI reg⟩
        (stageOneI_is_limit reg) (fun y _ => hall y)))

theorem not_posCovers_posFailParam (hnp : ¬PosCoreI S) :
    ¬PosCovers (posFailParam reg hnp) S :=
  WellFounded.min_mem wellFounded_lt {p : Ω | ¬PosCovers p S} _

theorem posCovers_of_lt_posFailParam (hnp : ¬PosCoreI S) {q : Ω}
    (hq : q < posFailParam reg hnp) : PosCovers q S := by
  by_contra hncov
  exact WellFounded.not_lt_min wellFounded_lt {p : Ω | ¬PosCovers p S} hncov hq

theorem posFailParam_lt_stageOneI (hnp : ¬PosCoreI S) :
    posFailParam reg hnp < S := by
  by_contra! hge
  exact hnp (posCovers_of_forall_lt_posCovers ⟨O, botI_lt_stageOneI reg⟩
    (stageOneI_is_limit reg) (fun y hy => posCovers_of_lt_posFailParam reg hnp (lt_of_lt_of_le hy hge)))

theorem stageOneI_lt_posNext_posFailParam (hnp : ¬PosCoreI S) :
    S < posNext (posFailParam reg hnp) := by
  by_contra! hle
  have hlt := posFailParam_lt_stageOneI reg hnp
  exact not_posCovers_posFailParam reg hnp
    (posCovers_mono_right hle (posNext_spec reg (Iio_countable_of_le_S reg hlt.le)).2.1)

end Helpers

/-! ### 1. General `Reach` vs `PosCovers`, `PosCoreI`, and `stageJump` -/

section ReachAndStageJump

/-- If `PosCovers r b` and `Reach r b` (`r ≤ b ∧ Local r r b`), then `PosCoreI r`. -/
theorem posCoreI_of_posCovers_reach {r b : Ω} (hcov : PosCovers r b) (hr : Reach r b) :
    PosCoreI r := by
  classical
  intro F
  obtain ⟨f, hf, hfb⟩ := hcov F
  have hsub : ∀ x ∈ F, f x ∈ F.image f := fun x hx => Finset.mem_image_of_mem f hx
  have hlow : ∀ y ∈ F.image f, y < b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hfb x hx
  obtain ⟨g, hg, hgr⟩ := hr.2 (F.image f) hlow
  exact ⟨g ∘ f, posCopy_comp le_rfl hf hsub hg, fun x hx => hgr (f x) (hsub x hx)⟩

include reg

/-- If `PosCoreI S`, then any `r < S` with `Reach r S` is a positive core strictly below
`stageJump reg`. -/
theorem posCoreI_of_reach_stageOneI (hpos : PosCoreI S) {r : Ω} (hrS : r < S)
    (hr : Reach r S) : PosCoreI r ∧ r < stageJump reg := by
  have hpc : PosCoreI r := posCoreI_of_posCovers_reach (posCovers_mono_left hrS.le hpos) hr
  exact ⟨hpc, posCoreI_lt_stageJump reg hrS hpc⟩

/-- Under `PosCoreI S`, no ordinal `z ∈ [stageJump reg, S)` reaches `S` (and hence `Safe z S`). -/
theorem not_reach_stageOneI_of_stageJump_le (hpos : PosCoreI S) {z : Ω}
    (hj : stageJump reg ≤ z) (hzS : z < S) : ¬Reach z S ∧ Safe z S := by
  have hnr : ¬Reach z S := fun hr => (posCoreI_of_reach_stageOneI reg hpos hzS hr).2.not_ge hj
  exact ⟨hnr, safe_of_stop hzS.le hnr⟩

/-- In Class III (`¬PosCoreI S`), no `z ∈ [stageJump reg, posFailParam reg hnp)` reaches `S`. -/
theorem not_reach_stageOneI_of_stageJump_le_lt_posFailParam (hnp : ¬PosCoreI S) {z : Ω}
    (hj : stageJump reg ≤ z) (hzp : z < posFailParam reg hnp) : ¬Reach z S := by
  intro hr
  have hzS : z < S := hzp.trans (posFailParam_lt_stageOneI reg hnp)
  have hpc : PosCoreI z := posCoreI_of_posCovers_reach (posCovers_of_lt_posFailParam reg hnp hzp) hr
  exact (posCoreI_lt_stageJump reg hzS hpc).not_ge hj

end ReachAndStageJump

/-! ### 2. `GreatestCut` Global Partition & `LastCut`/`EdgeArrays`/`posFailParam` Collapse -/

section GreatestCutAndLastCut

include reg

/-- Under `CutLimit S`, the unique `GreatestCut g` satisfies `S ≤ g`. -/
theorem cutLimit_le_greatestCut (hlim : CutLimit S) {g : Ω} (hg : GreatestCut g) : S ≤ g := by
  by_contra! hlt
  obtain ⟨c, hcS, hgc, hcut⟩ := hlim {g} (by simpa using hlt)
  have hle : c ≤ g := hg.greatest c (Iio_countable_of_le_S reg hcS.le) hcut
  exact hle.not_gt (hgc g (Finset.mem_singleton_self g))

/-- If the unique `GreatestCut g` lies strictly below `S`, then `LastCut g S` holds,
`g < stageJump reg`, `¬CutLimit S`, and `¬InteriorObstruction reg`. -/
theorem greatestCut_lt_stageOneI_summary {g : Ω} (hg : GreatestCut g) (hgS : g < S) :
    LastCut g S ∧ g < stageJump reg ∧ ¬CutLimit S ∧ ¬InteriorObstruction reg := by
  have hlast : LastCut g S := hg.last reg hgS
  have hltj : g < stageJump reg := posCoreI_lt_stageJump reg hgS (hg.positive reg)
  have hnolim : ¬CutLimit S := fun hlim => (cutLimit_le_greatestCut reg hlim hg).not_gt hgS
  have hnoint : ¬InteriorObstruction reg := by
    rintro ⟨_, _, _, _, _, _, _, _, m⟩
    exact hnolim (m.test.cofinal.limit reg m.test.room)
  exact ⟨hlast, hltj, hnolim, hnoint⟩

/-- Any `LastCut a S` satisfies `a ≤ g`, and `a = g` whenever `g < S`. -/
theorem lastCut_le_greatestCut {a g : Ω} (ha : LastCut a S) (hg : GreatestCut g) :
    a ≤ g ∧ (g < S → a = g) := by
  have hag : a ≤ g := hg.greatest a (Iio_countable_of_le_S reg ha.lt.le) ha.cut
  exact ⟨hag, fun hgS => le_antisymm hag (ha.greatest g hg.cut hgS)⟩

/-- Under `PosCoreI S`, any `EdgeArrays reg a` witnessing a `LastCut a S` failure has its
limit `r` either a non-cut positive core strictly in `(a, stageJump reg)`, or equal to `S`. -/
theorem edgeArrays_limit_dichotomy_of_posCoreI {a : Ω} (ha : LastCut a S)
    (hpos : PosCoreI S) (he : EdgeArrays reg a) :
    ∃ r, a < r ∧ r ≤ S ∧ Reach r S ∧ (∀ x, ¬x ⋖ r) ∧
      ((r < stageJump reg ∧ PosCoreI r ∧ ¬Cut r) ∨ r = S) := by
  obtain ⟨r, _, _, _, har, hrS, hreach, hlim, _⟩ := he
  refine ⟨r, har, hrS, hreach, hlim, ?_⟩
  rcases hrS.lt_or_eq with hrlt | rfl
  · left
    obtain ⟨hpc, hltj⟩ := posCoreI_of_reach_stageOneI reg hpos hrlt hreach
    have hncut : ¬Cut r := fun hcut => har.not_ge (ha.greatest r hcut hrlt)
    exact ⟨hltj, hpc, hncut⟩
  · exact .inr rfl

/-- **Collapse at `stepUp reg a`:** if `LastCut a S` and `S < posNext (stepUp reg a)`, then
Class III (`¬PosCoreI S`) and `S < K` hold, and all three distinguished failure/jump
parameters coincide with `stepUp reg a`. -/
theorem lastCut_stepUp_posJump_collapse {a : Ω} (ha : LastCut a S)
    (hgt : S < posNext (stepUp reg a)) :
    ∃ (hnp : ¬PosCoreI S) (hSK : S < K),
      stageJump reg = stepUp reg a ∧
      leastFailParamI reg hSK = stepUp reg a ∧
      posFailParam reg hnp = stepUp reg a := by
  have hcov_step : a ⋖ stepUp reg a := cov_step reg a
  have hstep_lt_S : stepUp reg a < S :=
    (le_of_not_gt fun h => hcov_step.2 ha.lt h).lt_of_ne
      (fun heq => stageOneI_not_covBy reg (heq ▸ hcov_step))
  have hnp : ¬PosCoreI S := fun hpos =>
    hgt.not_ge (posNext_le_of_posCoreI reg hpos
      (Iio_countable_of_le_S reg hstep_lt_S.le) hstep_lt_S.le)
  have hSK : S < K := (stageOneI_le_leastCoreI reg).lt_of_ne fun heq =>
    hnp (posCoreI_of_coreI ((stageOneI_eq_leastCoreI_iff reg).mp heq))
  have ha_lt_j : a < stageJump reg := posCoreI_lt_stageJump reg ha.lt (ha.positive reg)
  have hj_eq : stageJump reg = stepUp reg a :=
    le_antisymm (stageJump_le_of_le_posNext reg hgt.le)
      (le_of_not_gt fun h => hcov_step.2 ha_lt_j h)
  have hncov_pos : ¬PosCovers (stepUp reg a) S := fun hpcov =>
    hgt.not_ge ((posNext_spec reg (Iio_countable_of_le_S reg hstep_lt_S.le)).2.2.1 S hpcov)
  have hncov : ¬Covers (stepUp reg a) S := fun hc => hncov_pos (posCovers_of_covers hc)
  have ha_lt_f : a < leastFailParamI reg hSK :=
    (covers_stageOneI_iff_lt_leastFailParamI reg hSK a).mp (ha.covers reg)
  have hf_le : leastFailParamI reg hSK ≤ stepUp reg a := by
    by_contra! hlt
    exact hncov (covers_of_lt_leastFailParamI reg hSK hlt)
  have hf_eq : leastFailParamI reg hSK = stepUp reg a :=
    le_antisymm hf_le (le_of_not_gt fun h => hcov_step.2 ha_lt_f h)
  have ha_lt_pf : a < posFailParam reg hnp := by
    by_contra! hle
    exact not_posCovers_posFailParam reg hnp
      (posCovers_mono_left hle (posCovers_of_covers (ha.covers reg)))
  have hpf_le : posFailParam reg hnp ≤ stepUp reg a :=
    WellFounded.min_le wellFounded_lt hncov_pos
  have hpf_eq : posFailParam reg hnp = stepUp reg a :=
    le_antisymm hpf_le (le_of_not_gt fun h => hcov_step.2 ha_lt_pf h)
  exact ⟨hnp, hSK, hj_eq, hf_eq, hpf_eq⟩

/-- **Class III failure-type dichotomy:** when `¬PosCoreI S` (so `S < K`), either the least
signed failing parameter equals `posFailParam` (a positive failure), or it lies strictly
below `posFailParam` (a purely negative failure with `PosCovers` and `posNext ≤ S`). -/
theorem classIII_leastFailParam_dichotomy (hnp : ¬PosCoreI S) :
    ∃ hSK : S < K,
      (leastFailParamI reg hSK = posFailParam reg hnp ∧
        ¬PosCovers (leastFailParamI reg hSK) S ∧
        S < posNext (leastFailParamI reg hSK)) ∨
      (leastFailParamI reg hSK < posFailParam reg hnp ∧
        PosCovers (leastFailParamI reg hSK) S ∧
        posNext (leastFailParamI reg hSK) ≤ S ∧
        ¬Covers (leastFailParamI reg hSK) S) := by
  have hSK : S < K := (stageOneI_le_leastCoreI reg).lt_of_ne fun heq =>
    hnp (posCoreI_of_coreI ((stageOneI_eq_leastCoreI_iff reg).mp heq))
  have hle : leastFailParamI reg hSK ≤ posFailParam reg hnp := by
    by_contra! hlt
    exact not_posCovers_posFailParam reg hnp
      (posCovers_of_covers (covers_of_lt_leastFailParamI reg hSK hlt))
  refine ⟨hSK, ?_⟩
  rcases hle.lt_or_eq with hlt | heq
  · right
    have hpcov : PosCovers (leastFailParamI reg hSK) S := posCovers_of_lt_posFailParam reg hnp hlt
    have hfS : leastFailParamI reg hSK < S := leastFailParamI_lt_stageOneI reg hSK
    exact ⟨hlt, hpcov, (posNext_spec reg (Iio_countable_of_le_S reg hfS.le)).2.2.1 S hpcov,
      not_covers_leastFailParamI reg hSK⟩
  · left
    exact ⟨heq, heq ▸ not_posCovers_posFailParam reg hnp,
      heq ▸ stageOneI_lt_posNext_posFailParam reg hnp⟩

end GreatestCutAndLastCut

/-! ### 3. Exact `ReplyMatrix` Truth-Segment Cutoffs and `Local`/`Reach` Obstructions -/

section ReplyMatrixGeometry

include reg

variable {p : Ω} {xs : List Ω} {l : ℕ} {x q b : Ω} {Y B : ℕ → Ω}

private theorem extendPair_b_low (m : ReplyMatrix reg S p xs l x q b Y B) :
    ∀ z ∈ extendPair xs l x b, z < q := by
  have hlow0 : ∀ z ∈ extendPair xs l x (B 0), z < q :=
    m.test.answer_low reg (m.correct 0).2
  intro z hz
  simp only [extendPair, expand, List.mem_append, List.mem_singleton] at hz
  rcases hz with ((hz | rfl) | hz) | rfl
  · exact m.test.low reg z (List.mem_of_mem_take hz)
  · exact hlow0 z (by simp [extendPair, expand])
  · exact m.test.low reg z (List.mem_of_mem_drop hz)
  · exact m.inside

/-- **Endpoint absence everywhere above `q`:** in any `ReplyMatrix`, `extendPair xs l x b`
fails at every `y ≥ q` (including every `Y n` and `S`). -/
theorem replyMatrix_endpoint_absent_above (m : ReplyMatrix reg S p xs l x q b Y B)
    {y : Ω} (hqy : q ≤ y) : ¬Fact (extendPair xs l x b ++ [y]) (l + 1) :=
  fun h => m.absent (Cut.descend reg m.test.cut le_rfl hqy (extendPair_b_low reg m) h)

/-- **Downward truth persistence:** for every `i` and every `y ∈ [q, Y i]`,
`Fact (extendPair xs l x (B i) ++ [y]) (l + 1)` holds. -/
theorem replyMatrix_true_below_roof (m : ReplyMatrix reg S p xs l x q b Y B)
    (i : ℕ) {y : Ω} (hqy : q ≤ y) (hyi : y ≤ Y i) :
    Fact (extendPair xs l x (B i) ++ [y]) (l + 1) :=
  Cut.descend reg m.test.cut hqy hyi (m.test.answer_low reg (m.correct i).2) (m.correct i).2

/-- **Upward falsity persistence:** for every `i` and every `y ≥ Y (i + 1)` (in particular `y = S`),
`Fact (extendPair xs l x (B i) ++ [y]) (l + 1)` fails. -/
theorem replyMatrix_false_above_next_roof (m : ReplyMatrix reg S p xs l x q b Y B)
    (i : ℕ) {y : Ω} (hy : Y (i + 1) ≤ y) :
    ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1) := by
  intro h
  have h1 : Fact (extendPair xs l x (B i) ++ [Y (i + 1)]) (l + 1) :=
    Cut.descend reg m.test.cut (m.levels (i + 1)).1.le hy (m.test.answer_low reg (m.correct i).2) h
  have hle : i + 1 ≤ i := (m.signs i (i + 1)).mp h1
  omega

/-- Every reply `B i` is already a valid `Reply` at the base cut `q`. -/
theorem replyMatrix_reply_at_q (m : ReplyMatrix reg S p xs l x q b Y B) (i : ℕ) :
    Reply q xs l [x] [B i] := by
  refine ⟨answer_smaller m.test.size (m.correct i).1 ?_,
    replyMatrix_true_below_roof reg m i le_rfl (m.levels i).1.le⟩
  exact m.test.answer_low reg (m.correct i).2

/-- The exact cutoff ordinal `replyCutoff m i := min {y ≥ q | ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1)}`. -/
noncomputable def replyCutoff (m : ReplyMatrix reg S p xs l x q b Y B) (i : ℕ) : Ω :=
  WellFounded.min wellFounded_lt
    {y : Ω | q ≤ y ∧ ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1)}
    ⟨Y (i + 1), (m.levels (i + 1)).1.le,
      replyMatrix_false_above_next_roof reg m i le_rfl⟩

theorem replyCutoff_spec (m : ReplyMatrix reg S p xs l x q b Y B) (i : ℕ) :
    Y i < replyCutoff reg m i ∧
    replyCutoff reg m i ≤ Y (i + 1) ∧
    (∀ y, q ≤ y → (Fact (extendPair xs l x (B i) ++ [y]) (l + 1) ↔ y < replyCutoff reg m i)) := by
  have hmem := WellFounded.min_mem wellFounded_lt
    {y : Ω | q ≤ y ∧ ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1)}
    ⟨Y (i + 1), (m.levels (i + 1)).1.le, replyMatrix_false_above_next_roof reg m i le_rfl⟩
  have hle_next : replyCutoff reg m i ≤ Y (i + 1) :=
    WellFounded.min_le wellFounded_lt
      (show Y (i + 1) ∈ {y : Ω | q ≤ y ∧ ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1)} from
        ⟨(m.levels (i + 1)).1.le, replyMatrix_false_above_next_roof reg m i le_rfl⟩)
  have hgt_i : Y i < replyCutoff reg m i := by
    by_contra! hle
    exact hmem.2 (replyMatrix_true_below_roof reg m i hmem.1 hle)
  refine ⟨hgt_i, hle_next, fun y hqy => ⟨fun hf => ?_, fun hlt => ?_⟩⟩
  · by_contra! hge
    exact hmem.2 (Cut.descend reg m.test.cut hmem.1 hge (m.test.answer_low reg (m.correct i).2) hf)
  · by_contra hnf
    exact WellFounded.not_lt_min wellFounded_lt
      {w : Ω | q ≤ w ∧ ¬Fact (extendPair xs l x (B i) ++ [w]) (l + 1)} ⟨hqy, hnf⟩ hlt

theorem replyCutoff_strictMono (m : ReplyMatrix reg S p xs l x q b Y B) :
    StrictMono (replyCutoff reg m) :=
  strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (replyCutoff_spec reg m i).2.1 (replyCutoff_spec reg m (i + 1)).1

/-- **Exact `Local` and `Reach` separation across `ReplyMatrix` roofs and cutoffs:**
for every `i < j`, `¬Local q (Y i) (replyCutoff m i)`, `¬Local q (Y i) (Y j)`, and no
point `z ∈ [q, Y i]` can `Reach` either `replyCutoff m i` or `Y j` (hence `Safe z (Y j)`). -/
theorem replyMatrix_not_local_and_not_reach_q (m : ReplyMatrix reg S p xs l x q b Y B)
    {i j : ℕ} (hij : i < j) :
    ¬Local q (Y i) (replyCutoff reg m i) ∧
    ¬Local q (Y i) (Y j) ∧
    (∀ z, q ≤ z → z ≤ Y i → ¬Reach z (replyCutoff reg m i) ∧ ¬Reach z (Y j) ∧ Safe z (Y j)) := by
  have hcs := replyCutoff_spec reg m i
  have hcut_le_j : replyCutoff reg m i ≤ Y j :=
    hcs.2.1.trans (m.roofs.monotone (Nat.succ_le_of_lt hij))
  have hnl_cut : ¬Local q (Y i) (replyCutoff reg m i) := by
    intro hloc
    have hq_le_c : q ≤ replyCutoff reg m i := (m.levels i).1.le.trans hcs.1.le
    have htrue : Fact (extendPair xs l x (B i) ++ [replyCutoff reg m i]) (l + 1) :=
      Local.change hq_le_c (m.levels i).1.le (.of_le hcs.1.le) hloc
        (Cut.safe m.test.cut m.test.above)
        (expand_head (by have := m.test.wide; omega) m.test.head)
        (m.test.answer_low reg (m.correct i).2)
        (m.correct i).2
    exact ((hcs.2.2 _ hq_le_c).mp htrue).false
  have hnl_j : ¬Local q (Y i) (Y j) := fun h =>
    hnl_cut (h.mono le_rfl le_rfl hcut_le_j)
  refine ⟨hnl_cut, hnl_j, fun z hqz hzi => ?_⟩
  have hnr_cut : ¬Reach z (replyCutoff reg m i) := fun hr =>
    hnl_cut (hr.2.mono hqz hzi le_rfl)
  have hnr_j : ¬Reach z (Y j) := fun hr =>
    hnl_j (hr.2.mono hqz hzi le_rfl)
  exact ⟨hnr_cut, hnr_j, safe_of_stop (hzi.trans (m.roofs hij).le) hnr_j⟩

end ReplyMatrixGeometry

/-! ### 4. Non-Core `ReplyMatrix` Ceiling Bounds & Strengthened `posNext p`-Local Separation -/

section NonCoreReplyMatrix

include reg

variable {p : Ω} {xs : List Ω} {l : ℕ} {x q b : Ω} {Y B : ℕ → Ω}

/-- **Non-core `ReplyMatrix` ceiling:** when `¬PosCoreI p`, every entry of `xs`, `x`, and
every `B n` lies strictly below `posNext p`, hence `b ≤ posNext p`; moreover
`posNext (posNext p) = S`, `stageJump reg ≤ posNext p`, and either `stageJump reg ≤ p`
(so `posNext p = S`) or `p < stageJump reg ≤ posNext p < S`. -/
theorem replyMatrix_noncore_ceiling (m : ReplyMatrix reg S p xs l x q b Y B)
    (hnp : ¬PosCoreI p) :
    (∀ z ∈ xs, z < posNext p) ∧
    x < posNext p ∧
    (∀ n, B n < posNext p) ∧
    b ≤ posNext p ∧
    posNext (posNext p) = S ∧
    stageJump reg ≤ posNext p ∧
    ((stageJump reg ≤ p ∧ posNext p = S) ∨
      (p < stageJump reg ∧ stageJump reg ≤ posNext p ∧ posNext p < S)) := by
  have hpS : p < S := m.test.above.trans m.test.room
  have cp : (Set.Iio p).Countable := Iio_countable_of_le_S reg hpS.le
  have hp_lt : p < posNext p :=
    (posNext_spec reg cp).1.lt_of_ne (fun e => hnp ((posNext_eq_iff reg cp).mp e.symm))
  have hsafe : Safe p (posNext p) := safe_next reg cp le_rfl hp_lt
  have hlim : CutLimit S := m.test.cofinal.limit reg m.test.room
  have hposS : PosCoreI S := hlim.positive reg (signed_stage_cofinal reg)
  have hall_n : ∀ n, ∀ z ∈ extendPair xs l x (B n), z < posNext p := by
    intro n
    have hhd : (extendPair xs l x (B n)).head? = some p :=
      expand_head (by have := m.test.wide; omega) m.test.head
    have hsuit : Suitable (extendPair xs l x (B n) ++ [Y n]) (l + 1) :=
      ⟨by simp [extendPair_len m.test.size], by have := m.test.wide; omega⟩
    exact hsafe hhd (m.correct n).2 hsuit
  have hxs : ∀ z ∈ xs, z < posNext p := by
    intro z hz
    have hmem : z ∈ extendPair xs l x (B 0) := by
      have hsplit : z ∈ xs.take l ++ xs.drop l := by rwa [List.take_append_drop]
      simp only [extendPair, expand, List.mem_append] at hsplit ⊢
      rcases hsplit with h1 | h2
      · exact .inl (.inl (.inl h1))
      · exact .inl (.inr h2)
    exact hall_n 0 z hmem
  have hx : x < posNext p := hall_n 0 x (by simp [extendPair, expand])
  have hBn : ∀ n, B n < posNext p := fun n => hall_n n (B n) (by simp [extendPair, expand])
  have hb : b ≤ posNext p := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := m.full (posNext p) hlt
    exact (hBn n).not_gt hn
  -- Now prove `posNext (posNext p) = S` directly via `ImageCoreBlocks.change`.
  have hp1le : posNext p ≤ S := posNext_le_of_posCoreI reg hposS cp hpS.le
  have h2le : posNext (posNext p) ≤ S :=
    posNext_le_of_posCoreI reg hposS (Iio_countable_of_le_S reg hp1le) hp1le
  have h2ge : S ≤ posNext (posNext p) := by
    by_contra! h2lt
    obtain ⟨i, hi⟩ := m.high (posNext (posNext p)) h2lt
    have cnp : (Set.Iio (posNext p)).Countable := (posNext_spec reg cp).2.2.2
    have hcov_base : PosCovers (posNext p) (posNext (posNext p)) := (posNext_spec reg cnp).2.1
    have hcov_i : PosCovers (posNext p) (Y i) := posCovers_mono_right hi.le hcov_base
    have hcov_j : PosCovers (posNext p) (Y (i + 1)) :=
      posCovers_mono_right (hi.trans (m.roofs (Nat.lt_succ_self i))).le hcov_base
    have hhd : (extendPair xs l x (B i)).head? = some p :=
      expand_head (by have := m.test.wide; omega) m.test.head
    have htrue : Fact (extendPair xs l x (B i) ++ [Y (i + 1)]) (l + 1) :=
      ImageCoreBlocks.change hcov_j hcov_i hsafe hhd (hall_n i) (m.correct i).2
    exact replyMatrix_false_above_next_roof reg m i le_rfl htrue
  have h2eq : posNext (posNext p) = S := le_antisymm h2le h2ge
  have hjle : stageJump reg ≤ posNext p := stageJump_le_of_le_posNext reg h2ge
  refine ⟨hxs, hx, hBn, hb, h2eq, hjle, ?_⟩
  rcases le_or_gt (stageJump reg) p with hjp | hpj
  · left
    have hp1ge : S ≤ posNext p :=
      (stageOneI_le_posNext_stageJump reg).trans (posNext_mono reg cp hjp)
    exact ⟨hjp, le_antisymm hp1le hp1ge⟩
  · right
    have hp1lt : posNext p < S := by
      by_contra! hge
      exact hpj.not_ge (stageJump_le_of_le_posNext reg hge)
    exact ⟨hpj, hjle, hp1lt⟩

/-- **Strengthened `posNext p`-local separation for non-core heads:** when `¬PosCoreI p` and
`posNext p ≤ Y i`, for every `j > i` we have `¬Local (posNext p) (Y i) (replyCutoff m i)`,
`¬Local (posNext p) (Y i) (Y j)`, and for every `z ∈ [posNext p, Y i]` (including `z < q`
when `posNext p < q`), `¬Reach z (Y j)` and `Safe z (Y j)`. -/
theorem replyMatrix_noncore_not_local_posNext (m : ReplyMatrix reg S p xs l x q b Y B)
    (hnp : ¬PosCoreI p) {i j : ℕ} (hij : i < j) (hpi : posNext p ≤ Y i) :
    ¬Local (posNext p) (Y i) (replyCutoff reg m i) ∧
    ¬Local (posNext p) (Y i) (Y j) ∧
    (∀ z, posNext p ≤ z → z ≤ Y i → ¬Reach z (Y j) ∧ Safe z (Y j)) := by
  have hpS : p < S := m.test.above.trans m.test.room
  have cp : (Set.Iio p).Countable := Iio_countable_of_le_S reg hpS.le
  have hp_lt : p < posNext p :=
    (posNext_spec reg cp).1.lt_of_ne (fun e => hnp ((posNext_eq_iff reg cp).mp e.symm))
  have hsafe : Safe p (posNext p) := safe_next reg cp le_rfl hp_lt
  have hhd : (extendPair xs l x (B i)).head? = some p :=
    expand_head (by have := m.test.wide; omega) m.test.head
  have hsuit : Suitable (extendPair xs l x (B i) ++ [Y i]) (l + 1) :=
    ⟨by simp [extendPair_len m.test.size], by have := m.test.wide; omega⟩
  have hlow : ∀ z ∈ extendPair xs l x (B i), z < posNext p := hsafe hhd (m.correct i).2 hsuit
  have hcs := replyCutoff_spec reg m i
  have hcut_le_j : replyCutoff reg m i ≤ Y j :=
    hcs.2.1.trans (m.roofs.monotone (Nat.succ_le_of_lt hij))
  have hnl_cut : ¬Local (posNext p) (Y i) (replyCutoff reg m i) := by
    intro hloc
    have htrue : Fact (extendPair xs l x (B i) ++ [replyCutoff reg m i]) (l + 1) :=
      Local.change (hpi.trans hcs.1.le) hpi (.of_le hcs.1.le) hloc hsafe hhd hlow (m.correct i).2
    have hq_le_c : q ≤ replyCutoff reg m i := (m.levels i).1.le.trans hcs.1.le
    exact ((hcs.2.2 _ hq_le_c).mp htrue).false
  have hnl_j : ¬Local (posNext p) (Y i) (Y j) := fun h =>
    hnl_cut (h.mono le_rfl le_rfl hcut_le_j)
  refine ⟨hnl_cut, hnl_j, fun z hpz hzi => ?_⟩
  have hnr : ¬Reach z (Y j) := fun hr => hnl_j (hr.2.mono hpz hzi le_rfl)
  exact ⟨hnr, safe_of_stop (hzi.trans (m.roofs hij).le) hnr⟩

end NonCoreReplyMatrix

#print axioms posCoreI_of_posCovers_reach
#print axioms posCoreI_of_reach_stageOneI
#print axioms not_reach_stageOneI_of_stageJump_le
#print axioms not_reach_stageOneI_of_stageJump_le_lt_posFailParam
#print axioms cutLimit_le_greatestCut
#print axioms greatestCut_lt_stageOneI_summary
#print axioms lastCut_le_greatestCut
#print axioms edgeArrays_limit_dichotomy_of_posCoreI
#print axioms lastCut_stepUp_posJump_collapse
#print axioms classIII_leastFailParam_dichotomy
#print axioms replyMatrix_endpoint_absent_above
#print axioms replyMatrix_true_below_roof
#print axioms replyMatrix_false_above_next_roof
#print axioms replyMatrix_reply_at_q
#print axioms replyCutoff_spec
#print axioms replyCutoff_strictMono
#print axioms replyMatrix_not_local_and_not_reach_q
#print axioms replyMatrix_noncore_ceiling
#print axioms replyMatrix_noncore_not_local_posNext

end LogicUnity.CrossRepo.GeminiClosureIReplyMatrixBounds
