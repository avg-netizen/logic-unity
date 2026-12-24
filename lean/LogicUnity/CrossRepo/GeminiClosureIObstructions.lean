import LogicUnity.CrossRepo.ImageCoreCrossingClosureCases
import LogicUnity.CrossRepo.ImageCoreCrossingGreatestCut
import LogicUnity.CrossRepo.ImageCoreCrossingSignedLimit

/-!
# CLOSURE on I (`S = K`): `stageJump` Cofinality Closure, `ReplyMatrix` Head-to-Limit
# Reach & `replyCutoff` Cut/TestLoss Dichotomy, and `LastCut`/`EdgeArrays` Structure

This file advances `BLOCKED-OPUS56.md` item #4 (`CLOSURE on I`, `S = K`, components 3, 6, 9).
It is completely self-contained against the repository (no inbox imports, no `sorry`, no
`native_decide`, only `[propext, Classical.choice, Quot.sound]`).

**Scope note:** This file does **not** settle `S = K` unconditionally. It proves:
1. Unconditional closure under `CutLimit S ∧ stageJump reg = S` (in particular,
   `CutLimit S` plus cofinal `PosCoreI` below `S` implies `S = K`), and the reduction
   `stageJump reg = S → (S < K ↔ LastObstruction reg)`.
2. For any `ReplyMatrix`: `Reach p (B n)`, `Reach p b`, no `Cut` in `(p, b)`,
   `∀ c ∈ (p, b], PosCoreI c → PosCoreI p`, and `stageJump reg ≤ q` with no `PosCoreI`
   in `[q, S)`.
3. For every `i : ℕ`, `replyCutoff reg m i` is unconditionally a `Cut` (hence `First`,
   `¬PosCoreI`, `posNext = S`), fails `Local q z` and `Reach z` from every `z ∈ [q, replyCutoff)`,
   and satisfies an exact successor/limit `TestLoss` dichotomy (in the limit case,
   `LossCuts reg q (replyCutoff m i)`, `CutLimit (replyCutoff m i)`, and
   `¬CofinalSignedCopy reg (replyCutoff m i)`).
4. For any `LastCut a S`: `Threaded a b` and `Reach a b` for all `b ∈ [a, S]`,
   `Separates a (Set.Iic S)`, cofinal non-cut positive cores below any `EdgeArrays`
   limit `r < S` (under `PosCoreI S` or `r ≤ posFailParam`), and the Class III global
   partition.
-/

namespace LogicUnity.CrossRepo.GeminiClosureIObstructions

open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.ImageCore
open LogicUnity.CrossRepo.ImageCoreStageOne
open LogicUnity.CrossRepo.ImageCoreNoCrossingCollapse
open LogicUnity.CrossRepo.ImageCorePosCollapseAndTruncation
open LogicUnity.CrossRepo.ImageCoreBlocks
open LogicUnity.CrossRepo.ImageCoreLeastFailParamBounds
open LogicUnity.CrossRepo.ImageCoreCofinalLift
open LogicUnity.CrossRepo.ImageCoreJumpThresholdAndReachCut
open LogicUnity.CrossRepo.ImageCoreEscapeBandAndSignedLimit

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

private theorem posCoreI_of_posCovers_reach {r b : Ω} (hcov : PosCovers r b) (hr : Reach r b) :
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

private theorem Iio_stageOneI_countable : (Set.Iio S).Countable :=
  (next_spec reg (Iio_botI_countable reg)).2.2.1

private theorem Iio_countable_of_le_S {x : Ω} (hx : x ≤ S) : (Set.Iio x).Countable :=
  (Iio_stageOneI_countable reg).mono fun _ h => lt_of_lt_of_le h hx

private theorem stageOneI_is_limit : ∀ x < S, ∃ y, x < y ∧ y < S := by
  intro x hxS
  by_contra hno
  push Not at hno
  exact stageOneI_not_covBy reg ⟨hxS, fun y hxy hyS => (hno y hxy).not_gt hyS⟩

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

/-! ### 1. `stageJump` & `PosCoreI` Cofinality Closure vs `InteriorObstruction` -/

section StageJumpClosure

include reg

/-- If positive cores are cofinal strictly below `S`, then `stageJump reg = S`. -/
theorem stageJump_eq_stageOneI_of_cofinal_posCoreI
    (hcof : ∀ x < S, ∃ c, x < c ∧ c < S ∧ PosCoreI c) : stageJump reg = S := by
  refine le_antisymm (stageJump_le_stageOneI reg) ?_
  by_contra! hlt
  obtain ⟨c, hjc, hcS, hpc⟩ := hcof (stageJump reg) hlt
  exact hjc.not_ge (posCoreI_lt_stageJump reg hcS hpc).le

/-- If `stageJump reg = S`, then `PosCoreI S` holds. -/
theorem posCoreI_of_stageJump_eq_stageOneI (hj : stageJump reg = S) : PosCoreI S := by
  by_contra hnp
  have hle : stageJump reg ≤ posFailParam reg hnp :=
    stageJump_le_of_le_posNext reg (stageOneI_lt_posNext_posFailParam reg hnp).le
  exact (posFailParam_lt_stageOneI reg hnp).not_ge (hj ▸ hle)

/-- Under `EscapeAt S p` and any cut `q ∈ (p, S)`: `stageJump reg ≤ q`, `posNext q = S`,
and every `z ∈ [q, S)` satisfies `¬PosCoreI z ∧ posNext z = S`. -/
theorem escapeAt_stageJump_le_cut {p q : Ω} (hesc : EscapeAt S p) (hcut : Cut q)
    (hpq : p < q) (hqS : q < S) :
    stageJump reg ≤ q ∧
    posNext q = S ∧
    (∀ z, q ≤ z → z < S → ¬PosCoreI z ∧ posNext z = S) := by
  have hlim : CutLimit S := escape_forces_cut_limit reg hesc hcut hpq hqS
  have hposS : PosCoreI S := hlim.positive reg (signed_stage_cofinal reg)
  have hq_eq : posNext q = S :=
    escape_at_positive reg hesc hcut hpq hqS (Iio_countable_of_le_S reg hqS.le) hposS
  have hjle : stageJump reg ≤ q := stageJump_le_of_le_posNext reg hq_eq.ge
  refine ⟨hjle, hq_eq, fun z hqz hzS => ?_⟩
  have hnpc : ¬PosCoreI z := fun hpc =>
    (posCoreI_lt_stageJump reg hzS hpc).not_ge (hjle.trans hqz)
  have hz_ge : S ≤ posNext z :=
    hq_eq.ge.trans (posNext_mono reg (Iio_countable_of_le_S reg hzS.le) hqz)
  have hz_le : posNext z ≤ S :=
    (posNext_spec reg (Iio_countable_of_le_S reg hzS.le)).2.2.1 S
      (posCovers_mono_left hzS.le hposS)
  exact ⟨hnpc, le_antisymm hz_le hz_ge⟩

/-- If `stageJump reg = S`, then `InteriorObstruction reg` is impossible. -/
theorem not_interiorObstruction_of_stageJump_eq (hj : stageJump reg = S) :
    ¬InteriorObstruction reg := by
  rintro ⟨p, xs, l, x, q, b, Y, B, m⟩
  have hesc : EscapeAt S p :=
    ((m.test.no_best reg).mp (m.no_best reg)).escape
  have hjle : stageJump reg ≤ q :=
    (escapeAt_stageJump_le_cut reg hesc m.test.cut m.test.above m.test.room).1
  exact m.test.room.not_ge (hj ▸ hjle)

/-- **Unconditional cofinal-cut closure under `stageJump reg = S`:**
if cuts are cofinal below `S` and `stageJump reg = S`, then `S = K`. -/
theorem stageOneI_eq_leastCoreI_of_cutLimit_stageJump_eq
    (hlim : CutLimit S) (hj : stageJump reg = S) : S = K := by
  refine (stageOneI_le_leastCoreI reg).eq_of_not_lt fun hlt => ?_
  rcases (signed_gap_exact reg).mp hlt with hint | hlast
  · exact not_interiorObstruction_of_stageJump_eq reg hj hint
  · rcases hlast with ⟨a, _, _, _, _, _, _, ha, _⟩
    obtain ⟨c, hcS, hac, hcut⟩ := hlim {a} (by simpa using ha.lt)
    exact (ha.greatest c hcut hcS).not_gt (hac a (Finset.mem_singleton_self a))

/-- **Unconditional cofinal-cut closure under cofinal `PosCoreI` below `S`:**
if cuts are cofinal below `S` and positive cores are cofinal below `S`, then `S = K`. -/
theorem stageOneI_eq_leastCoreI_of_cutLimit_cofinal_posCoreI
    (hlim : CutLimit S) (hcof : ∀ x < S, ∃ c, x < c ∧ c < S ∧ PosCoreI c) : S = K :=
  stageOneI_eq_leastCoreI_of_cutLimit_stageJump_eq reg hlim
    (stageJump_eq_stageOneI_of_cofinal_posCoreI reg hcof)

/-- When `stageJump reg = S`, a strict gap `S < K` is equivalent to `LastObstruction reg`. -/
theorem signed_gap_of_stageJump_eq (hj : stageJump reg = S) :
    S < K ↔ LastObstruction reg := by
  rw [signed_gap_exact reg]
  exact ⟨fun h => h.elim (fun hi => (not_interiorObstruction_of_stageJump_eq reg hj hi).elim) id,
    Or.inr⟩

end StageJumpClosure

/-! ### 2. `ReplyMatrix` Head-to-Limit `Reach`, Cut-Free Gap, and `PosCoreI` Obstruction -/

section ReplyMatrixReach

include reg

variable {p : Ω} {xs : List Ω} {l : ℕ} {x q b : Ω} {Y B : ℕ → Ω}

/-- In any `ReplyMatrix`, the head `p` reaches every reply `B n`. -/
theorem replyMatrix_reach_reply (m : ReplyMatrix reg S p xs l x q b Y B) (n : ℕ) :
    Reach p (B n) := by
  have hfact : Fact (extendPair xs l x (B n) ++ [Y n]) (l + 1) := (m.correct n).2
  have hhd : (extendPair xs l x (B n)).head? = some p :=
    expand_head (by have := m.test.wide; omega) m.test.head
  obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp hhd
  have hlen : (l + 1) + 1 < (extendPair xs l x (B n) ++ [Y n]).length := by
    rw [List.length_append, List.length_singleton, extendPair_len m.test.size]
    have := m.test.wide
    omega
  have hmem : B n ∈ (extendPair xs l x (B n) ++ [Y n]).dropLast := by
    rw [List.dropLast_concat]
    simp [extendPair, expand]
  have hr := reach_member hfact hlen hmem
  have h0 : (extendPair xs l x (B n) ++ [Y n])[0]'(by omega) = p := by
    simp [hw]
  rwa [h0] at hr

/-- In any `ReplyMatrix`, the head `p` reaches the limit reply `b = sup_n B n`. -/
theorem replyMatrix_reach_endpoint (m : ReplyMatrix reg S p xs l x q b Y B) :
    Reach p b := by
  have hpb : p ≤ b := (replyMatrix_reach_reply reg m 0).1.trans (m.bounded 0).le
  refine ⟨hpb, fun F hF => ?_⟩
  by_cases hne : F.Nonempty
  · obtain ⟨n, hn⟩ := m.full (F.max' hne) (hF _ (F.max'_mem hne))
    exact (replyMatrix_reach_reply reg m n).2 F
      (fun z hz => (F.le_max' z hz).trans_lt hn)
  · exact (replyMatrix_reach_reply reg m 0).2 F
      (fun z hz => False.elim (hne ⟨z, hz⟩))

/-- No cut can lie strictly between the head `p` and the limit reply `b`. -/
theorem replyMatrix_no_cut_between_head_and_endpoint
    (m : ReplyMatrix reg S p xs l x q b Y B) {c : Ω} (hpc : p < c) (hcb : c < b) :
    ¬Cut c := by
  intro hcut
  obtain ⟨n, hn⟩ := m.full c hcb
  have hfact : Fact (extendPair xs l x (B n) ++ [Y n]) (l + 1) := (m.correct n).2
  have hhd : (extendPair xs l x (B n)).head? = some p :=
    expand_head (by have := m.test.wide; omega) m.test.head
  have hlen : (l + 1) + 2 ≤ (extendPair xs l x (B n) ++ [Y n]).length := by
    rw [List.length_append, List.length_singleton, extendPair_len m.test.size]
    have := m.test.wide
    omega
  have hp_mem : p ∈ extendPair xs l x (B n) ++ [Y n] :=
    List.mem_append_left _ (List.mem_of_head? hhd)
  have hB_mem : B n ∈ (extendPair xs l x (B n) ++ [Y n]).dropLast := by
    rw [List.dropLast_concat]
    simp [extendPair, expand]
  have hlt : B n < c := hcut hfact hlen ⟨p, hp_mem, hpc⟩ (B n) hB_mem
  exact hn.not_gt hlt

/-- Any positive core in `(p, b]` forces `PosCoreI p`; contrapositively, when `¬PosCoreI p`,
no ordinal in `[p, b]` is a positive core. -/
theorem replyMatrix_posCoreI_head_of_between
    (m : ReplyMatrix reg S p xs l x q b Y B) {c : Ω} (hpc : p < c) (hcb : c ≤ b)
    (hc : PosCoreI c) : PosCoreI p :=
  posCoreI_of_posCovers_reach (posCovers_mono_left hpc.le hc)
    ((replyMatrix_reach_endpoint reg m).trim hpc.le hcb)

/-- In any `ReplyMatrix`, `stageJump reg ≤ q`, `posNext q = S`, and every `z ∈ [q, S)`
satisfies `¬PosCoreI z ∧ posNext z = S`. -/
theorem replyMatrix_stageJump_le_q (m : ReplyMatrix reg S p xs l x q b Y B) :
    stageJump reg ≤ q ∧
    posNext q = S ∧
    (∀ z, q ≤ z → z < S → ¬PosCoreI z ∧ posNext z = S) :=
  escapeAt_stageJump_le_cut reg ((m.test.no_best reg).mp (m.no_best reg)).escape
    m.test.cut m.test.above m.test.room

end ReplyMatrixReach

/-! ### 3. Exact `Cut` and `TestLoss` Dichotomy at `replyCutoff reg m i` -/

section ReplyCutoffStructure

include reg

variable {p : Ω} {xs : List Ω} {l : ℕ} {x q b : Ω} {Y B : ℕ → Ω}

private theorem replyMatrix_true_below_roof (m : ReplyMatrix reg S p xs l x q b Y B)
    (i : ℕ) {y : Ω} (hqy : q ≤ y) (hyi : y ≤ Y i) :
    Fact (extendPair xs l x (B i) ++ [y]) (l + 1) :=
  Cut.descend reg m.test.cut hqy hyi (m.test.answer_low reg (m.correct i).2) (m.correct i).2

private theorem replyMatrix_false_above_next_roof (m : ReplyMatrix reg S p xs l x q b Y B)
    (i : ℕ) {y : Ω} (hy : Y (i + 1) ≤ y) :
    ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1) := by
  intro h
  have h1 : Fact (extendPair xs l x (B i) ++ [Y (i + 1)]) (l + 1) :=
    Cut.descend reg m.test.cut (m.levels (i + 1)).1.le hy (m.test.answer_low reg (m.correct i).2) h
  have hle : i + 1 ≤ i := (m.signs i (i + 1)).mp h1
  omega

/-- The exact cutoff ordinal `replyCutoff reg m i := min {y ≥ q | ¬Fact (extendPair xs l x (B i) ++ [y]) (l + 1)}`. -/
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

/-- For every `z ∈ [q, replyCutoff reg m i)`, `¬Local q z (replyCutoff reg m i)`,
`¬Reach z (replyCutoff reg m i)`, and `Safe z (replyCutoff reg m i)`. -/
theorem replyCutoff_not_local_from_q (m : ReplyMatrix reg S p xs l x q b Y B) (i : ℕ)
    {z : Ω} (hqz : q ≤ z) (hzc : z < replyCutoff reg m i) :
    ¬Local q z (replyCutoff reg m i) ∧
    ¬Reach z (replyCutoff reg m i) ∧
    Safe z (replyCutoff reg m i) := by
  have hcs := replyCutoff_spec reg m i
  have hq_le_c : q ≤ replyCutoff reg m i := hqz.trans hzc.le
  have hfz : Fact (extendPair xs l x (B i) ++ [z]) (l + 1) :=
    (hcs.2.2 z hqz).mpr hzc
  have hnl : ¬Local q z (replyCutoff reg m i) := by
    intro hloc
    have htrue : Fact (extendPair xs l x (B i) ++ [replyCutoff reg m i]) (l + 1) :=
      Local.change hq_le_c hqz (.of_le hzc.le) hloc
        (Cut.safe m.test.cut m.test.above)
        (expand_head (by have := m.test.wide; omega) m.test.head)
        (m.test.answer_low reg (m.correct i).2)
        hfz
    exact ((hcs.2.2 _ hq_le_c).mp htrue).false
  have hnr : ¬Reach z (replyCutoff reg m i) := fun hr =>
    hnl (hr.2.mono hqz le_rfl le_rfl)
  exact ⟨hnl, hnr, safe_of_stop hzc.le hnr⟩

/-- **Every `replyCutoff reg m i` is unconditionally a `Cut`** (and hence `First`,
`¬PosCoreI`, and `posNext = S`). -/
theorem replyCutoff_is_cut (m : ReplyMatrix reg S p xs l x q b Y B) (i : ℕ) :
    Cut (replyCutoff reg m i) ∧
    First (replyCutoff reg m i) ∧
    ¬PosCoreI (replyCutoff reg m i) ∧
    posNext (replyCutoff reg m i) = S := by
  have hcs := replyCutoff_spec reg m i
  have hq_lt_c : q < replyCutoff reg m i := (m.levels i).1.trans hcs.1
  have hc_lt_S : replyCutoff reg m i < S := hcs.2.1.trans_lt (m.levels (i + 1)).2.1
  have hcut : Cut (replyCutoff reg m i) := by
    intro zs k hfact hlen ⟨z, hz_mem, hz_lt⟩ y hy_mem
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz_mem
    have h0_le_z : zs[0]'(by omega) ≤ zs[j] :=
      low_of_at (fact_shape hfact).1 hj (Nat.zero_le _) le_rfl
    have h0_lt_c : zs[0]'(by omega) < replyCutoff reg m i := h0_le_z.trans_lt hz_lt
    rcases lt_or_ge (zs[0]'(by omega)) q with h0q | hq0
    · exact (m.test.cut hfact hlen ⟨zs[0]'(by omega), List.getElem_mem (by omega), h0q⟩ y hy_mem).trans hq_lt_c
    · have hnr : ¬Reach (zs[0]'(by omega)) (replyCutoff reg m i) :=
        (replyCutoff_not_local_from_q reg m i hq0 h0_lt_c).2.1
      have hr : Reach (zs[0]'(by omega)) y := reach_member hfact (by omega) hy_mem
      exact lt_of_not_ge fun hcy => hnr (hr.trim h0_lt_c.le hcy)
  have hstag := (replyMatrix_stageJump_le_q reg m).2.2 (replyCutoff reg m i) hq_lt_c.le hc_lt_S
  exact ⟨hcut, hcut.first, hstag.1, hstag.2⟩

/-- Between any `z ∈ (q, replyCutoff reg m i)` and `replyCutoff reg m i`, there is a
`TestLoss reg q S t` with `z ≤ t < replyCutoff reg m i`. -/
theorem replyCutoff_testLoss_between (m : ReplyMatrix reg S p xs l x q b Y B) (i : ℕ)
    {z : Ω} (hqz : q < z) (hzc : z < replyCutoff reg m i) :
    ∃ t, z ≤ t ∧ t < replyCutoff reg m i ∧ TestLoss reg q S t := by
  have hnl := (replyCutoff_not_local_from_q reg m i hqz.le hzc).1
  obtain ⟨t, hzt, htc, hloss⟩ :=
    ImageCoreCrestNextLoss.exists_unitLoss_of_not_local reg hnl
  have hqt : q < t := hqz.trans_le hzt
  have htS : t < S := htc.trans ((replyCutoff_spec reg m i).2.1.trans_lt (m.levels (i + 1)).2.1)
  have hcut_t : Cut t := Cut.unit_after reg m.test.cut hloss hqt.le
  exact ⟨t, hzt, htc, hqt, htS, hloss, hcut_t⟩

/-- **Exact successor/limit `TestLoss` dichotomy at `replyCutoff reg m i`:**
either `replyCutoff reg m i` has an immediate predecessor `z` with `TestLoss reg q S z`,
or it is a limit ordinal carrying `LossCuts reg q (replyCutoff m i)`, `CutLimit (replyCutoff m i)`,
and `¬CofinalSignedCopy reg (replyCutoff m i)`. -/
theorem replyCutoff_succ_or_limit (m : ReplyMatrix reg S p xs l x q b Y B) (i : ℕ) :
    (∃ z, z ⋖ replyCutoff reg m i ∧ TestLoss reg q S z) ∨
    ((∀ z, ¬z ⋖ replyCutoff reg m i) ∧
      LossCuts reg q (replyCutoff reg m i) ∧
      CutLimit (replyCutoff reg m i) ∧
      ¬CofinalSignedCopy reg (replyCutoff reg m i)) := by
  have hcs := replyCutoff_spec reg m i
  have hq_lt_c : q < replyCutoff reg m i := (m.levels i).1.trans hcs.1
  by_cases hsucc : ∃ z, z ⋖ replyCutoff reg m i
  · left
    obtain ⟨z, hzc⟩ := hsucc
    have hYi_le_z : Y i ≤ z := le_of_not_gt fun h => hzc.2 h hcs.1
    have hqz : q < z := (m.levels i).1.trans_le hYi_le_z
    obtain ⟨t, hzt, htc, htl⟩ := replyCutoff_testLoss_between reg m i hqz hzc.1
    have htz : t = z := le_antisymm (le_of_not_gt fun h => hzc.2 h htc) hzt
    exact ⟨z, hzc, htz ▸ htl⟩
  · right
    push Not at hsucc
    have hlc : LossCuts reg q (replyCutoff reg m i) := by
      intro y hyc
      let z' := max (Y i) y
      have hz'_lt : z' < replyCutoff reg m i := max_lt hcs.1 hyc
      have hnot_cov := hsucc z'
      have hex : ∃ w, z' < w ∧ w < replyCutoff reg m i := by
        by_contra hno
        push Not at hno
        exact hnot_cov ⟨hz'_lt, fun w h1 h2 => (hno w h1).not_gt h2⟩
      obtain ⟨w, hzw, hwc⟩ := hex
      have hqw : q < w := (m.levels i).1.trans ((le_max_left ..).trans_lt hzw)
      obtain ⟨t, hwt, htc, _, _, hloss, hcut_t⟩ :=
        replyCutoff_testLoss_between reg m i hqw hwc
      exact ⟨t, ((le_max_right ..).trans_lt hzw).trans_le hwt, htc, hloss, hcut_t⟩
    have hclim : CutLimit (replyCutoff reg m i) := hlc.limit reg hq_lt_c
    have hncof : ¬CofinalSignedCopy reg (replyCutoff reg m i) := fun hcof =>
      (replyCutoff_is_cut reg m i).2.2.1 (hclim.positive reg hcof)
    exact ⟨hsucc, hlc, hclim, hncof⟩

end ReplyCutoffStructure

/-! ### 4. `LastCut` Threading/Separation, `EdgeArrays` Cofinal Positive Cores, and Class III Partition -/

section LastCutAndClassIII

include reg

/-- Every `LastCut a S` is threaded to every `b ∈ [a, S)` (hence `Reach a b` and
`Separates a (Set.Iic b)`), and if `¬Cut S` then also at `S` itself
(`Threaded a S`, `Reach a S`, and `Separates a (Set.Iic S)`). -/
theorem lastCut_threaded_and_separates {a : Ω} (ha : LastCut a S) :
    (∀ b, a ≤ b → b < S → Threaded a b ∧ Reach a b ∧ Separates a (Set.Iic b)) ∧
    (¬Cut S → Threaded a S ∧ Reach a S ∧ Separates a (Set.Iic S)) := by
  refine ⟨fun b hab hbS => ?_, fun hncS => ?_⟩
  · have hcb : CutBase a b := ⟨ha.cut, hab, fun c hc hle => ha.greatest c hc (hle.trans_lt hbS)⟩
    have ht : Threaded a b := hcb.threaded
    exact ⟨ht, ht.reach, Cut.separates ha.cut ht.reach⟩
  · have hcb : CutBase a S := ⟨ha.cut, ha.lt.le, fun c hc hle =>
      ha.greatest c hc (lt_of_le_of_ne hle fun h => hncS (h ▸ hc))⟩
    have ht : Threaded a S := hcb.threaded
    exact ⟨ht, ht.reach, Cut.separates ha.cut ht.reach⟩

/-- Under `LastCut a S` and `EdgeArrays reg a`, if the limit `r` satisfies `r < S` and either
`PosCoreI S` holds or (in Class III) `r ≤ posFailParam reg hnp`, then `r` is a limit of
non-cut positive cores strictly below `stageJump reg`. -/
theorem edgeArrays_cofinal_posCoreI_of_lt {a r y z : Ω} {link : Bool}
    (ha : LastCut a S) (hrS : r < S)
    (hcol : ∀ t < r, ∃ f, EdgeColumn reg link a y z r t f)
    (hcov : ∀ u < r, PosCovers u S) :
    ∀ t < r, ∃ u, t < u ∧ u < r ∧ PosCoreI u ∧ ¬Cut u ∧ u < stageJump reg := by
  intro t htr
  obtain ⟨f, hf⟩ := hcol t htr
  have huS : f a < S := hf.low.trans hrS
  have hpc : PosCoreI (f a) := posCoreI_of_posCovers_reach (hcov (f a) hf.low) (hf.path hrS)
  have hncut : ¬Cut (f a) := fun hcut => hf.above.not_ge (ha.greatest (f a) hcut huS)
  exact ⟨f a, hf.tall, hf.low, hpc, hncut, posCoreI_lt_stageJump reg huS hpc⟩

/-- **Class III global partition:** when `¬PosCoreI S`, `CutLimit S` and `InteriorObstruction reg`
both fail, `LastObstruction reg` and `∃ a, LastCut a S` both hold, the unique `GreatestCut g`
cannot equal `S`, and `stageJump reg ≤ posFailParam reg hnp < S`. -/
theorem classIII_global_partition (hnp : ¬PosCoreI S) :
    ¬CutLimit S ∧
    ¬InteriorObstruction reg ∧
    LastObstruction reg ∧
    (∃ a, LastCut a S) ∧
    (∀ g, GreatestCut g → g ≠ S) ∧
    stageJump reg ≤ posFailParam reg hnp ∧
    posFailParam reg hnp < S := by
  have hnolim : ¬CutLimit S := fun hlim => hnp (hlim.positive reg (signed_stage_cofinal reg))
  have hnoint : ¬InteriorObstruction reg := by
    rintro ⟨_, _, _, _, _, _, _, _, m⟩
    exact hnolim (m.test.cofinal.limit reg m.test.room)
  have hSK : S < K := (stageOneI_le_leastCoreI reg).lt_of_ne fun heq =>
    hnp (posCoreI_of_coreI ((stageOneI_eq_leastCoreI_iff reg).mp heq))
  have hlast_obs : LastObstruction reg :=
    ((signed_gap_exact reg).mp hSK).elim (fun h => (hnoint h).elim) id
  have hex_last : ∃ a, LastCut a S := by
    rcases hlast_obs with ⟨a, _, _, _, _, _, _, ha, _⟩
    exact ⟨a, ha⟩
  have hg_ne : ∀ g, GreatestCut g → g ≠ S := fun g hg heq =>
    hnp (heq ▸ hg.positive reg)
  have hj_le : stageJump reg ≤ posFailParam reg hnp :=
    stageJump_le_of_le_posNext reg (stageOneI_lt_posNext_posFailParam reg hnp).le
  exact ⟨hnolim, hnoint, hlast_obs, hex_last, hg_ne, hj_le, posFailParam_lt_stageOneI reg hnp⟩

end LastCutAndClassIII

#print axioms stageJump_eq_stageOneI_of_cofinal_posCoreI
#print axioms posCoreI_of_stageJump_eq_stageOneI
#print axioms escapeAt_stageJump_le_cut
#print axioms not_interiorObstruction_of_stageJump_eq
#print axioms stageOneI_eq_leastCoreI_of_cutLimit_stageJump_eq
#print axioms stageOneI_eq_leastCoreI_of_cutLimit_cofinal_posCoreI
#print axioms signed_gap_of_stageJump_eq
#print axioms replyMatrix_reach_reply
#print axioms replyMatrix_reach_endpoint
#print axioms replyMatrix_no_cut_between_head_and_endpoint
#print axioms replyMatrix_posCoreI_head_of_between
#print axioms replyMatrix_stageJump_le_q
#print axioms replyCutoff_spec
#print axioms replyCutoff_not_local_from_q
#print axioms replyCutoff_is_cut
#print axioms replyCutoff_testLoss_between
#print axioms replyCutoff_succ_or_limit
#print axioms lastCut_threaded_and_separates
#print axioms edgeArrays_cofinal_posCoreI_of_lt
#print axioms classIII_global_partition

end LogicUnity.CrossRepo.GeminiClosureIObstructions
