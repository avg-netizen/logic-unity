import LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite

/-!
# CROSS-ROOT: Transfinite Veblen epsilon table up to `φ(ω + 1, 0)`

Advances `GeminiCrossRootEpsTransfinite` (which covered all epsilon numbers below
`phiOmTop = φ(ω, φ(ω, 0))`) up to `phiOmPlusOne = φ(ω + 1, 0) = deriv fVebOm 0 < coreBound`,
self-contained against the repository as-is:

* **Part 1 (`phiOmPlusOne`, `stairOm`)**: `phiOmPlusOne := deriv fVebOm 0` (the least fixed
  point of `φ(ω, ·)`), its normality/fixed-point properties, and the exact cofinality
  `⨆ m : ℕ, fVebOm (stairOm 0 (2 ^ (m + 1))) = phiOmPlusOne`.
* **Part 2 (`nextOmSeg`, `omegaIter`)**: The 4-row segment
  `nextOmSeg p = stepOmPure p ++ [back p (p + 3)]` advances `Block U (fVebOm a)` to
  `Block (U ++ nextOmSeg (slot U)) (fVebOm (a + fVebOm a))`, and descends in place to
  `U ++ segOmPure U (slot U)`. Its iterates `omegaIter n = Product.sequence omegaBase (nextOmSeg 8) n`
  have exact rank `fVebOm (stairOm 0 n)`.
* **Part 3 (`phiOmPlusOneTape`)**: `phiOmPlusOneTape := closeAt omegaBase (nextOmSeg 8)` has
  exact rank `phiOmPlusOne = φ(ω + 1, 0)`. A 19-step literal walk `phiOmPlusOneTape_walk`
  (verified by `decide +kernel`) reaches `stem ++ phiOmPlusOneTape` from `stem ++ factorRows`,
  and the same walk from `rawStep (stem ++ factorRows) 0` proves `phiOmPlusOne < coreBound`
  and `InPlace factorRows (omegaIter n ++ segOmPure (omegaIter n) (slot (omegaIter n)))` for all `n`.
* **Part 4 (`hiOmIterTab`, `phiOmPlusOneTab`)**: Computable table covering every epsilon number
  below `φ(ω + 1, 0)` with `AtomsOk epsStep`.
* **Part 5 (`tabOmPlusOne_spec`, `names_tabOmPlusOne`, `namesC_of_phiOmPlusOne_gap`)**:
  Joins with `tabW` to cover all `ε_ a < height εF` outside `[φ(ω + 1, 0), coreBound)`,
  settling product/power on names below `φ(ω + 1, 0)`, preserving `NamedC tabTrans`, and
  narrowing the remaining `NamesC` gap to `[φ(ω + 1, 0), coreBound)`.
-/

set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne

open Ordinal
open LogicUnity.TrackA hiding phiOmega
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack
open BOPath.Above.Product hiding feed
open LogicUnity.CrossRepo.RoadCrossRoot
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Comp RoadCrossRoot.Open
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab RoadCrossRoot.Compose.EpsLow
open RoadCrossRoot.Compose.EpsZeta
open RoadCrossRoot.Calc.Gen
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open GeminiCrossRootFreeBaseVeblen
open GeminiCrossRootEpsTransfinite
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Part 1: `phiOmPlusOne = φ(ω + 1, 0)` and the `stairOm` ladder -/

/-- `φ(ω + 1, 0)`: the least fixed point of `fVebOm = φ(ω, ·)`. -/
noncomputable def phiOmPlusOne : O := deriv fVebOm 0

/-- Iterated `φ(ω, ·)` staircase: `stairOm a 0 = a`,
`stairOm a (n + 1) = stairOm a n + φ(ω, stairOm a n)`. -/
noncomputable def stairOm (a : O) : ℕ → O
  | 0 => a
  | n + 1 => stairOm a n + fVebOm (stairOm a n)

theorem stairOm_zero (a : O) : stairOm a 0 = a := rfl

theorem stairOm_succ (a : O) (n : ℕ) :
    stairOm a (n + 1) = stairOm a n + fVebOm (stairOm a n) := rfl

theorem stairOm_mono (a : O) : Monotone (stairOm a) := by
  intro m n h
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_self_add

theorem fVebOm_fix_phiOmPlusOne : fVebOm phiOmPlusOne = phiOmPlusOne :=
  deriv_fp fVebOm_normal 0

theorem phiOmPlusOne_pos : 0 < phiOmPlusOne := by
  rw [← fVebOm_fix_phiOmPlusOne]; exact fVebOm_pos _

theorem stairOm_zero_lt_phiOmPlusOne : ∀ n : ℕ, stairOm 0 n < phiOmPlusOne
  | 0 => phiOmPlusOne_pos
  | n + 1 => by
    have ih := stairOm_zero_lt_phiOmPlusOne n
    have h1 : fVebOm (stairOm 0 n) < phiOmPlusOne := by
      rw [← fVebOm_fix_phiOmPlusOne]
      exact fVebOm_normal.strictMono ih
    rw [stairOm_succ, ← fVebOm_fix_phiOmPlusOne]
    have ih' : stairOm 0 n < fVebOm phiOmPlusOne := by rwa [fVebOm_fix_phiOmPlusOne]
    have h1' : fVebOm (stairOm 0 n) < fVebOm phiOmPlusOne := by rwa [fVebOm_fix_phiOmPlusOne]
    exact fVebOm_add_lt ih' h1'

theorem fVebOm_stairOm_lt_phiOmPlusOne (n : ℕ) : fVebOm (stairOm 0 n) < phiOmPlusOne := by
  rw [← fVebOm_fix_phiOmPlusOne]
  exact fVebOm_normal.strictMono (stairOm_zero_lt_phiOmPlusOne n)

theorem iSup_fVebOm_stairOm :
    (⨆ m : ℕ, fVebOm (stairOm 0 (2 ^ (m + 1)))) = phiOmPlusOne := by
  set s := ⨆ m : ℕ, fVebOm (stairOm 0 (2 ^ (m + 1)))
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => (fVebOm_stairOm_lt_phiOmPlusOne _).le
  · rw [phiOmPlusOne, Ordinal.deriv_zero_right]
    refine Ordinal.nfp_le_fp fVebOm_normal.monotone zero_le ?_
    rw [fVebOm_normal.map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun m => ?_
    have hle1 : fVebOm (stairOm 0 (2 ^ (m + 1))) ≤ stairOm 0 (2 ^ (m + 1) + 1) := by
      rw [stairOm_succ]; exact le_add_left le_rfl
    have hle2 : 2 ^ (m + 1) + 1 ≤ 2 ^ (m + 2) := by
      have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [pow_succ 2 (m + 1)]; omega
    have hle3 : fVebOm (stairOm 0 (2 ^ (m + 1))) ≤ stairOm 0 (2 ^ (m + 2)) :=
      hle1.trans (stairOm_mono 0 hle2)
    exact (fVebOm_normal.monotone hle3).trans
      (Ordinal.le_iSup (fun j => fVebOm (stairOm 0 (2 ^ (j + 1)))) (m + 1))

/-! ## Part 2: The 4-row `φ(ω, ·)` iteration segment `nextOmSeg` and `omegaIter` -/

/-- 4-row segment advancing `φ(ω, a)` to `φ(ω, a + φ(ω, a))`:
`nextOmSeg p = stepOmPure p ++ [back p (p + 3)]`. -/
def nextOmSeg (p : ℕ) : Pat := stepOmPure p ++ [back p (p + 3)]

theorem nextOmSeg_len (p : ℕ) : (nextOmSeg p).length = 4 := rfl

theorem nextOmSeg_pos (p : ℕ) : 0 < (nextOmSeg p).length := by rw [nextOmSeg_len]; omega

theorem nextOmSeg_segment : Segment nextOmSeg := by
  refine ⟨fun j g => ?_, fun j g c e l d => ?_⟩
  · obtain ⟨R, hR⟩ := stepOmPure_segment.1 j g
    exact ⟨R ++ [back j (j + 3)], by simp [nextOmSeg, hR]⟩
  · simp only [nextOmSeg, liftAt, List.map_append, List.map_cons, List.map_nil]
    have h1 : (stepOmPure j).map (mapRow (sh c d)) = stepOmPure (j + d) :=
      stepOmPure_segment.2 j g c e l d
    rw [h1]
    congr 1
    simp [back, mapRow, sh,
      show 3 < c by omega, show 4 < c by omega,
      show ¬ j < c by omega, show ¬ j + 3 < c by omega, show ¬ j + 3 + 1 < c by omega]
    omega

theorem nextOmSeg_rank {U : Pat} {a : O} (hU : Block U (fVebOm a)) (lU : 0 < U.length) :
    Block (U ++ nextOmSeg (slot U)) (fVebOm (a + fVebOm a)) := by
  have h1 : Block (U ++ stepOmPure (slot U)) (fVebOm (a + 1)) := stepOmPure_rank hU lU
  have h2 : Block (U ++ segOmPure U (slot U)) (fVebOm (a + fVebOm a)) := lift_rankOm hU hU lU
  rw [shift_eqOm] at h2
  have hslot : slot (U ++ stepOmPure (slot U)) = slot U + 3 := by
    rw [slot_add, stepOmPure_len]
  have heq : U ++ nextOmSeg (slot U) =
      (U ++ stepOmPure (slot U)) ++ [back (slot U) (slot (U ++ stepOmPure (slot U)))] := by
    rw [hslot, nextOmSeg, List.append_assoc]
  rw [heq]
  exact back_block hU h1 lU (stepOmPure_pos _) ⟨_, rfl⟩ h2

theorem inplace_nextOmSeg {U : Pat} {a : O} (hU : Block U (fVebOm a)) (lU : 0 < U.length) :
    InPlace (U ++ nextOmSeg (slot U)) (U ++ segOmPure U (slot U)) := by
  have h1 : Block (U ++ stepOmPure (slot U)) (fVebOm (a + 1)) := stepOmPure_rank hU lU
  have hslot : slot (U ++ stepOmPure (slot U)) = slot U + 3 := by
    rw [slot_add, stepOmPure_len]
  have heq : U ++ nextOmSeg (slot U) =
      (U ++ stepOmPure (slot U)) ++ [back (slot U) (slot (U ++ stepOmPure (slot U)))] := by
    rw [hslot, nextOmSeg, List.append_assoc]
  rw [heq, shift_eqOm]
  exact inplace_back hU h1 lU (stepOmPure_pos _) (.refl _)

/-- The `n`-th iterate of `nextOmSeg` over `omegaBase`, of exact rank `φ(ω, stairOm 0 n)`. -/
def omegaIter (n : ℕ) : Pat := Product.sequence omegaBase (nextOmSeg 8) n

theorem omegaIter_pos (n : ℕ) : 0 < (omegaIter n).length := by
  simp only [omegaIter, Product.sequence, List.length_append, omegaBase, List.length_cons,
    List.length_nil]
  omega

theorem omegaIter_zero : omegaIter 0 = omegaBase := by
  simp [omegaIter, Product.sequence, RawTransientClosure.copies]

theorem omegaIter_succ (n : ℕ) :
    omegaIter (n + 1) = omegaIter n ++ nextOmSeg (slot (omegaIter n)) :=
  nextOmSeg_segment.repeat_step (U := omegaBase) (by decide) n

theorem omegaIter_rank : ∀ n : ℕ, Block (omegaIter n) (fVebOm (stairOm 0 n))
  | 0 => by rw [omegaIter_zero, stairOm_zero]; exact omegaBase_rank
  | n + 1 => by
    rw [omegaIter_succ, stairOm_succ]
    exact nextOmSeg_rank (omegaIter_rank n) (omegaIter_pos n)

/-! ## Part 3: Concrete witness `phiOmPlusOneTape` (`φ(ω + 1, 0)`) and `phiOmPlusOne < coreBound` -/

/-- 9-row witness `closeAt omegaBase (nextOmSeg 8)` of exact rank `φ(ω + 1, 0)`,
reached in 19 literal steps from `stem ++ factorRows`. -/
def phiOmPlusOneTape : Pat := closeAt omegaBase (nextOmSeg 8)

theorem phiOmPlusOneTape_rank : Block phiOmPlusOneTape phiOmPlusOne := by
  rw [phiOmPlusOneTape, ← iSup_fVebOm_stairOm]
  have h1 : Block (omegaBase ++ nextOmSeg 8) (fVebOm (stairOm 0 1)) := by
    simpa [omegaIter, Product.sequence, RawTransientClosure.copies_one] using omegaIter_rank 1
  exact Block.close h1 (nextOmSeg_pos 8) fun m => omegaIter_rank (2 ^ (m + 1))

/-- 19-step literal walk from `stem ++ factorRows` (and from `rawStep (stem ++ factorRows) 0`)
to `stem ++ phiOmPlusOneTape`, factored into three short segments for fast kernel checking. -/
private def walkA : List Step :=
  [.cut 7, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .cut 8]

private def walkB : List Step :=
  [.call 0, .call 0, .call 0, .cut 11]

private def walkC : List Step :=
  [.call 0, .call 0, .call 0, .call 0, .call 0, .cut 12]

def phiOmPlusOneWalk : List Step := walkA ++ walkB ++ walkC

private def mid9 : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
   ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([3, 4, 5, 6, 7, 8], 3), ([3, 4, 5, 8, 9], 2)]

private def mid13 : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
   ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([3, 4, 5, 6, 7, 8], 3), ([3, 4, 8, 9], 1),
   ([3, 4, 8, 9, 10], 2), ([0, 1, 2, 9, 10, 11], 3), ([9, 10, 11, 12], 1)]

private theorem walkA_ok : cwalk (stem ++ factorRows) walkA = some mid9 := by decide +kernel
private theorem walkB_ok : cwalk mid9 walkB = some mid13 := by decide +kernel
private theorem walkC_ok : cwalk mid13 walkC = some (stem ++ phiOmPlusOneTape) := by decide +kernel

theorem phiOmPlusOneTape_walk :
    cwalk (stem ++ factorRows) phiOmPlusOneWalk = some (stem ++ phiOmPlusOneTape) := by
  simp only [phiOmPlusOneWalk, cwalk_append, walkA_ok, Option.bind_some, walkB_ok, walkC_ok]

theorem phiOmPlusOneTape_place : InPlace factorRows phiOmPlusOneTape :=
  inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _)
    phiOmPlusOneTape_rank.linked (cwalk_reach factor_block.root phiOmPlusOneTape_walk)

/-- Every iterate `omegaIter n` has `omegaIter n ++ segOmPure (omegaIter n) (slot (omegaIter n))`
in place below `factorRows`. -/
theorem omegaIter_seg_place (n : ℕ) :
    InPlace factorRows (omegaIter n ++ segOmPure (omegaIter n) (slot (omegaIter n))) := by
  have h1 : Block (omegaBase ++ nextOmSeg 8) (fVebOm (stairOm 0 1)) := by
    simpa [omegaIter, Product.sequence, RawTransientClosure.copies_one] using omegaIter_rank 1
  have hle : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
  have hiter : InPlace factorRows (omegaIter (n + 1)) :=
    phiOmPlusOneTape_place.trans
      (inplace_close h1 (nextOmSeg_pos 8) (by decide) n (.pre (sequence_mono hle) (.refl _)))
  rw [omegaIter_succ] at hiter
  exact hiter.trans (inplace_nextOmSeg (omegaIter_rank n) (omegaIter_pos n))

private def fs0Tape : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
   ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([5, 6, 7, 8], 1), ([3, 4, 5, 8, 9], 2),
   ([5, 8, 9, 10], 1)]

private theorem rawStep_fs0 : rawStep (stem ++ factorRows) 0 = some fs0Tape := by decide +kernel
private theorem walkA_fs0_ok : cwalk fs0Tape walkA = some mid9 := by decide +kernel

theorem phiOmPlusOneTape_from_fs0 :
    (rawStep (stem ++ factorRows) 0).bind (fun Q => cwalk Q phiOmPlusOneWalk) =
      some (stem ++ phiOmPlusOneTape) := by
  simp only [rawStep_fs0, Option.bind_some, phiOmPlusOneWalk, cwalk_append,
    walkA_fs0_ok, walkB_ok, walkC_ok]

theorem core_entries_phiOmPlusOne {u : CNam} (eu : u.ord = coreBound) (n : ℕ) :
    phiOmPlusOne ≤ (CNam.fs u n).ord ∧ (CNam.fs u n).ord < coreBound := by
  have q : rawStep (stem ++ factorRows) 0 = some fs0Tape := rawStep_fs0
  have r : HasRankRaw (stem ++ factorRows) u.ord := eu ▸ factor_block.rank
  have rQ := CNam.fs_any factor_cone (by decide +kernel) r q
  have w : cwalk fs0Tape phiOmPlusOneWalk = some (stem ++ phiOmPlusOneTape) := by
    simp only [phiOmPlusOneWalk, cwalk_append, walkA_fs0_ok, Option.bind_some, walkB_ok, walkC_ok]
  obtain ⟨y, l, s⟩ := reach_rank (cwalk_reach (factor_block.root.reached (.call ⟨0, q⟩)) w) rQ
  obtain rfl := hasRankRaw_unique s phiOmPlusOneTape_rank.rank
  have hlim : u.kindC = .limit := (u.kindC_spec _).mpr (by
    rw [eu, ← core_epsilon]
    exact fVeb_isSuccLimit 0 _)
  exact ⟨l.trans (CNam.le_ord.mp (CNam.fs_mono u (Nat.zero_le n))),
    eu ▸ CNam.lt_ord.mp (CNam.fs_lt (CNam.limit_iff.mp hlim).1 n)⟩

theorem phiOmPlusOne_lt_core : phiOmPlusOne < coreBound := by
  obtain ⟨u, eu⟩ := CNam.ord_onto (x := coreBound) (Wide.rankW_height Wide.rankW_clo.seed)
  obtain ⟨a, b⟩ := core_entries_phiOmPlusOne eu 0
  exact a.trans_lt b

/-! ## Part 4: Computable table `phiOmPlusOneTab` for all epsilon numbers below `φ(ω + 1, 0)` -/

/-- Computable table covering all epsilon numbers in `[φ(ω, 0), φ(ω + 1, 0))`. -/
def hiOmIterTab (n : ℕ) : Pat :=
  let idx := n.unpair.1
  let rest0 := n.unpair.2
  let a := rest0.unpair.1
  let fOm := a.unpair.1
  let iOm := EpsLow.nameN a.unpair.2
  let rest := lstN rest0.unpair.2
  match stepEmitOm (omegaIter idx) fOm iOm with
  | none => rootZero
  | some U' =>
    match rest with
    | [] => U'
    | x₀ :: tail =>
      let k := tail.length
      let f₀ := x₀.unpair.1
      let i₀ := EpsLow.nameN x₀.unpair.2
      match stepEmit k U' f₀ i₀ with
      | some U₀ => descend tail U₀
      | none => rootZero

/-- Combined computable table for all epsilon numbers below `φ(ω + 1, 0)`. -/
def phiOmPlusOneTab : ℕ → Pat := zipTab phiOmTab hiOmIterTab

theorem hiOmIterTab_ok {T : ℕ → Pat} {F : O → O} (g : Jumps T F) : AtomsOk T hiOmIterTab := by
  intro n
  unfold hiOmIterTab
  dsimp only
  set idx := n.unpair.1
  set rest0 := n.unpair.2
  set a := rest0.unpair.1
  set fOm := a.unpair.1
  set iOm := EpsLow.nameN a.unpair.2
  cases hsom : stepEmitOm (omegaIter idx) fOm iOm with
  | none => exact zero_atom g
  | some U' =>
    dsimp only
    obtain ⟨y, _, hU', lU', hU'p⟩ :=
      stepEmitOm_sound (omegaIter_rank idx) (omegaIter_pos idx) (omegaIter_seg_place idx) hsom
    cases hrest : lstN rest0.unpair.2 with
    | nil =>
      have hU'eps : Block U' (ε_ (fVebOm (stairOm 0 idx + y))) := by
        have hfix := fVeb_fix_fVebOm 0 (stairOm 0 idx + y)
        rwa [← hfix] at hU'
      have hadv := stepOmPure_advance_place hU' lU' hU'p
      exact ⟨fVebOm (stairOm 0 idx + y), 0, hU'eps,
        reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩
    | cons x₀ tail =>
      dsimp only
      set k := tail.length
      set f₀ := x₀.unpair.1
      set i₀ := EpsLow.nameN x₀.unpair.2
      have hU'k : Block U' (fVeb k (fVebOm (stairOm 0 idx + y))) := by
        have hfix := fVeb_fix_fVebOm k (stairOm 0 idx + y)
        rwa [← hfix] at hU'
      have hU'kp : InPlace factorRows (U' ++ segK k U' (slot U')) :=
        stepOmPure_segK_place k hU' lU' hU'p
      cases hs : stepEmit k U' f₀ i₀ with
      | none => exact zero_atom g
      | some U₀ =>
        obtain ⟨_, _, hb, hl0, hup⟩ := stepEmit_sound hU'k lU' hU'kp hs
        obtain ⟨b, hbb, hadv⟩ := descend_ok tail hb hl0 hup
        exact ⟨b, 0, hbb,
          reached_of_inplace g 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩

theorem phiOmPlusOneTab_ok : AtomsOk epsStep phiOmPlusOneTab :=
  zipTab_ok (phiOmTab_ok epsilon_jump) (hiOmIterTab_ok epsilon_jump)

private theorem split_stair_step' (k : ℕ) {c z : O}
    (hlo : fVeb k c ≤ z)
    (hhi : z < fVeb k (c + fVeb k c)) :
    (k = 0 → ∀ a, z = ε_ a → ∃ y < fVeb 0 c, fVeb 0 (c + y) = ε_ a) ∧
    (0 < k → ∃ y < fVeb k c, fVeb k (c + y) ≤ z ∧ z < fVeb k (c + y + 1)) := by
  constructor
  · rintro rfl a rfl
    have hca : c ≤ a := (fVeb_normal 0).strictMono.le_iff_le.mp hlo
    have hac : a < c + ε_ c := (fVeb_normal 0).strictMono.lt_iff_lt.mp hhi
    refine ⟨a - c, (Ordinal.sub_lt_of_le hca).mpr hac, ?_⟩
    rw [Ordinal.add_sub_cancel_of_le hca]; rfl
  · intro _
    obtain ⟨y, hy1, hy_lo, hy_hi⟩ := veb_interval k hlo hhi (fVeb_isSuccLimit k c)
    have hylt : y < fVeb k c := (lt_add_one y).trans_le hy1
    rw [← add_assoc] at hy_hi
    exact ⟨y, hylt, hy_lo, hy_hi⟩

theorem hiOmIterTab_all {a : O} (hlo : phiOmega ≤ ε_ a) (hhi : ε_ a < phiOmPlusOne) :
    ∃ n : ℕ, Block (hiOmIterTab n) (ε_ a) := by
  classical
  rw [← iSup_fVebOm_stairOm] at hhi
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hhi
  have hex : ∃ j : ℕ, ε_ a < fVebOm (stairOm 0 j) := ⟨2 ^ (m + 1), hm⟩
  set j0 := Nat.find hex
  have hj0_lt : ε_ a < fVebOm (stairOm 0 j0) := Nat.find_spec hex
  have hj0_pos : 0 < j0 := by
    by_contra h0
    have heq0 : j0 = 0 := by omega
    rw [heq0, stairOm_zero, fVebOm_zero] at hj0_lt
    exact absurd hlo (not_le.mpr hj0_lt)
  obtain ⟨idx, hidx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0_pos)
  have hidx_lo : fVebOm (stairOm 0 idx) ≤ ε_ a :=
    not_lt.mp (Nat.find_min hex (m := idx) (by omega))
  have hidx_hi : ε_ a < fVebOm (stairOm 0 idx + fVebOm (stairOm 0 idx)) := by
    rwa [hidx, stairOm_succ] at hj0_lt
  obtain ⟨y, hy1, hy_lo, hy_hi⟩ :=
    vebOm_interval hidx_lo hidx_hi (fVebOm_isSuccLimit (stairOm 0 idx))
  have hylt : y < fVebOm (stairOm 0 idx) := (lt_add_one y).trans_le hy1
  obtain ⟨fOm, iOm, U', hsom, hU', lU', hU'p⟩ :=
    stepEmitOm_complete (omegaIter_rank idx) (omegaIter_pos idx) (omegaIter_seg_place idx) hylt
  have eOm : EpsLow.nameN (Encodable.encode iOm) = iOm := by
    rw [EpsLow.nameN, Encodable.encodek]; rfl
  rcases eq_or_lt_of_le hy_lo with heq | hlt
  · refine ⟨Nat.pair idx (Nat.pair (Nat.pair fOm (Encodable.encode iOm))
      (Encodable.encode ([] : List ℕ))), ?_⟩
    have hlst : lstN (Encodable.encode ([] : List ℕ)) = [] := by
      rw [lstN, Encodable.encodek]; rfl
    unfold hiOmIterTab
    simp only [Nat.unpair_pair, eOm, hsom, hlst]
    rwa [heq] at hU'
  · rw [← add_assoc, ← iSup_fVeb_double_fVebOm (stairOm 0 idx + y)] at hy_hi
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hy_hi
    have hU'k : Block U' (fVeb k (fVebOm (stairOm 0 idx + y))) := by
      have hfix := fVeb_fix_fVebOm k (stairOm 0 idx + y)
      rwa [← hfix] at hU'
    have hU'kp : InPlace factorRows (U' ++ segK k U' (slot U')) :=
      stepOmPure_segK_place k hU' lU' hU'p
    have hk_lo : fVeb k (fVebOm (stairOm 0 idx + y)) ≤ ε_ a := by
      rwa [fVeb_fix_fVebOm k (stairOm 0 idx + y)]
    have hk_hi : ε_ a < fVeb k (fVebOm (stairOm 0 idx + y) +
        fVeb k (fVebOm (stairOm 0 idx + y))) := by
      rwa [fVeb_fix_fVebOm k (stairOm 0 idx + y)]
    have hsplit := split_stair_step' k hk_lo hk_hi
    have hbuild : ∃ (f₀ : ℕ) (i₀ : CutAddr) (tail : List ℕ), tail.length = k ∧
        match stepEmit k U' f₀ i₀ with
        | some U₀ => Block (descend tail U₀) (ε_ a)
        | none => False := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · obtain ⟨y₀, yl₀, hy₀_eq⟩ := hsplit.1 rfl a rfl
        obtain ⟨f₀, i₀, U₀, hs, hU₀, _, _⟩ := stepEmit_complete hU'k lU' hU'kp yl₀
        refine ⟨f₀, i₀, [], rfl, ?_⟩
        simp only [hs, GeminiCrossRootEpsTransfinite.descend]
        rwa [hy₀_eq] at hU₀
      · obtain ⟨y₀, yl₀, hy₀_lo, hy₀_hi⟩ := hsplit.2 hkpos
        obtain ⟨f₀, i₀, U₀, hs, hU₀, lU₀, hU₀p⟩ := stepEmit_complete hU'k lU' hU'kp yl₀
        obtain ⟨tail, hlen, hdesc⟩ := descend_complete k hU₀ lU₀ hU₀p
          (fun h0 => absurd h0 (Nat.ne_of_gt hkpos)) (fun _ => ⟨hy₀_lo, hy₀_hi⟩)
        refine ⟨f₀, i₀, tail, hlen, ?_⟩
        simp only [hs]
        exact hdesc
    obtain ⟨f₀, i₀, tail, hlen, hres⟩ := hbuild
    let x₀ : ℕ := Nat.pair f₀ (Encodable.encode i₀)
    refine ⟨Nat.pair idx (Nat.pair (Nat.pair fOm (Encodable.encode iOm))
      (Encodable.encode (x₀ :: tail))), ?_⟩
    have hlst : lstN (Encodable.encode (x₀ :: tail)) = x₀ :: tail := by
      rw [lstN, Encodable.encodek]; rfl
    have e₀ : EpsLow.nameN (Encodable.encode i₀) = i₀ := by
      rw [EpsLow.nameN, Encodable.encodek]; rfl
    unfold hiOmIterTab
    simp only [Nat.unpair_pair, eOm, hsom, hlst, hlen, x₀, e₀]
    cases hs : stepEmit k U' f₀ i₀ with
    | none => rw [hs] at hres; exact False.elim hres
    | some U₀ => rw [hs] at hres; exact hres

theorem phiOmPlusOneTab_all {a : O} (hi : ε_ a < phiOmPlusOne) :
    ∃ n : ℕ, Block (phiOmPlusOneTab n) (ε_ a) := by
  rcases lt_or_ge (ε_ a) phiOmega with h | h
  · obtain ⟨n, b⟩ := phiOmTab_all h
    exact ⟨2 * n, by rw [phiOmPlusOneTab, zipTab_left]; exact b⟩
  · obtain ⟨n, b⟩ := hiOmIterTab_all h hi
    exact ⟨2 * n + 1, by rw [phiOmPlusOneTab, zipTab_right]; exact b⟩

/-! ## Part 4b: Computability of `phiOmPlusOneTab` -/

private def omegaIterRec : ℕ → Pat
  | 0 => omegaBase
  | n + 1 => omegaIterRec n ++ nextOmSeg (slot (omegaIterRec n))

private theorem omegaIterRec_eq : ∀ n, omegaIterRec n = omegaIter n
  | 0 => omegaIter_zero.symm
  | n + 1 => by rw [omegaIterRec, omegaIterRec_eq n, omegaIter_succ]

@[rcomp] theorem c_nextOmSeg : Computable fun p : ℕ => nextOmSeg p := by comp

@[rcomp] theorem c_omegaIterRec : Computable fun n : ℕ => omegaIterRec n := by
  comp_rec fun n => n

@[rcomp] theorem c_omegaIter : Computable fun n : ℕ => omegaIter n := by
  have h : (fun n : ℕ => omegaIter n) = fun n => omegaIterRec n :=
    funext fun n => (omegaIterRec_eq n).symm
  rw [h]; exact c_omegaIterRec

theorem hiOmIterTab_computable : Computable hiOmIterTab := by
  have h : Computable fun p : ℕ => hiOmIterTab p := by comp
  exact h

theorem phiOmPlusOneTab_computable : Computable phiOmPlusOneTab :=
  zipTab_comp phiOmTab_computable hiOmIterTab_computable

/-- **The table for all epsilon numbers below `φ(ω + 1, 0)`**: computable, entries allowed
at every supported base, and every epsilon number below `φ(ω + 1, 0)` is reached. -/
theorem phiOmPlusOneTab_spec : Computable phiOmPlusOneTab ∧ AtomsOk epsStep phiOmPlusOneTab ∧
    ∀ a : O, ε_ a < phiOmPlusOne → ∃ n, Block (phiOmPlusOneTab n) (ε_ a) :=
  ⟨phiOmPlusOneTab_computable, phiOmPlusOneTab_ok, fun _ => phiOmPlusOneTab_all⟩

/-! ## Part 5: Joined table `tabOmPlusOne`, operations, and `NamesC` reduction -/

/-- Joined table combining `tabW` (below `ζ_ω` and `≥ coreBound`) with `phiOmPlusOneTab`
(below `φ(ω + 1, 0)`). -/
def tabOmPlusOne : ℕ → Pat := zipTab tabW phiOmPlusOneTab

theorem tabOmPlusOne_ok : AtomsOk epsStep tabOmPlusOne :=
  zipTab_ok tabW_ok phiOmPlusOneTab_ok

/-- **A computable table for all epsilon numbers below `H` except those in `[φ(ω + 1, 0), coreBound)`.** -/
theorem tabOmPlusOne_spec : Computable tabOmPlusOne ∧ AtomsOk epsStep tabOmPlusOne ∧
    ∀ a : O, ε_ a < height εF →
      ε_ a < phiOmPlusOne ∨ coreBound ≤ ε_ a →
      ∃ n, Block (tabOmPlusOne n) (ε_ a) := by
  refine ⟨zipTab_comp tabW_spec.1 phiOmPlusOneTab_computable, tabOmPlusOne_ok, fun a hi h => ?_⟩
  rcases h with h | h
  · obtain ⟨n, b⟩ := phiOmPlusOneTab_all h
    exact ⟨2 * n + 1, by rw [tabOmPlusOne, zipTab_right]; exact b⟩
  · obtain ⟨n, b⟩ := tabW_spec.2.2 a hi (.inr h)
    exact ⟨2 * n, by rw [tabOmPlusOne, zipTab_left]; exact b⟩

theorem cl_below_phiOmPlusOne {x : O} (h : x < phiOmPlusOne) : Cl tabOmPlusOne x :=
  cl_interval (fun x l e => by
    obtain ⟨a, rfl⟩ := eps_index e
    obtain ⟨n, b⟩ := tabOmPlusOne_spec.2.2 a
      (l.trans_le (phiOmPlusOne_lt_core.le.trans core_height.le))
      (.inl l)
    exact .atom b) h

/-- **Product and power on names below `φ(ω + 1, 0)`**: all large budgets settle on the right name. -/
theorem op_below_phiOmPlusOne (o : Compose.Op) {i j : CutAddr} {x y : O}
    (dx : denotesE epsStep i x) (dy : denotesE epsStep j y)
    (hx : x < phiOmPlusOne) (hy : y < phiOmPlusOne) :
    ∃ k, Walk.Settles (fun f => opR epsStep tabOmPlusOne o f i j) k ∧
      denotesE epsStep k (o.ord x y) :=
  opR_settles tabOmPlusOne_ok epsilon_jump o dx dy
    (cl_below_phiOmPlusOne hx) (cl_below_phiOmPlusOne hy)

theorem clOmPlusOne {x : O} (h : Cl tabW x) : Cl tabOmPlusOne x :=
  h.mono fun k _ b => .atom (k := 2 * k) (by rw [tabOmPlusOne, zipTab_left]; exact b)

theorem blkOmPlusOne {U : Pat} (h : BlkA tabW U) : BlkA tabOmPlusOne U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ a b hx hy u v => exact .mul u v a b (clOmPlusOne hx) (clOmPlusOne hy)
  | pow _ _ a b hx hy l u v => exact .pow u v a b (clOmPlusOne hx) (clOmPlusOne hy) l
  | self _ a hx l u => exact .self u a (clOmPlusOne hx) l

/-- The joined table `tabOmPlusOne` preserves every tape in `NamedC tabW`. -/
theorem named_tabOmPlusOne {P : Pat} (h : NamedC tabW P) : NamedC tabOmPlusOne P :=
  h.mono fun _ h => h.imp id fun ⟨U, e, h⟩ => ⟨U, e, blkOmPlusOne h⟩

/-- **Names on the class `NamedC tabOmPlusOne`.** -/
theorem names_tabOmPlusOne : Open.Names (NamedC tabOmPlusOne) :=
  GeminiCrossRootNamesBridge.names_namedC_of_computable tabOmPlusOne_spec.1 tabOmPlusOne_ok

/-- **What remains for `NamesC` after `tabOmPlusOne`**: a computable table with allowed entries
for the epsilon numbers in `[φ(ω + 1, 0), coreBound)`. -/
theorem namesC_of_phiOmPlusOne_gap (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧
    ∀ a : O, phiOmPlusOne ≤ ε_ a → ε_ a < coreBound →
      ∃ n, Block (B n) (ε_ a)) : NamesC := by
  obtain ⟨B, c, ok, all⟩ := h
  refine namesC_of_phiOmTop_gap ⟨zipTab phiOmPlusOneTab B,
    zipTab_comp phiOmPlusOneTab_computable c,
    zipTab_ok phiOmPlusOneTab_ok ok, fun a _ hi => ?_⟩
  rcases lt_or_ge (ε_ a) phiOmPlusOne with l | l
  · obtain ⟨n, b⟩ := phiOmPlusOneTab_all l
    exact ⟨2 * n, by rw [zipTab_left]; exact b⟩
  · obtain ⟨n, b⟩ := all a l hi
    exact ⟨2 * n + 1, by rw [zipTab_right]; exact b⟩

end LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne

#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTape_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOne_lt_core
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.omegaIter_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.omegaIter_seg_place
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTab_ok
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTab_all
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTab_computable
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.phiOmPlusOneTab_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.tabOmPlusOne_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.op_below_phiOmPlusOne
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.named_tabOmPlusOne
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.names_tabOmPlusOne
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaPlusOne.namesC_of_phiOmPlusOne_gap
