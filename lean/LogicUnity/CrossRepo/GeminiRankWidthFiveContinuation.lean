import LogicUnity.CrossRepo.DotRankWidthCompressionContinuation

/-!
# Width-5 Bank Continuation with Unbounded Repeated Wide Cells

This module lowers `DotRankWidthCompressionContinuation.repeated_wide`
unconditionally from row-width `6` to row-width `5`.

Starting from any valid, stable width-5 bank `D` (`Bank n D` with `Bounded 5 D`),
we build a valid, strictly `Stable`, width-5 tape `start5 n D` that reaches a
native `.limit` tape `child5 n D` in four raw `M` moves:

1. `start5 n D → stage1 n D`: the width-5 driver `drive5 x = ([4, x, x+4, x+5, x+6], 2)`
   copies four width-5 rows (`bridge x`, two `nodeRow 0` rows, and the width-5
   launcher `([2, x+1, x+2, x+3, x+4], 2)`). Completion opens `bridge x` into the
   `(n+2)`-row block `block5 n D` ending in `wideCell5 n D` of length `7 + 2 * n`,
   while shifting the three trailing rows past the completed block.
2. `stage1 n D → stage2 n D`: the shifted launcher `([2, y-1, y, y+1, y+2], 2)`
   copies `nodeRow 0 (y-1)` and completes it into `[nodeRow y (y+1), r7 y]`,
   where `r7 y = ([0, 1, 2, y, y+1, y+2, y+3], 3)`.
3. `stage2 n D → stage3 n D`: `r7 y` acts as the exact translation `(· + y)` on
   every entry `≤ y`, copying rows `2 .. y-1` (which contain `block5 n D` and end
   in `nodeRow 0 (y-1)`) cleanly to a stable suffix `B0 n D ++ [copyNode y]`
   with zero further completion.
4. `stage3 n D → child5 n D`: `copyNode y = ([y, y+1, y+2, 2*y-1, 2*y], 2)` copies
   `nodeRow y (y+1)` to the terminal limit row `nodeRow (y+2) (2*y-1)` right
   after `B0 n D`.

Applying `E_suffix` to `child5 n D` then shows that for every `m`, the single
`E` expansion `E (child5 n D) m` succeeds and contains at least `2 ^ m` rows of
length `> 6 + 2 * n` (specifically `7 + 2 * n`).
-/

namespace LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy RawStableFrontier RawTransientClosure
open RawStableSweep (M_stabilizes)
open LogicUnity.CrossRepo.RankWidth (schedule_last)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.Lanes.AstraA6.BlockAmplification
open DotRankWidthUpperLive (rail pre pre_len pre_valid pre_stable pre_prefix pre_width Bounded bridge headTape)
open DotRankWidthCompressionBank (Bank ready b ready_len)
open DotRankWidthCompressionContinuation (countWide count_append count_map count_copies)

/-! ## Definitions -/

def launch (j : ℕ) : Row × ℕ := ([2, j, j + 1, j + 2, j + 3], 2)
def drive5 (x : ℕ) : Row × ℕ := ([4, x, x + 4, x + 5, x + 6], 2)
def wake5 (x : ℕ) : Row × ℕ := ([0, 1, x + 4, x + 5, x + 6], 2)
def r7 (y : ℕ) : Row × ℕ := ([0, 1, 2, y, y + 1, y + 2, y + 3], 3)
def copyNode (y : ℕ) : Row × ℕ := ([y, y + 1, y + 2, 2 * y - 1, 2 * y], 2)

def mid5 (n : ℕ) (D : Pat) : Pat := ready n D ++ [bridge (b n D)]

def before5 (n : ℕ) (D : Pat) : Pat :=
  mid5 n D ++ [nodeRow 0 (b n D + 1), nodeRow 0 (b n D + 2),
    launch (b n D + 1), rail (4 + n) (b n D + 4)]

def start5 (n : ℕ) (D : Pat) : Pat :=
  before5 n D ++ [drive5 (b n D)]

def copied1 (n : ℕ) (D : Pat) : Pat :=
  before5 n D ++ [wake5 (b n D), nodeRow 0 (b n D + 6),
    nodeRow 0 (b n D + 7), launch (b n D + 6)]

def req5 (n : ℕ) (D : Pat) : List ℕ :=
  inserted (copied1 n D) 1 (b n D + 4)

def block5 (n : ℕ) (D : Pat) : Pat :=
  compBlock (wake5 (b n D)) (b n D + 5) ((req5 n D).insertionSort (· ≤ ·))

def yVal (n : ℕ) (D : Pat) : ℕ := b n D + n + 8

def pre2 (n : ℕ) (D : Pat) : Pat :=
  before5 n D ++ block5 n D ++ [nodeRow 0 (yVal n D - 1), nodeRow 0 (yVal n D)]

def stage1 (n : ℕ) (D : Pat) : Pat :=
  pre2 n D ++ [launch (yVal n D - 1)]

def copied2 (n : ℕ) (D : Pat) : Pat :=
  pre2 n D ++ [([0, 1, yVal n D, yVal n D + 1, yVal n D + 2], 2)]

def pre3 (n : ℕ) (D : Pat) : Pat :=
  pre2 n D ++ [nodeRow (yVal n D) (yVal n D + 1)]

def stage2 (n : ℕ) (D : Pat) : Pat :=
  pre3 n D ++ [r7 (yVal n D)]

def span3 (n : ℕ) (D : Pat) : Pat :=
  (before5 n D).drop 1 ++ block5 n D

def B0 (n : ℕ) (D : Pat) : Pat :=
  (span3 n D).map (mapRow (· + yVal n D))

def stage3 (n : ℕ) (D : Pat) : Pat :=
  pre3 n D ++ B0 n D ++ [copyNode (yVal n D)]

def child5 (n : ℕ) (D : Pat) : Pat :=
  pre3 n D ++ B0 n D ++ [nodeRow (yVal n D + 2) (2 * yVal n D - 1)]

/-! ## Length, Validity, Stability, and Width of `start5` -/

theorem mid5_len (n : ℕ) (D : Pat) : (mid5 n D).length = b n D := by
  simp [mid5, ready_len, b]; omega

theorem before5_len (n : ℕ) (D : Pat) : (before5 n D).length = b n D + 4 := by
  simp [before5, mid5_len]

private theorem mid5_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (mid5 n D) := by
  have V := DotRankWidthCompressionBank.before_valid K
  have E := V.dropLast (by rw [DotRankWidthCompressionBank.before_len]; unfold b; omega)
  simpa only [DotRankWidthCompressionBank.before, List.dropLast_concat, mid5] using E

private theorem mid5_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (mid5 n D) :=
  stable_prefix (DotRankWidthCompressionBank.before_valid K)
    (DotRankWidthCompressionBank.before_stable K) (List.prefix_append ..)

private theorem node0_at {i : ℕ} (L : 2 < i) : RowAt i (nodeRow 0 i) := by
  refine ⟨?_, by simp [nodeRow], by simp [nodeRow, fromEnd],
    by simp [nodeRow, fromEnd], by simp [nodeRow, StepAllowed]⟩
  simp [nodeRow, Increasing, List.pairwise_cons]; omega

theorem before5_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (before5 n D) := by
  have G : 5 ≤ b n D := by unfold b; omega
  have V1 : Valid (mid5 n D ++ [nodeRow 0 (b n D + 1)]) := by
    apply valid_snoc (mid5_valid K)
    rw [mid5_len]
    exact node0_at (by omega)
  have V2 : Valid ((mid5 n D ++ [nodeRow 0 (b n D + 1)]) ++ [nodeRow 0 (b n D + 2)]) := by
    apply valid_snoc V1
    rw [List.length_append, List.length_singleton, mid5_len]
    exact node0_at (by omega)
  have V3 : Valid (((mid5 n D ++ [nodeRow 0 (b n D + 1)]) ++ [nodeRow 0 (b n D + 2)]) ++
      [launch (b n D + 1)]) := by
    apply valid_snoc V2
    refine ⟨?_, by simp [launch], ?_, ?_, by simp [launch, StepAllowed]⟩
    · simp [launch, Increasing, List.pairwise_cons]; omega
    · simp [launch, fromEnd, mid5_len]
    · simp [launch, fromEnd, mid5_len]
  have V4 : Valid ((((mid5 n D ++ [nodeRow 0 (b n D + 1)]) ++ [nodeRow 0 (b n D + 2)]) ++
      [launch (b n D + 1)]) ++ [rail (4 + n) (b n D + 4)]) := by
    apply valid_snoc V3
    refine ⟨?_, by simp [rail], ?_, ?_, by simp [rail, StepAllowed]⟩
    · simp [rail, Increasing, List.pairwise_cons, b]; omega
    · simp [rail, fromEnd, mid5_len]
    · simp [rail, fromEnd, mid5_len]
  simpa only [before5, List.append_assoc, List.cons_append, List.nil_append] using V4

theorem start5_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (start5 n D) := by
  apply valid_snoc (before5_valid K)
  refine ⟨?_, by simp [drive5], ?_, ?_, by simp [drive5, StepAllowed]⟩
  · simp [drive5, Increasing, List.pairwise_cons, b]; omega
  · simp [drive5, fromEnd, before5_len]
  · simp [drive5, fromEnd, before5_len]

private theorem stable_snoc_triv {P : Pat} {r : Row × ℕ} (hs : Stable P)
    (ht : ∀ tail, suitable r.1 = true → Triv ((P ++ [r]) ++ tail) r) :
    Stable (P ++ [r]) := by
  intro tail s mem suit
  rcases List.mem_append.mp mem with hP | hr
  · simpa only [List.append_assoc] using hs ([r] ++ tail) s hP suit
  · rcases List.mem_singleton.mp hr with rfl
    exact ht tail suit

theorem before5_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (before5 n D) := by
  have G : 5 ≤ b n D := by unfold b; omega
  have Kbase : base <+: mid5 n D := by
    have h0 : base <+: headTape := List.prefix_append ..
    have h1 : headTape <+: pre n := pre_prefix (Nat.zero_le n)
    have h2 : pre n <+: ready n D := List.prefix_append ..
    have h3 : ready n D <+: mid5 n D := List.prefix_append ..
    exact ((h0.trans h1).trans h2).trans h3
  have S1 : Stable (mid5 n D ++ [nodeRow 0 (b n D + 1)]) := by
    apply stable_snoc_triv (mid5_stable K)
    intro tail _
    apply triv_of_predecessor
    · simp [gapLo, gapHi, nodeRow]
    · have hK : base <+: (mid5 n D ++ [nodeRow 0 (b n D + 1)]) ++ tail :=
        Kbase.trans ((List.prefix_append ..).trans (List.prefix_append ..))
      obtain ⟨Z, hZ⟩ := hK
      unfold predecessor
      rw [← hZ]
      simp [gapLo, gapHi, nodeRow, base, fromEnd]
  have S2 : Stable ((mid5 n D ++ [nodeRow 0 (b n D + 1)]) ++ [nodeRow 0 (b n D + 2)]) := by
    apply stable_snoc_triv S1
    intro tail _
    apply triv_of_predecessor
    · simp [gapLo, gapHi, nodeRow]
    · have hK : base <+: ((mid5 n D ++ [nodeRow 0 (b n D + 1)]) ++ [nodeRow 0 (b n D + 2)]) ++ tail :=
        Kbase.trans (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..))
      obtain ⟨Z, hZ⟩ := hK
      unfold predecessor
      rw [← hZ]
      simp [gapLo, gapHi, nodeRow, base, fromEnd]
  have S3 : Stable (((mid5 n D ++ [nodeRow 0 (b n D + 1)]) ++ [nodeRow 0 (b n D + 2)]) ++
      [launch (b n D + 1)]) := by
    apply stable_snoc_triv S2
    intro tail _
    apply triv_of_predecessor
    · simp [gapLo, gapHi, launch]
    · simp only [gapLo, gapHi, launch, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      unfold predecessor
      rw [List.getD_eq_getElem _ _ (by simp [mid5_len])]
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by rw [mid5_len]; omega)]
      simp only [show b n D + 1 + 1 - 1 - (mid5 n D).length = 1 by rw [mid5_len]; omega]
      simp [nodeRow, fromEnd]
      omega
  have S4 : Stable ((((mid5 n D ++ [nodeRow 0 (b n D + 1)]) ++ [nodeRow 0 (b n D + 2)]) ++
      [launch (b n D + 1)]) ++ [rail (4 + n) (b n D + 4)]) :=
    stable_append_unsuitable S3 (by simp [rail, suitable])
  simpa only [before5, List.append_assoc, List.cons_append, List.nil_append] using S4

theorem start5_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (start5 n D) := by
  apply stable_snoc_triv (before5_stable K)
  intro tail _
  apply triv_of_predecessor
  · simp [gapLo, gapHi, drive5]
  · simp only [gapLo, gapHi, drive5, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    unfold predecessor
    rw [List.getD_eq_getElem _ _ (by simp [before5_len]; omega)]
    simp only [before5, List.append_assoc]
    rw [List.getElem_append_right (by rw [mid5_len]; omega)]
    simp only [show b n D + 4 - 1 - (mid5 n D).length = 3 by rw [mid5_len]; omega]
    simp [rail, fromEnd, b]
    omega

private theorem pre_width5 (n : ℕ) : Bounded 5 (pre n) := by
  induction n with
  | zero =>
    intro r hr
    simp only [pre, headTape, base, nodeRow, rail, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | (rfl | rfl) <;> decide
  | succ n ih =>
    intro r hr
    simp only [pre, List.mem_append, List.mem_singleton] at hr
    rcases hr with h | rfl
    · exact ih r h
    · simp [rail]

theorem start5_width {n : ℕ} {D : Pat} (N : Bounded 5 D) : Bounded 5 (start5 n D) := by
  intro t M
  simp only [start5, before5, mid5, ready, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at M
  rcases M with (((M | M) | rfl) | rfl | rfl | rfl | rfl) | rfl
  · exact pre_width5 n _ M
  · exact N _ M
  · simp [bridge]
  · simp [nodeRow]
  · simp [nodeRow]
  · simp [launch]
  · simp [rail]
  · simp [drive5]

/-! ## Step 1: `start5 n D → stage1 n D` -/

theorem copy_step1 (n : ℕ) (D : Pat) : copied (start5 n D) = some (copied1 n D) := by
  have L := before5_len n D
  have G : 5 ≤ b n D := by unfold b; omega
  rw [start5, copied_concat (by omega)]
  have E : ((drive5 (b n D)).1, (drive5 (b n D)).2) = drive5 (b n D) := rfl
  rw [E]
  unfold copiedWith
  have N : ¬ ((drive5 (b n D)).1.length < (drive5 (b n D)).2 + 2 ∨
      fromEnd (drive5 (b n D)).1 ((drive5 (b n D)).2 + 2) < 1) := by
    simp [drive5, fromEnd]; omega
  rw [if_neg N]
  have X : fromEnd (drive5 (b n D)).1 ((drive5 (b n D)).2 + 2) = b n D := rfl
  have Y : fromEnd (drive5 (b n D)).1 ((drive5 (b n D)).2 + 1) = b n D + 4 := rfl
  rw [X, Y, show b n D + 4 - b n D = 4 by omega]
  change (optMap (fun r : Row × ℕ => (ap r.1 (drive5 (b n D)).1 2).map (fun z => (z, r.2)))
    (((before5 n D ++ [drive5 (b n D)]).drop (b n D - 1)).take 4)).map
      (fun z => (before5 n D ++ [drive5 (b n D)]).dropLast ++ z) = _
  have Span : ((before5 n D ++ [drive5 (b n D)]).drop (b n D - 1)).take 4 =
      [bridge (b n D), nodeRow 0 (b n D + 1), nodeRow 0 (b n D + 2), launch (b n D + 1)] := by
    rw [show b n D - 1 = (ready n D).length by rw [ready_len]]
    simp [before5, mid5, List.append_assoc]
  rw [Span, List.dropLast_concat]
  have hne : b n D ≠ 0 := by omega
  simp (disch := omega) [drive5, ap, fromEnd, optMap, apEntry, bridge, wake5, nodeRow, launch,
    copied1, hne, List.getElem?_cons_zero, List.getElem?_cons_succ]
  simp [show 4 < b n D by omega,
    show ¬ b n D < 4 by omega,
    show ¬ b n D + 1 < 4 by omega,
    show ¬ b n D + 2 < 4 by omega,
    show ¬ b n D + 2 + 1 < 4 by omega,
    show ¬ b n D + 1 + 3 < 4 by omega,
    show ¬ b n D + 1 + 1 < b n D by omega,
    show ¬ b n D + 2 + 1 < b n D by omega,
    show ¬ b n D + 1 + 3 < b n D by omega,
    show ¬ b n D + 4 < b n D + 1 + 2 by omega,
    show b n D + 5 + (b n D + 1) - b n D = b n D + 6 by omega,
    show b n D + 5 + (b n D + 2) - b n D = b n D + 7 by omega,
    show b n D + 5 + (b n D + 2 + 1) - b n D = b n D + 7 + 1 by omega,
    show b n D + 5 + (b n D + 1 + 3) - b n D = b n D + 6 + 3 by omega,
    show b n D + 7 = b n D + 6 + 1 by omega,
    show b n D + 7 + 1 = b n D + 6 + 2 by omega]

theorem step1_tag (n : ℕ) (D : Pat) : case (start5 n D) = .M := by
  unfold case
  have A : (start5 n D).length ≠ 2 := by simp [start5, before5_len, b]
  rw [if_neg A, copy_step1, if_neg (by simp), start5,
    kind_concat (by rw [before5_len]; unfold b; omega)]
  simp [drive5]

private theorem pre_pred5 {n : ℕ} {Q : Pat} (K : pre (n + 1) <+: Q) :
    predecessor Q (5 + n) = 4 + n := by
  have F : 5 + n - 1 < (pre (n + 1)).length := by rw [pre_len]; omega
  obtain ⟨Z, E⟩ := K
  unfold predecessor
  rw [← E, List.getD_append _ _ _ _ F, show 5 + n - 1 = (pre n).length by rw [pre_len]; omega]
  simp [pre, rail, fromEnd]

private theorem chain_exact5 {n : ℕ} {Q : Pat} (K : pre n <+: Q)
    {fuel : ℕ} (F : n + 2 ≤ fuel) :
    chainXs Q 1 fuel (4 + n) = (List.range' 4 (n + 1)).reverse ++ [1] := by
  induction n generalizing fuel with
  | zero =>
    obtain ⟨Z, E⟩ := K
    rw [← E]
    cases fuel with
    | zero => omega
    | succ f =>
      cases f with
      | zero => omega
      | succ f => simp [chainXs, pre, headTape, base, rail, nodeRow, fromEnd]
  | succ n IH =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [show 4 + (n + 1) = 5 + n by omega]
      change (if 1 < 5 + n then (5 + n) :: chainXs Q 1 f (predecessor Q (5 + n)) else [5 + n]) = _
      rw [if_pos (by omega), pre_pred5 K, IH ((pre_prefix (Nat.le_succ n)).trans K) (by omega)]
      conv_rhs => rw [List.range'_concat, List.reverse_append]
      simp [show 5 + n = 4 + (n + 1) by omega]

private theorem before5_pred {n : ℕ} {D Q : Pat} (K : before5 n D <+: Q) :
    predecessor Q (b n D + 4) = 4 + n := by
  have F : b n D + 4 - 1 < (before5 n D).length := by rw [before5_len]; omega
  obtain ⟨Z, E⟩ := K
  unfold predecessor
  rw [← E, List.getD_append _ _ _ _ F]
  simp only [before5]
  rw [List.getD_eq_getElem _ _ (by simp [mid5_len])]
  rw [List.getElem_append_right (by rw [mid5_len]; omega)]
  simp only [show b n D + 4 - 1 - (mid5 n D).length = 3 by rw [mid5_len]; omega]
  simp [rail, fromEnd]

theorem req5_exact (n : ℕ) (D : Pat) : req5 n D = (List.range' 4 (n + 1)).reverse := by
  let Q := copied1 n D
  have K : before5 n D <+: Q := List.prefix_append ..
  have K' : pre n <+: Q :=
    ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))).trans K
  have E : chainXs Q 1 (b n D + 4) (b n D + 4) =
      (b n D + 4) :: ((List.range' 4 (n + 1)).reverse ++ [1]) := by
    change (if 1 < b n D + 4 then (b n D + 4) :: chainXs Q 1 (b n D + 3)
      (predecessor Q (b n D + 4)) else [b n D + 4]) = _
    rw [if_pos (by unfold b; omega), before5_pred K, chain_exact5 K' (by unfold b; omega)]
  change ((chainXs Q 1 (b n D + 4) (b n D + 4)).drop 1).dropLast = _
  rw [E]
  simp

theorem req5_sorted (n : ℕ) (D : Pat) :
    (req5 n D).insertionSort (· ≤ ·) = List.range' 4 (n + 1) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ A B => Nat.le_antisymm A B)
  · exact List.pairwise_insertionSort ..
  · exact (show Increasing (List.range' 4 (n + 1)) from List.pairwise_lt_range').imp (fun h => h.le)
  · rw [req5_exact]
    exact (List.perm_insertionSort ..).trans (List.reverse_perm _)

theorem req5_length (n : ℕ) (D : Pat) : (req5 n D).length = n + 1 := by
  rw [req5_exact]; simp

theorem block5_len (n : ℕ) (D : Pat) : (block5 n D).length = n + 2 := by
  unfold block5
  rw [comp_block_length, (List.perm_insertionSort ..).length_eq, req5_length]

private theorem fullcomp_triv {Q : Pat} {i : ℕ} {r : Row × ℕ}
    (hget : Q[i]? = some r) (htriv : Triv Q r) :
    fullcomp Q (i + 1) = Q := by
  unfold fullcomp
  rw [Nat.add_sub_cancel, hget]
  change comp Q (i + 1) (inserted Q (gapLo r) (gapHi r)) = Q
  have htriv' : inserted Q (gapLo r) (gapHi r) = [] := htriv
  rw [htriv']
  simp [comp]

theorem full_wake5 (n : ℕ) (D : Pat) :
    fullcomp (copied1 n D) ((before5 n D).length + 1) = stage1 n D := by
  let i := (before5 n D).length
  let r := wake5 (b n D)
  have A : (copied1 n D)[i]? = some r := by simp [copied1, i, r]
  have B : req5 n D ≠ [] := by
    intro Y
    have X := req5_length n D
    rw [Y] at X
    simp at X
  unfold fullcomp
  rw [Nat.add_sub_cancel, A]
  change comp (copied1 n D) (i + 1) (req5 n D) = _
  rw [splice_relation i A B]
  have Left : (copied1 n D).take i = before5 n D := by simp [copied1, i]
  have Right : (copied1 n D).drop (i + 1) =
      [nodeRow 0 (b n D + 6), nodeRow 0 (b n D + 7), launch (b n D + 6)] := by
    unfold copied1
    rw [show i + 1 = (before5 n D ++ [r]).length by simp [i]]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.drop_left (l₁ := before5 n D ++ [r])
        (l₂ := [nodeRow 0 (b n D + 6), nodeRow 0 (b n D + 7), launch (b n D + 6)]))
  unfold splice
  rw [Left, Right]
  dsimp only [i, r]
  rw [before5_len]
  have E : ((req5 n D).insertionSort (· ≤ ·)).length = n + 1 :=
    (List.perm_insertionSort ..).length_eq.trans (req5_length n D)
  change before5 n D ++ block5 n D ++
      ([nodeRow 0 (b n D + 6), nodeRow 0 (b n D + 7), launch (b n D + 6)].map
        (laterRow (b n D + 5) ((req5 n D).insertionSort (· ≤ ·)).length)) = _
  rw [E]
  have G : 5 ≤ b n D := by unfold b; omega
  simp only [List.map_cons, List.map_nil, laterRow, nodeRow, if_true, launch, bump,
    if_neg (show ¬ b n D + 5 < 0 by omega),
    if_neg (show ¬ b n D + 5 < 1 by omega),
    if_neg (show ¬ b n D + 5 < 2 by omega),
    if_pos (show b n D + 5 < b n D + 6 by omega),
    if_pos (show b n D + 5 < b n D + 7 by omega),
    if_pos (show b n D + 5 < b n D + 7 + 1 by omega),
    if_pos (show b n D + 5 < b n D + 6 + 3 by omega)]
  simp only [stage1, pre2, yVal, nodeRow, if_true, launch, List.append_assoc, List.cons_append, List.nil_append]
  congr 1; congr 1
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

theorem step1_move {n : ℕ} {D : Pat} (K : Bank n D) :
    M (start5 n D) = some (stage1 n D) := by
  rw [M, copy_step1, Option.map_some]
  change some (finish (copied1 n D) (schedule (copied1 n D))) = _
  have G : 5 ≤ b n D := by unfold b; omega
  have Kbase : base <+: copied1 n D := by
    have h0 : base <+: headTape := List.prefix_append ..
    have h1 : headTape <+: pre n := pre_prefix (Nat.zero_le n)
    have h2 : pre n <+: ready n D := List.prefix_append ..
    have h3 : ready n D <+: mid5 n D := List.prefix_append ..
    have h4 : mid5 n D <+: before5 n D := List.prefix_append ..
    exact ((((h0.trans h1).trans h2).trans h3).trans h4).trans (List.prefix_append ..)
  have E : schedule (copied1 n D) =
      ((before5 n D).length + 3) :: ((before5 n D).length + 2) ::
      ((before5 n D).length + 1) :: (before5 n D).length :: schedule (before5 n D) := by
    have h1 : copied1 n D =
        (((before5 n D ++ [wake5 (b n D)]) ++ [nodeRow 0 (b n D + 6)]) ++
          [nodeRow 0 (b n D + 7)]) ++ [launch (b n D + 6)] := by
      simp [copied1, List.append_assoc]
    rw [h1]
    rw [schedule_last _ _ (by simp [launch, suitable])]
    rw [schedule_last _ _ (by simp [nodeRow, suitable])]
    rw [schedule_last _ _ (by simp [nodeRow, suitable])]
    rw [schedule_last _ _ (by simp [wake5, suitable])]
    simp
  rw [E, finish, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons]
  have T3 : fullcomp (copied1 n D) ((before5 n D).length + 3 + 1) = copied1 n D := by
    apply fullcomp_triv (r := launch (b n D + 6))
    · simp [copied1]
    · apply triv_of_predecessor
      · simp [gapLo, gapHi, launch]
      · simp only [gapLo, gapHi, launch, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        unfold predecessor
        rw [List.getD_eq_getElem _ _ (by simp [copied1, before5_len])]
        simp only [copied1]
        rw [List.getElem_append_right (by rw [before5_len]; omega)]
        simp only [show b n D + 6 + 1 - 1 - (before5 n D).length = 2 by rw [before5_len]; omega]
        simp [nodeRow, fromEnd]
  have T2 : fullcomp (copied1 n D) ((before5 n D).length + 2 + 1) = copied1 n D := by
    apply fullcomp_triv (r := nodeRow 0 (b n D + 7))
    · simp [copied1]
    · apply triv_of_predecessor
      · simp [gapLo, gapHi, nodeRow]
      · obtain ⟨Z, hZ⟩ := Kbase
        unfold predecessor
        rw [← hZ]
        simp [gapLo, gapHi, nodeRow, base, fromEnd]
  have T1 : fullcomp (copied1 n D) ((before5 n D).length + 1 + 1) = copied1 n D := by
    apply fullcomp_triv (r := nodeRow 0 (b n D + 6))
    · simp [copied1]
    · apply triv_of_predecessor
      · simp [gapLo, gapHi, nodeRow]
      · obtain ⟨Z, hZ⟩ := Kbase
        unfold predecessor
        rw [← hZ]
        simp [gapLo, gapHi, nodeRow, base, fromEnd]
  rw [T3, T2, T1, full_wake5]
  have F := finish_before_cut
    (D := block5 n D ++ [nodeRow 0 (yVal n D - 1), nodeRow 0 (yVal n D), launch (yVal n D - 1)])
    (before5_stable K) (is := schedule (before5 n D)) (fun _ => schedule_hit)
  simpa only [stage1, pre2, finish, List.append_assoc, List.cons_append, List.nil_append] using
    congrArg some F

theorem stage1_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (stage1 n D) :=
  M_valid (start5_valid K) (step1_move K)

theorem stage1_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (stage1 n D) :=
  M_stabilizes (start5_valid K) (step1_move K)

theorem pre2_len (n : ℕ) (D : Pat) : (pre2 n D).length = yVal n D := by
  simp [pre2, before5_len, block5_len, yVal]; omega

theorem pre2_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (pre2 n D) := by
  have V := stage1_valid K
  have L : 2 < (stage1 n D).length := by simp [stage1, pre2_len, yVal, b]
  simpa only [stage1, List.dropLast_concat] using V.dropLast L

theorem pre2_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (pre2 n D) :=
  stable_prefix (stage1_valid K) (stage1_stable K) (List.prefix_append ..)

/-! ## Step 2: `stage1 n D → stage2 n D` -/

theorem copy_step2 (n : ℕ) (D : Pat) : copied (stage1 n D) = some (copied2 n D) := by
  let y := yVal n D
  have Yg : 13 ≤ y := by unfold y yVal b; omega
  have L : (pre2 n D).length = y := pre2_len n D
  rw [stage1, copied_concat (by omega)]
  have E : ((launch (y - 1)).1, (launch (y - 1)).2) = launch (y - 1) := rfl
  rw [E]
  unfold copiedWith
  have N : ¬ ((launch (y - 1)).1.length < (launch (y - 1)).2 + 2 ∨
      fromEnd (launch (y - 1)).1 ((launch (y - 1)).2 + 2) < 1) := by
    simp [launch, fromEnd]; omega
  rw [if_neg N]
  have X : fromEnd (launch (y - 1)).1 ((launch (y - 1)).2 + 2) = y - 1 := rfl
  have Y : fromEnd (launch (y - 1)).1 ((launch (y - 1)).2 + 1) = y := by
    simp [launch, fromEnd]; omega
  rw [X, Y, show y - (y - 1) = 1 by omega]
  change (optMap (fun r : Row × ℕ => (ap r.1 (launch (y - 1)).1 2).map (fun z => (z, r.2)))
    (((pre2 n D ++ [launch (y - 1)]).drop (y - 1 - 1)).take 1)).map
      (fun z => (pre2 n D ++ [launch (y - 1)]).dropLast ++ z) = _
  have Span : ((pre2 n D ++ [launch (y - 1)]).drop (y - 1 - 1)).take 1 =
      [nodeRow 0 (y - 1)] := by
    have hidx : y - 1 - 1 = (before5 n D ++ block5 n D).length := by
      simp [before5_len, block5_len, y, yVal]; omega
    rw [hidx]
    simp [pre2, List.append_assoc, y]
  rw [Span, List.dropLast_concat]
  have e1 : y - 1 + 1 = y := by omega
  have e2 : y - 1 + 2 = y + 1 := by omega
  have e3 : y - 1 + 3 = y + 2 := by omega
  simp (disch := omega) [launch, ap, fromEnd, optMap, apEntry, nodeRow, copied2, y,
    e1, e2, e3, List.getElem?_cons_zero, List.getElem?_cons_succ]
  simp [show yVal n D - 1 ≠ 0 by unfold yVal b; omega,
    show yVal n D ≠ 0 by unfold yVal b; omega,
    show ¬ yVal n D ≤ 1 by unfold yVal b; omega,
    show 2 < yVal n D - 1 by unfold yVal b; omega,
    show ¬ yVal n D < yVal n D - 1 by unfold yVal b; omega,
    show ¬ yVal n D ≤ 2 by unfold yVal b; omega,
    show yVal n D + 1 + yVal n D - (yVal n D - 1) = yVal n D + 2 by unfold yVal b; omega]

theorem step2_tag (n : ℕ) (D : Pat) : case (stage1 n D) = .M := by
  unfold case
  have A : (stage1 n D).length ≠ 2 := by simp [stage1, pre2_len, yVal, b]
  rw [if_neg A, copy_step2, if_neg (by simp), stage1,
    kind_concat (by rw [pre2_len]; unfold yVal b; omega)]
  simp [launch]

private theorem base_pred2 {Q : Pat} (K : base <+: Q) : predecessor Q 2 = 1 := by
  obtain ⟨Z, E⟩ := K
  unfold predecessor
  rw [← E]
  simp [base, fromEnd]

theorem full_step2 (n : ℕ) (D : Pat) :
    fullcomp (copied2 n D) ((pre2 n D).length + 1) = stage2 n D := by
  let y := yVal n D
  have Yg : 13 ≤ y := by unfold y yVal b; omega
  let i := (pre2 n D).length
  let r : Row × ℕ := ([0, 1, y, y + 1, y + 2], 2)
  have A : (copied2 n D)[i]? = some r := by simp [copied2, i, r, y]
  have Kpre : pre n <+: copied2 n D := by
    have h1 : pre n <+: ready n D := List.prefix_append ..
    have h2 : ready n D <+: mid5 n D := List.prefix_append ..
    have h3 : mid5 n D <+: before5 n D := List.prefix_append ..
    have h4 : before5 n D <+: pre2 n D := by
      unfold pre2
      exact (List.prefix_append ..).trans (List.prefix_append ..)
    exact (((h1.trans h2).trans h3).trans h4).trans (List.prefix_append ..)
  have Kbase : base <+: copied2 n D := by
    have h0 : base <+: headTape := List.prefix_append ..
    exact (h0.trans (pre_prefix (Nat.zero_le n))).trans Kpre
  have HpredY : predecessor (copied2 n D) y = 2 := by
    unfold predecessor
    rw [List.getD_eq_getElem _ _ (by simp [copied2, pre2_len, y])]
    have hlen : (before5 n D ++ block5 n D).length = y - 2 := by
      simp [before5_len, block5_len, y, yVal]; omega
    have hsp : copied2 n D = (before5 n D ++ block5 n D) ++
        ([nodeRow 0 (y - 1), nodeRow 0 y, ([0, 1, y, y + 1, y + 2], 2)]) := by
      simp [copied2, pre2, y, List.append_assoc]
    have hget : (copied2 n D)[y - 1]'(by simp [copied2, pre2_len, y]) =
        ((before5 n D ++ block5 n D) ++
          [nodeRow 0 (y - 1), nodeRow 0 y, ([0, 1, y, y + 1, y + 2], 2)])[y - 1]'(by
            rw [← hsp]; simp [copied2, pre2_len, y]) := by
      congr 1
    rw [hget, List.getElem_append_right (by omega : (before5 n D ++ block5 n D).length ≤ y - 1)]
    simp only [show y - 1 - (before5 n D ++ block5 n D).length = 1 by omega]
    simp [nodeRow, fromEnd]
  have Hins : inserted (copied2 n D) 1 y = [2] := by
    change ((chainXs (copied2 n D) 1 y y).drop 1).dropLast = [2]
    rw [chain_head (copied2 n D) (by omega : 1 < y), HpredY]
    have hy1 : y - 1 = (y - 2) + 1 := by omega
    rw [hy1]
    change ((y :: (if 1 < 2 then 2 :: chainXs (copied2 n D) 1 (y - 2) (predecessor (copied2 n D) 2)
      else [2])).drop 1).dropLast = [2]
    rw [if_pos (by omega : 1 < 2), base_pred2 Kbase]
    have hy2 : y - 2 = (y - 3) + 1 := by omega
    rw [hy2, chainXs, if_neg (by omega : ¬ 1 < 1)]
    rfl
  unfold fullcomp
  rw [Nat.add_sub_cancel, A]
  change comp (copied2 n D) (i + 1) (inserted (copied2 n D) 1 y) = _
  rw [Hins, splice_relation i A (by decide)]
  have Left : (copied2 n D).take i = pre2 n D := by simp [copied2, i]
  have Right : (copied2 n D).drop (i + 1) = [] := by
    unfold copied2
    rw [show i + 1 = (pre2 n D ++ [r]).length by simp [i]]
    exact List.drop_length
  unfold splice
  rw [Left, Right]
  dsimp only [i, r]
  rw [pre2_len]
  simp only [compBlock, completedCore, List.insertionSort, List.range,
    List.range', List.map_nil, List.take_succ_cons, List.take_zero,
    List.append_nil, List.append_assoc,
    stage2, pre3, nodeRow, r7, y, show yVal n D ≠ 0 by unfold yVal b; omega, if_false]
  rfl

theorem step2_move {n : ℕ} {D : Pat} (K : Bank n D) :
    M (stage1 n D) = some (stage2 n D) := by
  rw [M, copy_step2, Option.map_some]
  change some (finish (copied2 n D) (schedule (copied2 n D))) = _
  have E : schedule (copied2 n D) = (pre2 n D).length :: schedule (pre2 n D) :=
    schedule_last _ _ (by simp [suitable])
  rw [E, finish, List.foldl_cons, full_step2 n D]
  have F := finish_before_cut
    (D := [nodeRow (yVal n D) (yVal n D + 1), r7 (yVal n D)])
    (pre2_stable K) (is := schedule (pre2 n D)) (fun _ => schedule_hit)
  simpa only [stage2, pre3, finish, List.append_assoc, List.cons_append, List.nil_append] using
    congrArg some F

theorem stage2_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (stage2 n D) :=
  M_valid (stage1_valid K) (step2_move K)

theorem stage2_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (stage2 n D) :=
  M_stabilizes (stage1_valid K) (step2_move K)

theorem pre3_len (n : ℕ) (D : Pat) : (pre3 n D).length = yVal n D + 1 := by
  simp [pre3, pre2_len]

theorem pre3_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (pre3 n D) := by
  have V := stage2_valid K
  have L : 2 < (stage2 n D).length := by simp [stage2, pre3_len, yVal, b]
  simpa only [stage2, List.dropLast_concat] using V.dropLast L

theorem pre3_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (pre3 n D) :=
  stable_prefix (stage2_valid K) (stage2_stable K) (List.prefix_append ..)

/-! ## Step 3: `stage2 n D → stage3 n D` -/

private theorem apEntry_r7 {y v : ℕ} (hy : 13 ≤ y) (hv : v ≤ y) :
    apEntry (r7 y).1 3 v = some (v + y) := by
  unfold apEntry r7 fromEnd
  simp only [List.length_cons, List.length_nil, List.headD_cons]
  have h1 : ¬ y < v := by omega
  have h2 : ¬ v < 0 := by omega
  by_cases h3 : v < 2
  · have hmem : v = 0 ∨ v = 1 := by omega
    rcases hmem with rfl | rfl
    · simp [List.idxOf, List.findIdx, List.findIdx.go, h1]
    · simp [List.idxOf, List.findIdx, List.findIdx.go, h1]; omega
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, h1, h2, h3, if_false]
    congr 1; omega

private theorem optMap_eq_some_map {α β : Type} {f : α → Option β} {g : α → β} {xs : List α}
    (h : ∀ x ∈ xs, f x = some (g x)) : optMap f xs = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [optMap, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

private theorem ap_r7 {y : ℕ} {s : Row} (hy : 13 ≤ y) (hs : ∀ v ∈ s, v ≤ y) :
    ap s (r7 y).1 3 = some (s.map (· + y)) := by
  unfold ap
  have hlen : ¬ ((r7 y).1.length < 3 + 2 ∨ fromEnd (r7 y).1 (3 + 2) = 0) := by
    simp [r7, fromEnd]
  rw [if_neg hlen]
  exact optMap_eq_some_map (fun v hv => apEntry_r7 hy (hs v hv))

theorem span3_len (n : ℕ) (D : Pat) : (span3 n D).length = yVal n D - 3 := by
  simp [span3, before5_len, block5_len, yVal, b]; omega

theorem B0_len (n : ℕ) (D : Pat) : (B0 n D).length = yVal n D - 3 := by
  simp [B0, span3_len]

theorem copy_step3 {n : ℕ} {D : Pat} (K : Bank n D) :
    copied (stage2 n D) = some (stage3 n D) := by
  let y := yVal n D
  have Yg : 13 ≤ y := by unfold y yVal b; omega
  have L : (pre3 n D).length = y + 1 := pre3_len n D
  rw [stage2, copied_concat (by omega)]
  have E : ((r7 y).1, (r7 y).2) = r7 y := rfl
  rw [E]
  unfold copiedWith
  have N : ¬ ((r7 y).1.length < (r7 y).2 + 2 ∨
      fromEnd (r7 y).1 ((r7 y).2 + 2) < 1) := by
    simp [r7, fromEnd]
  rw [if_neg N]
  have X : fromEnd (r7 y).1 ((r7 y).2 + 2) = 2 := rfl
  have Y : fromEnd (r7 y).1 ((r7 y).2 + 1) = y := rfl
  rw [X, Y]
  change (optMap (fun r : Row × ℕ => (ap r.1 (r7 y).1 3).map (fun z => (z, r.2)))
    (((pre3 n D ++ [r7 y]).drop (2 - 1)).take (y - 2))).map
      (fun z => (pre3 n D ++ [r7 y]).dropLast ++ z) = _
  have Span : ((pre3 n D ++ [r7 y]).drop 1).take (y - 2) =
      span3 n D ++ [nodeRow 0 (y - 1)] := by
    have hpre : pre3 n D ++ [r7 y] =
        (before5 n D ++ block5 n D) ++
        ([nodeRow 0 (y - 1)] ++ [nodeRow 0 y, nodeRow y (y + 1), r7 y]) := by
      simp [pre3, pre2, List.append_assoc, y]
    rw [hpre, List.drop_append_of_le_length (by simp [before5_len, b]; omega)]
    rw [List.drop_append_of_le_length (by simp [before5_len, b])]
    have hlen : ((before5 n D).drop 1 ++ block5 n D ++ [nodeRow 0 (y - 1)]).length = y - 2 := by
      simp [before5_len, block5_len, y, yVal, b]; omega
    rw [← List.append_assoc]
    rw [List.take_left' hlen]
    rfl
  rw [show 2 - 1 = 1 by rfl, Span, List.dropLast_concat]
  have Hopt : optMap (fun r : Row × ℕ => (ap r.1 (r7 y).1 3).map (fun z => (z, r.2)))
      (span3 n D ++ [nodeRow 0 (y - 1)]) =
      some ((span3 n D ++ [nodeRow 0 (y - 1)]).map (mapRow (· + y))) := by
    apply optMap_eq_some_map
    intro r hr
    have hr_mem : r ∈ (pre2 n D).take (y - 1) := by
      have htake : (pre2 n D).take (y - 1) = before5 n D ++ block5 n D ++ [nodeRow 0 (y - 1)] := by
        have hlen : (before5 n D ++ block5 n D ++ [nodeRow 0 (y - 1)]).length = y - 1 := by
          simp [before5_len, block5_len, y, yVal, b]; omega
        unfold pre2
        rw [show before5 n D ++ block5 n D ++ [nodeRow 0 (y - 1), nodeRow 0 y] =
            (before5 n D ++ block5 n D ++ [nodeRow 0 (y - 1)]) ++ [nodeRow 0 y] by
              simp [List.append_assoc, y]]
        exact List.take_left' hlen
      rw [htake]
      rcases List.mem_append.mp hr with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_drop h1a))
        · exact List.mem_append_left _ (List.mem_append_right _ h1b)
      · exact List.mem_append_right _ h2
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr_mem
    have hidx' : idx < (pre2 n D).length := by
      rw [List.length_take] at hidx; omega
    have hrow := (pre2_valid K).rows idx hidx'
    rw [List.getElem_take]
    have hle : ∀ v ∈ (pre2 n D)[idx].1, v ≤ y := by
      intro v hv
      have h1 := hrow.entry_le hv
      rw [List.length_take] at hidx
      omega
    rw [ap_r7 Yg hle]
    rfl
  rw [Hopt]
  simp only [Option.map_some, List.map_append, List.map_singleton, stage3, B0,
    List.append_assoc, y]
  congr 1; congr 1; congr 1
  simp only [mapRow, nodeRow, copyNode, if_true, List.map_cons, List.map_nil,
    List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem step3_tag {n : ℕ} {D : Pat} (K : Bank n D) : case (stage2 n D) = .M := by
  unfold case
  have A : (stage2 n D).length ≠ 2 := by simp [stage2, pre3_len, yVal, b]
  rw [if_neg A, copy_step3 K, if_neg (by simp), stage2,
    kind_concat (by rw [pre3_len]; unfold yVal b; omega)]
  simp [r7]

private theorem increasing_getElem_ge_aux {a : ℕ} {xs : Row} (h : Increasing (a :: xs)) :
    ∀ {k : ℕ} (hk : k < (a :: xs).length), a + k ≤ (a :: xs)[k] := by
  induction xs generalizing a with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | cons b ys ih =>
    intro k hk
    have ⟨ha, hby⟩ := List.pairwise_cons.mp h
    cases k with
    | zero => simp
    | succ k =>
      have hk' : k < (b :: ys).length := by simpa using hk
      have h1 := ih hby hk'
      have h2 : a < b := ha b (List.mem_cons_self ..)
      simp only [List.getElem_cons_succ]
      omega

private theorem increasing_getElem_ge {s : Row} (h : Increasing s) :
    ∀ {k : ℕ} (hk : k < s.length), k ≤ s[k] := by
  cases s with
  | nil => intro k hk; simp at hk
  | cons a xs =>
    intro k hk
    have := increasing_getElem_ge_aux h hk
    omega

private theorem stage3_stable_aux {n : ℕ} {D : Pat} (K : Bank n D) :
    Stable (stage3 n D) := by
  let y := yVal n D
  have Yg : 13 ≤ y := by unfold y yVal b; omega
  let S := span3 n D ++ [nodeRow 0 (y - 1)]
  have hstage : stage3 n D = pre3 n D ++ S.map (mapRow (· + y)) := by
    simp only [stage3, B0, S, List.map_append, List.map_singleton, List.append_assoc, y]
    congr 1; congr 1
    simp only [mapRow, nodeRow, copyNode, if_true, List.map_cons, List.map_nil]
    congr 1; congr 1
    simp only [List.cons.injEq, and_true]
    omega
  rw [hstage]
  have hS_eq : ∀ {k : ℕ} (hk : k < S.length), S[k] = (pre2 n D)[k + 1]'(by
      simp only [S, List.length_append, List.length_singleton, span3_len, pre2_len] at hk ⊢; omega) := by
    intro k hk
    have hpre2 : pre2 n D = ((before5 n D).take 1) ++ (S ++ [nodeRow 0 y]) := by
      have hb : (before5 n D).take 1 ++ (before5 n D).drop 1 = before5 n D :=
        List.take_append_drop 1 (before5 n D)
      calc pre2 n D
          = before5 n D ++ block5 n D ++ [nodeRow 0 (y - 1), nodeRow 0 y] := rfl
        _ = ((before5 n D).take 1 ++ (before5 n D).drop 1) ++ block5 n D ++
            [nodeRow 0 (y - 1), nodeRow 0 y] := by rw [hb]
        _ = (before5 n D).take 1 ++ (S ++ [nodeRow 0 y]) := by
            simp [S, span3, List.append_assoc, y]
    have htake1 : ((before5 n D).take 1).length = 1 := by
      rw [List.length_take, before5_len]; unfold b; omega
    have hget : (pre2 n D)[k + 1]'(by
        simp only [S, List.length_append, List.length_singleton, span3_len, pre2_len] at hk ⊢; omega) =
        ((before5 n D).take 1 ++ (S ++ [nodeRow 0 y]))[k + 1]'(by
          rw [← hpre2]; simp only [S, List.length_append, List.length_singleton, span3_len, pre2_len] at hk ⊢; omega) := by
      congr 1
    rw [hget, List.getElem_append_right (by omega : ((before5 n D).take 1).length ≤ k + 1)]
    rw [List.getElem_append_left (by omega : k + 1 - ((before5 n D).take 1).length < S.length)]
    congr 1; omega
  intro tail r hr suit
  change Triv ((pre3 n D ++ S.map (mapRow (· + y))) ++ tail) r
  rcases List.mem_append.mp hr with past | new
  · simpa only [List.append_assoc] using pre3_stable K (S.map (mapRow (· + y)) ++ tail) r past suit
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp new
    have ss : suitable s.1 = true := by simpa only [mapRow, suitable, List.length_map] using suit
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    have hSlen : S.length = y - 2 := by simp [S, span3_len, y]; omega
    have hk_pre : k + 1 < (pre2 n D).length := by rw [pre2_len]; omega
    have hrow : RowAt (k + 2) S[k] := by
      rw [hS_eq hk]
      exact (pre2_valid K).rows (k + 1) hk_pre
    obtain ⟨hlt, hhi, _, _⟩ := gap_bounds hrow ss
    obtain ⟨hsz, hl2⟩ := suitable_size hrow ss
    have hbound : gapHi S[k] ≤ (pre2 n D).length := by rw [pre2_len]; omega
    have htriv_old : Triv (pre2 n D) S[k] := by
      have hmem : S[k] ∈ pre2 n D := by
        rw [hS_eq hk]
        exact List.getElem_mem hk_pre
      simpa only [List.append_nil] using pre2_stable K [] S[k] hmem ss
    have hpred_old : predecessor (pre2 n D) (gapHi S[k]) ≤ gapLo S[k] :=
      (triv_iff_predecessor (pre2_valid K) hlt hbound).mp htriv_old
    have hge2 : 2 ≤ gapHi S[k] := by
      have hlen_l : S[k].2 < S[k].1.length := by omega
      have hge := increasing_getElem_ge hrow.1 hlen_l
      have heq : gapHi S[k] = S[k].1[S[k].2] := List.getD_eq_getElem _ _ hlen_l
      rw [heq]; omega
    have hlo_map : gapLo (mapRow (· + y) S[k]) = gapLo S[k] + y :=
      map_getD (· + y) S[k].1 (i := S[k].2 - 1) (by omega)
    have hhi_map : gapHi (mapRow (· + y) S[k]) = gapHi S[k] + y :=
      map_getD (· + y) S[k].1 (i := S[k].2) (by omega)
    apply triv_of_predecessor
    · rw [hlo_map, hhi_map]; omega
    · rw [hlo_map, hhi_map]
      have hgh_le : gapHi S[k] ≤ y - 1 := by omega
      have hidx_S : gapHi S[k] - 2 < S.length := by omega
      have hidx_pre3 : (pre3 n D).length ≤ gapHi S[k] + y - 1 := by rw [pre3_len]; omega
      have hidx_tot : gapHi S[k] + y - 1 < (pre3 n D ++ S.map (mapRow (· + y))).length := by
        simp [pre3_len, hSlen]; omega
      have hpred_eq : predecessor ((pre3 n D ++ S.map (mapRow (· + y))) ++ tail) (gapHi S[k] + y) =
          predecessor (pre2 n D) (gapHi S[k]) + y := by
        unfold predecessor
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega)]
        rw [List.getElem_append_left hidx_tot]
        rw [List.getElem_append_right hidx_pre3]
        rw [List.getElem_map]
        have hsub : gapHi S[k] + y - 1 - (pre3 n D).length = gapHi S[k] - 2 := by
          rw [pre3_len]; omega
        have hidx_m : gapHi S[k] + y - 1 - (pre3 n D).length < S.length := by omega
        have hpick : S[gapHi S[k] + y - 1 - (pre3 n D).length]'hidx_m =
            (pre2 n D)[gapHi S[k] - 1]'(by rw [pre2_len]; omega) := by
          have := hS_eq hidx_S
          convert this using 2; omega
        have hrow_hi : RowAt (gapHi S[k]) ((pre2 n D)[gapHi S[k] - 1]'(by rw [pre2_len]; omega)) := by
          have := (pre2_valid K).rows (gapHi S[k] - 1) (by rw [pre2_len]; omega)
          rwa [show gapHi S[k] - 1 + 1 = gapHi S[k] by omega] at this
        have hlen3 : 3 ≤ ((pre2 n D)[gapHi S[k] - 1]'(by rw [pre2_len]; omega)).1.length :=
          hrow_hi.nontrivial
        change fromEnd ((S[gapHi S[k] + y - 1 - (pre3 n D).length]'hidx_m).1.map (· + y)) 3 =
            fromEnd ((pre2 n D).getD (gapHi S[k] - 1) ([], 0)).1 3 + y
        rw [hpick, fromEnd_map (· + y) _ (by decide) hlen3]
        rw [List.getD_eq_getElem _ _ (by rw [pre2_len]; omega)]
      rw [hpred_eq]
      omega

theorem step3_move {n : ℕ} {D : Pat} (K : Bank n D) :
    M (stage2 n D) = some (stage3 n D) := by
  rw [M, copy_step3 K, Option.map_some]
  change some (finish (stage3 n D) (schedule (stage3 n D))) = _
  have F := finish_before_cut (D := []) (stage3_stable_aux K)
    (is := schedule (stage3 n D)) (fun _ => schedule_hit)
  simpa only [List.append_nil, finish] using congrArg some F

theorem stage3_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (stage3 n D) :=
  M_valid (stage2_valid K) (step3_move K)

theorem stage3_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (stage3 n D) :=
  M_stabilizes (stage2_valid K) (step3_move K)

/-! ## Step 4: `stage3 n D → child5 n D` -/

theorem copy_step4 (n : ℕ) (D : Pat) : copied (stage3 n D) = some (child5 n D) := by
  let y := yVal n D
  have Yg : 13 ≤ y := by unfold y yVal b; omega
  have L : (pre3 n D ++ B0 n D).length = 2 * y - 2 := by
    simp [pre3_len, B0_len, y]; omega
  rw [stage3, copied_concat (by omega)]
  have E : ((copyNode y).1, (copyNode y).2) = copyNode y := rfl
  rw [E]
  unfold copiedWith
  have N : ¬ ((copyNode y).1.length < (copyNode y).2 + 2 ∨
      fromEnd (copyNode y).1 ((copyNode y).2 + 2) < 1) := by
    simp [copyNode, fromEnd]
  rw [if_neg N]
  have X : fromEnd (copyNode y).1 ((copyNode y).2 + 2) = y + 1 := rfl
  have Y : fromEnd (copyNode y).1 ((copyNode y).2 + 1) = y + 2 := rfl
  rw [X, Y, show y + 2 - (y + 1) = 1 by omega]
  change (optMap (fun r : Row × ℕ => (ap r.1 (copyNode y).1 2).map (fun z => (z, r.2)))
    ((((pre3 n D ++ B0 n D) ++ [copyNode y]).drop (y + 1 - 1)).take 1)).map
      (fun z => ((pre3 n D ++ B0 n D) ++ [copyNode y]).dropLast ++ z) = _
  have Span : (((pre3 n D ++ B0 n D) ++ [copyNode y]).drop (y + 1 - 1)).take 1 =
      [nodeRow y (y + 1)] := by
    have hidx : y + 1 - 1 = (pre2 n D).length := by rw [pre2_len]; omega
    rw [hidx]
    simp [pre3, List.append_assoc, y]
  rw [Span, List.dropLast_concat]
  have hy0 : y ≠ 0 := by omega
  simp (disch := omega) [copyNode, ap, fromEnd, optMap, apEntry, nodeRow, child5, y,
    hy0, List.getElem?_cons_zero, List.getElem?_cons_succ]
  simp [show 1 < yVal n D by unfold yVal b; omega,
    show 2 < yVal n D by unfold yVal b; omega,
    show ¬ yVal n D + 1 + 1 < yVal n D by unfold yVal b; omega,
    show 2 * yVal n D - 1 + (yVal n D + 1 + 1) - (yVal n D + 1) = 2 * yVal n D by unfold yVal b; omega]

theorem step4_tag (n : ℕ) (D : Pat) : case (stage3 n D) = .M := by
  unfold case
  have A : (stage3 n D).length ≠ 2 := by simp [stage3, pre3_len, B0_len, yVal, b]; omega
  rw [if_neg A, copy_step4, if_neg (by simp), stage3,
    kind_concat (by simp [pre3_len, B0_len, yVal, b]; omega)]
  simp [copyNode]; unfold yVal b; omega

private theorem schedule_unsuitable5 (P : Pat) (r : Row × ℕ) (N : suitable r.1 = false) :
    schedule (P ++ [r]) = schedule P := by
  have E := schedule_inflated P [r] 0
  have L : Lift 0 [r] = [r] := BOPath.Above.lift_id 3 [r]
  have S : schedule [r] = [] := by simp [schedule, N]
  rw [L, S, List.map_nil, List.nil_append] at E
  exact E

theorem step4_move {n : ℕ} {D : Pat} (K : Bank n D) :
    M (stage3 n D) = some (child5 n D) := by
  rw [M, copy_step4, Option.map_some]
  change some (finish (child5 n D) (schedule (child5 n D))) = _
  have E : schedule (child5 n D) = schedule (pre3 n D ++ B0 n D) := by
    unfold child5
    exact schedule_unsuitable5 _ _ (by simp [nodeRow, suitable])
  rw [E]
  have hst : Stable (pre3 n D ++ B0 n D) :=
    stable_prefix (stage3_valid K) (stage3_stable K) (List.prefix_append ..)
  have F := finish_before_cut (D := [nodeRow (yVal n D + 2) (2 * yVal n D - 1)])
    hst (is := schedule (pre3 n D ++ B0 n D)) (fun _ => schedule_hit)
  simpa only [child5, finish] using congrArg some F

theorem child5_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (child5 n D) :=
  M_valid (stage3_valid K) (step4_move K)

theorem child5_limit {n : ℕ} {D : Pat} (K : Bank n D) : case (child5 n D) = .limit := by
  obtain ⟨R, E⟩ := (pre3_valid K).starts
  unfold child5
  rw [← E, List.append_assoc base R, case_node]
  simp

/-! ## Dyadic `E` Expansion and Unbounded Repeated Wide Cells -/

theorem child5_E {n : ℕ} {D : Pat} (K : Bank n D) (m : ℕ) :
    E (child5 n D) m = some (pre3 n D ++ RawTransientClosure.copies (yVal n D + 2) (B0 n D) (2 ^ m)) := by
  have V := child5_valid K
  have L : 2 < (child5 n D).length := by simp [child5, pre3_len, B0_len, yVal, b]; omega
  have P : Valid (pre3 n D ++ B0 n D) := by
    simpa only [child5, List.dropLast_concat] using V.dropLast L
  have H : (pre3 n D).length + 1 = yVal n D + 2 := by rw [pre3_len]
  have B : ∀ t ∈ B0 n D, ∀ v ∈ t.1, v ≤ yVal n D + 2 + (B0 n D).length := by
    intro t T v hv
    obtain ⟨j, J, E⟩ := List.getElem_of_mem T
    have R := P.rows ((pre3 n D).length + j) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at R
    simp only [Nat.add_sub_cancel_left] at R
    rw [E] at R
    have Z := R.entry_le hv
    omega
  have Pos : 0 < (B0 n D).length := by rw [B0_len]; unfold yVal b; omega
  unfold child5
  rw [E_suffix H (by unfold yVal b; omega) Pos B, RawTransientClosure.layout_copies]

def wideCell5 (n : ℕ) (D : Pat) : Row × ℕ :=
  ([0, 1] ++ List.range' 4 (n + 1) ++ [b n D + 4, b n D + 5] ++
    List.range' (b n D + 6) (n + 2), n + 3)

theorem block5_last (n : ℕ) (D : Pat) : ∃ Z, block5 n D = Z ++ [wideCell5 n D] := by
  rw [block5, req5_sorted]
  refine ⟨(List.range (n + 1)).map (fun k =>
    (completedCore (wake5 (b n D)) ((List.range' 4 (n + 1)).take (k + 1)) ++
      List.range' (b n D + 6) (k + 1), 2 + k + 1)), ?_⟩
  simp only [compBlock, List.length_range']
  simp [wideCell5, completedCore, wake5, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc,
    show 1 + (5 + b n D) = 6 + b n D by omega]

theorem wideCell5_width (n : ℕ) (D : Pat) : (wideCell5 n D).1.length = 7 + 2 * n := by
  simp [wideCell5]; omega

theorem B0_has_wide (n : ℕ) (D : Pat) : 1 ≤ countWide (6 + 2 * n) (B0 n D) := by
  obtain ⟨Z, hZ⟩ := block5_last n D
  unfold B0 span3
  rw [hZ, List.map_append, List.map_append, List.map_singleton,
    count_append, count_append]
  have h1 : countWide (6 + 2 * n) [mapRow (· + yVal n D) (wideCell5 n D)] = 1 := by
    simp [countWide, mapRow, wideCell5_width]
  omega

/-- Unconditional width-5 continuation theorem: for any width-5 `Bank n D`,
`start5 n D` is valid, strictly stable, and width-5, reaches the native
`.limit` tape `child5 n D` in four raw `M` moves, and every dyadic `E`
expansion of `child5 n D` retains at least `2 ^ m` rows of width `7 + 2 * n`. -/
theorem repeated_wide_five {n : ℕ} {D : Pat} (K : Bank n D) (N : Bounded 5 D) (m : ℕ) :
    Valid (start5 n D) ∧ Stable (start5 n D) ∧ Bounded 5 (start5 n D) ∧
    case (start5 n D) = .M ∧ M (start5 n D) = some (stage1 n D) ∧
    case (stage1 n D) = .M ∧ M (stage1 n D) = some (stage2 n D) ∧
    case (stage2 n D) = .M ∧ M (stage2 n D) = some (stage3 n D) ∧
    case (stage3 n D) = .M ∧ M (stage3 n D) = some (child5 n D) ∧
    case (child5 n D) = .limit ∧
    ∃ Q, E (child5 n D) m = some Q ∧ 2 ^ m ≤ countWide (6 + 2 * n) Q := by
  refine ⟨start5_valid K, start5_stable K, start5_width N,
    step1_tag n D, step1_move K,
    step2_tag n D, step2_move K,
    step3_tag K, step3_move K,
    step4_tag n D, step4_move K,
    child5_limit K,
    pre3 n D ++ RawTransientClosure.copies (yVal n D + 2) (B0 n D) (2 ^ m),
    child5_E K m, ?_⟩
  have G := count_copies (a := yVal n D + 2) (B0_has_wide n D) (2 ^ m)
  rw [count_append]
  omega

/-- Standalone width-5 bank (`D = []`) corollary: for every `n` and `m`,
there is a valid, strictly stable, width-5 tape reaching a `.limit` tape
in four raw `M` steps whose `m`-th `E` expansion has `≥ 2 ^ m` rows of
width `> 6 + 2 * n`. -/
theorem repeated_wide_five_uncond (n m : ℕ) :
    ∃ P Q1 Q2 Q3 C R,
      Valid P ∧ Stable P ∧ Bounded 5 P ∧
      case P = .M ∧ M P = some Q1 ∧
      case Q1 = .M ∧ M Q1 = some Q2 ∧
      case Q2 = .M ∧ M Q2 = some Q3 ∧
      case Q3 = .M ∧ M Q3 = some C ∧
      case C = .limit ∧
      E C m = some R ∧ 2 ^ m ≤ countWide (6 + 2 * n) R := by
  have K : Bank n [] := ⟨by simpa using pre_valid n, by simpa using pre_stable n,
    fun s hs => by cases hs⟩
  have N : Bounded 5 ([] : Pat) := fun s hs => by cases hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, R, hE, hcnt⟩ :=
    repeated_wide_five K N m
  exact ⟨start5 n [], stage1 n [], stage2 n [], stage3 n [], child5 n [], R,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hE, hcnt⟩

end LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation

#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.start5_valid
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.start5_stable
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.start5_width
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.step1_move
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.step2_move
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.step3_move
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.step4_move
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.child5_limit
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.child5_E
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.repeated_wide_five
#print axioms LogicUnity.CrossRepo.GeminiRankWidthFiveContinuation.repeated_wide_five_uncond
