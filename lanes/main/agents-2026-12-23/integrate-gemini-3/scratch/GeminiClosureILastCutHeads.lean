import LogicUnity.CrossRepo.RoadClosureICofinal

/-!
# CLOSURE on I (Row 4, Part 3): Last Cut with `S` a Positive Core —
# Non-Core Single-High Collapse, Broken-vs-Oscillating Dichotomy,
# Class II Last-Cut Single-Row Failure, Coherent Late-Signed Ultrafilters,
# and Step-`b` Localization

This module advances `BLOCKED-OPUS56.md` Row 4 (`CLOSURE on I`, `S = K`, components 3, 6, 9),
specifically Part 3 (a last cut `a < S` with `PosCoreI S`, covering both Class I and Class II)
and the unified `PosCoreI S` late-signed ultrafilter framework.

**Honest scope statement:** This module does **not** decide `S = K` (neither in Class I, nor in
Class II, nor in Class III). It strengthens the necessary-and-sufficient structural reductions
of `RoadClosureICore`, `RoadClosureIHead`, and `RoadClosureICofinal`:

1. **Non-core single-high-point collapse without `CutLimit`** (`noncore_changed_single_high`,
   `noncore_changed_posNext_two`):
   Whenever `PosCoreI S`, for ANY non-core head `p < S` (`¬PosCoreI p`), any row `xs` over `F`
   that changes sign under `low reg g` (for `g` late above `reachBound reg p`) has ONLY its last
   entry `≥ S`: `xs = ys ++ [y]` with `∀ x ∈ ys, x < posNext p`, `S ≤ y`, and
   `Fact xs l ↔ Fact (ys ++ [S]) l`. Moreover, once `g` is late above `posNext (posNext p)` whenever
   that is `< S`, `posNext (posNext p) = S`, `stageJump reg ≤ posNext p`, and every positive core
   below `S` lies strictly below `posNext p`.
2. **Broken-vs-oscillating direction dichotomy without `CutLimit`**
   (`noncore_changed_cofinal_dichotomy`, `not_oscillates_of_cutLimit`):
   If a non-core single-high row `ys ++ [y]` changes sign for arbitrarily late `g`, then either
   `¬Fact (ys ++ [S]) l ∧ Broken reg ys l ∧ EscapeAt S p` (gain / broken) or
   `Fact (ys ++ [S]) l ∧ Oscillates reg ys l` (loss / oscillating cofinally below `S`).
   Under `CutLimit S`, oscillation is impossible (`not_oscillates_of_cutLimit`), isolating why
   `changed_gains` holds under cofinal cuts while a last cut allows oscillation.
3. **Unified `PosCoreI S` + `LastCut a S` single-row failure & criterion**
   (`posCore_lastCut_changed_row`, `posCore_lastCut_eq_iff_kept`):
   Extends `RoadClosureIHead.core_head_row` from Class I (`stageJump = S`) to ALL `LastCut a S`
   with `PosCoreI S` (both Class I and Class II), and sharpens `RoadClosureICofinal.eq_iff_heads_kept`
   at a last cut to finite sets `F ⊆ [a, ∞)` and single-high-point non-core rows with `ys < posNext p`.
4. **Coherent late-signed ultrafilter characterization of `S = K`**
   (`lateCoherent_exists`, `limitLate_agrees_low`, `limitLate_agrees_high`,
   `limitLate_agrees_noncore_low2`, `limitLate_false_noncore_two_high`,
   `eq_iff_exists_lateCoherent_agrees`, `classI_eq_iff_exists_lateCoherent_agrees`,
   `lateCoherent_disagrees_of_gap`):
   For every `PosCoreI S`, `S = K` holds iff there exists a coherent late-signed ultrafilter `V`
   whose limit truth predicate `LimitLate reg V` agrees with `Fact` on active heads (positive cores
   `< stageJump`, and single-high-point non-core rows with `posNext (posNext p) = S`; in Class I,
   only positive cores `< S`).
5. **Step-`b` localization in `LastObstruction` / `SplitRow`**
   (`SplitRow.mem_b_of_eq_stepUp`, `SplitRow.head_lt_c`, `lastObstruction_step_b_mem_or_limit`):
   Formalizes the `[hand]` observation in `closure-i-head/NOTE.md`: when `c = stepUp reg b`,
   every `SplitRow F b c xs l` contains `b` itself.
-/

namespace LogicUnity.CrossRepo.GeminiClosureILastCutHeads

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreReachMaxAndMinimalScreen
open GeminiClosureIPosCoreLastCut DotIClosureRelativeReach
open RoadClosureICore RoadClosureIHead RoadClosureICofinal
open Filter

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (reg : Reg Ω)
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg

/-! ## Section 1: Non-core single-high-point collapse and Broken-vs-Oscillating dichotomy -/

/-- A prefix `ys` oscillates below `S` if `ys ++ [z]` is both true cofinally below `S`
and false cofinally below `S`. -/
def Oscillates (ys : List Ω) (l : ℕ) : Prop :=
  Recurs S ys l ∧ ∀ t < S, ∃ z, t < z ∧ z < S ∧ ¬Fact (ys ++ [z]) l

/-- Under `CutLimit S`, no prefix `ys` can oscillate below `S`: once `Recurs S ys l` holds,
`Fact (ys ++ [z]) l` holds for every `z` from a cut above `ys` up to `S`. -/
theorem not_oscillates_of_cutLimit (v : CutLimit S) {ys : List Ω} {l : ℕ} :
    ¬Oscillates reg ys l := by
  classical
  rintro ⟨r, hfalse⟩
  obtain ⟨q, qS, qys, C⟩ := v ys.toFinset fun x i => r.below x (List.mem_toFinset.mp i)
  obtain ⟨z, qz, zS, hnf⟩ := hfalse q qS
  exact hnf (recurs_all reg C (fun x i => qys x (List.mem_toFinset.mpr i)) r qz.le zS)

/-- **Non-core single-high-point collapse (no `CutLimit` needed).**
When `PosCoreI S`, for any non-core head `p < S` and any late signed copy `g` above
`reachBound reg p`, a changed row `xs` over `F` with head `p` has only its last entry `≥ S`,
has all earlier entries strictly below `posNext p`, and satisfies `Fact xs l ↔ Fact (ys ++ [S]) l`. -/
theorem noncore_changed_single_high (c : PosCoreI S) {F : Finset Ω} {t p : Ω} {g : Ω → Ω}
    {xs : List Ω} {l : ℕ} (N : ¬PosCoreI p)
    (ht : reachBound reg p ≤ t) (hlate : Late reg F t g) (ch : ChangedRow reg F g xs l p) :
    ∃ ys y, xs = ys ++ [y] ∧ ys.head? = some p ∧ l + 1 ≤ ys.length ∧
      (∀ x ∈ ys, x < posNext p) ∧ (∀ x ∈ ys, x < S) ∧ S ≤ y ∧
      (Fact xs l ↔ Fact (ys ++ [S]) l) ∧
      xs.map (low reg g) = ys ++ [g y] := by
  have cp : (Set.Iio p).Countable := countable_below reg ch.below
  have hp_lt : p < posNext p :=
    (posNext_spec reg cp).1.lt_of_ne fun e => N ((posNext_eq_iff reg cp).mp e.symm)
  have pm : p ∈ xs := List.mem_of_head? ch.head
  have fix (x : Ω) (jx : x < S) : low reg g x = x := if_pos jx
  have hi (x : Ω) (jx : S ≤ x) : low reg g x = g x := if_neg jx.not_gt
  have low_drop : ∀ x ∈ xs.dropLast, x < S := by
    by_contra! htwo
    obtain ⟨x, hx_mem, hxS⟩ := htwo
    refine ch.changed (iff_of_false (fun hf => ?_) (fun hf => ?_))
    · have r := DotIClosureSignedSplice.fact_head_reach hf ch.len ch.head hx_mem
      exact N (core_of_reach_core (r.trim ch.below.le hxS) c)
    · have hd' : (xs.map (low reg g)).head? = some p := by
        rw [List.head?_map, ch.head]; simp [fix p ch.below]
      have r := DotIClosureSignedSplice.fact_head_reach hf (by simpa using ch.len) hd'
        (z := g x) (by
          rw [← List.map_dropLast, ← hi x hxS]
          exact List.mem_map_of_mem hx_mem)
      have hgt : reachBound reg p < g x :=
        ht.trans_lt (hlate.2 x (ch.mem x (List.dropLast_subset _ hx_mem)) hxS).1
      exact ((global_reach_iff reg N).mp r).2.not_gt hgt
  have ne : xs ≠ [] := by rintro rfl; simp at pm
  have eq_xs : xs.dropLast ++ [xs.getLast ne] = xs := List.dropLast_append_getLast ne
  have hl_drop : xs.dropLast.length = xs.length - 1 := List.length_dropLast
  have yS : S ≤ xs.getLast ne := by
    by_contra! hy_lt
    obtain ⟨x, hx_mem, hxS⟩ := ch.high
    rw [← eq_xs] at hx_mem
    rcases List.mem_append.mp hx_mem with hx_mem | hx_mem
    · exact (low_drop x hx_mem).not_ge hxS
    · rw [List.mem_singleton.mp hx_mem] at hxS
      exact hy_lt.not_ge hxS
  have ys_ne : xs.dropLast ≠ [] := by
    intro z; rw [z, List.length_nil] at hl_drop; have := ch.len; omega
  have yhd : xs.dropLast.head? = some p := by
    have hhead := ch.head
    rwa [← eq_xs, List.head?_append_of_ne_nil _ ys_ne] at hhead
  have ylen : l + 1 ≤ xs.dropLast.length := by have := ch.len; omega
  have m_drop : xs.dropLast.map (low reg g) = xs.dropLast :=
    (List.map_congr_left (g := id) fun x ix => fix x (low_drop x ix)).trans (List.map_id _)
  have him : xs.map (low reg g) = xs.dropLast ++ [g (xs.getLast ne)] := by
    conv_lhs => rw [← eq_xs]
    rw [List.map_append, m_drop, List.map_singleton, hi _ yS]
  have bound_prefix : ∀ x ∈ xs.dropLast, x < posNext p := by
    have haux {W : List Ω} {u : Ω} (hW : W.head? = some p) (hlenW : l + 1 ≤ W.length)
        (hu : Fact (W ++ [u]) l) : ∀ x ∈ W, x < posNext p := by
      obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp hW
      have b := below_all reg cp hu (by simp at hlenW ⊢; omega) le_rfl hp_lt
      simpa only [List.dropLast_concat] using b
    by_cases h1 : Fact xs l
    · exact haux yhd ylen (eq_xs.symm ▸ h1)
    · have h2 : Fact (xs.map (low reg g)) l :=
        of_not_not fun h2 => ch.changed (iff_of_false h1 h2)
      exact haux yhd ylen (him ▸ h2)
  have hatS : Fact xs l ↔ Fact (xs.dropLast ++ [S]) l := by
    conv_lhs => rw [← eq_xs]
    exact terminal_above_core N ch.below c yhd low_drop yS
  exact ⟨xs.dropLast, xs.getLast ne, eq_xs.symm, yhd, ylen, bound_prefix, low_drop, yS, hatS, him⟩

/-- If `g` is also late above `posNext (posNext p)` whenever that lies below `S`, then any
changed row with non-core head `p < S` forces `posNext (posNext p) = S`,
`stageJump reg ≤ posNext p`, and `q < posNext p` for every positive core `q < S`. -/
theorem noncore_changed_posNext_two (c : PosCoreI S) {F : Finset Ω} {t p : Ω} {g : Ω → Ω}
    {xs : List Ω} {l : ℕ} (N : ¬PosCoreI p)
    (ht : reachBound reg p ≤ t) (ht2 : posNext (posNext p) < S → posNext (posNext p) ≤ t)
    (hlate : Late reg F t g) (ch : ChangedRow reg F g xs l p) :
    posNext (posNext p) = S ∧ stageJump reg ≤ posNext p ∧
    (∀ q < S, PosCoreI q → q < posNext p) := by
  have cp : (Set.Iio p).Countable := countable_below reg ch.below
  have le1 : posNext p ≤ S :=
    (posNext_spec reg cp).2.2.1 S (posCovers_mono_left ch.below.le c)
  have le2 : posNext (posNext p) ≤ S :=
    (posNext_spec reg (posNext_spec reg cp).2.2.2).2.2.1 S (posCovers_mono_left le1 c)
  obtain ⟨ys, y, rfl, yhd, ylen, _, _, yS, _, him⟩ :=
    noncore_changed_single_high reg c N ht hlate ch
  have hpp : posNext (posNext p) = S := by
    refine le2.antisymm (le_of_not_gt fun hlt => ?_)
    have hyF : y ∈ F := ch.mem y (by simp)
    have hgy : posNext (posNext p) ≤ g y := (ht2 hlt).trans (hlate.2 y hyF yS).1.le
    have hstab := terminal_stable reg cp N yhd ylen (hlt.le.trans yS) hgy
    exact ch.changed (him ▸ hstab)
  have hjs : stageJump reg ≤ posNext p := stageJump_le_of_le_posNext reg hpp.ge
  exact ⟨hpp, hjs, fun q hqS hqc => (posCoreI_lt_stageJump reg hqS hqc).trans_le hjs⟩

/-- **Broken-vs-Oscillating dichotomy for non-core heads (no `CutLimit` needed).**
If `ys ++ [y]` (with non-core head `p < S`, `ys < S ≤ y`) changes sign under `low reg g`
for arbitrarily late `g`, then either it is **Broken** (false at `S`, true cofinally below `S`,
and `EscapeAt S p`), or it **Oscillates** (true at `S`, hence true cofinally below `S` via
`PosCoreI S`, and false cofinally below `S` via `g y`). -/
theorem noncore_changed_cofinal_dichotomy (c : PosCoreI S) {F : Finset Ω} {p y : Ω}
    {ys : List Ω} {l : ℕ} (N : ¬PosCoreI p) (pS : p < S) (yS : S ≤ y)
    (yhd : ys.head? = some p) (low_ys : ∀ x ∈ ys, x < S)
    (hcof : ∀ t < S, ∃ g, Late reg F t g ∧ ChangedRow reg F g (ys ++ [y]) l p) :
    (¬Fact (ys ++ [S]) l ∧ Broken reg ys l ∧ EscapeAt S p) ∨
    (Fact (ys ++ [S]) l ∧ Oscillates reg ys l) := by
  have hatS : Fact (ys ++ [y]) l ↔ Fact (ys ++ [S]) l :=
    terminal_above_core N pS c yhd low_ys yS
  have fix_im (g : Ω → Ω) : (ys ++ [y]).map (low reg g) = ys ++ [g y] := by
    have m_ys : ys.map (low reg g) = ys :=
      (List.map_congr_left (g := id) fun x ix => if_pos (low_ys x ix)).trans (List.map_id _)
    rw [List.map_append, m_ys, List.map_singleton, low, if_neg yS.not_gt]
  by_cases hS : Fact (ys ++ [S]) l
  · right
    refine ⟨hS, recurs c hS, fun t ht => ?_⟩
    obtain ⟨g, hlate, ch⟩ := hcof t ht
    have hyF : y ∈ F := ch.mem y (by simp)
    have hnf : ¬Fact (ys ++ [g y]) l := by
      intro hgy
      exact ch.changed (iff_of_true (hatS.mpr hS) (by rwa [fix_im g]))
    exact ⟨g y, (hlate.2 y hyF yS).1, (hlate.2 y hyF yS).2, hnf⟩
  · left
    have hrec : Recurs S ys l := by
      intro G hG
      obtain ⟨t, ht, hGt⟩ : ∃ t < S, ∀ x ∈ G, x ≤ t := by
        by_cases hne : G.Nonempty
        · exact ⟨G.max' hne, hG _ (G.max'_mem hne), fun x ix => G.le_max' x ix⟩
        · exact ⟨p, pS, fun x ix => (hne ⟨x, ix⟩).elim⟩
      obtain ⟨g, hlate, ch⟩ := hcof t ht
      have hyF : y ∈ F := ch.mem y (by simp)
      have hf : Fact (ys ++ [g y]) l := by
        by_contra hnf
        exact ch.changed (iff_of_false (fun h => hS (hatS.mp h)) (by rwa [fix_im g]))
      exact ⟨g y, (hlate.2 y hyF yS).2, fun x ix => (hGt x ix).trans_lt (hlate.2 y hyF yS).1, hf⟩
    have hesc : EscapeAt S p := (escape_iff c pS).mpr fun hcl => hS (hcl ys l yhd hrec)
    exact ⟨hS, ⟨hrec, hS⟩, hesc⟩

/-! ## Section 2: Unified `PosCoreI S` + `LastCut a S` single-row failure & criterion -/

/-- **Unified `PosCoreI S` + `LastCut a S` single-row failure theorem** (extends
`RoadClosureIHead.core_head_row` from Class I to ALL `PosCoreI S` with a last cut, covering
both Class I and Class II). -/
theorem posCore_lastCut_changed_row {a : Ω} (s : LastCut a S) (c : PosCoreI S) (n : S < K) :
    ∃ b F xs l p, a ≤ b ∧ b < S ∧ Covers b S ∧ b ∈ F ∧ (∀ y ∈ F, a ≤ y) ∧
      (∀ f, Copy (stepUp reg b) F f → ∃ x ∈ F, S ≤ f x) ∧
      a ≤ p ∧ p < S ∧
      (∀ t < S, ∃ g, Late reg F t g ∧ ChangedRow reg F g xs l p) ∧
      ((PosCoreI p ∧ p < stageJump reg) ∨
        (¬PosCoreI p ∧ posNext (posNext p) = S ∧ stageJump reg ≤ posNext p ∧
          (∀ q < S, PosCoreI q → q < posNext p) ∧
          ∃ ys y, xs = ys ++ [y] ∧ ys.head? = some p ∧ l + 1 ≤ ys.length ∧
            (∀ x ∈ ys, x < posNext p) ∧ (∀ x ∈ ys, x < S) ∧ S ≤ y ∧
            (Fact xs l ↔ Fact (ys ++ [S]) l) ∧
            ((¬Fact (ys ++ [S]) l ∧ Broken reg ys l ∧ EscapeAt S p) ∨
              (Fact (ys ++ [S]) l ∧ Oscillates reg ys l)))) := by
  classical
  obtain ⟨b, F, _, _, i, k, w, m, lo, no, _⟩ := RoadClosureICore.last_cut_row reg s c n
  have up : stepUp reg b ≤ S := le_of_not_gt fun x => (cov_step reg b).2 k x
  have noS : ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x := fun f q => no f (copy_param q up)
  obtain ⟨t0, t0S, H⟩ := changed_head reg c F
  -- Find a single row `(xs, l, p)` over `F` that changes for arbitrarily late `g`.
  have key : ∃ xs l p, (PosCoreI p ∨ posNext (posNext p) = S) ∧
      ∀ t < S, ∃ g, Late reg F t g ∧ ChangedRow reg F g xs l p := by
    let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card + 1)
    by_contra! e
    have ex (r : List Ω × ℕ) : ∃ t < S, ∀ p, (PosCoreI p ∨ posNext (posNext p) = S) →
        ∀ g, Late reg F t g → ¬ChangedRow reg F g r.1 r.2 p := by
      by_cases q : ∃ p, r.1.head? = some p ∧ (PosCoreI p ∨ posNext (posNext p) = S)
      · obtain ⟨p, hd, hp⟩ := q
        obtain ⟨t, ht, z⟩ := e r.1 r.2 p hp
        refine ⟨t, ht, fun p' _ g y x => z g y ?_⟩
        rwa [Option.some.inj (hd.symm.trans x.head)]
      · exact ⟨O, botI_lt_stageOneI reg, fun p hp g _ x => q ⟨p, x.head, hp⟩⟩
    choose t tS ht using ex
    let M := insert t0 (T.image t)
    have ne : M.Nonempty := Finset.insert_nonempty _ _
    have top : M.max' ne < S := by
      refine (Finset.max'_lt_iff M ne).mpr fun x ix => ?_
      rcases Finset.mem_insert.mp ix with rfl | ix
      · exact t0S
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ix
        exact tS r
    obtain ⟨g, q⟩ := late_exists reg F top
    have weak {t'} (h : t' ≤ M.max' ne) : Late reg F t' g :=
      ⟨q.1, fun y iy jy => ⟨h.trans_lt (q.2 y iy jy).1, (q.2 y iy jy).2⟩⟩
    obtain ⟨mono, hch⟩ := H g (weak (M.le_max' _ (Finset.mem_insert_self _ _)))
    obtain ⟨xs, l, mem, ch⟩ := changes reg noS (weak (M.le_max' _ (Finset.mem_insert_self _ _))) mono
    obtain ⟨p, x, hp⟩ := hch xs l mem ch
    have memT : (xs, l) ∈ T := by
      have sel := sorted_test x.strict x.mem
      have z := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
      rw [Finset.length_sort] at z
      exact Finset.mem_product.mpr ⟨sel, Finset.mem_range.mpr
        (show l < F.card + 1 by have := x.len; omega)⟩
    exact ht (xs, l) p hp g (weak (M.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem t memT)))) x
  obtain ⟨xs, l, p, hp, hcof⟩ := key
  obtain ⟨g0, _, x0⟩ := hcof t0 t0S
  have ap : a ≤ p := lo p (x0.mem p (List.mem_of_head? x0.head))
  refine ⟨b, F, xs, l, p, i, k, w, m, lo, no, ap, x0.below, hcof, ?_⟩
  by_cases pc : PosCoreI p
  · exact .inl ⟨pc, posCoreI_lt_stageJump reg x0.below pc⟩
  · have hpp : posNext (posNext p) = S := hp.resolve_left pc
    have hjs : stageJump reg ≤ posNext p := stageJump_le_of_le_posNext reg hpp.ge
    have hq_lt : ∀ q < S, PosCoreI q → q < posNext p :=
      fun q hqS hqc => (posCoreI_lt_stageJump reg hqS hqc).trans_le hjs
    have hrb : reachBound reg p < S := bound_strictly_before_core reg pc x0.below c
    obtain ⟨g1, hlate1, ch1⟩ := hcof (reachBound reg p) hrb
    obtain ⟨ys, y, rfl, yhd, ylen, hys_pn, hys_S, yS, hatS, _⟩ :=
      noncore_changed_single_high reg c pc le_rfl hlate1 ch1
    have hdich := noncore_changed_cofinal_dichotomy reg c pc x0.below yS yhd hys_S hcof
    exact .inr ⟨pc, hpp, hjs, hq_lt, ys, y, rfl, yhd, ylen, hys_pn, hys_S, yS, hatS, hdich⟩

/-- **Sharpened exact criterion for `LastCut a S` + `PosCoreI S` (both Class I and Class II).**
`S = K` iff for every finite `F ⊆ [a, ∞)` and every `t < S`, there is a late copy `g` above `t`
keeping: (i) all rows over `F` with positive-core head `p < S`, and (ii) all single-high-point
rows `ys ++ [y]` over `F` (`ys < posNext p`, `S ≤ y`) with non-core head `p < S` and
`posNext (posNext p) = S`. -/
theorem posCore_lastCut_eq_iff_kept {a : Ω} (s : LastCut a S) (c : PosCoreI S) :
    S = K ↔ ∀ F : Finset Ω, (∀ y ∈ F, a ≤ y) → ∀ t < S, ∃ g, Late reg F t g ∧
      (∀ xs l p, (∀ x ∈ xs, x ∈ F) → xs.head? = some p → p < S → PosCoreI p →
        (Fact xs l ↔ Fact (xs.map (low reg g)) l)) ∧
      (∀ ys y l p, (∀ x ∈ ys, x ∈ F) → y ∈ F → ys.head? = some p → p < S → ¬PosCoreI p →
        posNext (posNext p) = S → (∀ x ∈ ys, x < posNext p) → S ≤ y →
        (Fact (ys ++ [y]) l ↔ Fact ((ys ++ [y]).map (low reg g)) l)) := by
  classical
  constructor
  · intro e F _ t ht
    obtain ⟨f, k, b⟩ := (stageOneI_eq_leastCoreI_iff reg).mp e (insert t F)
    have im (x) (ix : x ∈ F) : x ∈ insert t F := Finset.mem_insert_of_mem ix
    have tm := Finset.mem_insert_self t F
    refine ⟨f, ⟨copy_mono_subset (copy_param k (botI_le reg _))
      ((Finset.filter_subset _ _).trans (Finset.subset_insert _ _)), fun y iy ly =>
        ⟨(k.2.1 t tm ht).symm.trans_lt (k.1 t tm y (im y iy) (ht.trans_le ly)), b y (im y iy)⟩⟩,
      ?_, ?_⟩
    · intro xs l _ mem _ _ _
      have : xs.map (low reg f) = xs.map f := List.map_congr_left fun x ix => by
        unfold low; split_ifs with u
        · exact (k.2.1 x (im x (mem x ix)) u).symm
        · rfl
      rw [this]
      exact k.2.2 xs l fun x ix => im x (mem x ix)
    · intro ys y l _ memy hyF _ _ _ _ _ _
      have mem : ∀ x ∈ ys ++ [y], x ∈ F := by
        intro x ix; rcases List.mem_append.mp ix with ix | ix
        · exact memy x ix
        · rwa [List.mem_singleton.mp ix]
      have : (ys ++ [y]).map (low reg f) = (ys ++ [y]).map f := List.map_congr_left fun x ix => by
        unfold low; split_ifs with u
        · exact (k.2.1 x (im x (mem x ix)) u).symm
        · rfl
      rw [this]
      exact k.2.2 (ys ++ [y]) l fun x ix => im x (mem x ix)
  · intro h
    by_contra e
    obtain ⟨b, F, _, _, _, _, bS, _, _, lo, no, _, _, _, _⟩ :=
      posCore_lastCut_changed_row reg s c ((stageOneI_le_leastCoreI reg).lt_of_ne e)
    have up : stepUp reg b ≤ S := le_of_not_gt fun x => (cov_step reg b).2 bS x
    have noS : ∀ f, Copy S F f → ∃ x ∈ F, S ≤ f x := fun f q => no f (copy_param q up)
    obtain ⟨t0, t0S, H⟩ := changed_head reg c F
    have ex_rb (q : Ω) : ∃ r < S, q < S → ¬PosCoreI q → reachBound reg q ≤ r := by
      by_cases hq : q < S ∧ ¬PosCoreI q
      · exact ⟨reachBound reg q, bound_strictly_before_core reg hq.2 hq.1 c, fun _ _ => le_rfl⟩
      · exact ⟨O, botI_lt_stageOneI reg, fun h1 h2 => (hq ⟨h1, h2⟩).elim⟩
    choose rb rbS hrb using ex_rb
    let M := insert t0 (F.image rb)
    have ne : M.Nonempty := Finset.insert_nonempty _ _
    have top : M.max' ne < S := by
      refine (Finset.max'_lt_iff M ne).mpr fun x ix => ?_
      rcases Finset.mem_insert.mp ix with rfl | ix
      · exact t0S
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ix
        exact rbS q
    obtain ⟨g, hlate, hcore, hnoncore⟩ := h F lo (M.max' ne) top
    have hlate0 : Late reg F t0 g :=
      ⟨hlate.1, fun y iy jy => ⟨(M.le_max' _ (Finset.mem_insert_self _ _)).trans_lt (hlate.2 y iy jy).1,
        (hlate.2 y iy jy).2⟩⟩
    obtain ⟨mono, hch⟩ := H g hlate0
    obtain ⟨xs, l, mem, ch⟩ := changes reg noS hlate0 mono
    obtain ⟨p, z, hp⟩ := hch xs l mem ch
    by_cases pc : PosCoreI p
    · exact z.changed (hcore xs l p mem z.head z.below pc)
    · have hpp : posNext (posNext p) = S := hp.resolve_left pc
      have pF : p ∈ F := mem p (List.mem_of_head? z.head)
      have hrb_le : reachBound reg p ≤ M.max' ne :=
        (hrb p z.below pc).trans
          (M.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rb pF)))
      obtain ⟨ys, y, rfl, yhd, _, hys_pn, _, yS, _, _⟩ :=
        noncore_changed_single_high reg c pc hrb_le hlate z
      exact z.changed (hnoncore ys y l p (fun x ix => mem x (List.mem_append_left _ ix))
        (mem y (by simp)) yhd z.below pc hpp hys_pn yS)

/-! ## Section 3: Coherent Late-Signed Ultrafilter Characterization of `S = K` -/

/-- `V` is a coherent late-signed ultrafilter if for every finite `F` and every `t < S`,
almost every `g` in `V` is a `Late reg F t g` signed copy of `F ∩ [S, ∞)` into `(t, S)`. -/
def LateCoherent (V : Ultrafilter (Ω → Ω)) : Prop :=
  ∀ (F : Finset Ω) (t : Ω), t < S → ∀ᶠ g in V.toFilter, Late reg F t g

/-- The limit truth assignment of a late-signed ultrafilter `V` under `low reg g`. -/
def LimitLate (V : Ultrafilter (Ω → Ω)) (xs : List Ω) (l : ℕ) : Prop :=
  ∀ᶠ g in V.toFilter, Fact (xs.map (low reg g)) l

/-- Coherent late-signed ultrafilters always exist (no `PosCoreI S` hypothesis needed). -/
theorem lateCoherent_exists : ∃ V : Ultrafilter (Ω → Ω), LateCoherent reg V := by
  classical
  let B : Filter (Ω → Ω) :=
    ⨅ (p : Finset Ω × {t : Ω // t < S}), Filter.principal {g | Late reg p.1 p.2.1 g}
  have hne : B.NeBot := by
    haveI : Nonempty (Finset Ω × {t : Ω // t < S}) := ⟨(∅, ⟨O, botI_lt_stageOneI reg⟩)⟩
    refine (Filter.iInf_neBot_iff_of_directed' ?_).mpr ?_
    · intro p₁ p₂
      refine ⟨(p₁.1 ∪ p₂.1, ⟨max p₁.2.1 p₂.2.1, max_lt p₁.2.2 p₂.2.2⟩), ?_, ?_⟩
      · refine Filter.principal_mono.mpr fun g hg => ?_
        refine ⟨copy_mono_subset hg.1 (Finset.filter_subset_filter _ Finset.subset_union_left),
          fun y iy jy => ⟨(le_max_left _ _).trans_lt (hg.2 y (Finset.mem_union_left _ iy) jy).1,
            (hg.2 y (Finset.mem_union_left _ iy) jy).2⟩⟩
      · refine Filter.principal_mono.mpr fun g hg => ?_
        refine ⟨copy_mono_subset hg.1 (Finset.filter_subset_filter _ Finset.subset_union_right),
          fun y iy jy => ⟨(le_max_right _ _).trans_lt (hg.2 y (Finset.mem_union_right _ iy) jy).1,
            (hg.2 y (Finset.mem_union_right _ iy) jy).2⟩⟩
    · intro p
      rw [Filter.principal_neBot_iff]
      exact late_exists reg p.1 p.2.2
  obtain ⟨V, hV⟩ := Ultrafilter.exists_le B
  refine ⟨V, fun F t ht => hV ?_⟩
  exact Filter.mem_iInf_of_mem (F, ⟨t, ht⟩) (Filter.mem_principal_self _)

/-- Every ultrafilter agrees with `Fact` on rows wholly below `S` under `low reg g`. -/
theorem limitLate_agrees_low {V : Ultrafilter (Ω → Ω)}
    {xs : List Ω} {l : ℕ} (hlow : ∀ x ∈ xs, x < S) :
    LimitLate reg V xs l ↔ Fact xs l := by
  have heq : ∀ g : Ω → Ω, xs.map (low reg g) = xs := fun g =>
    (List.map_congr_left (g := id) fun x ix => if_pos (hlow x ix)).trans (List.map_id _)
  simp only [LimitLate, heq, Filter.eventually_const]

/-- Every coherent late-signed ultrafilter agrees with `Fact` on rows wholly from `S` on. -/
theorem limitLate_agrees_high {V : Ultrafilter (Ω → Ω)} (hV : LateCoherent reg V)
    {xs : List Ω} {l : ℕ} (hhi : ∀ x ∈ xs, S ≤ x) :
    LimitLate reg V xs l ↔ Fact xs l := by
  classical
  have hev : ∀ᶠ g in V.toFilter, (Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
    refine (hV xs.toFinset O (botI_lt_stageOneI reg)).mono fun g hg => ?_
    have hmap : xs.map (low reg g) = xs.map g :=
      List.map_congr_left fun x ix => if_neg (hhi x ix).not_gt
    rw [hmap]
    exact hg.1.2.2 xs l fun x ix => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ix, hhi x ix⟩
  constructor
  · intro hlim
    obtain ⟨g, hiff, hfg⟩ := (hev.and hlim).exists
    exact hiff.mpr hfg
  · intro hf
    exact hev.mono fun g hiff => hiff.mp hf

/-- When `PosCoreI S`, every coherent late-signed ultrafilter agrees with `Fact` on rows with
non-core head `p < S` and `posNext (posNext p) < S`. -/
theorem limitLate_agrees_noncore_low2 (c : PosCoreI S) {V : Ultrafilter (Ω → Ω)}
    (hV : LateCoherent reg V) {xs : List Ω} {l : ℕ} {p : Ω}
    (hd : xs.head? = some p) (hlen : l + 2 ≤ xs.length) (N : ¬PosCoreI p)
    (pS : p < S) (h2 : posNext (posNext p) < S) :
    LimitLate reg V xs l ↔ Fact xs l := by
  classical
  obtain ⟨t, tS, hkeep⟩ := noncore_keeps reg c N pS h2
  have hev : ∀ᶠ g in V.toFilter, (Fact xs l ↔ Fact (xs.map (low reg g)) l) := by
    refine (hV xs.toFinset t tS).mono fun g hg => ?_
    exact hkeep xs l (low reg g) hd hlen (fun x _ j => if_pos j) fun x ix j => by
      rw [low, if_neg j.not_gt]
      exact (hg.2 x (List.mem_toFinset.mpr ix) j).1
  constructor
  · intro hlim
    obtain ⟨g, hiff, hfg⟩ := (hev.and hlim).exists
    exact hiff.mpr hfg
  · intro hf
    exact hev.mono fun g hiff => hiff.mp hf

/-- When `PosCoreI S`, every row with non-core head `p < S` and an entry `≥ S` in `xs.dropLast`
is false both in `Fact` and in `LimitLate reg V` for every coherent late-signed ultrafilter `V`. -/
theorem limitLate_false_noncore_two_high (c : PosCoreI S) {V : Ultrafilter (Ω → Ω)}
    (hV : LateCoherent reg V) {xs : List Ω} {l : ℕ} {p : Ω}
    (hd : xs.head? = some p) (hlen : l + 2 ≤ xs.length) (N : ¬PosCoreI p)
    (pS : p < S) (htwo : ∃ x ∈ xs.dropLast, S ≤ x) :
    ¬Fact xs l ∧ ¬LimitLate reg V xs l := by
  classical
  obtain ⟨x, hx_mem, hxS⟩ := htwo
  refine ⟨fun hf => ?_, fun hlim => ?_⟩
  · have r := DotIClosureSignedSplice.fact_head_reach hf hlen hd hx_mem
    exact N (core_of_reach_core (r.trim pS.le hxS) c)
  · have hrb : reachBound reg p < S := bound_strictly_before_core reg N pS c
    obtain ⟨g, hlate, hfg⟩ := ((hV xs.toFinset (reachBound reg p) hrb).and hlim).exists
    have hd' : (xs.map (low reg g)).head? = some p := by
      rw [List.head?_map, hd]; simp [low, if_pos pS]
    have r := DotIClosureSignedSplice.fact_head_reach hfg (by simpa using hlen) hd'
      (z := g x) (by
        rw [← List.map_dropLast]
        have hx_eq : low reg g x = g x := if_neg hxS.not_gt
        rw [← hx_eq]
        exact List.mem_map_of_mem hx_mem)
    exact ((global_reach_iff reg N).mp r).2.not_gt
      (hlate.2 x (List.mem_toFinset.mpr (List.dropLast_subset _ hx_mem)) hxS).1

/-- **Coherent late-signed ultrafilter characterization of `S = K` (for every `PosCoreI S`).**
`S = K` holds iff there exists a coherent late-signed ultrafilter `V` whose limit truth
predicate `LimitLate reg V` agrees with `Fact` on all active heads (positive cores `< S`,
and single-high-point non-core rows with `posNext (posNext p) = S` and `ys < posNext p`). -/
theorem eq_iff_exists_lateCoherent_agrees (c : PosCoreI S) :
    S = K ↔ ∃ V : Ultrafilter (Ω → Ω), LateCoherent reg V ∧
      (∀ xs l p, xs.head? = some p → p < S → PosCoreI p →
        (LimitLate reg V xs l ↔ Fact xs l)) ∧
      (∀ ys y l p, ys.head? = some p → p < S → ¬PosCoreI p →
        posNext (posNext p) = S → (∀ x ∈ ys, x < posNext p) → S ≤ y →
        (LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [y]) l)) := by
  classical
  constructor
  · intro heq
    let Good (F : Finset Ω) (t : Ω) : Set (Ω → Ω) :=
      {g | Late reg F t g ∧ ∀ xs l, (∀ x ∈ xs, x ∈ F) → (Fact xs l ↔ Fact (xs.map (low reg g)) l)}
    let B : Filter (Ω → Ω) :=
      ⨅ (p : Finset Ω × {t : Ω // t < S}), Filter.principal (Good p.1 p.2.1)
    have hne : B.NeBot := by
      haveI : Nonempty (Finset Ω × {t : Ω // t < S}) := ⟨(∅, ⟨O, botI_lt_stageOneI reg⟩)⟩
      refine (Filter.iInf_neBot_iff_of_directed' ?_).mpr ?_
      · intro p₁ p₂
        refine ⟨(p₁.1 ∪ p₂.1, ⟨max p₁.2.1 p₂.2.1, max_lt p₁.2.2 p₂.2.2⟩), ?_, ?_⟩
        · refine Filter.principal_mono.mpr fun g ⟨hg, hkeep⟩ => ⟨?_, fun xs l m =>
            hkeep xs l fun x ix => Finset.mem_union_left _ (m x ix)⟩
          exact ⟨copy_mono_subset hg.1 (Finset.filter_subset_filter _ Finset.subset_union_left),
            fun y iy jy => ⟨(le_max_left _ _).trans_lt (hg.2 y (Finset.mem_union_left _ iy) jy).1,
              (hg.2 y (Finset.mem_union_left _ iy) jy).2⟩⟩
        · refine Filter.principal_mono.mpr fun g ⟨hg, hkeep⟩ => ⟨?_, fun xs l m =>
            hkeep xs l fun x ix => Finset.mem_union_right _ (m x ix)⟩
          exact ⟨copy_mono_subset hg.1 (Finset.filter_subset_filter _ Finset.subset_union_right),
            fun y iy jy => ⟨(le_max_right _ _).trans_lt (hg.2 y (Finset.mem_union_right _ iy) jy).1,
              (hg.2 y (Finset.mem_union_right _ iy) jy).2⟩⟩
      · intro ⟨F, ⟨t, ht⟩⟩
        rw [Filter.principal_neBot_iff]
        obtain ⟨f, k, b⟩ := (stageOneI_eq_leastCoreI_iff reg).mp heq (insert t F)
        have im (x) (ix : x ∈ F) : x ∈ insert t F := Finset.mem_insert_of_mem ix
        have tm := Finset.mem_insert_self t F
        refine ⟨f, ⟨copy_mono_subset (copy_param k (botI_le reg _))
          ((Finset.filter_subset _ _).trans (Finset.subset_insert _ _)), fun y iy ly =>
            ⟨(k.2.1 t tm ht).symm.trans_lt (k.1 t tm y (im y iy) (ht.trans_le ly)),
              b y (im y iy)⟩⟩, fun xs l m => ?_⟩
        have hmap : xs.map (low reg f) = xs.map f := List.map_congr_left fun x ix => by
          unfold low; split_ifs with u
          · exact (k.2.1 x (im x (m x ix)) u).symm
          · rfl
        rw [hmap]
        exact k.2.2 xs l fun x ix => im x (m x ix)
    obtain ⟨V, hV⟩ := Ultrafilter.exists_le B
    have hcoh : LateCoherent reg V := fun F t ht =>
      Filter.Eventually.mono
        (hV (Filter.mem_iInf_of_mem (F, ⟨t, ht⟩) (Filter.mem_principal_self _)))
        fun _ hg => hg.1
    have hall : ∀ xs l, LimitLate reg V xs l ↔ Fact xs l := fun xs l => by
      have hev : ∀ᶠ g in V.toFilter, (Fact xs l ↔ Fact (xs.map (low reg g)) l) :=
        Filter.Eventually.mono
          (hV (Filter.mem_iInf_of_mem (xs.toFinset, ⟨O, botI_lt_stageOneI reg⟩)
            (Filter.mem_principal_self _)))
          fun g hg => hg.2 xs l fun x ix => List.mem_toFinset.mpr ix
      exact ⟨fun hlim => let ⟨_, hiff, hfg⟩ := (hev.and hlim).exists; hiff.mpr hfg,
        fun hf => hev.mono fun _ hiff => hiff.mp hf⟩
    exact ⟨V, hcoh, fun xs l _ _ _ _ => hall xs l, fun ys y l _ _ _ _ _ _ _ => hall (ys ++ [y]) l⟩
  · rintro ⟨V, hcoh, hcore, hnoncore⟩
    refine (stageOneI_eq_leastCoreI_iff reg).mpr fun F => ?_
    by_contra! no
    obtain ⟨t0, t0S, H⟩ := changed_head reg c F
    have ex_rb (q : Ω) : ∃ r < S, q < S → ¬PosCoreI q → reachBound reg q ≤ r := by
      by_cases hq : q < S ∧ ¬PosCoreI q
      · exact ⟨reachBound reg q, bound_strictly_before_core reg hq.2 hq.1 c, fun _ _ => le_rfl⟩
      · exact ⟨O, botI_lt_stageOneI reg, fun h1 h2 => (hq ⟨h1, h2⟩).elim⟩
    choose rb rbS hrb using ex_rb
    let M := insert t0 (F.image rb)
    have ne : M.Nonempty := Finset.insert_nonempty _ _
    have top : M.max' ne < S := by
      refine (Finset.max'_lt_iff M ne).mpr fun x ix => ?_
      rcases Finset.mem_insert.mp ix with rfl | ix
      · exact t0S
      · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ix
        exact rbS q
    let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card + 1)
    have hrow_ev : ∀ r ∈ T,
        ∀ᶠ g in V.toFilter,
          (∃ p, r.1.head? = some p ∧ p < S ∧ PosCoreI p) ∨
          (∃ ys y p, r.1 = ys ++ [y] ∧ ys.head? = some p ∧ p < S ∧ ¬PosCoreI p ∧
            posNext (posNext p) = S ∧ (∀ x ∈ ys, x < posNext p) ∧ S ≤ y) →
          (Fact r.1 r.2 ↔ Fact (r.1.map (low reg g)) r.2) := by
      intro ⟨xs, l⟩ _
      by_cases hact : (∃ p, xs.head? = some p ∧ p < S ∧ PosCoreI p) ∨
          (∃ ys y p, xs = ys ++ [y] ∧ ys.head? = some p ∧ p < S ∧ ¬PosCoreI p ∧
            posNext (posNext p) = S ∧ (∀ x ∈ ys, x < posNext p) ∧ S ≤ y)
      · have hiff : LimitLate reg V xs l ↔ Fact xs l := by
          rcases hact with ⟨p, hd, pS, pc⟩ | ⟨ys, y, p, rfl, yhd, pS, npc, hpp, hys, yS⟩
          · exact hcore xs l p hd pS pc
          · exact hnoncore ys y l p yhd pS npc hpp hys yS
        by_cases hf : Fact xs l
        · exact (hiff.mpr hf).mono fun g hfg _ => iff_of_true hf hfg
        · have hnf : ∀ᶠ g in V.toFilter, ¬Fact (xs.map (low reg g)) l :=
            V.eventually_not.mpr fun hlim => hf (hiff.mp hlim)
          exact hnf.mono fun g hnfg _ => iff_of_false hf hnfg
      · exact Filter.Eventually.of_forall fun _ h => (hact h).elim
    have hall_ev := (eventually_all_finset T).mpr hrow_ev
    obtain ⟨g, hlate, hkeep⟩ := ((hcoh F (M.max' ne) top).and hall_ev).exists
    have hlate0 : Late reg F t0 g :=
      ⟨hlate.1, fun y iy jy => ⟨(M.le_max' _ (Finset.mem_insert_self _ _)).trans_lt (hlate.2 y iy jy).1,
        (hlate.2 y iy jy).2⟩⟩
    obtain ⟨mono, hch⟩ := H g hlate0
    obtain ⟨xs, l, mem, ch⟩ := changes reg no hlate0 mono
    obtain ⟨p, z, hp⟩ := hch xs l mem ch
    have memT : (xs, l) ∈ T := by
      have sel := sorted_test z.strict z.mem
      have hlen_le := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
      rw [Finset.length_sort] at hlen_le
      exact Finset.mem_product.mpr ⟨sel, Finset.mem_range.mpr
        (show l < F.card + 1 by have := z.len; omega)⟩
    by_cases pc : PosCoreI p
    · exact z.changed (hkeep (xs, l) memT (.inl ⟨p, z.head, z.below, pc⟩))
    · have hpp : posNext (posNext p) = S := hp.resolve_left pc
      have pF : p ∈ F := mem p (List.mem_of_head? z.head)
      have hrb_le : reachBound reg p ≤ M.max' ne :=
        (hrb p z.below pc).trans
          (M.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rb pF)))
      obtain ⟨ys, y, rfl, yhd, _, hys_pn, _, yS, _, _⟩ :=
        noncore_changed_single_high reg c pc hrb_le hlate z
      exact z.changed (hkeep (ys ++ [y], l) memT (.inr ⟨ys, y, p, rfl, yhd, z.below, pc, hpp, hys_pn, yS⟩))

/-- **Class I ultrafilter specialization (`stageJump reg = S`).**
In Class I, `S = K` holds iff there exists a coherent late-signed ultrafilter `V` whose limit
truth predicate agrees with `Fact` on all rows with positive-core head `p < S`. -/
theorem classI_eq_iff_exists_lateCoherent_agrees (j : stageJump reg = S) :
    S = K ↔ ∃ V : Ultrafilter (Ω → Ω), LateCoherent reg V ∧
      ∀ xs l p, xs.head? = some p → p < S → PosCoreI p →
        (LimitLate reg V xs l ↔ Fact xs l) := by
  have low2 := (stageJump_eq_stageOneI_iff reg).mp j
  have c : PosCoreI S :=
    (posCoreI_stageOneI_iff_forall_posNext_le reg).mpr fun z hz => (low2 z hz).le
  rw [eq_iff_exists_lateCoherent_agrees reg c]
  constructor
  · rintro ⟨V, hV, hc, _⟩; exact ⟨V, hV, hc⟩
  · rintro ⟨V, hV, hc⟩
    exact ⟨V, hV, hc, fun _ _ _ p _ pS _ hpp _ _ => (absurd hpp (low2 _ (low2 p pS)).ne)⟩

/-- Contrapositive: when `PosCoreI S` and `S < K`, EVERY coherent late-signed ultrafilter `V`
disagrees with `Fact` on some active-head row below `S`. -/
theorem lateCoherent_disagrees_of_gap (c : PosCoreI S) (n : S < K)
    {V : Ultrafilter (Ω → Ω)} (hV : LateCoherent reg V) :
    (∃ xs l p, xs.head? = some p ∧ p < S ∧ PosCoreI p ∧
      ¬(LimitLate reg V xs l ↔ Fact xs l)) ∨
    (∃ ys y l p, ys.head? = some p ∧ p < S ∧ ¬PosCoreI p ∧
      posNext (posNext p) = S ∧ (∀ x ∈ ys, x < posNext p) ∧ S ≤ y ∧
      ¬(LimitLate reg V (ys ++ [y]) l ↔ Fact (ys ++ [y]) l)) := by
  by_contra! h
  exact n.ne ((eq_iff_exists_lateCoherent_agrees reg c).mpr ⟨V, hV, h.1, h.2⟩)

/-! ## Section 4: Step-`b` localization in `LastObstruction` / `SplitRow` -/

/-- When the split boundary `c` is `stepUp reg b` (`b + 1`), every `SplitRow F b c xs l`
contains `b` itself (formalizing the `[hand]` remark in `closure-i-head/NOTE.md`). -/
theorem SplitRow.mem_b_of_eq_stepUp {F : Finset Ω} {b c : Ω} {xs : List Ω} {l : ℕ}
    (sr : SplitRow F b c xs l) (hc : c = stepUp reg b) : b ∈ xs := by
  obtain ⟨z, hz_mem, hbz, hzc⟩ := sr.low
  rw [hc] at hzc
  have hzb : z = b := by
    by_contra hne
    exact (cov_step reg b).2 (hbz.lt_of_ne (Ne.symm hne)) hzc
  exact hzb ▸ hz_mem

/-- Every `SplitRow F b c xs l` has a head `p < c`. -/
theorem SplitRow.head_lt_c {F : Finset Ω} {b c : Ω} {xs : List Ω} {l : ℕ}
    (sr : SplitRow F b c xs l) : ∃ p, xs.head? = some p ∧ p < c := by
  cases xs with
  | nil => exact absurd sr.len (by simp)
  | cons p ys =>
    obtain ⟨z, hz_mem, _, hzc⟩ := sr.low
    refine ⟨p, rfl, ?_⟩
    rcases List.mem_cons.mp hz_mem with rfl | hz_ys
    · exact hzc
    · exact ((List.pairwise_cons.mp sr.strict).1 z hz_ys).trans hzc

/-- Step-`b` localization in `LastObstruction`: in the `up = true` branch (`c = stepUp reg b`),
the witnessing `SplitRow` contains `b` itself; in the `up = false` branch, `b` is a limit
strictly above the last cut `a` and `xs` contains some `z ∈ [b, c)`. In both branches `xs` has
a head `p ∈ [a, c)`. -/
theorem lastObstruction_step_b_mem_or_limit (v : LastObstruction reg) :
    ∃ a b F c, ∃ up : Bool, ∃ xs l p,
      LastCut a S ∧ a ≤ b ∧ b < S ∧ Covers b S ∧ b ∈ F ∧ (∀ y ∈ F, a ≤ y) ∧
      b < c ∧ c < S ∧ SplitRow F b c xs l ∧ xs.head? = some p ∧ a ≤ p ∧ p < c ∧
      (if up then c = stepUp reg b ∧ b ∈ xs else a < b ∧ (∀ z, ¬z ⋖ b) ∧ ∃ z ∈ xs, b ≤ z ∧ z < c) := by
  obtain ⟨a, b, F, c, up, xs, l, s, ab, bS, cov, bF, lo, _, bc, cS, hup, sr, _, _⟩ := v
  obtain ⟨p, hd, pc⟩ := SplitRow.head_lt_c sr
  have ap : a ≤ p := lo p (sr.mem p (List.mem_of_head? hd))
  refine ⟨a, b, F, c, up, xs, l, p, s, ab, bS, cov, bF, lo, bc, cS, sr, hd, ap, pc, ?_⟩
  cases up
  · simp only [Bool.false_eq_true, ↓reduceIte] at hup ⊢
    exact ⟨hup.1, hup.2, sr.low⟩
  · simp only [↓reduceIte] at hup ⊢
    exact ⟨hup, SplitRow.mem_b_of_eq_stepUp reg sr hup⟩

#print axioms not_oscillates_of_cutLimit
#print axioms noncore_changed_single_high
#print axioms noncore_changed_posNext_two
#print axioms noncore_changed_cofinal_dichotomy
#print axioms posCore_lastCut_changed_row
#print axioms posCore_lastCut_eq_iff_kept
#print axioms lateCoherent_exists
#print axioms limitLate_agrees_low
#print axioms limitLate_agrees_high
#print axioms limitLate_agrees_noncore_low2
#print axioms limitLate_false_noncore_two_high
#print axioms eq_iff_exists_lateCoherent_agrees
#print axioms classI_eq_iff_exists_lateCoherent_agrees
#print axioms lateCoherent_disagrees_of_gap
#print axioms SplitRow.mem_b_of_eq_stepUp
#print axioms SplitRow.head_lt_c
#print axioms lastObstruction_step_b_mem_or_limit

end LogicUnity.CrossRepo.GeminiClosureILastCutHeads
