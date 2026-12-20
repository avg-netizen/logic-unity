import LogicUnity.CrossRepo.ImageCoreReachMaxAndMinimalScreen
import LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot
import R1Calculator.Correctness

/-!
# `G.card ≥ 3` Cardinality Barrier for `HighLoss`, `Stopped`-Component Constancy of `TerminalType` Above `wallMinScreen`, and `EscapeAt` `reachMax`/`posNext` Dichotomy

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side:
`S_I = C_I` / `D = C` / `Covers S_I S_I`), building directly on repo modules
`ImageCoreReachMaxAndMinimalScreen` and `ImageCoreStoppedComponentsAndJumpRoot`.

All results are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **`G.card ≥ 3` cardinality barrier for `Adds` and `HighLoss`, and unconditional `G.card ≤ 2` exact copies:**
   - `not_adds_of_card_le_two`, `copy_of_posCopy_of_card_le_two`, `not_highLoss_of_card_le_two`:
     no `Adds G f` or `HighLoss D F G` can occur when `G.card ≤ 2`.
   - `highLoss_card_ge_three` & `highLoss_exists_strict_triple`: every `HighLoss D F G` witness
     satisfies `3 ≤ G.card` and contains a strictly increasing triple in `G`.
   - `inClass_card_le_two_of_no_escape`: unconditionally in ZFC, for any `F ⊆ Iio D` with no
     escaping heads, any `G ⊆ Ici D` with `G.card ≤ 2`, and any `b < D`, there is a signed copy
     of `G` in `(b, D)` preserving `TerminalType F D` exactly.
   - `exists_exact_terminalType_above_of_no_escape` & `exists_posTerminal_above`: cofinal
     exact (resp. positive) `TerminalType F D` witnesses below `D`.
   - `not_highLoss_iff_card_ge_three`.

2. **Component hard-wall screen `wallMinScreen` and `Stopped`-component constancy of `TerminalType`:**
   - `wallMinScreen reg F := reachMax reg (reachRoot reg (minScreen reg F))` satisfies
     `minScreen reg F ≤ wallMinScreen reg F < D`, `Screen F (wallMinScreen reg F)`,
     `Screen (insert (wallMinScreen reg F) F) (wallMinScreen reg F)`,
     `wallMinScreen reg F ⋖ reachBound reg (reachRoot reg (minScreen reg F))`, and
     `Stopped (reachBound reg (reachRoot reg (minScreen reg F)))`.
   - `lt_reachRoot_above_stopped_reachMax`: for any `Stopped r < D` and `y ∈ (reachMax reg r, D)`,
     `reachMax reg r < reachBound reg r ≤ reachRoot reg y ≤ y`.
   - `terminalType_eq_reachRoot_of_screen_stopped_reachMax`, `terminalType_eq_reachRoot_above_wallMinScreen`,
     and `terminalType_eq_of_same_reachRoot_above_wallMinScreen`: above `wallMinScreen reg F`,
     `TerminalType F y = TerminalType F (reachRoot reg y)` is constant on every `Reach`-component.
   - `exists_stopped_posTerminal_component` & `exists_stopped_exact_terminalType_component`:
     cofinal `Stopped` components `[r, reachMax reg r]` below `D` on which every point realizes
     `TerminalType F D` positively (and exactly when `F` has no escaping heads).
   - `not_highLoss_wallMinScreen_iff_reachRoot_posTerminal` & `highLoss_wallMinScreen_iff_reachRoot`:
     exact `reachRoot`-reduced `HighLoss` characterization at `insert (wallMinScreen reg F) F`.

3. **Exact `EscapeAt` component localization and `reachMax`/`posNext` dichotomy:**
   - `escapeAt_xs_mem_Icc_reachMax` & `escapeAt_reply_mem_Icc_reachMax`: every witness entry `x ∈ xs`
     and every reply entry `z ∈ ys` lies in `[p, reachMax reg p]`.
   - `escapeAt_posNext_reachMax_dichotomy` & `escapeAt_stopped_head_posNext_reachMax_dichotomy`:
     exact split between `J ≤ reachMax reg p ∧ posNext (reachMax reg p) = D` and
     `reachMax reg p ⋖ J ∧ reachBound reg p = J ∧ posNext (reachMax reg p) < D` (forcing `Stopped J`
     when `Stopped p`).
   - `escapeAt_ge_jumpThreshold_reachMax` & `not_escapeAt_of_finite_Icc_reachMax`.

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`)** illustrating the distinction between
   an interior hard wall (`ω² + 1`) and its enclosing component hard wall (`ω² + 2`).
-/

namespace LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreSignedRestart
open ImageCoreEscapeBandAndSignedLimit ImageCoreHighLossCompression
open ImageCoreJumpThresholdAndReachCut ImageCoreReachMaxAndMinimalScreen
open ImageCoreStoppedComponentsAndJumpRoot

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t x y z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}

local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg

/-! ### 1. Exact `G.card ≥ 3` barrier for `Adds` and `HighLoss` -/

section CardThreeBarrier

/-- No list of length `≥ 3` of strictly increasing elements can lie in a `Finset` of cardinality `≤ 2`,
so `Adds G f` is unconditionally impossible whenever `G.card ≤ 2`. -/
theorem not_adds_of_card_le_two (hcard : G.card ≤ 2) : ¬ Adds G f := by
  classical
  rintro ⟨xs, l, hmem, hlen, hsh, _, _⟩
  have hnodup : xs.Nodup := hsh.1.imp ne_of_lt
  have hlpos : 0 < l := hsh.2.1
  have h3 : 3 ≤ xs.length := by omega
  have hsub : xs.toFinset ⊆ G := fun x hx => hmem x (List.mem_toFinset.mp hx)
  have hle : xs.length ≤ G.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  omega

/-- Every `PosCopy` on a finite set of cardinality `≤ 2` is automatically an exact signed `Copy`. -/
theorem copy_of_posCopy_of_card_le_two (hpc : PosCopy d G f) (hcard : G.card ≤ 2) :
    Copy d G f :=
  (no_add_iff hpc).mp (not_adds_of_card_le_two hcard)

include reg

/-- `HighLoss D F G` is unconditionally impossible whenever `G.card ≤ 2` (in particular for
empty, singleton, and two-point high sets `G`). -/
theorem not_highLoss_of_card_le_two (hcard : G.card ≤ 2) : ¬ HighLoss D F G := by
  intro hloss
  obtain ⟨f, hpc, hflt⟩ := leastPosCoreI_posCoreI reg (F ∪ G)
  exact not_adds_of_card_le_two hcard (hloss.2.2 f hpc hflt)

/-- Every `HighLoss D F G` witness has at least 3 high points (`3 ≤ G.card`). -/
theorem highLoss_card_ge_three (hloss : HighLoss D F G) : 3 ≤ G.card := by
  by_contra hlt
  exact not_highLoss_of_card_le_two reg (by omega) hloss

/-- Every `HighLoss D F G` witness contains a strictly increasing triple in `G`. -/
theorem highLoss_exists_strict_triple (hloss : HighLoss D F G) :
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, x < y ∧ y < z := by
  obtain ⟨xs, l, hmem, hlen, hsh, _⟩ := hloss.missing (leastPosCoreI_posCoreI reg)
  have hlpos : 0 < l := hsh.2.1
  have h3 : 3 ≤ xs.length := by omega
  have hpw := List.pairwise_iff_getElem.mp hsh.1
  refine ⟨xs[0]'(by omega), hmem _ (List.getElem_mem _),
    xs[1]'(by omega), hmem _ (List.getElem_mem _),
    xs[2]'(by omega), hmem _ (List.getElem_mem _),
    hpw 0 1 (by omega) (by omega) (by omega),
    hpw 1 2 (by omega) (by omega) (by omega)⟩

/-- **Unconditional exact `G.card ≤ 2` signed copy with exact `TerminalType F D`:**
in ZFC alone (without `CofinalSignedCopy` or `¬ HighLoss`), whenever `F ⊆ Iio D` has no
escaping heads, every `G ⊆ Ici D` with `G.card ≤ 2` has a signed copy in `(b, D)` for every
`b < D` realizing `TerminalType F D` exactly at every point of `G`. -/
theorem inClass_card_le_two_of_no_escape (hF : ∀ x ∈ F, x < D) (hG : ∀ y ∈ G, D ≤ y)
    (hnoEsc : ∀ x ∈ F, ¬ EscapeAt D x) (hcard : G.card ≤ 2) (hbD : b < D) :
    ∃ g, Copy (botI reg) G g ∧
      ∀ y ∈ G, b < g y ∧ g y < D ∧ TerminalType F (g y) = TerminalType F D := by
  obtain ⟨r, _, _, hstep⟩ := inClass_pointwise_of_not_highLoss reg hF hG hnoEsc hbD
  exact hstep (not_highLoss_of_card_le_two reg hcard)

/-- Unconditionally in ZFC, for any `F ⊆ Iio D` with no escaping heads and any `b < D`,
there exists `y ∈ (b, D)` with exact `TerminalType F y = TerminalType F D`. -/
theorem exists_exact_terminalType_above_of_no_escape (hF : ∀ x ∈ F, x < D)
    (hnoEsc : ∀ x ∈ F, ¬ EscapeAt D x) (hbD : b < D) :
    ∃ y < D, b < y ∧ TerminalType F y = TerminalType F D := by
  have hG : ∀ y ∈ ({D} : Finset Ω), D ≤ y := fun y hy => by
    rw [Finset.mem_singleton.mp hy]
  have hcard : ({D} : Finset Ω).card ≤ 2 := by simp
  obtain ⟨g, _, hg⟩ := inClass_card_le_two_of_no_escape reg hF hG hnoEsc hcard hbD
  obtain ⟨hb, hlt, heq⟩ := hg D (Finset.mem_singleton_self D)
  exact ⟨g D, hlt, hb, heq⟩

/-- Unconditionally in ZFC (even when `F` contains escaping heads), for any `F ⊆ Iio D` and
`b < D`, there exists `y ∈ (b, D)` preserving `TerminalType F D` forward. -/
theorem exists_posTerminal_above (hF : ∀ x ∈ F, x < D) (hbD : b < D) :
    ∃ y < D, b < y ∧ ∀ xs l, TerminalType F D xs l → TerminalType F y xs l := by
  classical
  have hL : ∀ x ∈ insert b F, x < D := fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ hbD) (hF x)
  have hG : ∀ y ∈ ({D} : Finset Ω), D ≤ y := fun y hy => by
    rw [Finset.mem_singleton.mp hy]
  have hcard : ({D} : Finset Ω).card ≤ 2 := by simp
  obtain ⟨g, _, hg⟩ := posTerminal_copy_of_not_highLoss reg hL hG
    (not_highLoss_of_card_le_two reg hcard)
  obtain ⟨hgt, hlt, hT⟩ := hg D (Finset.mem_singleton_self D)
  refine ⟨g D, hlt, hgt b (Finset.mem_insert_self b F), fun xs l hTD => ?_⟩
  have hTD' : TerminalType (insert b F) D xs l :=
    ⟨fun x hx => Finset.mem_insert_of_mem (hTD.1 x hx), hTD.2⟩
  exact ⟨hTD.1, (hT xs l hTD').2⟩

/-- Ruling out `HighLoss D F G` for all `(F, G)` is equivalent to ruling it out for `3 ≤ G.card`. -/
theorem not_highLoss_iff_card_ge_three :
    (∀ F G : Finset Ω, ¬ HighLoss D F G) ↔
      (∀ F G : Finset Ω, 3 ≤ G.card → ¬ HighLoss D F G) := by
  constructor
  · intro h F G _; exact h F G
  · intro h F G hloss
    exact h F G (highLoss_card_ge_three reg hloss) hloss

end CardThreeBarrier

/-! ### 2. Component hard-wall screen `wallMinScreen` and `Stopped`-component constancy of `TerminalType` -/

section StoppedComponentTerminal

include reg

/-- If `r < D` is `Stopped`, then every `y > reachMax reg r` satisfies
`reachMax reg r < reachBound reg r ≤ reachRoot reg y ≤ y`. -/
theorem lt_reachRoot_above_stopped_reachMax (hrD : r < D) (hs : Stopped r)
    (hy1 : reachMax reg r < y) :
    reachMax reg r < reachBound reg r ∧ reachBound reg r ≤ reachRoot reg y ∧
      reachRoot reg y ≤ y := by
  have hcov : reachMax reg r ⋖ reachBound reg r := reachMax_covBy_reachBound reg hrD
  have hby : reachBound reg r ≤ y := le_of_not_gt fun hlt => hcov.2 hy1 hlt
  have hsB : Stopped (reachBound reg r) := stopped_reachBound_of_stopped reg hrD hs
  have hBroot : reachBound reg r ≤ reachRoot reg y := by
    by_contra hlt
    have hlt' : reachRoot reg y < reachBound reg r := not_le.mp hlt
    exact hsB (reachRoot reg y) hlt' ((reach_reachRoot reg y).trim hlt'.le hby)
  exact ⟨hcov.lt, hBroot, reachRoot_le reg y⟩

/-- Above a `Screen F (reachMax reg r)` where `Stopped r < D`, `TerminalType F y` depends ONLY on
`reachRoot reg y`: `TerminalType F y = TerminalType F (reachRoot reg y)` for every
`y > reachMax reg r`. -/
theorem terminalType_eq_reachRoot_of_screen_stopped_reachMax (hrD : r < D) (hs : Stopped r)
    (hscr : Screen F (reachMax reg r)) (hy1 : reachMax reg r < y) :
    TerminalType F y = TerminalType F (reachRoot reg y) := by
  have ⟨h1, h2, _⟩ := lt_reachRoot_above_stopped_reachMax reg hrD hs hy1
  exact hscr.interval (h1.trans_le h2) (reach_reachRoot reg y)

/-- The canonical component hard-wall screen of `F`: the greatest reachable point of the
`Reach`-root of `minScreen reg F`. Unlike `minScreen reg F` (which can be an interior hard wall
such as `ω² + 1`), `wallMinScreen reg F` is always a full `Stopped`-component hard wall whose
immediate successor is `Stopped`. -/
noncomputable def wallMinScreen (F : Finset Ω) : Ω :=
  reachMax reg (reachRoot reg (minScreen reg F))

theorem minScreen_le_wallMinScreen (hF : ∀ x ∈ F, x < D) :
    minScreen reg F ≤ wallMinScreen reg F := by
  have hmD : minScreen reg F < D := minScreen_lt_D reg hF
  exact reach_le_reachMax reg (reachRoot_lt_D reg hmD) (reach_reachRoot reg (minScreen reg F))

theorem wallMinScreen_lt_D (hF : ∀ x ∈ F, x < D) :
    wallMinScreen reg F < D :=
  reachMax_lt_D reg (reachRoot_lt_D reg (minScreen_lt_D reg hF))

theorem screen_wallMinScreen (hF : ∀ x ∈ F, x < D) :
    Screen F (wallMinScreen reg F) := by
  intro p hp
  have ⟨h1, h2⟩ := screen_minScreen reg hF p hp
  have hle := minScreen_le_wallMinScreen reg hF
  exact ⟨h1.trans hle, fun c hc => h2 c (hle.trans_lt hc)⟩

theorem reachMax_wallMinScreen (hF : ∀ x ∈ F, x < D) :
    reachMax reg (wallMinScreen reg F) = wallMinScreen reg F :=
  reachMax_idempotent reg (reachRoot_lt_D reg (minScreen_lt_D reg hF))

theorem screen_insert_wallMinScreen (hF : ∀ x ∈ F, x < D) :
    Screen (insert (wallMinScreen reg F) F) (wallMinScreen reg F) := by
  have hF' : ∀ x ∈ insert (wallMinScreen reg F) F, x < D := fun x hx =>
    (Finset.mem_insert.mp hx).elim (fun h => h ▸ wallMinScreen_lt_D reg hF) (hF x)
  rw [screen_iff_forall_reachMax_le reg hF']
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxF
  · exact (reachMax_wallMinScreen reg hF).le
  · exact ((screen_iff_forall_reachMax_le reg hF).mp (screen_wallMinScreen reg hF)) x hxF

theorem wallMinScreen_covBy_stopped (hF : ∀ x ∈ F, x < D) :
    let r := reachRoot reg (minScreen reg F)
    wallMinScreen reg F ⋖ reachBound reg r ∧ Stopped (reachBound reg r) := by
  have hrD : reachRoot reg (minScreen reg F) < D := reachRoot_lt_D reg (minScreen_lt_D reg hF)
  exact ⟨reachMax_covBy_reachBound reg hrD,
    stopped_reachBound_of_stopped reg hrD (stopped_reachRoot reg (minScreen reg F))⟩

/-- **`Stopped`-component constancy of `TerminalType` above `wallMinScreen reg F`:**
for every `F ⊆ Iio D` and every `y > wallMinScreen reg F`,
`TerminalType F y = TerminalType F (reachRoot reg y)`. -/
theorem terminalType_eq_reachRoot_above_wallMinScreen (hF : ∀ x ∈ F, x < D)
    (hy1 : wallMinScreen reg F < y) :
    TerminalType F y = TerminalType F (reachRoot reg y) :=
  terminalType_eq_reachRoot_of_screen_stopped_reachMax reg
    (reachRoot_lt_D reg (minScreen_lt_D reg hF))
    (stopped_reachRoot reg (minScreen reg F))
    (screen_wallMinScreen reg hF) hy1

/-- Above `wallMinScreen reg F`, `TerminalType (insert (wallMinScreen reg F) F) y` is also
constant on every `Reach`-component and equals its value at `reachRoot reg y`. -/
theorem terminalType_insert_wallMinScreen_eq_reachRoot (hF : ∀ x ∈ F, x < D)
    (hy1 : wallMinScreen reg F < y) :
    TerminalType (insert (wallMinScreen reg F) F) y =
      TerminalType (insert (wallMinScreen reg F) F) (reachRoot reg y) :=
  terminalType_eq_reachRoot_of_screen_stopped_reachMax reg
    (reachRoot_lt_D reg (minScreen_lt_D reg hF))
    (stopped_reachRoot reg (minScreen reg F))
    (screen_insert_wallMinScreen reg hF) hy1

/-- Two points `y₁, y₂ > wallMinScreen reg F` in the same `Reach`-component have identical
`TerminalType F`. -/
theorem terminalType_eq_of_same_reachRoot_above_wallMinScreen (hF : ∀ x ∈ F, x < D)
    (hy₁1 : wallMinScreen reg F < y₁) (hy₂1 : wallMinScreen reg F < y₂)
    (hroot : reachRoot reg y₁ = reachRoot reg y₂) :
    TerminalType F y₁ = TerminalType F y₂ := by
  rw [terminalType_eq_reachRoot_above_wallMinScreen reg hF hy₁1,
    terminalType_eq_reachRoot_above_wallMinScreen reg hF hy₂1, hroot]

/-- Unconditionally in ZFC, for any `F ⊆ Iio D` and `b < D`, there exists a `Stopped` point
`r ∈ (b, D)` such that EVERY point `z ∈ [r, reachMax reg r]` realizes `TerminalType F D` forward. -/
theorem exists_stopped_posTerminal_component (hF : ∀ x ∈ F, x < D) (hbD : b < D) :
    ∃ r < D, b < r ∧ Stopped r ∧
      ∀ z, r ≤ z → z ≤ reachMax reg r →
        ∀ xs l, TerminalType F D xs l → TerminalType F z xs l := by
  let w := wallMinScreen reg F
  have hwD : w < D := wallMinScreen_lt_D reg hF
  have hb'D : max b w < D := max_lt hbD hwD
  let s := reachBound reg (reachRoot reg (max b w))
  have hsD : s < D := reachBound_lt_D reg (reachRoot_lt_D reg hb'D)
  have hs_stop : Stopped s :=
    stopped_reachBound_of_stopped reg (reachRoot_lt_D reg hb'D) (stopped_reachRoot reg (max b w))
  have hmax_lt_s : max b w < s := lt_reachBound_reachRoot reg hb'D
  obtain ⟨y, hyD, hsy, hT⟩ := exists_posTerminal_above reg hF hsD
  let r := reachRoot reg y
  have hrD : r < D := reachRoot_lt_D reg hyD
  have hr_stop : Stopped r := stopped_reachRoot reg y
  have hsr : s ≤ r := by
    by_contra hlt
    have hlt' : r < s := not_le.mp hlt
    exact hs_stop r hlt' ((reach_reachRoot reg y).trim hlt'.le hsy.le)
  have hbr : b < r := ((le_max_left b w).trans_lt hmax_lt_s).trans_le hsr
  have hwr : w < r := ((le_max_right b w).trans_lt hmax_lt_s).trans_le hsr
  have hwy : w < y := hwr.trans_le (reachRoot_le reg y)
  have hTr : TerminalType F r = TerminalType F y :=
    (terminalType_eq_reachRoot_above_wallMinScreen reg hF hwy).symm
  refine ⟨r, hrD, hbr, hr_stop, fun z hrz hzH xs l hTD => ?_⟩
  have hreach : Reach r z := (reach_iff_mem_Icc_reachMax reg hrD).mpr ⟨hrz, hzH⟩
  have hTz : TerminalType F z = TerminalType F r :=
    (screen_wallMinScreen reg hF).interval hwr hreach
  rw [hTz, hTr]
  exact hT xs l hTD

/-- Unconditionally in ZFC, if `F ⊆ Iio D` has no escaping heads, then for every `b < D` there
exists a `Stopped` point `r ∈ (b, D)` such that EVERY point `z ∈ [r, reachMax reg r]` has EXACT
`TerminalType F z = TerminalType F D`. -/
theorem exists_stopped_exact_terminalType_component (hF : ∀ x ∈ F, x < D)
    (hnoEsc : ∀ x ∈ F, ¬ EscapeAt D x) (hbD : b < D) :
    ∃ r < D, b < r ∧ Stopped r ∧
      ∀ z, r ≤ z → z ≤ reachMax reg r → TerminalType F z = TerminalType F D := by
  let w := wallMinScreen reg F
  have hwD : w < D := wallMinScreen_lt_D reg hF
  have hb'D : max b w < D := max_lt hbD hwD
  let s := reachBound reg (reachRoot reg (max b w))
  have hsD : s < D := reachBound_lt_D reg (reachRoot_lt_D reg hb'D)
  have hs_stop : Stopped s :=
    stopped_reachBound_of_stopped reg (reachRoot_lt_D reg hb'D) (stopped_reachRoot reg (max b w))
  have hmax_lt_s : max b w < s := lt_reachBound_reachRoot reg hb'D
  obtain ⟨y, hyD, hsy, hTeq⟩ := exists_exact_terminalType_above_of_no_escape reg hF hnoEsc hsD
  let r := reachRoot reg y
  have hrD : r < D := reachRoot_lt_D reg hyD
  have hr_stop : Stopped r := stopped_reachRoot reg y
  have hsr : s ≤ r := by
    by_contra hlt
    have hlt' : r < s := not_le.mp hlt
    exact hs_stop r hlt' ((reach_reachRoot reg y).trim hlt'.le hsy.le)
  have hbr : b < r := ((le_max_left b w).trans_lt hmax_lt_s).trans_le hsr
  have hwr : w < r := ((le_max_right b w).trans_lt hmax_lt_s).trans_le hsr
  have hwy : w < y := hwr.trans_le (reachRoot_le reg y)
  have hTr : TerminalType F r = TerminalType F y :=
    (terminalType_eq_reachRoot_above_wallMinScreen reg hF hwy).symm
  refine ⟨r, hrD, hbr, hr_stop, fun z hrz hzH => ?_⟩
  have hreach : Reach r z := (reach_iff_mem_Icc_reachMax reg hrD).mpr ⟨hrz, hzH⟩
  have hTz : TerminalType F z = TerminalType F r :=
    (screen_wallMinScreen reg hF).interval hwr hreach
  rw [hTz, hTr, hTeq]

/-- **Exact `reachRoot`-reduced `HighLoss` criterion at `insert (wallMinScreen reg F) F`:**
for any `F ⊆ Iio D` and `G ⊆ Ici D`, letting `w := wallMinScreen reg F`,
`¬ HighLoss D (insert w F) G` holds iff `G` has a signed copy `g` in `(w, D)` whose
`Reach`-roots `reachRoot reg (g y)` preserve `TerminalType (insert w F) D` forward. -/
theorem not_highLoss_wallMinScreen_iff_reachRoot_posTerminal (hF : ∀ x ∈ F, x < D)
    (hG : ∀ y ∈ G, D ≤ y) :
    let w := wallMinScreen reg F
    ¬ HighLoss D (insert w F) G ↔
      ∃ g, Copy (botI reg) G g ∧
        ∀ y ∈ G, w < g y ∧ g y < D ∧
          ∀ xs l, TerminalType (insert w F) D xs l →
            TerminalType (insert w F) (reachRoot reg (g y)) xs l := by
  intro w
  rw [not_highLoss_iff_posTerminal_copy_screen reg (screen_insert_wallMinScreen reg hF)
    (wallMinScreen_lt_D reg hF) (Finset.mem_insert_self w F) hG]
  constructor
  · rintro ⟨g, hcopy, hg⟩
    refine ⟨g, hcopy, fun y hy => ?_⟩
    obtain ⟨hwg, hgD, hT⟩ := hg y hy
    refine ⟨hwg, hgD, fun xs l hTD => ?_⟩
    rw [← terminalType_insert_wallMinScreen_eq_reachRoot reg hF hwg]
    exact hT xs l hTD
  · rintro ⟨g, hcopy, hg⟩
    refine ⟨g, hcopy, fun y hy => ?_⟩
    obtain ⟨hwg, hgD, hT⟩ := hg y hy
    refine ⟨hwg, hgD, fun xs l hTD => ?_⟩
    rw [terminalType_insert_wallMinScreen_eq_reachRoot reg hF hwg]
    exact hT xs l hTD

/-- Contrapositive `reachRoot`-reduced characterization of `HighLoss D (insert (wallMinScreen reg F) F) G`. -/
theorem highLoss_wallMinScreen_iff_reachRoot (hF : ∀ x ∈ F, x < D) (hG : ∀ y ∈ G, D ≤ y) :
    let w := wallMinScreen reg F
    HighLoss D (insert w F) G ↔
      ∀ g, Copy (botI reg) G g → (∀ y ∈ G, w < g y ∧ g y < D) →
        ∃ y ∈ G, ∃ xs l, TerminalType (insert w F) D xs l ∧
          ¬ TerminalType (insert w F) (reachRoot reg (g y)) xs l := by
  intro w
  have hiff := not_highLoss_wallMinScreen_iff_reachRoot_posTerminal reg hF hG
  dsimp only at hiff
  rw [← not_iff_not, hiff]
  push Not
  constructor
  · rintro ⟨g, hcopy, hg⟩
    exact ⟨g, hcopy, fun y hy => ⟨(hg y hy).1, (hg y hy).2.1⟩, fun y hy => (hg y hy).2.2⟩
  · rintro ⟨g, hcopy, hgb, hT⟩
    exact ⟨g, hcopy, fun y hy => ⟨(hgb y hy).1, (hgb y hy).2, hT y hy⟩⟩

end StoppedComponentTerminal

/-! ### 3. Exact `EscapeAt` component localization and `reachMax`/`posNext` dichotomy -/

section EscapeReachMaxDichotomy

include reg

/-- Every entry `x ∈ xs` of a recurring suitable prefix starting at `p < D` lies in
`[p, reachMax reg p]`. -/
theorem escapeAt_xs_mem_Icc_reachMax (hp : p < D) (hhead : xs.head? = some p)
    (hrec : Recurs D xs l) (hsuit : Suitable (xs ++ [D]) l) :
    ∀ x ∈ xs, p ≤ x ∧ x ≤ reachMax reg p := by
  intro x hx
  obtain ⟨y, _, _, hfact⟩ := hrec.above hp
  obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp hhead
  have hlen : l + 1 < ((p :: w) ++ [y]).length := by
    have h1 := hsuit.1
    have h2 := hsuit.2
    simp only [List.length_append, List.length_singleton] at h1 ⊢
    omega
  have hr : Reach p x := reach_member hfact hlen (by rw [List.dropLast_concat]; exact hx)
  exact (reach_iff_mem_Icc_reachMax reg hp).mp hr

/-- Every reply entry `z ∈ ys` to any suitable request starting at `p < D` lies in
`[p, reachMax reg p]`. -/
theorem escapeAt_reply_mem_Icc_reachMax (hp : p < D) (hhead : xs.head? = some p)
    (hsuit : Suitable (xs ++ [D]) l) (hrep : Reply y xs l us ys) :
    ∀ z ∈ ys, p ≤ z ∧ z ≤ reachMax reg p := fun _ hz =>
  (reach_iff_mem_Icc_reachMax reg hp).mp (reply_reach hhead hsuit hrep hz)

/-- **Exact `reachMax`/`posNext` dichotomy for escaping heads:**
every escaping head `p < D` satisfies either:
1. `J ≤ reachMax reg p ∧ posNext (reachMax reg p) = D`, or
2. `reachMax reg p ⋖ J ∧ reachBound reg p = J ∧ posNext (reachMax reg p) < D`. -/
theorem escapeAt_posNext_reachMax_dichotomy (hp : p < D) (hesc : EscapeAt D p) :
    (J ≤ reachMax reg p ∧ posNext (reachMax reg p) = D) ∨
      (reachMax reg p ⋖ J ∧ reachBound reg p = J ∧ posNext (reachMax reg p) < D) := by
  have hJle : J ≤ reachBound reg p := (escapeAt_reachBound_ge_jumpThreshold reg hp hesc).1
  have hcov : reachMax reg p ⋖ reachBound reg p := reachMax_covBy_reachBound reg hp
  rcases le_or_gt J (reachMax reg p) with hle | hlt
  · exact .inl ⟨hle, posNext_eq_D_of_jumpThreshold_le reg hle (reachMax_lt_D reg hp).le⟩
  · have hBeq : reachBound reg p = J := by
      refine le_antisymm ?_ hJle
      by_contra hgt
      exact hcov.2 hlt (not_le.mp hgt)
    exact .inr ⟨hBeq ▸ hcov, hBeq, posNext_lt_D_of_lt_jumpThreshold reg hlt⟩

/-- If an escaping head `p < D` is `Stopped`, then the second branch of
`escapeAt_posNext_reachMax_dichotomy` additionally forces `Stopped J`. -/
theorem escapeAt_stopped_head_posNext_reachMax_dichotomy (hp : p < D) (hsp : Stopped p)
    (hesc : EscapeAt D p) :
    (J ≤ reachMax reg p ∧ posNext (reachMax reg p) = D) ∨
      (Stopped J ∧ reachMax reg p ⋖ J ∧ reachBound reg p = J ∧ posNext (reachMax reg p) < D) := by
  rcases escapeAt_posNext_reachMax_dichotomy reg hp hesc with h1 | ⟨hcov, hBeq, hlt⟩
  · exact .inl h1
  · exact .inr ⟨hBeq ▸ stopped_reachBound_of_stopped reg hp hsp, hcov, hBeq, hlt⟩

/-- Every escaping head `p ∈ [J, D)` satisfies `J ≤ p < reachMax reg p < D` and
`posNext (reachMax reg p) = D`. -/
theorem escapeAt_ge_jumpThreshold_reachMax (hJp : J ≤ p) (hpD : p < D) (hesc : EscapeAt D p) :
    J ≤ p ∧ p < reachMax reg p ∧ reachMax reg p < D ∧ posNext (reachMax reg p) = D := by
  have hlt : p < reachMax reg p := lt_reachMax_of_escapeAt reg hpD hesc
  have hJmax : J ≤ reachMax reg p := hJp.trans hlt.le
  exact ⟨hJp, hlt, reachMax_lt_D reg hpD,
    posNext_eq_D_of_jumpThreshold_le reg hJmax (reachMax_lt_D reg hpD).le⟩

/-- Any `p < D` whose reachable interval `[p, reachMax reg p]` is finite is non-escaping and
closed (`¬ EscapeAt D p ∧ ClosedHead D p`). -/
theorem not_escapeAt_of_finite_Icc_reachMax (hp : p < D)
    (hfin : (Set.Icc p (reachMax reg p)).Finite) :
    ¬ EscapeAt D p ∧ ClosedHead D p := by
  have hne : ¬ EscapeAt D p := fun hesc => escapeAt_Icc_reachMax_infinite reg hp hesc hfin
  exact ⟨hne, not_not.mp ((escape_iff (leastPosCoreI_posCoreI reg) hp).not.mp hne)⟩

end EscapeReachMaxDichotomy

/-! ### 4. `R1Calculator` `< ε₀` kernel verification (`by decide`) -/

section R1CalcChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oThree : ONote := ONote.oadd oZero 3 oZero
private def oOmegaSq : ONote := ONote.oadd oTwo 1 oZero
private def oOmegaSqPlusOne : ONote := ONote.oadd oTwo 1 oOne
private def oOmegaSqPlusTwo : ONote := ONote.oadd oTwo 1 oTwo
private def oOmegaSqPlusThree : ONote := ONote.oadd oTwo 1 oThree

/-- Concrete pure-`R₁` `< ε₀` check via `R1Calculator` (`by decide`) illustrating why
`wallMinScreen` (`reachMax (reachRoot (minScreen F))`) is strictly needed over `minScreen`:
at `b = ω² + 1`, `endpoint (ω² + 1) = ω² + 1` (interior hard wall), yet `ω²` reaches past
`ω² + 1` to `endpoint ω² = ω² + 2`, whereas `ω² + 2` is the full component hard wall and
`ω² + 3` is `Stopped` (`¬ (ω² ≤₁ ω² + 3)`). -/
theorem r1calc_interior_vs_component_wall :
    endpoint oOmegaSqPlusOne = oOmegaSqPlusOne ∧
    endpoint oOmegaSq = oOmegaSqPlusTwo ∧
    endpoint oOmegaSqPlusTwo = oOmegaSqPlusTwo ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨oOmegaSq, by decide⟩ ⟨oOmegaSqPlusThree, by decide⟩ = false ∧
    endpoint oOmegaSqPlusThree = oOmegaSqPlusThree := by
  decide

end R1CalcChecks

end LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier

#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.not_adds_of_card_le_two
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.copy_of_posCopy_of_card_le_two
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.not_highLoss_of_card_le_two
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.highLoss_card_ge_three
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.highLoss_exists_strict_triple
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.inClass_card_le_two_of_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.exists_exact_terminalType_above_of_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.exists_posTerminal_above
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.not_highLoss_iff_card_ge_three
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.lt_reachRoot_above_stopped_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.terminalType_eq_reachRoot_of_screen_stopped_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.minScreen_le_wallMinScreen
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.wallMinScreen_lt_D
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.screen_wallMinScreen
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.reachMax_wallMinScreen
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.screen_insert_wallMinScreen
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.wallMinScreen_covBy_stopped
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.terminalType_eq_reachRoot_above_wallMinScreen
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.terminalType_insert_wallMinScreen_eq_reachRoot
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.terminalType_eq_of_same_reachRoot_above_wallMinScreen
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.exists_stopped_posTerminal_component
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.exists_stopped_exact_terminalType_component
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.not_highLoss_wallMinScreen_iff_reachRoot_posTerminal
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.highLoss_wallMinScreen_iff_reachRoot
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.escapeAt_xs_mem_Icc_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.escapeAt_reply_mem_Icc_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.escapeAt_posNext_reachMax_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.escapeAt_stopped_head_posNext_reachMax_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.escapeAt_ge_jumpThreshold_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.not_escapeAt_of_finite_Icc_reachMax
#print axioms LogicUnity.CrossRepo.ImageCoreStoppedTerminalAndCardThreeBarrier.r1calc_interior_vs_component_wall
