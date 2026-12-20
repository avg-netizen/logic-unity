import LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition
import LogicUnity.CrossRepo.ImageCoreCofinalLiftRoomLoss

/-!
# Stopped-component `Cut`-slicing of signed supports and `TerminalType`-preserving `CutWindow`/`FirstPivot` lift

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`, `I`-side: `ImageCore`,
`D = C` / `S_I = C_I`) on top of `ImageCoreSignedSupportDecomposition`,
`ImageCoreStoppedComponentsAndJumpRoot`, `ImageCoreReachMaxAndMinimalScreen`, and
`ImageCoreCofinalLiftRoomLoss`.

All results are unconditional in ZFC (holding in every `Reg Ω` well-order, with no normal
measure or large-cardinal hypothesis).

## Main results

1. **`Cut`-slicing and stopped-component decomposition of signed supports:**
   - Every `Cut c` fails to split any `Holes D xs l`, `RecurringFailure D xs l`, or
     `Varies D xs l` row (`cut_holes_side`, `cut_recurringFailure_side`, `cut_varies_side`),
     and therefore splits `VaryingSupport D F`, `SelfPositiveSupport D H`, and
     `SelfNegativeSupport D N` into `< c` and `≥ c` sub-supports.
   - Slicing to a single `Stopped` component `compSlice reg S r := S.filter (fun y => reachRoot reg y = r)`
     preserves `VaryingSupport D`, `SelfPositiveSupport D`, and `SelfNegativeSupport D`.
   - **Unconditional pointwise `reachRoot`-reach lower bounds:**
     - For every `VaryingSupport D F` below `D` and every `x ∈ F`, `J ≤ E (R x)`, and
       `2 * (F.image R).card ≤ F.card` (so `F.card < 4` confines `F` to one `Stopped` component).
     - For every `SelfPositiveSupport D H` below `D` and every `x ∈ H`,
       `stepUp reg (crest reg J) ≤ E (R x)`, and `2 * (H.image R).card ≤ H.card`
       (so `H.card < 4` confines `H` to one `Stopped` component).
     - For every `SelfNegativeSupport D N` below `D`, every `r ∈ N.image R` has
       `4 ≤ (compSlice reg N r).card` and an escaping minimum in `compSlice reg N r`,
       summing to `4 * (N.image R).card ≤ N.card` (so `N.card < 8` confines `N` to one
       `Stopped` component).
     - For every `VaryingSupport D F` below `D`, any `x ∈ F` with
       `E (R x) < stepUp reg (crest reg J)` forces `compSlice reg F (R x)` to be a nonempty
       `SelfNegativeSupport D` of cardinality `≥ 4` with an escaping minimum in the same
       component; hence under `∀ a ∈ F, ¬ EscapeAt D a`, every `x ∈ F` satisfies
       `stepUp reg (crest reg J) ≤ E (R x)`.

2. **`TerminalType`-preserving `CutWindow`/`FirstPivot` lift and signed `DifferentProfiles` obstructions:**
   - `cutWindow_terminalType_eq` and `through_first_pivot_with_terminalType`: upgrade
     `ImageCoreCofinalLift.through_first_pivot` to preserve `TerminalType F` on every
     `H ⊆ [D, run reg p 2)` (in particular `H ⊆ [D, stepUp reg p]`).
   - `signed_gap_profiles_of_terminalType` & `signed_gap_room_cuts_of_no_escape` (plus
     `_of_proper_limit` and `_of_triple_crest_gt`): upgrade `Gap.profiles` and `Gap.room_cuts`
     to signed `TerminalType F` obstructions; under `∀ z ∈ F, ¬ EscapeAt D z`, `first_room`
     automatically produces cofinal `Cut` witnesses `x < D` with `Tests F D x`,
     `TerminalType F x = TerminalType F D`, `FirstPivot x G q`, `ExactEnd reg (R x) q`,
     and `DifferentProfiles D x` (and `Contact x` when `¬ Contact D`).
   - `highLoss_profiles_of_terminalType` & `highLoss_room_cuts_of_no_escape`: direct
     application to `HighLoss D F H` via `minScreen reg F` and `not_escapeAt_minScreen`.
-/

namespace LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreHighLossCompression ImageCoreCofinalLift
open ImageCoreSupportReduction ImageCoreEscapeDichotomy
open ImageCoreSignedSupportDecomposition

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H N S : Finset Ω} {f g h k : Ω → Ω}

/-! ## 1. `Cut`-slicing and stopped-component decomposition of signed supports -/

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg
local notation "C" => leastCoreI reg
local notation "O" => botI reg

theorem cut_holes_side (hc : Cut c) (hv : Holes D xs l) :
    (∀ y ∈ xs, y < c) ∨ (∀ y ∈ xs, c ≤ y) := by
  by_cases hex : ∃ z ∈ xs, z < c
  · left
    obtain ⟨z, hz, hzc⟩ := hex
    have hdl := hc hv.1 (hv.long reg) ⟨z, List.mem_append_left _ hz, hzc⟩
    intro y hy
    have hy' : y ∈ (xs ++ [D]).dropLast := by simpa using hy
    exact hdl y hy'
  · right
    push Not at hex
    exact hex

theorem cut_recurringFailure_side (hc : Cut c) (rf : RecurringFailure D xs l) :
    (∀ y ∈ xs, y < c) ∨ (∀ y ∈ xs, c ≤ y) := by
  by_cases hex : ∃ z ∈ xs, z < c
  · left
    obtain ⟨z, hz, hzc⟩ := hex
    obtain ⟨w, _, hfact⟩ := rf.1.first
    have hsuit := rf.suitable
    have hlen : l + 2 ≤ (xs ++ [w]).length := by
      have h1 : xs.length = 2 * l := by simpa using hsuit.1
      have h2 : 2 ≤ l := hsuit.2
      simp
      omega
    have hdl := hc hfact hlen ⟨z, List.mem_append_left _ hz, hzc⟩
    intro y hy
    have hy' : y ∈ (xs ++ [w]).dropLast := by simpa using hy
    exact hdl y hy'
  · right
    push Not at hex
    exact hex

theorem cut_varies_side (hc : Cut c) (hv : Varies D xs l) :
    (∀ y ∈ xs, y < c) ∨ (∀ y ∈ xs, c ≤ y) := by
  rcases hv with h | rf
  · exact cut_holes_side reg hc h
  · exact cut_recurringFailure_side reg hc rf

theorem cut_split_varyingSupport (hc : Cut c) (h : VaryingSupport D F) :
    VaryingSupport D (F.filter (· < c)) ∧ VaryingSupport D (F.filter (c ≤ ·)) := by
  constructor
  · intro x hx
    obtain ⟨hxF, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs, l, all, hv, hmem⟩ := h x hxF
    have hlt : ∀ y ∈ xs, y < c :=
      (cut_varies_side reg hc hv).resolve_right (fun hge => (hge x hmem).not_gt hxc)
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨all y hy, hlt y hy⟩, hv, hmem⟩
  · intro x hx
    obtain ⟨hxF, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs, l, all, hv, hmem⟩ := h x hxF
    have hge : ∀ y ∈ xs, c ≤ y :=
      (cut_varies_side reg hc hv).resolve_left (fun hlt => hcx.not_gt (hlt x hmem))
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨all y hy, hge y hy⟩, hv, hmem⟩

theorem cut_split_selfPositiveSupport (hc : Cut c) (h : SelfPositiveSupport D H) :
    SelfPositiveSupport D (H.filter (· < c)) ∧ SelfPositiveSupport D (H.filter (c ≤ ·)) := by
  constructor
  · intro x hx
    obtain ⟨hxH, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs, l, all, hv, hmem⟩ := h x hxH
    have hlt : ∀ y ∈ xs, y < c :=
      (cut_holes_side reg hc hv).resolve_right (fun hge => (hge x hmem).not_gt hxc)
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨all y hy, hlt y hy⟩, hv, hmem⟩
  · intro x hx
    obtain ⟨hxH, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs, l, all, hv, hmem⟩ := h x hxH
    have hge : ∀ y ∈ xs, c ≤ y :=
      (cut_holes_side reg hc hv).resolve_left (fun hlt => hcx.not_gt (hlt x hmem))
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨all y hy, hge y hy⟩, hv, hmem⟩

theorem cut_split_selfNegativeSupport (hc : Cut c) (h : SelfNegativeSupport D N) :
    SelfNegativeSupport D (N.filter (· < c)) ∧ SelfNegativeSupport D (N.filter (c ≤ ·)) := by
  constructor
  · intro x hx
    obtain ⟨hxN, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs, l, all, rf, hmem⟩ := h x hxN
    have hlt : ∀ y ∈ xs, y < c :=
      (cut_recurringFailure_side reg hc rf).resolve_right (fun hge => (hge x hmem).not_gt hxc)
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨all y hy, hlt y hy⟩, rf, hmem⟩
  · intro x hx
    obtain ⟨hxN, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨xs, l, all, rf, hmem⟩ := h x hxN
    have hge : ∀ y ∈ xs, c ≤ y :=
      (cut_recurringFailure_side reg hc rf).resolve_left (fun hlt => hcx.not_gt (hlt x hmem))
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨all y hy, hge y hy⟩, rf, hmem⟩

/-- The fiber of `S` in the `Stopped` component rooted at `r`. -/
noncomputable def compSlice (S : Finset Ω) (r : Ω) : Finset Ω :=
  open Classical in S.filter (fun y => R y = r)

theorem mem_compSlice : x ∈ compSlice reg S r ↔ x ∈ S ∧ R x = r := by
  classical
  simp [compSlice]

theorem compSlice_subset : compSlice reg S r ⊆ S := by
  classical
  exact Finset.filter_subset _ _

theorem compSlice_eq_filter_interval (hs : Stopped r) (hrD : r < D)
    (low : ∀ y ∈ S, y < D) :
    compSlice reg S r = (S.filter (r ≤ ·)).filter (· < reachBound reg r) := by
  classical
  ext y
  simp only [compSlice, Finset.mem_filter]
  constructor
  · rintro ⟨hyS, rfl⟩
    exact ⟨⟨hyS, reachRoot_le reg y⟩, lt_reachBound_reachRoot reg (low y hyS)⟩
  · rintro ⟨⟨hyS, hry⟩, hyrb⟩
    exact ⟨hyS, reachRoot_eq_of_mem_component reg hs hrD hry hyrb⟩

theorem varyingSupport_compSlice (h : VaryingSupport D F) (low : ∀ y ∈ F, y < D)
    (hs : Stopped r) (hrD : r < D) :
    VaryingSupport D (compSlice reg F r) := by
  rw [compSlice_eq_filter_interval reg hs hrD low]
  have h1 := (cut_split_varyingSupport reg (cut_of_stopped hs) h).2
  have hs2 : Stopped (reachBound reg r) := stopped_reachBound_of_stopped reg hrD hs
  exact (cut_split_varyingSupport reg (cut_of_stopped hs2) h1).1

theorem selfPositiveSupport_compSlice (h : SelfPositiveSupport D H) (low : ∀ y ∈ H, y < D)
    (hs : Stopped r) (hrD : r < D) :
    SelfPositiveSupport D (compSlice reg H r) := by
  rw [compSlice_eq_filter_interval reg hs hrD low]
  have h1 := (cut_split_selfPositiveSupport reg (cut_of_stopped hs) h).2
  have hs2 : Stopped (reachBound reg r) := stopped_reachBound_of_stopped reg hrD hs
  exact (cut_split_selfPositiveSupport reg (cut_of_stopped hs2) h1).1

theorem selfNegativeSupport_compSlice (h : SelfNegativeSupport D N) (low : ∀ y ∈ N, y < D)
    (hs : Stopped r) (hrD : r < D) :
    SelfNegativeSupport D (compSlice reg N r) := by
  rw [compSlice_eq_filter_interval reg hs hrD low]
  have h1 := (cut_split_selfNegativeSupport reg (cut_of_stopped hs) h).2
  have hs2 : Stopped (reachBound reg r) := stopped_reachBound_of_stopped reg hrD hs
  exact (cut_split_selfNegativeSupport reg (cut_of_stopped hs2) h1).1

private theorem reachMax_le_reachMax_reachRoot (hxD : x < D) : E x ≤ E (R x) := by
  have hrD : R x < D := reachRoot_lt_D reg hxD
  have hrx : R x ≤ x := reachRoot_le reg x
  have hxlt : x < reachBound reg (R x) := lt_reachBound_reachRoot reg hxD
  have hcov : E (R x) ⋖ reachBound reg (R x) := reachMax_covBy_reachBound reg hrD
  have hxE : x ≤ E (R x) := le_of_not_gt fun hgt => hcov.2 hgt hxlt
  exact reachMax_laminar reg hrD hrx hxE

private theorem mul_image_card_le_of_fiber_ge (k : ℕ)
    (hfib : ∀ r ∈ S.image R, k ≤ (compSlice reg S r).card) :
    k * (S.image R).card ≤ S.card := by
  classical
  have hcard : S.card = ∑ r ∈ S.image R, (S.filter (fun y => R y = r)).card := by
    rw [Finset.card_eq_sum_card_image R S]
  have hsum : ∑ _r ∈ S.image R, k ≤ ∑ r ∈ S.image R, (S.filter (fun y => R y = r)).card :=
    Finset.sum_le_sum fun r hr => by simpa [compSlice] using hfib r hr
  simpa [Finset.sum_const, smul_eq_mul, mul_comm, hcard] using hsum

private theorem single_component_of_image_card_le_one (ne : S.Nonempty)
    (hcard : (S.image R).card ≤ 1) :
    ∀ x ∈ S, R x = R (S.min' ne) := by
  classical
  have hne_img : (S.image R).Nonempty := ne.image R
  have hpos : 1 ≤ (S.image R).card := Finset.one_le_card.mpr hne_img
  have heq1 : (S.image R).card = 1 := le_antisymm hcard hpos
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp heq1
  have hm : R (S.min' ne) = r := by
    have : R (S.min' ne) ∈ S.image R := Finset.mem_image_of_mem R (S.min'_mem ne)
    rw [hr] at this
    exact Finset.mem_singleton.mp this
  intro x hx
  have hx' : R x ∈ S.image R := Finset.mem_image_of_mem R hx
  rw [hr] at hx'
  exact (Finset.mem_singleton.mp hx').trans hm.symm

theorem varyingSupport_comp_min_head (h : VaryingSupport D F) (low : ∀ y ∈ F, y < D)
    (hx : x ∈ F) :
    let Sx := compSlice reg F (R x)
    ∃ ne : Sx.Nonempty, 2 ≤ Sx.card ∧ Sx.min' ne ≤ x ∧
      J ≤ E (Sx.min' ne) ∧ J ≤ E (R x) := by
  intro Sx
  have hxS : x ∈ Sx := (mem_compSlice reg).mpr ⟨hx, rfl⟩
  have ne : Sx.Nonempty := ⟨x, hxS⟩
  have hvar : VaryingSupport D Sx :=
    varyingSupport_compSlice reg h low (stopped_reachRoot reg x) (reachRoot_lt_D reg (low x hx))
  obtain ⟨_, _, hJ, _, _⟩ := VaryingSupport.min_head reg hvar ne
  have hmF : Sx.min' ne ∈ F := compSlice_subset reg (Sx.min'_mem ne)
  have hmR : R (Sx.min' ne) = R x := ((mem_compSlice reg).mp (Sx.min'_mem ne)).2
  have hER : E (Sx.min' ne) ≤ E (R x) := hmR ▸ reachMax_le_reachMax_reachRoot reg (low _ hmF)
  exact ⟨ne, VaryingSupport.card_ge_two reg hvar ne, Sx.min'_le x hxS, hJ, hJ.trans hER⟩

theorem varyingSupport_two_mul_comp_card_le (h : VaryingSupport D F) (low : ∀ y ∈ F, y < D) :
    2 * (F.image R).card ≤ F.card := by
  classical
  refine mul_image_card_le_of_fiber_ge reg 2 fun r hr => ?_
  obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨_, hcard, _, _, _⟩ := varyingSupport_comp_min_head reg h low hxF
  exact hcard

theorem varyingSupport_single_component_of_card_lt_four (h : VaryingSupport D F)
    (low : ∀ y ∈ F, y < D) (ne : F.Nonempty) (hcard : F.card < 4) :
    ∀ x ∈ F, R x = R (F.min' ne) := by
  have hmul := varyingSupport_two_mul_comp_card_le reg h low
  exact single_component_of_image_card_le_one reg ne (by omega)

/-- **Unconditional pointwise `stepUp reg (crest reg J) ≤ E (R x)` bound on every element of any
`SelfPositiveSupport D H` below `D`.** -/
theorem selfPositiveSupport_comp_min_head (h : SelfPositiveSupport D H) (low : ∀ y ∈ H, y < D)
    (hx : x ∈ H) :
    let Sx := compSlice reg H (R x)
    ∃ ne : Sx.Nonempty, 2 ≤ Sx.card ∧ Sx.min' ne ≤ x ∧
      TerminalHead reg (stepUp reg (crest reg J)) (Sx.min' ne) ∧
      stepUp reg (crest reg J) ≤ E (R x) := by
  intro Sx
  have hxS : x ∈ Sx := (mem_compSlice reg).mpr ⟨hx, rfl⟩
  have ne : Sx.Nonempty := ⟨x, hxS⟩
  have hpos : SelfPositiveSupport D Sx :=
    selfPositiveSupport_compSlice reg h low (stopped_reachRoot reg x) (reachRoot_lt_D reg (low x hx))
  have hth := SelfPositiveSupport.min_head reg hpos ne
  have hmH : Sx.min' ne ∈ H := compSlice_subset reg (Sx.min'_mem ne)
  have hmR : R (Sx.min' ne) = R x := ((mem_compSlice reg).mp (Sx.min'_mem ne)).2
  have hER : E (Sx.min' ne) ≤ E (R x) := hmR ▸ reachMax_le_reachMax_reachRoot reg (low _ hmH)
  exact ⟨ne, SelfPositiveSupport.card_ge_two reg hpos ne, Sx.min'_le x hxS, hth, hth.1.trans hER⟩

theorem selfPositiveSupport_forall_stepUp_crest_le_reachMax_reachRoot
    (h : SelfPositiveSupport D H) (low : ∀ y ∈ H, y < D) :
    ∀ x ∈ H, stepUp reg (crest reg J) ≤ E (R x) := by
  intro x hx
  obtain ⟨_, _, _, _, hle⟩ := selfPositiveSupport_comp_min_head reg h low hx
  exact hle

theorem selfPositiveSupport_two_mul_comp_card_le (h : SelfPositiveSupport D H)
    (low : ∀ y ∈ H, y < D) :
    2 * (H.image R).card ≤ H.card :=
  varyingSupport_two_mul_comp_card_le reg h.varyingSupport low

theorem selfPositiveSupport_single_component_of_card_lt_four (h : SelfPositiveSupport D H)
    (low : ∀ y ∈ H, y < D) (ne : H.Nonempty) (hcard : H.card < 4) :
    ∀ x ∈ H, R x = R (H.min' ne) :=
  varyingSupport_single_component_of_card_lt_four reg h.varyingSupport low ne hcard

theorem selfNegativeSupport_comp_min_escape (h : SelfNegativeSupport D N) (low : ∀ y ∈ N, y < D)
    (hx : x ∈ N) :
    let Sx := compSlice reg N (R x)
    ∃ ne : Sx.Nonempty, 4 ≤ Sx.card ∧ Sx.min' ne ≤ x ∧
      EscapeAt D (Sx.min' ne) ∧ J ≤ E (Sx.min' ne) ∧
      (crest reg)^[3] (Sx.min' ne) ≤ E (Sx.min' ne) ∧
      posNext (posNext (Sx.min' ne)) = D ∧
      (crest reg)^[3] (Sx.min' ne) ≤ E (R x) := by
  intro Sx
  have hxS : x ∈ Sx := (mem_compSlice reg).mpr ⟨hx, rfl⟩
  have ne : Sx.Nonempty := ⟨x, hxS⟩
  have hneg : SelfNegativeSupport D Sx :=
    selfNegativeSupport_compSlice reg h low (stopped_reachRoot reg x) (reachRoot_lt_D reg (low x hx))
  have hlowS : ∀ y ∈ Sx, y < D := fun y hy => low y (compSlice_subset reg hy)
  obtain ⟨_, _, hesc, hJ, htrip, _, _, _⟩ := SelfNegativeSupport.min_escape reg hneg ne
  obtain ⟨_, hpn2⟩ := SelfNegativeSupport.stabilizes_and_posNext_two reg hneg ne hlowS
  have hmN : Sx.min' ne ∈ N := compSlice_subset reg (Sx.min'_mem ne)
  have hmR : R (Sx.min' ne) = R x := ((mem_compSlice reg).mp (Sx.min'_mem ne)).2
  have hER : E (Sx.min' ne) ≤ E (R x) := hmR ▸ reachMax_le_reachMax_reachRoot reg (low _ hmN)
  exact ⟨ne, SelfNegativeSupport.card_ge_four reg hneg ne, Sx.min'_le x hxS, hesc, hJ, htrip,
    hpn2, htrip.trans hER⟩

theorem selfNegativeSupport_four_mul_comp_card_le (h : SelfNegativeSupport D N)
    (low : ∀ y ∈ N, y < D) :
    4 * (N.image R).card ≤ N.card := by
  classical
  refine mul_image_card_le_of_fiber_ge reg 4 fun r hr => ?_
  obtain ⟨x, hxN, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨_, hcard, _, _, _, _, _, _⟩ := selfNegativeSupport_comp_min_escape reg h low hxN
  exact hcard

theorem selfNegativeSupport_single_component_of_card_lt_eight (h : SelfNegativeSupport D N)
    (low : ∀ y ∈ N, y < D) (ne : N.Nonempty) (hcard : N.card < 8) :
    (∀ x ∈ N, R x = R (N.min' ne)) ∧ N.max' ne ≤ E (R (N.min' ne)) := by
  have hmul := selfNegativeSupport_four_mul_comp_card_le reg h low
  have hsame : ∀ x ∈ N, R x = R (N.min' ne) :=
    single_component_of_image_card_le_one reg ne (by omega)
  refine ⟨hsame, ?_⟩
  have hmaxD : N.max' ne < D := low _ (N.max'_mem ne)
  have hmaxR : R (N.max' ne) = R (N.min' ne) := hsame _ (N.max'_mem ne)
  have hlt : N.max' ne < reachBound reg (R (N.min' ne)) :=
    hmaxR ▸ lt_reachBound_reachRoot reg hmaxD
  have hcov := reachMax_covBy_reachBound reg (reachRoot_lt_D reg (low _ (N.min'_mem ne)))
  exact le_of_not_gt fun hgt => hcov.2 hgt hlt

/-- **Pointwise low-reach negative localization for `VaryingSupport D F`:**
if `x ∈ F` lies in a `Stopped` component with `E (R x) < stepUp reg (crest reg J)`, then the
entire component slice `compSlice reg F (R x)` is a nonempty `SelfNegativeSupport D` of
cardinality `≥ 4` with an escaping minimum in the same component. -/
theorem varyingSupport_compSlice_selfNegative_of_reachMax_reachRoot_lt
    (h : VaryingSupport D F) (low : ∀ y ∈ F, y < D)
    (hx : x ∈ F) (hlt : E (R x) < stepUp reg (crest reg J)) :
    let Sx := compSlice reg F (R x)
    SelfNegativeSupport D Sx ∧
      ∃ ne : Sx.Nonempty, 4 ≤ Sx.card ∧ Sx.min' ne ≤ x ∧
        EscapeAt D (Sx.min' ne) ∧ J ≤ E (Sx.min' ne) ∧
        (crest reg)^[3] (Sx.min' ne) ≤ E (Sx.min' ne) ∧
        posNext (posNext (Sx.min' ne)) = D := by
  intro Sx
  have hvar : VaryingSupport D Sx :=
    varyingSupport_compSlice reg h low (stopped_reachRoot reg x) (reachRoot_lt_D reg (low x hx))
  have hlowS : ∀ y ∈ Sx, y < D := fun y hy => low y (compSlice_subset reg hy)
  have hltS : ∀ y ∈ Sx, E y < stepUp reg (crest reg J) := by
    intro y hy
    have hyR : R y = R x := ((mem_compSlice reg).mp hy).2
    exact (hyR ▸ reachMax_le_reachMax_reachRoot reg (hlowS y hy)).trans_lt hlt
  have hneg : SelfNegativeSupport D Sx :=
    varyingSupport_selfNegative_of_reachMax_lt_stepUp reg hvar hltS
  have hxS : x ∈ Sx := (mem_compSlice reg).mpr ⟨hx, rfl⟩
  have ne : Sx.Nonempty := ⟨x, hxS⟩
  obtain ⟨_, _, hesc, hJ, htrip, _, _, _⟩ := SelfNegativeSupport.min_escape reg hneg ne
  obtain ⟨_, hpn2⟩ := SelfNegativeSupport.stabilizes_and_posNext_two reg hneg ne hlowS
  exact ⟨hneg, ne, SelfNegativeSupport.card_ge_four reg hneg ne, Sx.min'_le x hxS, hesc, hJ,
    htrip, hpn2⟩

theorem varyingSupport_forall_stepUp_crest_le_reachMax_reachRoot_of_no_escape
    (h : VaryingSupport D F) (low : ∀ y ∈ F, y < D)
    (no : ∀ a ∈ F, ¬ EscapeAt D a) :
    ∀ x ∈ F, stepUp reg (crest reg J) ≤ E (R x) := by
  intro x hx
  by_contra hlt
  obtain ⟨_, ne, _, _, hesc, _, _, _⟩ :=
    varyingSupport_compSlice_selfNegative_of_reachMax_reachRoot_lt reg h low hx (not_le.mp hlt)
  exact no _ (compSlice_subset reg ((compSlice reg F (R x)).min'_mem ne)) hesc

/-! ## 2. `TerminalType`-preserving `CutWindow`/`FirstPivot` lift and signed `DifferentProfiles` obstructions -/

omit reg in
theorem cutWindow_terminalType_eq (w : CutWindow d p e q f g)
    (low : ∀ z ∈ F, z < e) (dy : d ≤ y) (yp : y < p) :
    TerminalType F (f y) = TerminalType F e :=
  Cut.lower_type w.right low w.toQ (w.out y dy yp.le).1
    ((w.strict y p dy yp le_rfl).trans_eq w.finish)

theorem through_first_pivot_with_terminalType (s : Cut e) (u : TraceLe D e) (v : TraceLe e D)
    (a : FirstPivot D G p) (h : PinRoom G e) (ed : e < D)
    (low : ∀ z ∈ F, z < e) (htype : TerminalType F e = TerminalType F D)
    (lim : ∀ x ∈ H, D ≤ x ∧ x < run reg p 2) :
    ∃ f, Copy O H f ∧
      ∀ x ∈ H, e ≤ f x ∧ f x < D ∧ TerminalType F (f x) = TerminalType F D := by
  obtain ⟨q, m⟩ := h.first
  have qd : q < D := lt_of_not_ge fun j => ((least_blocks reg).stopped reg) _ ed
    (m.pin.reach.trim ed.le j)
  obtain ⟨f, g, w⟩ := first_pivot_window reg (cut_of_stopped ((least_blocks reg).stopped reg))
    s u v a m
  refine ⟨f, w.copy reg u v (fun x hx => ⟨(lim x hx).1, (lim x hx).2.le⟩), fun x hx => ?_⟩
  have h1 := w.out x (lim x hx).1 (lim x hx).2.le
  have h2 : f x < D := h1.2.trans_lt (run_below_D reg qd 2)
  have h3 : TerminalType F (f x) = TerminalType F D :=
    (cutWindow_terminalType_eq w low (lim x hx).1 (lim x hx).2).trans htype
  exact ⟨h1.1, h2, h3⟩

/-- Signed `TerminalType` upgrade of `Gap.profiles`: any obstruction to copying `H ⊆ [D, run reg p 2)`
below `D` above `b` while preserving `TerminalType F D` separates `D` from every late `Cut` `e`
with `PinRoom G e` and `TerminalType F e = TerminalType F D`. -/
theorem signed_gap_profiles_of_terminalType
    (a : FirstPivot D G p) (lim : ∀ x ∈ H, D ≤ x ∧ x < run reg p 2)
    (hobs : ¬ ∃ f, Copy O H f ∧
      ∀ x ∈ H, b < f x ∧ f x < D ∧ TerminalType F (f x) = TerminalType F D)
    (be : b < e) (ed : e < D) (low : ∀ z ∈ F, z < e)
    (s : Cut e) (hroom : PinRoom G e) (htype : TerminalType F e = TerminalType F D) :
    ¬ (TraceLe D e ∧ TraceLe e D) ∧ DifferentProfiles D e := by
  have hnot : ¬ (TraceLe D e ∧ TraceLe e D) := by
    rintro ⟨u, v⟩
    obtain ⟨f, hc, hf⟩ := through_first_pivot_with_terminalType reg s u v a hroom ed low htype lim
    exact hobs ⟨f, hc, fun x hx => ⟨be.trans_le (hf x hx).1, (hf x hx).2.1, (hf x hx).2.2⟩⟩
  exact ⟨hnot, different_of_not_same hnot⟩

theorem signed_gap_contact_of_terminalType
    (a : FirstPivot D G p) (lim : ∀ x ∈ H, D ≤ x ∧ x < run reg p 2)
    (hobs : ¬ ∃ f, Copy O H f ∧
      ∀ x ∈ H, b < f x ∧ f x < D ∧ TerminalType F (f x) = TerminalType F D)
    (k : ¬ Contact D) (be : b < e) (ed : e < D) (low : ∀ z ∈ F, z < e)
    (s : Cut e) (hroom : PinRoom G e) (htype : TerminalType F e = TerminalType F D) :
    Contact e := by
  by_contra hnc
  exact (signed_gap_profiles_of_terminalType reg a lim hobs be ed low s hroom htype).1
    ⟨traceLe_of_no_contact k, traceLe_of_no_contact hnc⟩

/-- Under `∀ z ∈ F, ¬ EscapeAt D z`, `first_room` automatically supplies cofinal `Cut` witnesses
`x < D` realizing `Tests F D x`, `TerminalType F x = TerminalType F D`, `FirstPivot x G q`,
`ExactEnd reg (R x) q`, and `DifferentProfiles D x` for any signed `TerminalType F` obstruction
inside `[D, run reg p 2)`. -/
theorem signed_gap_room_cuts_of_no_escape
    (a : FirstPivot D G p) (lim : ∀ x ∈ H, D ≤ x ∧ x < run reg p 2)
    (hobs : ¬ ∃ f, Copy O H f ∧
      ∀ x ∈ H, b < f x ∧ f x < D ∧ TerminalType F (f x) = TerminalType F D)
    (no : ∀ z ∈ F, ¬ EscapeAt D z)
    (ba : b ≤ d) (dd : d < D) (low : ∀ z ∈ F, z ≤ d) :
    ∃ x q, d < x ∧ x < D ∧ Cut x ∧ Tests F D x ∧
      TerminalType F x = TerminalType F D ∧ FirstPivot x G q ∧
      ExactEnd reg (R x) q ∧ DifferentProfiles D x ∧ (¬ Contact D → Contact x) := by
  obtain ⟨t, htD, hdt, hiff⟩ := terminalType_iff_tests_of_no_escape reg no dd
  have hlow_t : ∀ z ∈ F, z ≤ t := fun z hz => (low z hz).trans hdt
  have hroomD : PinRoom G D := ⟨p, a.pin, a.fits⟩
  obtain ⟨c, x, htc, hxD, hfr⟩ := first_room reg hroomD hlow_t htD
  obtain ⟨q, hfp, hend⟩ := hfr.pivot reg
  have htx : t < x := htc.trans_le hfr.above
  have hdx : d < x := hdt.trans_lt htx
  have hbx : b < x := ba.trans_lt hdx
  have hcut : Cut x := hfr.cut reg
  have hlow_x : ∀ z ∈ F, z < x := fun z hz => (hfr.low z hz).trans_le hfr.above
  have htype : TerminalType F x = TerminalType F D := (hiff x htx hxD).mpr hfr.test
  have hprof := signed_gap_profiles_of_terminalType reg a lim hobs hbx hxD hlow_x hcut hfr.room htype
  exact ⟨x, q, hdx, hxD, hcut, hfr.test, htype, hfp, hend, hprof.2,
    fun hnc => signed_gap_contact_of_terminalType reg a lim hobs hnc hbx hxD hlow_x hcut hfr.room htype⟩

theorem signed_gap_room_cuts_of_proper_limit
    (a : FirstPivot D G p) (lim : ∀ x ∈ H, D ≤ x ∧ x < run reg p 2)
    (hobs : ¬ ∃ f, Copy O H f ∧
      ∀ x ∈ H, b < f x ∧ f x < D ∧ TerminalType F (f x) = TerminalType F D)
    (hlim : ∀ n, positive reg n < D)
    (ba : b ≤ d) (dd : d < D) (low : ∀ z ∈ F, z ≤ d) :
    ∃ x q, d < x ∧ x < D ∧ Cut x ∧ Tests F D x ∧
      TerminalType F x = TerminalType F D ∧ FirstPivot x G q ∧
      ExactEnd reg (R x) q ∧ DifferentProfiles D x ∧ (¬ Contact D → Contact x) :=
  signed_gap_room_cuts_of_no_escape reg a lim hobs
    (fun z hz hesc => by
      obtain ⟨n, hn⟩ := escape_stabilizes reg ((low z hz).trans_lt dd) hesc
      exact (hlim n).ne hn)
    ba dd low

theorem signed_gap_room_cuts_of_triple_crest_gt
    (a : FirstPivot D G p) (lim : ∀ x ∈ H, D ≤ x ∧ x < run reg p 2)
    (hobs : ¬ ∃ f, Copy O H f ∧
      ∀ x ∈ H, b < f x ∧ f x < D ∧ TerminalType F (f x) = TerminalType F D)
    (gt : ∀ z ∈ F, E z < (crest reg)^[3] z)
    (ba : b ≤ d) (dd : d < D) (low : ∀ z ∈ F, z ≤ d) :
    ∃ x q, d < x ∧ x < D ∧ Cut x ∧ Tests F D x ∧
      TerminalType F x = TerminalType F D ∧ FirstPivot x G q ∧
      ExactEnd reg (R x) q ∧ DifferentProfiles D x ∧ (¬ Contact D → Contact x) :=
  signed_gap_room_cuts_of_no_escape reg a lim hobs
    (fun z hz hesc => (gt z hz).not_ge (escapeAt_triple_crest reg hesc))
    ba dd low

/-- Direct `HighLoss` specialization: any `HighLoss D F H` with `F.Nonempty`, `FirstPivot D G p`,
and `H ⊆ [D, run reg p 2)` forces `DifferentProfiles D e` at every late `Cut` `e ∈ (minScreen reg F, D)`
with `PinRoom G e` and `TerminalType (insert (minScreen reg F) F) e = TerminalType (insert (minScreen reg F) F) D`. -/
theorem highLoss_profiles_of_terminalType
    (ne : F.Nonempty) (hloss : HighLoss D F H)
    (a : FirstPivot D G p) (lim : ∀ x ∈ H, D ≤ x ∧ x < run reg p 2)
    (he : minScreen reg F < e) (ed : e < D)
    (s : Cut e) (hroom : PinRoom G e)
    (htype : TerminalType (insert (minScreen reg F) F) e =
      TerminalType (insert (minScreen reg F) F) D) :
    ¬ (TraceLe D e ∧ TraceLe e D) ∧ DifferentProfiles D e ∧ (¬ Contact D → Contact e) := by
  let b := minScreen reg F
  let F' := insert b F
  have hloss' : HighLoss D F' H := highLoss_insert_minScreen_of_highLoss reg hloss
  have hobs : ¬ ∃ f, Copy O H f ∧
      ∀ x ∈ H, b < f x ∧ f x < D ∧ TerminalType F' (f x) = TerminalType F' D := by
    rintro ⟨f, hc, hf⟩
    have hnot := (not_highLoss_insert_minScreen_iff reg ne hloss.1 hloss.2.1).mpr
      ⟨f, hc, fun x hx => ⟨(hf x hx).1, (hf x hx).2.1, fun xs l ht => by rw [(hf x hx).2.2]; exact ht⟩⟩
    exact hnot hloss'
  have hlow : ∀ z ∈ F', z < e := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · exact he
    · exact ((le_reachMax reg (hloss.1 z hzF)).trans (reachMax_le_minScreen reg ne hzF)).trans_lt he
  have hprof := signed_gap_profiles_of_terminalType reg a lim hobs he ed hlow s hroom htype
  exact ⟨hprof.1, hprof.2,
    fun hnc => signed_gap_contact_of_terminalType reg a lim hobs hnc he ed hlow s hroom htype⟩

/-- Direct `HighLoss` + `first_room` specialization under `∀ z ∈ F, ¬ EscapeAt D z`:
`not_escapeAt_minScreen` automatically extends no-escape to `insert (minScreen reg F) F`,
producing cofinal `DifferentProfiles D x` cuts above any `d ≥ minScreen reg F` below `D`. -/
theorem highLoss_room_cuts_of_no_escape
    (ne : F.Nonempty) (hloss : HighLoss D F H)
    (a : FirstPivot D G p) (lim : ∀ x ∈ H, D ≤ x ∧ x < run reg p 2)
    (no : ∀ z ∈ F, ¬ EscapeAt D z)
    (hd : minScreen reg F ≤ d) (dd : d < D) :
    let F' := insert (minScreen reg F) F
    ∃ x q, d < x ∧ x < D ∧ Cut x ∧ Tests F' D x ∧
      TerminalType F' x = TerminalType F' D ∧ FirstPivot x G q ∧
      ExactEnd reg (R x) q ∧ DifferentProfiles D x ∧ (¬ Contact D → Contact x) := by
  intro F'
  let b := minScreen reg F
  have hloss' : HighLoss D F' H := highLoss_insert_minScreen_of_highLoss reg hloss
  have hobs : ¬ ∃ f, Copy O H f ∧
      ∀ x ∈ H, b < f x ∧ f x < D ∧ TerminalType F' (f x) = TerminalType F' D := by
    rintro ⟨f, hc, hf⟩
    have hnot := (not_highLoss_insert_minScreen_iff reg ne hloss.1 hloss.2.1).mpr
      ⟨f, hc, fun x hx => ⟨(hf x hx).1, (hf x hx).2.1, fun xs l ht => by rw [(hf x hx).2.2]; exact ht⟩⟩
    exact hnot hloss'
  have hno' : ∀ z ∈ F', ¬ EscapeAt D z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · exact not_escapeAt_minScreen reg ne hloss.1
    · exact no z hzF
  have hlow' : ∀ z ∈ F', z ≤ d := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · exact hd
    · exact ((le_reachMax reg (hloss.1 z hzF)).trans (reachMax_le_minScreen reg ne hzF)).trans hd
  exact signed_gap_room_cuts_of_no_escape reg a lim hobs hno' hd dd hlow'

end LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift

#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.cut_holes_side
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.cut_recurringFailure_side
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.cut_varies_side
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.cut_split_varyingSupport
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.cut_split_selfPositiveSupport
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.cut_split_selfNegativeSupport
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.compSlice_eq_filter_interval
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.varyingSupport_compSlice
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfPositiveSupport_compSlice
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfNegativeSupport_compSlice
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.varyingSupport_comp_min_head
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.varyingSupport_two_mul_comp_card_le
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.varyingSupport_single_component_of_card_lt_four
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfPositiveSupport_comp_min_head
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfPositiveSupport_forall_stepUp_crest_le_reachMax_reachRoot
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfPositiveSupport_two_mul_comp_card_le
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfPositiveSupport_single_component_of_card_lt_four
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfNegativeSupport_comp_min_escape
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfNegativeSupport_four_mul_comp_card_le
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.selfNegativeSupport_single_component_of_card_lt_eight
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.varyingSupport_compSlice_selfNegative_of_reachMax_reachRoot_lt
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.varyingSupport_forall_stepUp_crest_le_reachMax_reachRoot_of_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.cutWindow_terminalType_eq
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.through_first_pivot_with_terminalType
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.signed_gap_profiles_of_terminalType
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.signed_gap_contact_of_terminalType
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.signed_gap_room_cuts_of_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.signed_gap_room_cuts_of_proper_limit
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.signed_gap_room_cuts_of_triple_crest_gt
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.highLoss_profiles_of_terminalType
#print axioms LogicUnity.CrossRepo.ImageCoreComponentSlicingAndCutTerminalLift.highLoss_room_cuts_of_no_escape
