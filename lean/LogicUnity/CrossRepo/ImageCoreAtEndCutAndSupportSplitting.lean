import LogicUnity.CrossRepo.ImageCoreCofinalLiftFourTests
import LogicUnity.CrossRepo.ImageCoreSignedSupportDecomposition

/-!
# `AtEnd` Three-Test Cut Criterion, Cut-Triggered `TerminalType` Transfer, and `Cut`-Splitting of Signed Supports

Bridges `ImageCoreCofinalLiftFourTests` (`ShortCut` / `Cut`),
`ImageCoreCofinalLiftAnchoredRoot` (`AtEnd` / `at_end_below`), and
`ImageCoreSignedSupportDecomposition` (`VaryingSupport` / `SelfPositiveSupport` /
`SelfNegativeSupport`) on Active #2 (`JOINTPINS + stage-1 INVARIANCE`, `I`-side `D = C`):

1. **`AtEnd` three-test cut criterion & component-localized crossing anatomy**:
   Because `AtEnd.bound` already discharges `ShortCut.triple`, `Cut x` at any `AtEnd reg x q`
   reduces to the three request-free tests `AtEndCutTests x` (`empty`, `two`, `three`).
   Equivalently, `¬ Cut x` holds iff one of those three canonical crossing rows occurs with
   full component localization:
   `reachRoot reg x ≤ a < t < b < x ≤ y ≤ stepUp reg q`, `y ≤ q ∨ y = stepUp reg q`,
   `Pin a b`, `Reach a x`, `Reach x y`.
   In particular, no row starting below `reachRoot reg x` can cross `x`, and `x = reachRoot reg x`
   immediately yields `Cut x`.

2. **Uniform `TerminalType` transfer on `AtEnd` / `RootImage`**:
   - For any `AtEnd reg x (f p)` with `RootImage d x G f` and `PinnedTop d G p`, `Cut x` forces
     `TerminalType F w = TerminalType F x` across the entire reach window `[x, stepUp reg (f p)]`,
     and in particular `TerminalType F (f y) = TerminalType F x` for every `y ∈ G` (whenever
     `∀ z ∈ F, z < x`).
   - Whenever `F` has no escaping point below `D` (including proper-limit `D` and the
     `E z < (crest reg)^[3] z` regime), `at_end_below` ALREADY achieves
     `TerminalType F x = TerminalType F D` and `∀ y ∈ G, TerminalType F (f y) = TerminalType F D`
     unconditionally (without needing `Cut x`).

3. **Exact `Cut`-splitting of `VaryingSupport`, `SelfPositiveSupport`, and `SelfNegativeSupport`**:
   No `Cut x` can split any `Holes D xs l` or `RecurringFailure D xs l` row. Consequently, every
   `Cut x` partitions any `VaryingSupport D F`, `SelfPositiveSupport D H`, or
   `SelfNegativeSupport D N` into two disjoint sub-supports `S.filter (· < x)` and
   `S.filter (x ≤ ·)` of the same kind.

4. **Eight-point and dual-escape laws for `Cut`-straddling `SelfNegativeSupport`**:
   Any `SelfNegativeSupport D N` straddling a `Cut x` (`∃ u ∈ N, u < x` and `∃ v ∈ N, x ≤ v`)
   satisfies `8 ≤ N.card` and contains two distinct escaping points `m₁ < x ≤ m₂` in `N` with
   `(crest reg)^[3] mᵢ ≤ E mᵢ`. Equivalently, if `N.card < 8`, then no point `x` in
   `(N.min' ne, N.max' ne]` can satisfy `Cut x` (hence neither `Stopped x` nor `ShortCut x`).
-/

namespace LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting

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
variable {a b c d e t v w z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H N : Finset Ω} {f g h k : Ω → Ω}

/-! ## 1. `AtEnd` three-test cut criterion and component-localized crossing anatomy -/

/-- The three request-free non-triple tests of `ShortCut x`. -/
structure AtEndCutTests (x : Ω) : Prop where
  empty : ∀ {a t b y z}, a < x → t ⋖ b → Fact [a, t, b, y, z] 2 → y < x
  two : ∀ {a t v w b y z}, a < x → Fact [a, t, v, w, b, y, z] 4 → y < x
  three : ∀ {a v t w b c y z}, a < x → Fact [a, v, t, w, b, c, y, z] 4 → y < x

/-- Localized canonical crossing of an `AtEnd reg x q` point by one of the three request-free
non-triple test rows, with all low labels inside `[reachRoot reg x, x)` and endpoint `y` inside
`[x, stepUp reg q]`. -/
def AtEndCrossing (reg : Reg Ω) (x q : Ω) : Prop :=
  ∃ a t b y z,
    reachRoot reg x ≤ a ∧ a < t ∧ t < b ∧ b < x ∧ x ≤ y ∧ y ≤ stepUp reg q ∧
    (y ≤ q ∨ y = stepUp reg q) ∧
    Pin a b ∧ Reach a x ∧ Reach x y ∧
    ((t ⋖ b ∧ Fact [a, t, b, y, z] 2) ∨
     (∃ v w, Fact [a, t, v, w, b, y, z] 4) ∨
     (∃ v w c, Fact [a, v, t, w, b, c, y, z] 4))

section AtEndSection

variable (reg : Reg Ω)

theorem AtEnd.shortCut_of_three_tests (s : AtEnd reg x q) (ht : AtEndCutTests x) :
    ShortCut x where
  triple := fun ax h => s.bound reg _ ax ⟨_, h⟩
  empty := ht.empty
  two := ht.two
  three := ht.three

theorem AtEnd.cut_iff_three_tests (s : AtEnd reg x q) :
    Cut x ↔ AtEndCutTests x := by
  rw [cut_iff_short]
  exact ⟨fun sc => ⟨sc.empty, sc.two, sc.three⟩, AtEnd.shortCut_of_three_tests reg s⟩

private theorem le_or_eq_stepUp (hy : y ≤ stepUp reg q) :
    y ≤ q ∨ y = stepUp reg q := by
  rcases hy.eq_or_lt with rfl | hlt
  · exact .inr rfl
  · left
    by_contra hgt
    push Not at hgt
    exact (cov_step reg q).2 hgt hlt

theorem AtEnd.crossing_of_empty (s : AtEnd reg x q)
    (ax : a < x) (tb : t ⋖ b) (h : Fact [a, t, b, y, z] 2) (xy : x ≤ y) :
    AtEndCrossing reg x q := by
  have hp := List.pairwise_iff_getElem.mp (fact_shape h).1
  have hat : a < t := hp 0 1 (by simp) (by simp) (by decide)
  have htb : t < b := tb.1
  have hpin : Pin a b := by
    have k := multiple_triple (c := z) (n := 1) h rfl (by decide) (by simp)
    exact ⟨z, by simpa using k⟩
  have hbx : b < x := s.bound reg a ax hpin
  have hray : Reach a y := reach_member h (by simp) (by simp)
  have hrax : Reach a x := hray.trim ax.le xy
  have hroot : reachRoot reg x ≤ a := reachRoot_le_of_reach reg hrax
  have hyq : y ≤ stepUp reg q := s.extent reg hrax hray
  have hrxy : Reach x y := s.all reg hrax hray xy
  exact ⟨a, t, b, y, z, hroot, hat, htb, hbx, xy, hyq, le_or_eq_stepUp reg hyq,
    hpin, hrax, hrxy, .inl ⟨tb, h⟩⟩

theorem AtEnd.crossing_of_two (s : AtEnd reg x q)
    (ax : a < x) (h : Fact [a, t, v, w, b, y, z] 4) (xy : x ≤ y) :
    AtEndCrossing reg x q := by
  have hp := List.pairwise_iff_getElem.mp (fact_shape h).1
  have hat : a < t := hp 0 1 (by simp) (by simp) (by decide)
  have htb : t < b := hp 1 4 (by simp) (by simp) (by decide)
  have hpin : Pin a b := by
    have k := multiple_triple (c := z) (n := 1) h rfl (by decide) (by simp)
    exact ⟨z, by simpa using k⟩
  have hbx : b < x := s.bound reg a ax hpin
  have hray : Reach a y := reach_member h (by simp) (by simp)
  have hrax : Reach a x := hray.trim ax.le xy
  have hroot : reachRoot reg x ≤ a := reachRoot_le_of_reach reg hrax
  have hyq : y ≤ stepUp reg q := s.extent reg hrax hray
  have hrxy : Reach x y := s.all reg hrax hray xy
  exact ⟨a, t, b, y, z, hroot, hat, htb, hbx, xy, hyq, le_or_eq_stepUp reg hyq,
    hpin, hrax, hrxy, .inr (.inl ⟨v, w, h⟩)⟩

theorem AtEnd.crossing_of_three (s : AtEnd reg x q)
    (ax : a < x) (h : Fact [a, v, t, w, b, c, y, z] 4) (xy : x ≤ y) :
    AtEndCrossing reg x q := by
  have hp := List.pairwise_iff_getElem.mp (fact_shape h).1
  have hat : a < t := hp 0 2 (by simp) (by simp) (by decide)
  have htb : t < b := hp 2 4 (by simp) (by simp) (by decide)
  have hpin : Pin a b := by
    have k := multiple_triple (c := z) (n := 1) h rfl (by decide) (by simp)
    exact ⟨z, by simpa using k⟩
  have hbx : b < x := s.bound reg a ax hpin
  have hray : Reach a y := reach_member h (by simp) (by simp)
  have hrax : Reach a x := hray.trim ax.le xy
  have hroot : reachRoot reg x ≤ a := reachRoot_le_of_reach reg hrax
  have hyq : y ≤ stepUp reg q := s.extent reg hrax hray
  have hrxy : Reach x y := s.all reg hrax hray xy
  exact ⟨a, t, b, y, z, hroot, hat, htb, hbx, xy, hyq, le_or_eq_stepUp reg hyq,
    hpin, hrax, hrxy, .inr (.inr ⟨v, w, c, h⟩)⟩

theorem AtEnd.not_cut_iff_crossing (s : AtEnd reg x q) :
    ¬ Cut x ↔ AtEndCrossing reg x q := by
  constructor
  · intro hnc
    rw [AtEnd.cut_iff_three_tests reg s] at hnc
    by_contra hno
    apply hnc
    refine ⟨?_, ?_, ?_⟩
    · intro a t b y z ax tb h
      by_contra hge
      push Not at hge
      exact hno (AtEnd.crossing_of_empty reg s ax tb h hge)
    · intro a t v w b y z ax h
      by_contra hge
      push Not at hge
      exact hno (AtEnd.crossing_of_two reg s ax h hge)
    · intro a v t w b c y z ax h
      by_contra hge
      push Not at hge
      exact hno (AtEnd.crossing_of_three reg s ax h hge)
  · rintro ⟨a, t, b, y, z, _, hat, htb, hbx, hxy, _, _, _, _, _, hrow⟩ hcut
    have hax : a < x := (hat.trans htb).trans hbx
    have hsc := (cut_iff_short.mp hcut)
    rcases hrow with ⟨tb, h⟩ | ⟨v, w, h⟩ | ⟨v, w, c, h⟩
    · exact hxy.not_gt (hsc.empty hax tb h)
    · exact hxy.not_gt (hsc.two hax h)
    · exact hxy.not_gt (hsc.three hax h)

theorem AtEnd.no_crossing_below_root (_s : AtEnd reg x q)
    (h : Fact zs l) (hlen : l + 2 ≤ zs.length)
    (he : ∃ u ∈ zs, u < reachRoot reg x) :
    ∀ y ∈ zs.dropLast, y < x := by
  intro y hy
  have hstop : Stopped (reachRoot reg x) := stopped_reachRoot reg x
  exact (Stopped.below hstop h hlen he y hy).trans_le (reachRoot_le reg x)

theorem AtEnd.cut_of_eq_root (_s : AtEnd reg x q) (heq : x = reachRoot reg x) :
    Cut x := by
  rw [heq]
  exact cut_of_stopped (stopped_reachRoot reg x)

end AtEndSection

/-! ## 2. Uniform `TerminalType` transfer on `AtEnd` / `RootImage` -/

section TerminalTypeTransfer

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "E" => reachMax reg

theorem AtEnd.low_type_window (s : AtEnd reg x q) (hc : Cut x)
    (low : ∀ z ∈ F, z < x) (hxw : x ≤ w) (hwq : w ≤ stepUp reg q) :
    TerminalType F w = TerminalType F x :=
  hc.low_type low (s.pin.cover reg) hxw hwq

theorem AtEnd.low_type_on_rootImage (s : AtEnd reg x (f p)) (hc : Cut x)
    (k : PinnedTop d G p) (r : RootImage d x G f)
    (low : ∀ z ∈ F, z < x) :
    ∀ y ∈ G, TerminalType F (f y) = TerminalType F x := by
  intro y hy
  have hxy : x ≤ f y := by
    have hdy : d ≤ y := k.high y hy
    rcases hdy.eq_or_lt with rfl | hlt
    · exact r.below
    · exact r.below.trans (r.positive.1 d k.start y hy hlt).le
  have hyp : f y ≤ f p := by
    have hyp' : y ≤ p := (k.range.2 y hy).2
    rcases hyp'.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (r.positive.1 y hy p k.range.1 hlt).le
  exact AtEnd.low_type_window reg s hc low hxy (hyp.trans (cov_step reg (f p)).1.le)

theorem at_end_below_terminalType_eq_D_of_no_escape
    (k : PinnedTop D G p) (low : ∀ z ∈ F, z < D)
    (no : ∀ a ∈ F, ¬ EscapeAt D a) (hp₀ : p₀ < D) :
    ∃ b x f, p₀ ≤ b ∧ b < D ∧ (∀ z ∈ F, z ≤ b) ∧
      Inside F b D x ∧ AtEnd reg x (f p) ∧ RootImage D x G f ∧ Passes D x G ∧
      (∀ y ∈ G, Inside F b D (f y)) ∧
      TerminalType F x = TerminalType F D ∧
      ∀ y ∈ G, TerminalType F (f y) = TerminalType F D := by
  classical
  obtain ⟨b₁, hb₁D, hp₀b₁, hiff⟩ := terminalType_iff_tests_of_no_escape reg no hp₀
  let b := if hne : F.Nonempty then max b₁ (F.max' hne) else b₁
  have hb₁b : b₁ ≤ b := by
    dsimp only [b]
    split_ifs with hne
    · exact le_max_left _ _
    · exact le_rfl
  have hbD : b < D := by
    dsimp only [b]
    split_ifs with hne
    · exact max_lt hb₁D (low _ (F.max'_mem hne))
    · exact hb₁D
  have hFlow : ∀ z ∈ F, z ≤ b := by
    intro z hz
    have hne : F.Nonempty := ⟨z, hz⟩
    dsimp only [b]
    rw [dif_pos hne]
    exact le_max_of_le_right (F.le_max' z hz)
  obtain ⟨x, f, hInx, hAt, hRoot, hPass, hInG⟩ := at_end_below reg k hFlow hbD
  refine ⟨b, x, f, hp₀b₁.trans hb₁b, hbD, hFlow, hInx, hAt, hRoot, hPass, hInG, ?_, ?_⟩
  · exact (hiff x (hb₁b.trans_lt hInx.1) hInx.2.1).mpr hInx.2.2
  · intro y hy
    exact (hiff (f y) (hb₁b.trans_lt (hInG y hy).1) (hInG y hy).2.1).mpr (hInG y hy).2.2

theorem at_end_below_terminalType_eq_D_of_proper_limit
    (k : PinnedTop D G p) (low : ∀ z ∈ F, z < D)
    (hlim : ∀ n, positive reg n < D) (hp₀ : p₀ < D) :
    ∃ b x f, p₀ ≤ b ∧ b < D ∧ (∀ z ∈ F, z ≤ b) ∧
      Inside F b D x ∧ AtEnd reg x (f p) ∧ RootImage D x G f ∧ Passes D x G ∧
      (∀ y ∈ G, Inside F b D (f y)) ∧
      TerminalType F x = TerminalType F D ∧
      ∀ y ∈ G, TerminalType F (f y) = TerminalType F D :=
  at_end_below_terminalType_eq_D_of_no_escape reg k low
    (fun a ha hesc => by
      obtain ⟨n, hn⟩ := escape_stabilizes reg (low a ha) hesc
      exact (hlim n).ne hn) hp₀

theorem at_end_below_terminalType_eq_D_of_triple_crest_gt
    (k : PinnedTop D G p) (low : ∀ z ∈ F, z < D)
    (gt : ∀ a ∈ F, E a < (crest reg)^[3] a) (hp₀ : p₀ < D) :
    ∃ b x f, p₀ ≤ b ∧ b < D ∧ (∀ z ∈ F, z ≤ b) ∧
      Inside F b D x ∧ AtEnd reg x (f p) ∧ RootImage D x G f ∧ Passes D x G ∧
      (∀ y ∈ G, Inside F b D (f y)) ∧
      TerminalType F x = TerminalType F D ∧
      ∀ y ∈ G, TerminalType F (f y) = TerminalType F D :=
  at_end_below_terminalType_eq_D_of_no_escape reg k low
    (fun a ha hesc => (gt a ha).not_ge (escapeAt_triple_crest reg hesc)) hp₀

end TerminalTypeTransfer

/-! ## 3. Exact `Cut`-splitting of `VaryingSupport`, `SelfPositiveSupport`, and `SelfNegativeSupport` -/

section CutSplitting

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "E" => reachMax reg

theorem Cut.no_split_holes (hc : Cut x) (hv : Holes D xs l)
    (hmem : ∃ u ∈ xs, u < x) : ∀ y ∈ xs, y < x := by
  have hlong : l < xs.length := hv.nontrivial reg
  obtain ⟨u, hu, hux⟩ := hmem
  intro y hy
  have hy' : y ∈ (xs ++ [D]).dropLast := by simpa using hy
  exact hc hv.1 (by simp; omega) ⟨u, List.mem_append_left _ hu, hux⟩ y hy'

theorem Cut.no_split_recurringFailure (hc : Cut x) (rf : RecurringFailure D xs l)
    (hmem : ∃ u ∈ xs, u < x) : ∀ y ∈ xs, y < x := by
  have hlong : l < xs.length := rf.long
  obtain ⟨z, _, _, hfact⟩ := rf.1 ∅ (by simp)
  obtain ⟨u, hu, hux⟩ := hmem
  intro y hy
  have hy' : y ∈ (xs ++ [z]).dropLast := by simpa using hy
  exact hc hfact (by simp; omega) ⟨u, List.mem_append_left _ hu, hux⟩ y hy'

theorem Cut.no_split_varies (hc : Cut x) (hv : Varies D xs l)
    (hmem : ∃ u ∈ xs, u < x) : ∀ y ∈ xs, y < x := by
  rcases hv with hhole | hrf
  · exact Cut.no_split_holes reg hc hhole hmem
  · exact Cut.no_split_recurringFailure reg hc hrf hmem

theorem Cut.split_varyingSupport (hc : Cut x) (h : VaryingSupport D F) :
    VaryingSupport D (F.filter (· < x)) ∧ VaryingSupport D (F.filter (x ≤ ·)) := by
  classical
  constructor
  · intro u hu
    obtain ⟨huF, hux⟩ := Finset.mem_filter.mp hu
    obtain ⟨xs, l, hall, hvar, huxs⟩ := h u huF
    have hlt : ∀ y ∈ xs, y < x := Cut.no_split_varies reg hc hvar ⟨u, huxs, hux⟩
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨hall y hy, hlt y hy⟩, hvar, huxs⟩
  · intro u hu
    obtain ⟨huF, hxu⟩ := Finset.mem_filter.mp hu
    obtain ⟨xs, l, hall, hvar, huxs⟩ := h u huF
    have hge : ∀ y ∈ xs, x ≤ y := by
      intro y hy
      by_contra hlt
      push Not at hlt
      exact hxu.not_gt (Cut.no_split_varies reg hc hvar ⟨y, hy, hlt⟩ u huxs)
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨hall y hy, hge y hy⟩, hvar, huxs⟩

theorem Cut.split_selfPositiveSupport (hc : Cut x) (h : SelfPositiveSupport D H) :
    SelfPositiveSupport D (H.filter (· < x)) ∧ SelfPositiveSupport D (H.filter (x ≤ ·)) := by
  classical
  constructor
  · intro u hu
    obtain ⟨huH, hux⟩ := Finset.mem_filter.mp hu
    obtain ⟨xs, l, hall, hhole, huxs⟩ := h u huH
    have hlt : ∀ y ∈ xs, y < x := Cut.no_split_holes reg hc hhole ⟨u, huxs, hux⟩
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨hall y hy, hlt y hy⟩, hhole, huxs⟩
  · intro u hu
    obtain ⟨huH, hxu⟩ := Finset.mem_filter.mp hu
    obtain ⟨xs, l, hall, hhole, huxs⟩ := h u huH
    have hge : ∀ y ∈ xs, x ≤ y := by
      intro y hy
      by_contra hlt
      push Not at hlt
      exact hxu.not_gt (Cut.no_split_holes reg hc hhole ⟨y, hy, hlt⟩ u huxs)
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨hall y hy, hge y hy⟩, hhole, huxs⟩

theorem Cut.split_selfNegativeSupport (hc : Cut x) (h : SelfNegativeSupport D N) :
    SelfNegativeSupport D (N.filter (· < x)) ∧ SelfNegativeSupport D (N.filter (x ≤ ·)) := by
  classical
  constructor
  · intro u hu
    obtain ⟨huN, hux⟩ := Finset.mem_filter.mp hu
    obtain ⟨xs, l, hall, hrf, huxs⟩ := h u huN
    have hlt : ∀ y ∈ xs, y < x := Cut.no_split_recurringFailure reg hc hrf ⟨u, huxs, hux⟩
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨hall y hy, hlt y hy⟩, hrf, huxs⟩
  · intro u hu
    obtain ⟨huN, hxu⟩ := Finset.mem_filter.mp hu
    obtain ⟨xs, l, hall, hrf, huxs⟩ := h u huN
    have hge : ∀ y ∈ xs, x ≤ y := by
      intro y hy
      by_contra hlt
      push Not at hlt
      exact hxu.not_gt (Cut.no_split_recurringFailure reg hc hrf ⟨y, hy, hlt⟩ u huxs)
    exact ⟨xs, l, fun y hy => Finset.mem_filter.mpr ⟨hall y hy, hge y hy⟩, hrf, huxs⟩

/-! ## 4. Eight-point and dual-escape laws for `Cut`-straddling `SelfNegativeSupport` -/

theorem SelfNegativeSupport.straddle_cut_card_ge_eight
    (h : SelfNegativeSupport D N) (hc : Cut x)
    (hlo : ∃ u ∈ N, u < x) (hhi : ∃ v ∈ N, x ≤ v) :
    8 ≤ N.card ∧
      ∃ m₁ ∈ N, ∃ m₂ ∈ N,
        m₁ < x ∧ x ≤ m₂ ∧
        EscapeAt D m₁ ∧ EscapeAt D m₂ ∧
        (crest reg)^[3] m₁ ≤ E m₁ ∧ (crest reg)^[3] m₂ ≤ E m₂ := by
  classical
  let Nlo := N.filter (· < x)
  let Nhi := N.filter (x ≤ ·)
  obtain ⟨hlo_self, hhi_self⟩ := Cut.split_selfNegativeSupport reg hc h
  obtain ⟨u, huN, hux⟩ := hlo
  obtain ⟨v, hvN, hxv⟩ := hhi
  have hlo_ne : Nlo.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨huN, hux⟩⟩
  have hhi_ne : Nhi.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨hvN, hxv⟩⟩
  have hdisj : Disjoint Nlo Nhi := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.not_gt (Finset.mem_filter.mp h1).2
  have hunion : Nlo ∪ Nhi = N := by
    ext z
    simp only [Nlo, Nhi, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases lt_or_ge z x with hlt | hge
      · exact .inl ⟨hz, hlt⟩
      · exact .inr ⟨hz, hge⟩
  have hcard_eq : N.card = Nlo.card + Nhi.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hc1 : 4 ≤ Nlo.card := hlo_self.card_ge_four reg hlo_ne
  have hc2 : 4 ≤ Nhi.card := hhi_self.card_ge_four reg hhi_ne
  obtain ⟨_, _, hesc1, _, htrip1, _, _, _⟩ := hlo_self.min_escape reg hlo_ne
  obtain ⟨_, _, hesc2, _, htrip2, _, _, _⟩ := hhi_self.min_escape reg hhi_ne
  have hm1_mem := Finset.mem_filter.mp (Nlo.min'_mem hlo_ne)
  have hm2_mem := Finset.mem_filter.mp (Nhi.min'_mem hhi_ne)
  exact ⟨by omega, Nlo.min' hlo_ne, hm1_mem.1, Nhi.min' hhi_ne, hm2_mem.1,
    hm1_mem.2, hm2_mem.2, hesc1, hesc2, htrip1, htrip2⟩

theorem SelfNegativeSupport.no_cut_between_of_card_lt_eight
    (h : SelfNegativeSupport D N) (ne : N.Nonempty) (hcard : N.card < 8)
    (hlo : N.min' ne < x) (hhi : x ≤ N.max' ne) :
    ¬ Cut x := by
  intro hc
  have hge := (SelfNegativeSupport.straddle_cut_card_ge_eight reg h hc
    ⟨N.min' ne, N.min'_mem ne, hlo⟩ ⟨N.max' ne, N.max'_mem ne, hhi⟩).1
  omega

theorem SelfNegativeSupport.no_stopped_between_of_card_lt_eight
    (h : SelfNegativeSupport D N) (ne : N.Nonempty) (hcard : N.card < 8)
    (hlo : N.min' ne < x) (hhi : x ≤ N.max' ne) :
    ¬ Stopped x :=
  fun hs => SelfNegativeSupport.no_cut_between_of_card_lt_eight reg h ne hcard hlo hhi
    (cut_of_stopped hs)

end CutSplitting

end LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting

#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.shortCut_of_three_tests
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.cut_iff_three_tests
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.crossing_of_empty
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.crossing_of_two
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.crossing_of_three
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.not_cut_iff_crossing
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.no_crossing_below_root
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.cut_of_eq_root
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.low_type_window
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.AtEnd.low_type_on_rootImage
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.at_end_below_terminalType_eq_D_of_no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.at_end_below_terminalType_eq_D_of_proper_limit
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.at_end_below_terminalType_eq_D_of_triple_crest_gt
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.Cut.no_split_holes
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.Cut.no_split_recurringFailure
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.Cut.no_split_varies
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.Cut.split_varyingSupport
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.Cut.split_selfPositiveSupport
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.Cut.split_selfNegativeSupport
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.SelfNegativeSupport.straddle_cut_card_ge_eight
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.SelfNegativeSupport.no_cut_between_of_card_lt_eight
#print axioms LogicUnity.CrossRepo.ImageCoreAtEndCutAndSupportSplitting.SelfNegativeSupport.no_stopped_between_of_card_lt_eight
