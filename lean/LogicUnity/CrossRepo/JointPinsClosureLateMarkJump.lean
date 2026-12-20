import LogicUnity.CrossRepo.JointPinsClosureInfiniteBand
import LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy

/-!
# Late-Mark `ForcedDrop` Elimination, Finite-Layer Pin Exclusion, and `(M*, a)` Jump

Connects `JointPinsClosureLastMotion` / `JointPinsClosureInfiniteBand` (`ProperBand.late_mark`,
`ProperBand.infinite`, `ProperBand.finite_touch`, `ProperBand.new_mark`) with
`JointPinsClosureFailingRowAnatomy` (`ForcedDrop`, `CanSlideBelowRoof`) at the least stuck
limit `M*` of a stage-one gap `S < C`:

1. **General mark-vs-drop incompatibility**: `Marked (Response n x y E E) (y n) M M`
   contradicts `ForcedDrop n x y M` whenever `∀ c < M, FixThrough c n x y`, hence forces
   `CanSlideBelowRoof n x y M`.
2. **Band separation**: for `a ⋖ p ⋖ b₁ ⋖ r₁` at a `ProperBand (o) d a p c t δ` of a
   `QuietObstruction`, `ProperBand.infinite` gives `r₁ < c` unconditionally.
3. **Late-roof failing rows at `M*`**: any isolated failing row `E n x y` at `d` with
   `r₁ < y n < δ` and a proper pin `d ≤ y j ≤ c` satisfies:
   - `Marked (Response n x y E E) (y n) d d` and `Marked (Response n x y E E) (y n) a a`,
   - `¬ForcedDrop n x y d` and `CanSlideBelowRoof n x y d`,
   - every proper pin `k < n` with `d ≤ y k` and `x k ≤ c` lies strictly beyond every
     finite successor of `a` (`a < x k`, `¬FiniteLayer a (x k)`, and `r₁ < x k`),
   - every `(< d)`-fixing response `f` on a finite set containing `{d, y j}` with `d < f d`
     jumps `d` completely across `(d, a)` (`a ≤ f d < x j`), and
   - every finite `F ⊆ Iio (y n)` admits a `(< d)`-fixing response `f` giving
     `PosCopy (x n) d F f` with `a ≤ f d < x j`.
4. **Tighter `RestartObstruction` version** (threshold `p < y n < δ` via `ProperBand.mark`)
   and **unconditional `S < C` gap package** splitting any failing row with a proper pin in
   `[M', c]` into the 3-step low-roof window `M' < y n ≤ r₁` versus the late-roof jump
   regime `r₁ < y n < δ₀`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureLateMarkJump

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit
open LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t δ M : Ω} {m n i j k : ℕ} {x y : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-! ### Helper: restriction and `(< M)`-fixing response extraction -/

private theorem response_restrict {F G : Finset Ω} {f : Ω → Ω}
    (hf : Response n x y E E G f) (hsub : F ⊆ G) :
    Response n x y E E F f :=
  ⟨fun u hu v hv => hf.mono u (hsub hu) v (hsub hv),
   fun u hu => hf.fix u (hsub hu),
   fun s hs hmem => hf.pin s hs (hsub hmem),
   fun u hu => hf.bound u (hsub hu),
   fun l u v e hmem => hf.keep l u v e fun s hs => ⟨hsub (hmem s hs).1, hsub (hmem s hs).2⟩⟩

private theorem exists_response_fixing_lt (e : E n x y)
    (hbelow : ∀ z < M, FixThrough z n x y)
    (F : Finset Ω) (hlow : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z < M → f z = z := by
  classical
  let Flt : Finset Ω := F.filter (· < M)
  by_cases hne : Flt.Nonempty
  · let z₀ := Flt.max' hne
    have hz₀ : z₀ < M := (Finset.mem_filter.mp (Finset.max'_mem Flt hne)).2
    obtain ⟨f, hf, hfix⟩ := hbelow z₀ hz₀ F hlow
    refine ⟨f, hf, fun z hz hzM => hfix z hz ?_⟩
    exact Finset.le_max' Flt z (Finset.mem_filter.mpr ⟨hz, hzM⟩)
  · obtain ⟨f, hf⟩ := e.respond F hlow
    refine ⟨f, hf, fun z hz hzM => ?_⟩
    exact absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzM⟩⟩ hne

/-! ### 1. General `Marked` vs `ForcedDrop` / `CanSlideBelowRoof` -/

/-- `Marked (Response n x y E E) (y n) M M` unconditionally contradicts `ForcedDrop n x y M`
whenever `FixThrough z n x y` holds for all `z < M`. -/
theorem not_forcedDrop_of_marked (e : E n x y)
    (hbelow : ∀ z < M, FixThrough z n x y)
    (hmark : Marked (Response n x y E E) (y n) M M) :
    ¬ForcedDrop n x y M := by
  classical
  rintro ⟨F, hFlow, hMF, hdrop⟩
  obtain ⟨A, hAlow, hAmark⟩ := hmark
  let G := F ∪ A
  have hGlow : ∀ z ∈ G, z < y n := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzF | hzA
    · exact hFlow z hzF
    · exact hAlow z hzA
  obtain ⟨f, hf, hfix⟩ := exists_response_fixing_lt e hbelow G hGlow
  have hlt : f M < M :=
    hdrop f (response_restrict hf Finset.subset_union_left)
      (fun z hz hzM => hfix z (Finset.mem_union_left A hz) hzM)
  have hge : M ≤ f M := hAmark G f hf Finset.subset_union_right
  exact hlt.not_ge hge

/-- Under isolated `FixThrough` failure at `M`, `Marked (Response n x y E E) (y n) M M`
forces `CanSlideBelowRoof n x y M`. -/
theorem canSlideBelowRoof_of_marked (e : E n x y)
    (hbelow : ∀ z < M, FixThrough z n x y)
    (hfail : ¬FixThrough M n x y)
    (hmark : Marked (Response n x y E E) (y n) M M) :
    CanSlideBelowRoof n x y M :=
  ((failing_row_drop_or_slide hfail).1).resolve_left
    (not_forcedDrop_of_marked e hbelow hmark)

/-! ### 2. Unconditional band separation `r₁ < c` at a `QuietObstruction` -/

/-- At a `ProperBand (o) d a p c t δ` of a `QuietObstruction`, any three-step finite chain
`a ⋖ p ⋖ b₁ ⋖ r₁` lies strictly below the band top `c`. -/
theorem properBand_three_steps_lt_c (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) {b₁ r₁ : Ω} (w : p ⋖ b₁) (s' : b₁ ⋖ r₁) :
    r₁ < c := by
  have hfin : FiniteLayer a r₁ := (((FiniteLayer.base a).next B.step).next w).next s'
  have hac : a ≤ c := B.step.lt.le.trans B.low
  by_contra hle
  push Not at hle
  exact B.infinite hreg U (hfin.lower hac hle)

/-! ### 3. Late-roof failing rows at a `QuietObstruction` / least stuck limit -/

/-- For an isolated failing row at `d` with `y n < δ` and `Marked ... d d`, every proper pin
`k < n` with `d ≤ y k` and `x k ≤ c` lies strictly beyond every finite successor of `a`. -/
theorem marked_failing_row_pin_beyond_finite_layer (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (e : E n x y)
    (hbelow : ∀ z < d, FixThrough z n x y) (hfail : ¬FixThrough d n x y)
    (ha_le : a ≤ y n) (v : y n < δ)
    (hmark : Marked (Response n x y E E) (y n) d d)
    (hk : k < n) (hdyk : d ≤ y k) (hxkc : x k ≤ c) :
    a < x k ∧ ¬FiniteLayer a (x k) := by
  have hdxk : d ≤ x k := fixThrough_below_pin_ge_of_ge e hbelow hk hdyk
  have haxk : a ≤ x k := by
    by_contra hlt
    push Not at hlt
    exact hfail (B.first.hold hreg e ha_le v hk hdxk hlt hmark).2
  have hnotfin : ¬FiniteLayer a (x k) := by
    intro hfin
    exact hfail (B.finite_touch hreg U e v hk haxk hxkc hfin hmark).2
  have hne : a ≠ x k := fun hEq => hnotfin (hEq ▸ FiniteLayer.base a)
  exact ⟨lt_of_le_of_ne haxk hne, hnotfin⟩

/-- Any `(< d)`-fixing response `f` on a finite set containing `{d, y j}` with `d < f d`
must jump `d` completely across `(d, a)` (`a ≤ f d < x j`) whenever `d ≤ y j ≤ c` and
`a < x j`. -/
theorem response_jumps_over_a (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (e : E n x y)
    (hj : j < n) (hdyj : d ≤ y j) (hyjc : y j ≤ c) (haxj : a < x j)
    {F : Finset Ω} {f : Ω → Ω}
    (hf : Response n x y E E F f) (hdF : d ∈ F) (hyjF : y j ∈ F)
    (hup : d < f d) :
    a ≤ f d ∧ f d < x j := by
  have hfyj : f (y j) = x j := hf.pin j hj.le hyjF
  have hdyj_lt : d < y j := B.first.lt.trans (haxj.trans_le (e.shape.le j hj.le))
  have hfd_lt_xj : f d < x j := hfyj ▸ hf.mono d hdF (y j) hyjF hdyj_lt
  have hR : Reach d (y j) :=
    (U.limit.reach hreg U.lt.le).2.lower hdyj (hyjc.trans B.high)
  have hRf : Reach (f d) (f (y j)) := hf.keep _ _ _ hR (fun _ _ => ⟨hdF, hyjF⟩)
  rw [hfyj] at hRf
  have ha_le : a ≤ f d := by
    by_contra hlt
    push Not at hlt
    exact (ProperEnd.liftable_quiet hreg B.first U).zero (f d) hup hlt
      (hRf.lower hlt.le haxj.le)
  exact ⟨ha_le, hfd_lt_xj⟩

/-- Full late-roof failing-row elimination and `(d, a)`-jump theorem at a `QuietObstruction`
with `BelowStuckLimitDichotomy` (such as the least stuck limit `M*`). -/
theorem late_failing_row_jump (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : BelowStuckLimitDichotomy hreg q d t δ)
    (M : Motion (o) p d a) {b₁ r₁ : Ω} (w : p ⋖ b₁) (s' : b₁ ⋖ r₁)
    (e : E n x y)
    (hbelow : ∀ z < d, FixThrough z n x y) (hfail : ¬FixThrough d n x y)
    (h : r₁ < y n) (v : y n < δ)
    (hj : j < n) (hdyj : d ≤ y j) (hyjc : y j ≤ c) :
    Marked (Response n x y E E) (y n) d d ∧
    Marked (Response n x y E E) (y n) a a ∧
    ¬ForcedDrop n x y d ∧
    CanSlideBelowRoof n x y d ∧
    (∀ k < n, d ≤ y k → x k ≤ c → a < x k ∧ ¬FiniteLayer a (x k) ∧ r₁ < x k) ∧
    (∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ a ≤ f d ∧ f d < x j) := by
  classical
  have ha_lt_r₁ : a < r₁ := B.step.lt.trans (w.lt.trans s'.lt)
  have ha_le_yn : a ≤ y n := (ha_lt_r₁.trans h).le
  have hmark_d : Marked (Response n x y E E) (y n) d d :=
    B.late_mark hreg U K M w s' e h v hj hdyj hyjc
  have hnotdrop : ¬ForcedDrop n x y d := not_forcedDrop_of_marked e hbelow hmark_d
  have hslide : CanSlideBelowRoof n x y d := canSlideBelowRoof_of_marked e hbelow hfail hmark_d
  have hfin_r₁ : FiniteLayer a r₁ := (((FiniteLayer.base a).next B.step).next w).next s'
  have hpins : ∀ k < n, d ≤ y k → x k ≤ c → a < x k ∧ ¬FiniteLayer a (x k) ∧ r₁ < x k := by
    intro k hk hdyk hxkc
    obtain ⟨haxk, hnotfin⟩ :=
      marked_failing_row_pin_beyond_finite_layer hreg B U e hbelow hfail ha_le_yn v hmark_d
        hk hdyk hxkc
    have hr₁_lt : r₁ < x k := by
      by_contra hle
      push Not at hle
      exact hnotfin (hfin_r₁.lower haxk.le hle)
    exact ⟨haxk, hnotfin, hr₁_lt⟩
  have hxjc : x j ≤ c := (e.shape.le j hj.le).trans hyjc
  obtain ⟨haxj, _, _⟩ := hpins j hj hdyj hxjc
  have hmark_a : Marked (Response n x y E E) (y n) a a :=
    B.new_mark hreg U e hj haxj.le hyjc hmark_d
  have hpos : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ a ≤ f d ∧ f d < x j := by
    intro F hFlow
    have hyjn : y j < y n := e.shape.right j n hj le_rfl
    have hd_lt_yn : d < y n := hdyj.trans_lt hyjn
    let G := insert d (insert (y j) F)
    have hGlow : ∀ z ∈ G, z < y n := by
      intro z hz
      simp only [G, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      exacts [hd_lt_yn, hyjn, hFlow z hz]
    obtain ⟨f, hf, hfix, hup⟩ := hslide G hGlow (by simp [G])
    obtain ⟨ha_le_fd, hfd_lt_xj⟩ :=
      response_jumps_over_a hreg B U e hj hdyj hyjc haxj hf (by simp [G]) (by simp [G]) hup
    have hsub : F ⊆ G := fun z hz => by simp [G, hz]
    have hfF : Response n x y E E F f := response_restrict hf hsub
    refine ⟨f, hfF, ⟨hfF.mono, fun z hz hzd => hfix z (hsub hz) hzd, hfF.bound, hfF.keep⟩,
      ha_le_fd, hfd_lt_xj⟩
  exact ⟨hmark_d, hmark_a, hnotdrop, hslide, hpins, hpos⟩

/-! ### 4. Tighter `RestartObstruction` threshold (`p < y n < δ`) -/

include hreg in
/-- Every `RestartObstruction` is in particular a `QuietObstruction`. -/
theorem restartObstruction_toQuietObstruction (U : RestartObstruction q d t δ) :
    QuietObstruction q d t δ :=
  ⟨⟨U.base, U.limit, U.lt, fun _ _ _ e h v _ j g l => U.quiet hreg e h v j g l⟩,
    U.minimal, U.moving, U.stuck, U.far⟩

/-- At a `RestartObstruction`, `ProperBand.mark` lowers the threshold from `r₁ < y n` to
`p < y n`: any isolated failing row with `p < y n < δ` and a proper pin `d ≤ y j ≤ c`
eliminates `ForcedDrop`, forces `CanSlideBelowRoof`, excludes all finite-layer high pins,
marks `a`, and jumps `d` across `(d, a)`. -/
theorem restart_failing_row_jump (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (hbelow : ∀ z < d, FixThrough z n x y) (hfail : ¬FixThrough d n x y)
    (hp : p < y n) (v : y n < δ)
    (hj : j < n) (hdyj : d ≤ y j) (hyjc : y j ≤ c) :
    Marked (Response n x y E E) (y n) d d ∧
    Marked (Response n x y E E) (y n) a a ∧
    ¬ForcedDrop n x y d ∧
    CanSlideBelowRoof n x y d ∧
    (∀ k < n, d ≤ y k → x k ≤ c → a < x k ∧ ¬FiniteLayer a (x k)) ∧
    (∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ a ≤ f d ∧ f d < x j) := by
  classical
  have Uq : QuietObstruction q d t δ := restartObstruction_toQuietObstruction hreg U
  have ha_le_yn : a ≤ y n := (B.step.lt.trans hp).le
  have hmark_d : Marked (Response n x y E E) (y n) d d :=
    B.mark hreg U e hp v hj hdyj hyjc
  have hnotdrop : ¬ForcedDrop n x y d := not_forcedDrop_of_marked e hbelow hmark_d
  have hslide : CanSlideBelowRoof n x y d := canSlideBelowRoof_of_marked e hbelow hfail hmark_d
  have hpins : ∀ k < n, d ≤ y k → x k ≤ c → a < x k ∧ ¬FiniteLayer a (x k) := fun k hk hdyk hxkc =>
    marked_failing_row_pin_beyond_finite_layer hreg B Uq e hbelow hfail ha_le_yn v hmark_d
      hk hdyk hxkc
  have hxjc : x j ≤ c := (e.shape.le j hj.le).trans hyjc
  obtain ⟨haxj, _⟩ := hpins j hj hdyj hxjc
  have hmark_a : Marked (Response n x y E E) (y n) a a :=
    B.new_mark hreg Uq e hj haxj.le hyjc hmark_d
  have hpos : ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ a ≤ f d ∧ f d < x j := by
    intro F hFlow
    have hyjn : y j < y n := e.shape.right j n hj le_rfl
    have hd_lt_yn : d < y n := hdyj.trans_lt hyjn
    let G := insert d (insert (y j) F)
    have hGlow : ∀ z ∈ G, z < y n := by
      intro z hz
      simp only [G, Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      exacts [hd_lt_yn, hyjn, hFlow z hz]
    obtain ⟨f, hf, hfix, hup⟩ := hslide G hGlow (by simp [G])
    obtain ⟨ha_le_fd, hfd_lt_xj⟩ :=
      response_jumps_over_a hreg B Uq e hj hdyj hyjc haxj hf (by simp [G]) (by simp [G]) hup
    have hsub : F ⊆ G := fun z hz => by simp [G, hz]
    have hfF : Response n x y E E F f := response_restrict hf hsub
    refine ⟨f, hfF, ⟨hfF.mono, fun z hz hzd => hfix z (hsub hz) hzd, hfF.bound, hfF.keep⟩,
      ha_le_fd, hfd_lt_xj⟩
  exact ⟨hmark_d, hmark_a, hnotdrop, hslide, hpins, hpos⟩

/-! ### 5. Unconditional `S < C` gap package at the least stuck limit `M*` -/

/-- Unconditionally from a stage-one gap `S < C`, the least stuck limit `M'` carries a
three-step finite chain `a ⋖ p ⋖ b₁ ⋖ r₁ < c ≤ t₀ < δ₀ ≤ S` such that every isolated
failing row at `M'` with `y n < δ₀` and a proper pin `M' ≤ y j ≤ c` falls into either:
- the narrow low-roof window `M' < y n ≤ r₁`, or
- the late-roof jump regime `r₁ < y n < δ₀`, where `ForcedDrop` is impossible,
  `CanSlideBelowRoof` holds, `M'` and `a` are both marked, every proper pin `M' ≤ y k`
  with `x k ≤ c` satisfies `r₁ < x k ∧ ¬FiniteLayer a (x k)`, and every finite `F` below
  `y n` admits a `PosCopy (x n) M' F f` jumping `M'` across `(M', a)` into `[a, x j)`. -/
theorem gap_stuck_limit_late_failing_row_package (gap : S < C) :
    ∃ δ₀ q₀ t₀ M' a p b₁ r₁ c,
      δ₀ ≤ S ∧
      a ⋖ p ∧ p ⋖ b₁ ∧ b₁ ⋖ r₁ ∧ r₁ < c ∧ c ≤ t₀ ∧ t₀ < δ₀ ∧
      ProperBand (o) M' a p c t₀ δ₀ ∧
      QuietObstruction q₀ M' t₀ δ₀ ∧
      BelowStuckLimitDichotomy hreg q₀ M' t₀ δ₀ ∧
      Motion (o) p M' a ∧
      ∀ n (x y : ℕ → Ω), E n x y →
        (∀ z < M', FixThrough z n x y) → ¬FixThrough M' n x y →
        y n < δ₀ → ∀ j < n, M' ≤ y j → y j ≤ c →
        (M' < y n ∧ y n ≤ r₁) ∨
        (r₁ < y n ∧
         Marked (Response n x y E E) (y n) M' M' ∧
         Marked (Response n x y E E) (y n) a a ∧
         ¬ForcedDrop n x y M' ∧
         CanSlideBelowRoof n x y M' ∧
         (∀ k < n, M' ≤ y k → x k ≤ c → a < x k ∧ ¬FiniteLayer a (x k) ∧ r₁ < x k) ∧
         (∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
           ∃ f, Response n x y E E F f ∧ PosCopy (x n) M' F f ∧ a ≤ f M' ∧ f M' < x j)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨δ₀, q₀, t₀, M', a, p, c, hδ₀, _, _, dich, Q, B, mot⟩ :=
    stuck_limit_properBand_in_gap hreg gap
  obtain ⟨b₁, w⟩ := exists_covBy_of_noMaxOrder p
  obtain ⟨r₁, s'⟩ := exists_covBy_of_noMaxOrder b₁
  have hr₁c : r₁ < c := properBand_three_steps_lt_c hreg B Q w s'
  refine ⟨δ₀, q₀, t₀, M', a, p, b₁, r₁, c, hδ₀, B.step, w, s', hr₁c, B.high, Q.base.bound,
    B, Q, dich, mot, ?_⟩
  intro n x y e hbelow hfail hv j hj hMyj hyjc
  rcases le_or_gt (y n) r₁ with hle | hgt
  · exact Or.inl ⟨fixThrough_below_lt_roof e hbelow hfail, hle⟩
  · right
    obtain ⟨hmd, hma, hnd, hsl, hpins, hpos⟩ :=
      late_failing_row_jump hreg B Q dich mot w s' e hbelow hfail hgt hv hj hMyj hyjc
    exact ⟨hgt, hmd, hma, hnd, hsl, hpins, hpos⟩

end LogicUnity.CrossRepo.JointPinsClosureLateMarkJump

#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.not_forcedDrop_of_marked
#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.canSlideBelowRoof_of_marked
#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.properBand_three_steps_lt_c
#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.marked_failing_row_pin_beyond_finite_layer
#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.response_jumps_over_a
#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.late_failing_row_jump
#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.restartObstruction_toQuietObstruction
#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.restart_failing_row_jump
#print axioms LogicUnity.CrossRepo.JointPinsClosureLateMarkJump.gap_stuck_limit_late_failing_row_package
