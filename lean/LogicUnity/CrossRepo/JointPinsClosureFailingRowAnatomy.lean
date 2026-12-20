import LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower

/-!
# Exact Pin-Splitting, Roof Elimination, and Response-Direction Dichotomy for the Isolated Failing Row

Continuing directly from `JointPinsClosureLeastBoundTower` (`stuck_regionLimit_failing_row`
and `least_bound_tower_obstruction_in_gap`), we analyze the internal anatomy of any row
`E n x y` satisfying the isolated `FixThrough` failure condition
`(∀ c < M, FixThrough c n x y) ∧ ¬FixThrough M n x y`:

1. **General pin-splitting and non-triviality laws**:
   - `M < y n` automatically;
   - every proper pin with `x k < M` is fixed (`x k = y k ∧ y k < M`);
   - no proper pin equals `M` (`∀ k < n, y k ≠ M`), so `M ≤ y k → M ≤ x k ∧ M < y k`;
   - the bottom source satisfies `x 0 ≤ M`;
   - any proper pin `M ≤ y j` forces the source roof strictly above `M` (`M < x n`);
   - whenever `M ≤ x n`, there is a moving pin at or above `M` (`∃ k ≤ n, M ≤ x k ∧ x k < y k`),
     and when `x n = y n` this moving pin is proper (`k < n`);
   - when `∃ j < n, M ≤ y j`, there is a least high pin `k₀ < n` cleanly splitting the row
     into fixed pins `< M` (for `k < k₀`) and pins `≥ M` (for `k₀ ≤ k < n`).

2. **Mutually exclusive response-direction dichotomy (`ForcedDrop` vs `CanSlideBelowRoof`)**:
   - Either `ForcedDrop n x y M` (some finite `F` below `y n` with `M ∈ F` forces every
     `(< M)`-fixing response to satisfy `f M < M`), or `CanSlideBelowRoof n x y M`
     (every finite `F` below `y n` with `M ∈ F` admits a `(< M)`-fixing response with
     `M < f M`), and never both.
   - Under `ForcedDrop`, the drop of `M` is cofinal below `M`: for every `G` below `y n`
     and every `c < M`, there is a response fixing `≤ c` with `c < f M < M`.
   - Any proper pin with `x k = M` unconditionally forces `ForcedDrop`.
   - Under `CanSlideBelowRoof`, every proper pin `M ≤ y k` has a strict source gap `M < x k`;
     when `0 < n`, the bottom pin is strictly fixed below `M` (`x 0 = y 0 < M`, hence `0 < k₀`);
     and for every `G` below `y n` with `M ∈ G` and every high pin `M ≤ y k`, there is a
     `PosCopy (x n) M G f` with `M < f M < x k`.

3. **Refinement at a stuck `RegionLimit` and in the `S < C` gap**:
   - Because `q₀ < M < x n`, the `x n ≤ q₀` branch in `stuck_regionLimit_failing_row` is
     eliminated outright: the failing row satisfies either `(M < x n ∧ y n ≤ t)` or
     `(x n = b ∧ y n = b)`.
   - In the `y n = b` case, the failing row has a proper moving pin `k < n` with
     `M ≤ x k < y k ≤ t`, and every response on a finite set containing `{M, t}` preserves
     `Reach (f M) (f t)`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t δ M : Ω} {m n s i k : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg

/-! ### Helper: restricting a `Response` and extracting `Reach` -/

private theorem response_restrict {F G : Finset Ω} {f : Ω → Ω}
    (hf : Response n x y E E G f) (hsub : F ⊆ G) :
    Response n x y E E F f :=
  ⟨fun u hu v hv => hf.mono u (hsub hu) v (hsub hv),
   fun u hu => hf.fix u (hsub hu),
   fun j hj hmem => hf.pin j hj (hsub hmem),
   fun u hu => hf.bound u (hsub hu),
   fun m u v e hmem => hf.keep m u v e fun j hj => ⟨hsub (hmem j hj).1, hsub (hmem j hj).2⟩⟩

private theorem response_reach {F : Finset Ω} {f : Ω → Ω}
    (hf : Response n x y E E F f) {u v : Ω} (hu : u ∈ F) (hv : v ∈ F) (huv : Reach u v) :
    Reach (f u) (f v) := by
  have hkeep := hf.keep 0 (fun _ => u) (fun _ => v) huv (fun _ _ => ⟨hu, hv⟩)
  exact hkeep

private theorem exists_response_fixing_lt (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y)
    (F : Finset Ω) (hlow : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z < M → f z = z := by
  classical
  let Flt : Finset Ω := F.filter (· < M)
  by_cases hne : Flt.Nonempty
  · let c := Flt.max' hne
    have hcM : c < M := (Finset.mem_filter.mp (Finset.max'_mem Flt hne)).2
    obtain ⟨f, hf, hfix⟩ := hbelow c hcM F hlow
    refine ⟨f, hf, fun z hz hzM => hfix z hz ?_⟩
    exact Finset.le_max' Flt z (Finset.mem_filter.mpr ⟨hz, hzM⟩)
  · obtain ⟨f, hf⟩ := e.respond F hlow
    refine ⟨f, hf, fun z hz hzM => ?_⟩
    exact absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzM⟩⟩ hne

/-! ### 1. General `FixThrough` pin-splitting and non-triviality laws -/

/-- If `FixThrough c n x y` holds for all `c < M` and fails at `M`, then `M < y n`. -/
theorem fixThrough_below_lt_roof (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y) :
    M < y n := by
  by_contra hle
  push Not at hle
  apply hfail
  intro F hlow
  obtain ⟨f, hf, hfix⟩ := exists_response_fixing_lt e hbelow F hlow
  exact ⟨f, hf, fun z hz _ => hfix z hz ((hlow z hz).trans_le hle)⟩

/-- If `FixThrough c n x y` holds for all `c < M`, then every proper pin with `x k < M` is
fixed (`x k = y k ∧ y k < M`). -/
theorem fixThrough_below_pin_fixed (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hk : k < n) (hxk : x k < M) :
    x k = y k ∧ y k < M := by
  classical
  have hykn : y k < y n := e.shape.right k n hk le_rfl
  have hxyn : x k ≤ y k := e.shape.le k hk.le
  obtain ⟨f, hf, hfix⟩ := hbelow (x k) hxk {x k, y k} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxyn.trans_lt hykn
    · exact hykn)
  have hfx : f (x k) = x k := hfix (x k) (by simp) le_rfl
  have hfy : f (y k) = x k := hf.pin k hk.le (by simp)
  have heq : x k = y k := by
    rcases hxyn.eq_or_lt with h | hlt
    · exact h
    · exact absurd (hfx ▸ hfy ▸ hf.mono (x k) (by simp) (y k) (by simp) hlt) (lt_irrefl _)
  exact ⟨heq, heq ▸ hxk⟩

/-- Contrapositive of `fixThrough_below_pin_fixed`: any proper pin with `M ≤ y k` has `M ≤ x k`. -/
theorem fixThrough_below_pin_ge_of_ge (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hk : k < n) (hMyk : M ≤ y k) :
    M ≤ x k := by
  by_contra hlt
  push Not at hlt
  exact (not_lt_of_ge hMyk) (fixThrough_below_pin_fixed e hbelow hk hlt).2

/-- If `FixThrough c n x y` holds for all `c < M` and fails at `M`, then no proper target pin
equals `M`. -/
theorem fixThrough_below_pin_ne (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y)
    (hk : k < n) : y k ≠ M := by
  classical
  intro hyk
  apply hfail
  intro F hlow
  have hMlt : M < y n := hyk ▸ e.shape.right k n hk le_rfl
  let B := insert M F
  have hBlow : ∀ z ∈ B, z < y n := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzF
    · exact hMlt
    · exact hlow z hzF
  obtain ⟨f, hf, hfix⟩ := exists_response_fixing_lt e hbelow B hBlow
  have hxk_le : x k ≤ M := hyk ▸ e.shape.le k hk.le
  have hxk_ge : M ≤ x k := fixThrough_below_pin_ge_of_ge e hbelow hk hyk.ge
  have hxk_eq : x k = M := le_antisymm hxk_le hxk_ge
  have hfM : f M = M := by
    have hmem : y k ∈ B := hyk ▸ Finset.mem_insert_self M F
    simpa [hyk, hxk_eq] using hf.pin k hk.le hmem
  refine ⟨f, response_restrict hf (Finset.subset_insert M F), fun z hz hzM => ?_⟩
  rcases hzM.eq_or_lt with rfl | hzlt
  · exact hfM
  · exact hfix z (Finset.mem_insert_of_mem hz) hzlt

/-- Combining `fixThrough_below_pin_ge_of_ge` and `fixThrough_below_pin_ne`:
any proper pin with `M ≤ y k` satisfies `M ≤ x k ∧ M < y k`. -/
theorem fixThrough_below_pin_gt_of_ge (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y)
    (hk : k < n) (hMyk : M ≤ y k) :
    M ≤ x k ∧ M < y k :=
  ⟨fixThrough_below_pin_ge_of_ge e hbelow hk hMyk,
   lt_of_le_of_ne hMyk (fixThrough_below_pin_ne e hbelow hfail hk).symm⟩

/-- Failure of `FixThrough M n x y` forces `x 0 ≤ M`. -/
theorem fixThrough_below_bot_le (e : E n x y) (hfail : ¬FixThrough M n x y) :
    x 0 ≤ M := by
  by_contra hlt
  push Not at hlt
  apply hfail
  intro F hlow
  obtain ⟨f, hf⟩ := e.respond F hlow
  exact ⟨f, hf, fun z hz hzM => hf.fix z hz (hzM.trans_lt hlt)⟩

/-- If the failing row has a proper pin `M ≤ y j`, then its source roof satisfies `M < x n`. -/
theorem fixThrough_below_source_roof_gt (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y)
    (hj : i < n) (hMy : M ≤ y i) :
    M < x n :=
  (fixThrough_below_pin_ge_of_ge e hbelow hj hMy).trans_lt (e.shape.left i n hj le_rfl)

/-- If every pin `k ≤ n` is fixed (`x k = y k`), then `FixThrough q n x y` holds for all `q`
(witnessed by `id`). -/
theorem fixThrough_of_all_eq (hall : ∀ k ≤ n, x k = y k) (q : Ω) :
    FixThrough q n x y := by
  intro F hlow
  refine ⟨id, ⟨fun _ _ _ _ h => h, fun _ _ _ => rfl, fun k hk _ => (hall k hk).symm,
    fun u hu => (hall n le_rfl).symm ▸ hlow u hu, fun _ _ _ e _ => e⟩,
    fun _ _ _ => rfl⟩

/-- Any row failing `FixThrough M` with `FixThrough (< M)` and `M ≤ x n` has a moving pin
at or above `M`. -/
theorem fixThrough_below_exists_moving_ge (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y)
    (hMxn : M ≤ x n) :
    ∃ k ≤ n, M ≤ x k ∧ x k < y k := by
  by_contra hno
  push Not at hno
  apply hfail
  apply fixThrough_of_all_eq
  intro k hk
  rcases hk.eq_or_lt with rfl | hklt
  · exact le_antisymm (e.shape.le k le_rfl) (hno k le_rfl hMxn)
  · by_cases hxk : x k < M
    · exact (fixThrough_below_pin_fixed e hbelow hklt hxk).1
    · push Not at hxk
      exact le_antisymm (e.shape.le k hk) (hno k hk hxk)

/-- If in addition `x n = y n`, the moving pin at or above `M` is strictly proper (`k < n`). -/
theorem fixThrough_below_exists_proper_moving_ge (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y)
    (hMxn : M ≤ x n) (hxyn : x n = y n) :
    ∃ k < n, M ≤ x k ∧ x k < y k := by
  obtain ⟨k, hk, hMxk, hlt⟩ := fixThrough_below_exists_moving_ge e hbelow hfail hMxn
  rcases hk.eq_or_lt with rfl | hklt
  · exact absurd (hxyn ▸ hlt) (lt_irrefl _)
  · exact ⟨k, hklt, hMxk, hlt⟩

/-- When a failing row has a proper pin `M ≤ y i`, there is a least high pin `k₀ < n` cleanly
splitting the proper pins into fixed pins `< M` (below `k₀`) and pins `≥ M` (from `k₀` to `n - 1`). -/
theorem fixThrough_below_least_high_pin (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y)
    (hi : i < n) (hMyi : M ≤ y i) :
    ∃ k₀ < n,
      (∀ k < k₀, x k = y k ∧ y k < M) ∧
      (∀ k, k₀ ≤ k → k < n → M ≤ x k ∧ M < y k) := by
  classical
  have hex : ∃ j, j < n ∧ M ≤ y j := ⟨i, hi, hMyi⟩
  let k₀ := Nat.find hex
  have hk₀_spec : k₀ < n ∧ M ≤ y k₀ := Nat.find_spec hex
  refine ⟨k₀, hk₀_spec.1, ?_, ?_⟩
  · intro k hk
    have hnot : ¬(k < n ∧ M ≤ y k) := Nat.find_min hex hk
    have hkn : k < n := hk.trans hk₀_spec.1
    have hyklt : y k < M := lt_of_not_ge fun hge => hnot ⟨hkn, hge⟩
    exact fixThrough_below_pin_fixed e hbelow hkn ((e.shape.le k hkn.le).trans_lt hyklt)
  · intro k hk₀k hkn
    have hMyk : M ≤ y k := by
      rcases hk₀k.eq_or_lt with rfl | hlt
      · exact hk₀_spec.2
      · exact hk₀_spec.2.trans (e.shape.right k₀ k hlt hkn.le).le
    exact fixThrough_below_pin_gt_of_ge e hbelow hfail hkn hMyk

/-! ### 2. Mutually exclusive response-direction dichotomy (`ForcedDrop` vs `CanSlideBelowRoof`) -/

/-- Some finite test set `F` below `y n` with `M ∈ F` forces every `(< M)`-fixing response to
strictly drop `M` (`f M < M`). -/
def ForcedDrop (n : ℕ) (x y : ℕ → Ω) (M : Ω) : Prop :=
  ∃ F : Finset Ω, (∀ z ∈ F, z < y n) ∧ M ∈ F ∧
    ∀ f, Response n x y E E F f → (∀ z ∈ F, z < M → f z = z) → f M < M

/-- Every finite test set `F` below `y n` with `M ∈ F` admits a `(< M)`-fixing response that
strictly pushes `M` upward (`M < f M`). -/
def CanSlideBelowRoof (n : ℕ) (x y : ℕ → Ω) (M : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) → M ∈ F →
    ∃ f, Response n x y E E F f ∧ (∀ z ∈ F, z < M → f z = z) ∧ M < f M

/-- `ForcedDrop` and `CanSlideBelowRoof` are mutually exclusive. -/
theorem not_forcedDrop_and_canSlideBelowRoof :
    ¬(ForcedDrop n x y M ∧ CanSlideBelowRoof n x y M) := by
  rintro ⟨⟨F, hlow, hMF, hdrop⟩, hslide⟩
  obtain ⟨f, hf, hfix, hup⟩ := hslide F hlow hMF
  exact (hdrop f hf hfix).not_gt hup

/-- Under isolated failure at `M`, every failing row satisfies either `ForcedDrop` or
`CanSlideBelowRoof`, and never both. -/
theorem failing_row_drop_or_slide
    (hfail : ¬FixThrough M n x y) :
    (ForcedDrop n x y M ∨ CanSlideBelowRoof n x y M) ∧
    ¬(ForcedDrop n x y M ∧ CanSlideBelowRoof n x y M) := by
  classical
  refine ⟨?_, not_forcedDrop_and_canSlideBelowRoof⟩
  by_cases hslide : CanSlideBelowRoof n x y M
  · exact Or.inr hslide
  · left
    unfold CanSlideBelowRoof at hslide
    push Not at hslide
    obtain ⟨F₁, hlow₁, hMF₁, hle₁⟩ := hslide
    have hfail' : ∃ F₀ : Finset Ω, (∀ z ∈ F₀, z < y n) ∧
        ∀ f, Response n x y E E F₀ f → ∃ z ∈ F₀, z ≤ M ∧ f z ≠ z := by
      unfold FixThrough at hfail
      push Not at hfail
      exact hfail
    obtain ⟨F₀, hlow₀, hmove₀⟩ := hfail'
    let F := F₀ ∪ F₁
    have hlow : ∀ z ∈ F, z < y n := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz0 | hz1
      · exact hlow₀ z hz0
      · exact hlow₁ z hz1
    have hMF : M ∈ F := Finset.mem_union_right F₀ hMF₁
    refine ⟨F, hlow, hMF, fun f hf hfix => ?_⟩
    have hle : f M ≤ M :=
      hle₁ f (response_restrict hf Finset.subset_union_right)
        (fun z hz hzM => hfix z (Finset.mem_union_right F₀ hz) hzM)
    have hne : f M ≠ M := by
      intro hEq
      obtain ⟨z, hz0, hzM, hfz⟩ := hmove₀ f (response_restrict hf Finset.subset_union_left)
      rcases hzM.eq_or_lt with rfl | hzlt
      · exact hfz hEq
      · exact hfz (hfix z (Finset.mem_union_left F₁ hz0) hzlt)
    exact lt_of_le_of_ne hle hne

/-- Under `ForcedDrop`, the drop of `M` is cofinal below `M`: for every finite `G` below `y n`
and every `c < M`, there is a response on `insert M (insert c G)` fixing `≤ c` with
`c < f M < M`. -/
theorem forcedDrop_cofinal (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hdrop : ForcedDrop n x y M)
    (G : Finset Ω) (hGlow : ∀ z ∈ G, z < y n) (hcM : c < M) :
    ∃ f, Response n x y E E (insert M (insert c G)) f ∧
      (∀ z ∈ insert M (insert c G), z ≤ c → f z = z) ∧
      c < f M ∧ f M < M := by
  classical
  obtain ⟨F, hFlow, hMF, hFdrop⟩ := hdrop
  have hMlt : M < y n := hFlow M hMF
  let G' := insert M (insert c G)
  have hG'low : ∀ z ∈ G', z < y n := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hMlt
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hcM.trans hMlt
      · exact hGlow z hz
  let B := F ∪ G'
  have hBlow : ∀ z ∈ B, z < y n := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzF | hzG
    · exact hFlow z hzF
    · exact hG'low z hzG
  obtain ⟨f, hf, hfix⟩ := exists_response_fixing_lt e hbelow B hBlow
  have hfM_lt : f M < M :=
    hFdrop f (response_restrict hf Finset.subset_union_left)
      (fun z hz hzM => hfix z (Finset.mem_union_left G' hz) hzM)
  have hcB : c ∈ B := Finset.mem_union_right F (Finset.mem_insert_of_mem (Finset.mem_insert_self c G))
  have hMB : M ∈ B := Finset.mem_union_right F (Finset.mem_insert_self M (insert c G))
  have hfc : f c = c := hfix c hcB hcM
  have hcfM : c < f M := hfc ▸ hf.mono c hcB M hMB hcM
  refine ⟨f, response_restrict hf Finset.subset_union_right, ?_, hcfM, hfM_lt⟩
  intro z hz hzc
  exact hfix z (Finset.mem_union_right F hz) (hzc.trans_lt hcM)

/-- Any proper pin with `x k = M` and `M < y k` forces `ForcedDrop` outright (using `{M, y k}`). -/
theorem forcedDrop_of_pin_eq_lt (e : E n x y) (hk : k < n) (hxk : x k = M) (hMyk : M < y k) :
    ForcedDrop n x y M := by
  classical
  have hykn : y k < y n := e.shape.right k n hk le_rfl
  refine ⟨{M, y k}, ?_, by simp, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hMyk.trans hykn
    · exact hykn
  · intro f hf _
    have hfy : f (y k) = M := hxk ▸ hf.pin k hk.le (by simp)
    exact hfy ▸ hf.mono M (by simp) (y k) (by simp) hMyk

/-- Under isolated failure at `M`, any proper pin with `x k = M` unconditionally forces
`ForcedDrop`. -/
theorem forcedDrop_of_pin_eq (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y)
    (hk : k < n) (hxk : x k = M) :
    ForcedDrop n x y M := by
  have hMyk : M < y k :=
    lt_of_le_of_ne (hxk ▸ e.shape.le k hk.le) (fixThrough_below_pin_ne e hbelow hfail hk).symm
  exact forcedDrop_of_pin_eq_lt e hk hxk hMyk

/-- Under `CanSlideBelowRoof`, every proper pin `M ≤ y k` satisfies the strict gap `M < x k`. -/
theorem canSlideBelowRoof_pin_gt (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y)
    (hslide : CanSlideBelowRoof n x y M) (hk : k < n) (hMyk : M ≤ y k) :
    M < x k := by
  have hge : M ≤ x k := fixThrough_below_pin_ge_of_ge e hbelow hk hMyk
  rcases hge.eq_or_lt with hEq | hlt
  · exact absurd ⟨forcedDrop_of_pin_eq e hbelow hfail hk hEq.symm, hslide⟩
      not_forcedDrop_and_canSlideBelowRoof
  · exact hlt

/-- Under `CanSlideBelowRoof`, if `0 < n` then the bottom pin is strictly fixed below `M`
(`x 0 = y 0 ∧ y 0 < M`). -/
theorem canSlideBelowRoof_bot_fixed (e : E n x y)
    (hbelow : ∀ c < M, FixThrough c n x y) (hfail : ¬FixThrough M n x y)
    (hslide : CanSlideBelowRoof n x y M) (hn : 0 < n) :
    x 0 = y 0 ∧ y 0 < M := by
  have hbot : x 0 ≤ M := fixThrough_below_bot_le e hfail
  have hy0 : y 0 < M := by
    by_contra hge
    push Not at hge
    exact hbot.not_gt (canSlideBelowRoof_pin_gt e hbelow hfail hslide hn hge)
  exact fixThrough_below_pin_fixed e hbelow hn ((e.shape.le 0 (Nat.zero_le n)).trans_lt hy0)

/-- Under `CanSlideBelowRoof`, for any proper pin `M < y k` and any finite `G` below `y n` with
`M ∈ G`, there is a `PosCopy (x n) M G f` pushing `M` strictly into `(M, x k)`. -/
theorem canSlideBelowRoof_posCopy (e : E n x y)
    (hslide : CanSlideBelowRoof n x y M) (hk : k < n) (hMyk : M < y k)
    (G : Finset Ω) (hGlow : ∀ z ∈ G, z < y n) (hMG : M ∈ G) :
    ∃ f, PosCopy (x n) M G f ∧ M < f M ∧ f M < x k := by
  classical
  have hykn : y k < y n := e.shape.right k n hk le_rfl
  let B := insert (y k) G
  have hBlow : ∀ z ∈ B, z < y n := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzG
    · exact hykn
    · exact hGlow z hzG
  have hMB : M ∈ B := Finset.mem_insert_of_mem hMG
  obtain ⟨f, hf, hfix, hup⟩ := hslide B hBlow hMB
  have hfy : f (y k) = x k := hf.pin k hk.le (Finset.mem_insert_self (y k) G)
  have hfM_lt : f M < x k := hfy ▸ hf.mono M hMB (y k) (Finset.mem_insert_self (y k) G) hMyk
  have hfG : Response n x y E E G f := response_restrict hf (Finset.subset_insert (y k) G)
  refine ⟨f, ⟨hfG.mono, fun z hz hzM => hfix z (Finset.mem_insert_of_mem hz) hzM,
    hfG.bound, hfG.keep⟩, hup, hfM_lt⟩

/-! ### 3. Application to the stuck `RegionLimit` and the `S < C` gap -/

include hreg in
/-- Refined isolated failing row at a stuck `RegionLimit q₀ M t δ` (`t ⋖ b ⋖ δ`):
- eliminates the `x n ≤ q₀` roof branch, leaving `(M < x n ∧ y n ≤ t) ∨ (x n = b ∧ y n = b)`;
- splits the proper pins at a least high pin `k₀ < n` (`x k = y k < M` below `k₀`,
  `M ≤ x k ∧ M < y k` from `k₀` to `n - 1`, with `M < y k₀ ≤ t` and `x 0 ≤ M`);
- yields a moving pin `≥ M` (strictly proper `k < n` with `y k ≤ t` when `y n = b`);
- yields the mutually exclusive `ForcedDrop` / `CanSlideBelowRoof` dichotomy, plus in the
  `y n = b` case preservation of `Reach (f M) (f t)` on any finite test set containing `{M, t}`. -/
theorem stuck_regionLimit_failing_row_refined
    (T : Region q₀ t δ) (L : RegionLimit q₀ M t δ) (hMt : M < t)
    (hStuck : ∀ r, ¬RestartRegion M r t δ) (w : t ⋖ b) (hb : b ⋖ δ) :
    ∃ (n : ℕ) (x y : ℕ → Ω) (k₀ : ℕ),
      E n x y ∧ y n < δ ∧ k₀ < n ∧
      x 0 ≤ M ∧
      (∀ k < k₀, x k = y k ∧ y k < M) ∧
      (∀ k, k₀ ≤ k → k < n → M ≤ x k ∧ M < y k) ∧
      M < y k₀ ∧ y k₀ ≤ t ∧
      ((M < x n ∧ y n ≤ t) ∨ (x n = b ∧ y n = b)) ∧
      (∃ k ≤ n, M ≤ x k ∧ x k < y k) ∧
      (y n = b → ∃ k < n, M ≤ x k ∧ x k < y k ∧ y k ≤ t) ∧
      (∀ c < M, FixThrough c n x y) ∧
      ¬FixThrough M n x y ∧
      ((ForcedDrop n x y M ∨ CanSlideBelowRoof n x y M) ∧
       ¬(ForcedDrop n x y M ∧ CanSlideBelowRoof n x y M)) ∧
      (CanSlideBelowRoof n x y M →
        0 < k₀ ∧ x 0 = y 0 ∧ y 0 < M ∧ ∀ k, k₀ ≤ k → k < n → M < x k) ∧
      (y n = b → ∀ (F : Finset Ω) (f : Ω → Ω),
        M ∈ F → t ∈ F → Response n x y E E F f → Reach (f M) (f t)) := by
  obtain ⟨n, x, y, i, e, hyn, hi, hMyi, hyit, hroof, hbelow, hfail, _⟩ :=
    stuck_regionLimit_failing_row hreg T L hMt hStuck w hb
  have hMxn : M < x n := fixThrough_below_source_roof_gt e hbelow hi hMyi
  have hroof' : (M < x n ∧ y n ≤ t) ∨ (x n = b ∧ y n = b) := by
    rcases hroof with hyt | ⟨hynb, hxb | hxq⟩
    · exact Or.inl ⟨hMxn, hyt⟩
    · exact Or.inr ⟨hxb, hynb⟩
    · exact absurd (hxq.trans_lt L.1) hMxn.not_gt
  obtain ⟨k₀, hk₀n, hlow_split, hhigh_split⟩ :=
    fixThrough_below_least_high_pin e hbelow hfail hi hMyi
  have hk₀_le_i : k₀ ≤ i := by
    by_contra hgt
    push Not at hgt
    exact (hlow_split i hgt).2.not_ge hMyi
  have hyk₀_le_t : y k₀ ≤ t := by
    rcases hk₀_le_i.eq_or_lt with rfl | hlt
    · exact hyit
    · exact (e.shape.right k₀ i hlt hi.le).le.trans hyit
  have hMyk₀ : M < y k₀ := (hhigh_split k₀ le_rfl hk₀n).2
  have hbot : x 0 ≤ M := fixThrough_below_bot_le e hfail
  have hmov : ∃ k ≤ n, M ≤ x k ∧ x k < y k :=
    fixThrough_below_exists_moving_ge e hbelow hfail hMxn.le
  have hmov_b : y n = b → ∃ k < n, M ≤ x k ∧ x k < y k ∧ y k ≤ t := by
    intro hynb
    have hxb : x n = b := by
      rcases hroof' with ⟨_, hyt⟩ | ⟨hxb, _⟩
      · exact absurd (hynb ▸ hyt) w.lt.not_ge
      · exact hxb
    obtain ⟨k, hkn, hMxk, hlt⟩ :=
      fixThrough_below_exists_proper_moving_ge e hbelow hfail hMxn.le (hxb.trans hynb.symm)
    have hykb : y k < b := hynb ▸ e.shape.right k n hkn le_rfl
    exact ⟨k, hkn, hMxk, hlt, w.le_of_lt hykb⟩
  have hdich := failing_row_drop_or_slide hfail
  have hslide_extra : CanSlideBelowRoof n x y M →
      0 < k₀ ∧ x 0 = y 0 ∧ y 0 < M ∧ ∀ k, k₀ ≤ k → k < n → M < x k := by
    intro hslide
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k₀) hk₀n
    obtain ⟨h0eq, h0lt⟩ := canSlideBelowRoof_bot_fixed e hbelow hfail hslide hn0
    have hk₀_pos : 0 < k₀ := by
      rcases Nat.eq_zero_or_pos k₀ with hk0 | hpos
      · exact absurd (hk0 ▸ hMyk₀) h0lt.not_gt
      · exact hpos
    refine ⟨hk₀_pos, h0eq, h0lt, fun k hk₀k hkn =>
      canSlideBelowRoof_pin_gt e hbelow hfail hslide hkn (hhigh_split k hk₀k hkn).2.le⟩
  have hReachMt : Reach M t := (regionLimit_greatest_reach hreg T L hMt.le).1
  have hkeepReach : y n = b → ∀ (F : Finset Ω) (f : Ω → Ω),
      M ∈ F → t ∈ F → Response n x y E E F f → Reach (f M) (f t) :=
    fun _ F f hMF htF hf => response_reach hf hMF htF hReachMt
  exact ⟨n, x, y, k₀, e, hyn, hk₀n, hbot, hlow_split, hhigh_split, hMyk₀, hyk₀_le_t,
    hroof', hmov, hmov_b, hbelow, hfail, hdich, hslide_extra, hkeepReach⟩

include hreg in
/-- Master synthesis in the `S < C` gap: upgrades `least_bound_tower_obstruction_in_gap` with the
complete failing-row anatomy (pin-splitting at `k₀`, elimination of `u m ≤ q₀`, existence of a
moving pin `≥ M`, and the mutually exclusive `ForcedDrop` / `CanSlideBelowRoof` dichotomy). -/
theorem least_bound_tower_failing_row_anatomy_in_gap (gap : S < C) :
    ∃ δ₀ q₀ t₀ b M n x y i,
      δ₀ ≤ S ∧
      t₀ ⋖ b ∧ b ⋖ δ₀ ∧
      LeastObstructionBound δ₀ ∧
      AbsoluteMinimum t₀ ∧
      (∀ q' t', Mixed q' t' δ₀ → t' = t₀) ∧
      MinimalMixed t₀ δ₀ ∧
      Region q₀ t₀ δ₀ ∧
      RegionLimit q₀ M t₀ δ₀ ∧
      IsGreatest {z | Reach M z} t₀ ∧
      E n x y ∧ x n = b ∧ y n = b ∧ i < n ∧ M < x i ∧ x i < y i ∧ y i < t₀ ∧
      (∀ z < M, Motion z b (x i) (y i) ∧
        ExactImage 2 (triple z (x i) b) (triple z (y i) b) t₀ t₀) ∧
      (∃ (m : ℕ) (u v : ℕ → Ω) (k₀ : ℕ),
        E m u v ∧ v m < δ₀ ∧ k₀ < m ∧
        u 0 ≤ M ∧
        (∀ k < k₀, u k = v k ∧ v k < M) ∧
        (∀ k, k₀ ≤ k → k < m → M ≤ u k ∧ M < v k) ∧
        M < v k₀ ∧ v k₀ ≤ t₀ ∧
        ((M < u m ∧ v m ≤ t₀) ∨ (u m = b ∧ v m = b)) ∧
        (∃ k ≤ m, M ≤ u k ∧ u k < v k) ∧
        (v m = b → ∃ k < m, M ≤ u k ∧ u k < v k ∧ v k ≤ t₀) ∧
        (∀ c < M, FixThrough c m u v) ∧
        ¬FixThrough M m u v ∧
        ((ForcedDrop m u v M ∨ CanSlideBelowRoof m u v M) ∧
         ¬(ForcedDrop m u v M ∧ CanSlideBelowRoof m u v M)) ∧
        (CanSlideBelowRoof m u v M →
          0 < k₀ ∧ u 0 = v 0 ∧ v 0 < M ∧ ∀ k, k₀ ≤ k → k < m → M < u k) ∧
        (v m = b → ∀ (F : Finset Ω) (f : Ω → Ω),
          M ∈ F → t₀ ∈ F → Response m u v E E F f → Reach (f M) (f t₀))) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨δ₀, q₀, t₀, M, n, x, y, i, hδ₀, hminδ, hMM, hR0,
    he, hxn, hyn, hi, _, hxy, hyt, hL, hMx, hStuck, _, hStep⟩ :=
    JointPinsClosureStrictDropRestart.unconditional_same_max_tower_in_gap hreg gap
  have hJ : LeastObstructionBound δ₀ := hminδ
  obtain ⟨_, _, _, _, _, _, _, _, _, hU0, _, _, _, _, _⟩ := hStep q₀ le_rfl hL.1 hR0
  obtain ⟨b, w⟩ := JointPinsSlideDemandAndPrefixBridge.exists_covBy_of_noMaxOrder t₀
  have hbd : b ⋖ δ₀ := hJ.endpoint hreg hU0 w
  have hAbs : AbsoluteMinimum t₀ := hJ.absolute hreg hU0
  have hUniq : ∀ q' t', Mixed q' t' δ₀ → t' = t₀ :=
    fun q' t' H => leastObstructionBound_target_unique hreg hJ hU0 H
  obtain ⟨hcovx, hxyn, _⟩ := hJ.roofs hreg hU0 he hxn hyn
  have hxb : x n = b := (w.unique_right hcovx).symm
  have hyb : y n = b := hxyn.symm.trans hxb
  obtain ⟨hyt_lt, hUnif⟩ :=
    regionLimit_uniform_exact_motion hreg hMM hL w he hxn hyn hi hMx hxy hyt
  have hMt : M < t₀ := hMx.trans (hxy.trans hyt_lt)
  have hReach : IsGreatest {z | Reach M z} t₀ :=
    regionLimit_greatest_reach hreg hR0 hL hMt.le
  have hFail := stuck_regionLimit_failing_row_refined hreg hR0 hL hMt hStuck w hbd
  exact ⟨δ₀, q₀, t₀, b, M, n, x, y, i, hδ₀, w, hbd, hJ, hAbs, hUniq, hMM, hR0,
    hL, hReach, he, hxb, hyb, hi, hMx, hxy, hyt_lt, hUnif, hFail⟩

end LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy

#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_lt_roof
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_pin_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_pin_ge_of_ge
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_pin_ne
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_pin_gt_of_ge
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_bot_le
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_source_roof_gt
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_of_all_eq
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_exists_moving_ge
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_exists_proper_moving_ge
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.fixThrough_below_least_high_pin
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.not_forcedDrop_and_canSlideBelowRoof
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.failing_row_drop_or_slide
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.forcedDrop_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.forcedDrop_of_pin_eq_lt
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.forcedDrop_of_pin_eq
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.canSlideBelowRoof_pin_gt
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.canSlideBelowRoof_bot_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.canSlideBelowRoof_posCopy
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.stuck_regionLimit_failing_row_refined
#print axioms LogicUnity.CrossRepo.JointPinsClosureFailingRowAnatomy.least_bound_tower_failing_row_anatomy_in_gap
