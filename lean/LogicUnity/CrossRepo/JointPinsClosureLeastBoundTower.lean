import LogicUnity.CrossRepo.JointPinsClosureLeastBound

/-!
# Target uniqueness, uniform exact motion, and isolated `FixThrough` obstruction at the least bound

Combining `JointPinsClosureLeastBound` (`t₀ ⋖ b ⋖ δ₀`, `AbsoluteMinimum t₀`) with
`JointPinsClosureStrictDropRestart` (`unconditional_same_max_tower_in_gap`):

1. **Target uniqueness at `δ₀`**: every `Mixed q' t' δ₀` and every
   `RestartObstruction q' d' t' δ₀` at the least obstruction bound has `t' = t₀`.
2. **Roof trichotomy at `b`**: for `Region q t δ` with `t ⋖ b ⋖ δ` and any row `E n x y`
   ending at `y n = b`, either `x n ≤ q`, or (`q < x n ≤ t ∧ ∀ i < n, y i < q`), or `x n = b`.
   In particular, any proper pin `q ≤ y i` (with `i < n`) forces `x n = b ∨ x n ≤ q`.
3. **Uniform width-2 exact motion below `M`**: below a `RegionLimit q₀ M t δ` with
   `MinimalMixed t δ` and `t ⋖ b`, the single witness pair `(x i, y i)` satisfies `y i < t`
   and gives `Motion z b (x i) (y i)` and `ExactImage 2 (triple z (x i) b) (triple z (y i) b) t t`
   simultaneously for every `z < M`.
4. **Isolation of the `Region M t δ` obstruction**: under `Region q₀ t δ`, `RegionLimit q₀ M t δ`,
   and `M < t`, five of the six `Region M t δ` fields (`lt`, `bound`, `top : IsGreatest {z | Reach M z} t`,
   `proper`, `out : ∃ A, Exterior M t δ A`) hold automatically. Hence `Region M t δ` holds iff
   every row `E n x y` with `y n < δ` and a proper pin `M ≤ y i ≤ t` satisfies `FixThrough M n x y`.
5. **Isolated failing row and finite witness**: at the stuck `RegionLimit` `M`, there is a single
   row `E n x y` (`y n < δ₀`, `i < n`, `M ≤ y i ≤ t₀`) such that `FixThrough c n x y` holds for
   every `c < M`, `¬FixThrough M n x y`, and a finite set `F` below `y n` with `M ∈ F` admits a
   response fixing `F ∩ (< M)` while every response fixing `F ∩ (< M)` moves `M`. Moreover,
   `y n ≤ t₀ ∨ (y n = b ∧ (x n = b ∨ x n ≤ q₀))`.
-/

namespace LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureStrictDropRestart
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t δ : Ω} {m n s i : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

/-! ### 1. Target uniqueness at the least obstruction bound -/

include hreg in
/-- At a least obstruction bound `δ`, every `Mixed q' t' δ` has the exact same target `t' = t`. -/
theorem leastObstructionBound_target_unique
    (J : LeastObstructionBound δ) (U : RestartObstruction q d t δ)
    {q' t' : Ω} (H : Mixed q' t' δ) : t' = t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hge : t ≤ t' := le_of_not_gt (fun hlt => J.absolute hreg U δ t' hlt q' H)
  obtain ⟨b, w⟩ := exists_covBy_of_noMaxOrder t
  have hbd : b ⋖ δ := J.endpoint hreg U w
  obtain ⟨n, x, y, i, e, hxn, hyn, _, _, _, _⟩ := H.witness
  have hynb : y n ≤ b := hbd.le_of_lt hyn
  have ht'b : t' < b := hxn.trans_le ((e.shape.le n le_rfl).trans hynb)
  have hle : t' ≤ t := w.le_of_lt ht'b
  exact le_antisymm hle hge

include hreg in
/-- At a least obstruction bound `δ`, every `RestartObstruction q' d' t' δ` has `t' = t`. -/
theorem leastObstructionBound_obstruction_target_unique
    (J : LeastObstructionBound δ) (U : RestartObstruction q d t δ)
    {q' d' t' : Ω} (U' : RestartObstruction q' d' t' δ) : t' = t :=
  leastObstructionBound_target_unique hreg J U U'.mixed

/-! ### 2. Roof trichotomy for rows ending at `b` (`t ⋖ b ⋖ δ`) -/

/-- For `Region q t δ` with `t ⋖ b ⋖ δ`, any row `E n x y` with `y n = b` falls into one of three
cases: `x n ≤ q`, or (`q < x n ≤ t` with all proper pins strictly below `q`), or `x n = b`. -/
theorem region_b_row_trichotomy
    (T : Region q t δ) (w : t ⋖ b) (hb : b ⋖ δ)
    (e : E n x y) (hyn : y n = b) :
    x n ≤ q ∨ (q < x n ∧ x n ≤ t ∧ ∀ j < n, y j < q) ∨ x n = b := by
  by_cases hxq : x n ≤ q
  · exact Or.inl hxq
  · have hqx : q < x n := lt_of_not_ge hxq
    have hxb : x n ≤ b := hyn ▸ e.shape.le n le_rfl
    rcases hxb.eq_or_lt with hxb_eq | hxb_lt
    · exact Or.inr (Or.inr hxb_eq)
    · have hxt : x n ≤ t := w.le_of_lt hxb_lt
      obtain ⟨A, _, hExt⟩ := T.out
      have hOut : Outside q A n x y :=
        hExt n x y e (hyn ▸ hb.lt) hqx hxt (hyn ▸ w.lt)
      exact Or.inr (Or.inl ⟨hqx, hxt, hOut.2.1⟩)

/-- If a row ending at `b` has any proper pin `y i ≥ q`, the exterior case is ruled out,
so `x n = b ∨ x n ≤ q`. -/
theorem region_b_row_pin_forces_roof_or_low
    (T : Region q t δ) (w : t ⋖ b) (hb : b ⋖ δ)
    (e : E n x y) (hyn : y n = b) (hi : i < n) (hqyi : q ≤ y i) :
    x n = b ∨ x n ≤ q := by
  rcases region_b_row_trichotomy T w hb e hyn with hlow | ⟨_, _, hall⟩ | hroof
  · exact Or.inr hlow
  · exact absurd (hall i hi) (not_lt_of_ge hqyi)
  · exact Or.inl hroof

/-! ### 3. Left-monotonicity and uniform width-2 exact motion below `RegionLimit` -/

/-- Lowering the left pin `q'` of `ExactImage 2 (triple q' a b) (triple q' c b) v w` to any `z ≤ q'`
preserves `ExactImage 2`. -/
theorem exactImage_triple_mono_left {q' z v w : Ω} (hzq : z ≤ q')
    (H : ExactImage 2 (triple q' a b) (triple q' c b) v w) :
    ExactImage 2 (triple z a b) (triple z c b) v w := by
  intro F hlow
  obtain ⟨f, hf, hfw⟩ := H F hlow
  refine ⟨f, ⟨hf.mono, ?_, ?_, hf.bound, hf.keep⟩, hfw⟩
  · intro u hu hlt
    exact hf.fix u hu (hlt.trans_le hzq)
  · intro k hk hmem
    interval_cases k
    · change f z = z
      rcases hzq.eq_or_lt with rfl | hlt
      · exact hf.pin 0 (by decide) hmem
      · exact hf.fix z hmem hlt
    · exact hf.pin 1 (by decide) hmem
    · exact hf.pin 2 (by decide) hmem

/-- Lowering the left pin `q'` of `Motion q' b a c` to any `z ≤ q'` preserves `Motion z b a c`. -/
theorem motion_mono_left {q' z : Ω} (hzq : z ≤ q') (M : Motion q' b a c) :
    Motion z b a c := by
  have hqa : q' < a := M.2.shape.left (i := 0) (j := 1) (by decide) (by decide)
  have hcb : c < b := M.2.shape.right (i := 1) (j := 2) (by decide) (by decide)
  refine ⟨M.1, unfold_E.mpr ⟨trip_shape (hzq.trans_lt hqa) M.1.le hcb, fun F hlow => ?_⟩⟩
  obtain ⟨f, hf⟩ := M.2.respond F hlow
  refine ⟨f, hf.mono, ?_, ?_, hf.bound, hf.keep⟩
  · intro u hu hlt
    exact hf.fix u hu (hlt.trans_le hzq)
  · intro k hk hmem
    interval_cases k
    · change f z = z
      rcases hzq.eq_or_lt with rfl | hlt
      · exact hf.pin 0 (by decide) hmem
      · exact hf.fix z hmem hlt
    · exact hf.pin 1 (by decide) hmem
    · exact hf.pin 2 (by decide) hmem

include hreg in
/-- Below a `RegionLimit q₀ M t δ` with `MinimalMixed t δ` and `t ⋖ b`, a single high witness row
moving `M < x i < y i ≤ t` yields `y i < t` and uniform width-2 `Motion` and `ExactImage 2`
witnesses at `b` fixing `t` for every `z < M`. -/
theorem regionLimit_uniform_exact_motion
    (K : MinimalMixed t δ) (L : RegionLimit q₀ M t δ) (w : t ⋖ b)
    (e : E n x y) (hxn : t < x n) (hyn : y n < δ) (hi : i < n)
    (hMx : M < x i) (hl : x i < y i) (hu : y i ≤ t) :
    y i < t ∧
    ∀ z < M, Motion z b (x i) (y i) ∧
      ExactImage 2 (triple z (x i) b) (triple z (y i) b) t t := by
  obtain ⟨r, _, hrM, _, Rr⟩ := L.2 q₀ L.1
  have hyt : y i < t :=
    (K.successor_motion hreg Rr e hxn hyn hi (hrM.trans hMx) hl hu w).1
  refine ⟨hyt, fun z hzM => ?_⟩
  obtain ⟨r', hzr', hr'M, _, Rr'⟩ := L.2 z hzM
  obtain ⟨_, hMot, hEx⟩ :=
    K.successor_motion hreg Rr' e hxn hyn hi (hr'M.trans hMx) hl hu w
  exact ⟨motion_mono_left hzr'.le hMot, exactImage_triple_mono_left hzr'.le hEx⟩

/-! ### 4. Automatic `Region M t δ` fields and isolation of `FixThrough M` -/

private theorem reach_trans {u v w : Ω} (h1 : Reach u v) (h2 : Reach v w) : Reach u w :=
  (h1.lift h2).congr
    (by intro k hk; have hk0 : k = 0 := by omega
        subst hk0; rfl)
    (by intro k hk; have hk0 : k = 0 := by omega
        subst hk0; simp)

include hreg in
/-- Under `Region q₀ t δ` and `RegionLimit q₀ M t δ` with `M ≤ t`, `t` is still the greatest
element reachable from `M`. -/
theorem regionLimit_greatest_reach
    (T : Region q₀ t δ) (L : RegionLimit q₀ M t δ) (hMt : M ≤ t) :
    IsGreatest {z | Reach M z} t := by
  refine ⟨(L.reach hreg hMt).2, ?_⟩
  intro z hMz
  have hqM : Reach q₀ M := Reach.lower T.top.1 L.1.le hMt
  exact T.top.2 (reach_trans hqM hMz)

/-- The `proper` field of `Region` transfers upward to any `M ≥ q₀`. -/
theorem region_proper_of_le (T : Region q₀ t δ) (hqM : q₀ ≤ M) :
    ∀ n (x y : ℕ → Ω), E n x y → y n < δ →
      ∀ i < n, M ≤ x i → x i ≤ t → y i ≤ t :=
  fun n x y e hyn i hi hMx hxt => T.proper n x y e hyn i hi (hqM.trans hMx) hxt

/-- The `Exterior` field of `Region` transfers upward to any `M ≥ q₀` (using `insert q₀ A`). -/
theorem region_exterior_of_le (T : Region q₀ t δ) (hqM : q₀ ≤ M) :
    ∃ A, Exterior M t δ A := by
  classical
  obtain ⟨A, hAle, hExt⟩ := T.out
  refine ⟨insert q₀ A, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzA
    · exact hqM
    · exact (hAle z hzA).trans hqM
  · intro n x y e hyn hMx hxt hty
    have hOut := hExt n x y e hyn (hqM.trans_lt hMx) hxt hty
    refine ⟨hOut.1, fun i hi => (hOut.2.1 i hi).trans_le hqM, ?_⟩
    intro F u f hsub hOn hPos hMF hfM hxf
    have hAsub : A ⊆ F := fun z hz => hsub (Finset.mem_insert_of_mem hz)
    have hqF : q₀ ∈ F := hsub (Finset.mem_insert_self q₀ A)
    have hfq : f q₀ = q₀ := by
      rcases hqM.eq_or_lt with rfl | hlt
      · exact hfM
      · exact hPos.fix q₀ hqF hlt
    have hPos' : PosCopy u q₀ F f :=
      ⟨hPos.mono, fun z hz hlt => hPos.fix z hz (hlt.trans_le hqM), hPos.bound, hPos.keep⟩
    exact hOut.2.2 F u f hAsub hOn hPos' hqF hfq hxf

include hreg in
/-- Under `Region q₀ t δ`, `RegionLimit q₀ M t δ`, and `M < t`, five of the six fields of
`Region M t δ` are automatic; `Region M t δ` holds iff the `fixed` (`FixThrough M`) field holds. -/
theorem regionLimit_region_iff_fixed
    (T : Region q₀ t δ) (L : RegionLimit q₀ M t δ) (hMt : M < t) :
    Region M t δ ↔
      ∀ n (x y : ℕ → Ω), E n x y → y n < δ →
        ∀ i < n, M ≤ y i → y i ≤ t → FixThrough M n x y := by
  constructor
  · exact fun R => R.fixed
  · intro hfixed
    exact ⟨hMt, T.bound, regionLimit_greatest_reach hreg T L hMt.le,
      region_proper_of_le T L.1.le, hfixed, region_exterior_of_le T L.1.le⟩

/-! ### 5. Isolated failing row and finite witness at the stuck `RegionLimit` -/

theorem fixThrough_mono_left {c₁ c₂ : Ω} (hc : c₁ ≤ c₂)
    (H : FixThrough c₂ n x y) : FixThrough c₁ n x y := by
  intro F hlow
  obtain ⟨f, hf, hfix⟩ := H F hlow
  exact ⟨f, hf, fun z hz hzc => hfix z hz (hzc.trans hc)⟩

include hreg in
/-- At a stuck `RegionLimit q₀ M t δ` (`M < t`, `∀ r, ¬RestartRegion M r t δ`), there is a single
row `E n x y` (`y n < δ`, `i < n`, `M ≤ y i ≤ t`) such that:
- `FixThrough c n x y` holds for every `c < M`;
- `¬FixThrough M n x y`;
- a finite set `F` below `y n` with `M ∈ F` admits a response fixing `F ∩ (< M)`, while every
  response on `F` fixing `F ∩ (< M)` moves `M` (`f M ≠ M`).
When `t ⋖ b ⋖ δ`, we additionally have `y n ≤ t ∨ (y n = b ∧ (x n = b ∨ x n ≤ q₀))`. -/
theorem stuck_regionLimit_failing_row
    (T : Region q₀ t δ) (L : RegionLimit q₀ M t δ) (hMt : M < t)
    (hStuck : ∀ r, ¬RestartRegion M r t δ) (w : t ⋖ b) (hb : b ⋖ δ) :
    ∃ (n : ℕ) (x y : ℕ → Ω) (i : ℕ),
      E n x y ∧ y n < δ ∧ i < n ∧ M ≤ y i ∧ y i ≤ t ∧
      (y n ≤ t ∨ (y n = b ∧ (x n = b ∨ x n ≤ q₀))) ∧
      (∀ c < M, FixThrough c n x y) ∧
      ¬FixThrough M n x y ∧
      ∃ F : Finset Ω, (∀ z ∈ F, z < y n) ∧ M ∈ F ∧
        (∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z < M → f z = z) ∧
        (∀ f, Response n x y E E F f → (∀ z ∈ F, z < M → f z = z) → f M ≠ M) := by
  classical
  have hnotReg : ¬Region M t δ := fun R => hStuck M R.restart
  have hnotFix : ¬∀ n (x y : ℕ → Ω), E n x y → y n < δ →
      ∀ i < n, M ≤ y i → y i ≤ t → FixThrough M n x y :=
    fun H => hnotReg ((regionLimit_region_iff_fixed hreg T L hMt).mpr H)
  push Not at hnotFix
  obtain ⟨n, x, y, e, hyn, i, hi, hMyi, hyit, hfail⟩ := hnotFix
  have hbelow : ∀ c < M, FixThrough c n x y := by
    intro c hcM
    obtain ⟨r, hcr, hrM, _, Rr⟩ := L.2 c hcM
    exact fixThrough_mono_left hcr.le (Rr.fixed n x y e hyn i hi (hrM.le.trans hMyi) hyit)
  have hroof : y n ≤ t ∨ (y n = b ∧ (x n = b ∨ x n ≤ q₀)) := by
    have hynb : y n ≤ b := hb.le_of_lt hyn
    rcases hynb.eq_or_lt with hyn_eq | hyn_lt
    · exact Or.inr ⟨hyn_eq,
        region_b_row_pin_forces_roof_or_low T w hb e hyn_eq hi (L.1.le.trans hMyi)⟩
    · exact Or.inl (w.le_of_lt hyn_lt)
  have hfail' : ∃ F : Finset Ω, (∀ z ∈ F, z < y n) ∧
      ∀ f, Response n x y E E F f → ∃ z ∈ F, z ≤ M ∧ f z ≠ z := by
    unfold FixThrough at hfail
    push Not at hfail
    exact hfail
  obtain ⟨F, hlow, hmove⟩ := hfail'
  let Flt : Finset Ω := F.filter (· < M)
  have hresp_lt : ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z < M → f z = z := by
    by_cases hne : Flt.Nonempty
    · let c := Flt.max' hne
      have hcM : c < M := (Finset.mem_filter.mp (Finset.max'_mem Flt hne)).2
      obtain ⟨f, hf, hfix⟩ := hbelow c hcM F hlow
      refine ⟨f, hf, fun z hz hzM => hfix z hz ?_⟩
      exact Finset.le_max' Flt z (Finset.mem_filter.mpr ⟨hz, hzM⟩)
    · obtain ⟨f, hf⟩ := e.respond F hlow
      refine ⟨f, hf, fun z hz hzM => ?_⟩
      exact absurd ⟨z, Finset.mem_filter.mpr ⟨hz, hzM⟩⟩ hne
  have hMF : M ∈ F := by
    by_contra hMnot
    obtain ⟨f, hf, hfix⟩ := hresp_lt
    obtain ⟨z, hzF, hzM, hfz⟩ := hmove f hf
    have hzlt : z < M := hzM.lt_of_ne (fun h => hMnot (h ▸ hzF))
    exact hfz (hfix z hzF hzlt)
  have hall_move : ∀ f, Response n x y E E F f → (∀ z ∈ F, z < M → f z = z) → f M ≠ M := by
    intro f hf hfix hEq
    obtain ⟨z, hzF, hzM, hfz⟩ := hmove f hf
    rcases hzM.eq_or_lt with rfl | hzlt
    · exact hfz hEq
    · exact hfz (hfix z hzF hzlt)
  exact ⟨n, x, y, i, e, hyn, hi, hMyi, hyit, hroof, hbelow, hfail,
    F, hlow, hMF, hresp_lt, hall_move⟩

/-! ### 6. Master synthesis in the `S < C` gap -/

include hreg in
/-- Unconditional synthesis in the `S < C` gap: at the least obstruction bound `δ₀ ≤ S` with
`t₀ ⋖ b ⋖ δ₀` and `AbsoluteMinimum t₀`, target uniqueness holds at `δ₀`, the stuck `RegionLimit`
`M < x i < y i < t₀` has uniform width-2 `Motion` and `ExactImage 2` witnesses at `b` fixing `t₀`
for all `z < M`, `IsGreatest {z | Reach M z} t₀` holds, and the failure of `Region M t₀ δ₀` is
isolated to a single row `E m u v` with `FixThrough c m u v` for all `c < M`, `¬FixThrough M m u v`,
and a finite set `F` with `M ∈ F` where every `(< M)`-fixing response moves `M`. -/
theorem least_bound_tower_obstruction_in_gap (gap : S < C) :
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
      (∃ (m : ℕ) (u v : ℕ → Ω) (j : ℕ),
        E m u v ∧ v m < δ₀ ∧ j < m ∧ M ≤ v j ∧ v j ≤ t₀ ∧
        (v m ≤ t₀ ∨ (v m = b ∧ (u m = b ∨ u m ≤ q₀))) ∧
        (∀ c < M, FixThrough c m u v) ∧
        ¬FixThrough M m u v ∧
        ∃ F : Finset Ω, (∀ z ∈ F, z < v m) ∧ M ∈ F ∧
          (∃ f, Response m u v E E F f ∧ ∀ z ∈ F, z < M → f z = z) ∧
          (∀ f, Response m u v E E F f → (∀ z ∈ F, z < M → f z = z) → f M ≠ M)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨δ₀, q₀, t₀, M, n, x, y, i, hδ₀, hminδ, hMM, hR0,
    he, hxn, hyn, hi, _, hxy, hyt, hL, hMx, hStuck, _, hStep⟩ :=
    unconditional_same_max_tower_in_gap hreg gap
  have hJ : LeastObstructionBound δ₀ := hminδ
  obtain ⟨d', _, _, _, _, _, _, _, _, hU0, _, _, _, _, _⟩ := hStep q₀ le_rfl hL.1 hR0
  obtain ⟨b, w⟩ := exists_covBy_of_noMaxOrder t₀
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
  have hFail := stuck_regionLimit_failing_row hreg hR0 hL hMt hStuck w hbd
  exact ⟨δ₀, q₀, t₀, b, M, n, x, y, i, hδ₀, w, hbd, hJ, hAbs, hUniq, hMM, hR0,
    hL, hReach, he, hxb, hyb, hi, hMx, hxy, hyt_lt, hUnif, hFail⟩

end LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower

#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.leastObstructionBound_target_unique
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.leastObstructionBound_obstruction_target_unique
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.region_b_row_trichotomy
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.region_b_row_pin_forces_roof_or_low
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.exactImage_triple_mono_left
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.motion_mono_left
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.regionLimit_uniform_exact_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.regionLimit_greatest_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.region_proper_of_le
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.region_exterior_of_le
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.regionLimit_region_iff_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.stuck_regionLimit_failing_row
#print axioms LogicUnity.CrossRepo.JointPinsClosureLeastBoundTower.least_bound_tower_obstruction_in_gap
