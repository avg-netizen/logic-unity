import LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit

/-!
# Roof-multiplicity dichotomy and unconditional least-head reflection at a first crossing

This module extends `ImageCoreFirstCrossingCanonicalZoneAndWideLimit` (A-R2191) on
Active #2 (`JOINTPINS` + stage-1 `INVARIANCE`, I-side `ImageCore` / `FirstLossCrossing`).

In A-R2191, guarded `Wide`-predecessor reflection (`reflect_wide_head_of_fact_q` and
`least_head_reflection_of_fact_q`) required the tight hypothesis `Fact [x, y, q] 1`
(e.g., `crest reg y = q`), leaving slack crossings (`crest reg y < q`) and unconditional
reflection at the least crossing head `x₀` open.

Here we prove:
1. **High-roof generalization (`reflect_wide_head_of_high_roof`,
   `least_head_reflection_of_high_roof`)**: guarded `Wide`-predecessor reflection works
   for ANY crossing triple `Fact [x, y, z] 1` that admits an intermediate roof
   `w ∈ [q, z)` with `Fact [x, y, w] 1`. In particular, it fires whenever:
   - `crest reg y = q` (tight, A-R2191), OR
   - `(x, y)` has ANY `UnitLoss` roof `run reg q k` in `[q, d)`, OR
   - `(x, y)` has at least two distinct crossing roofs `d ≤ z₁ < z₂` (even if `crest reg y < q`).
   At the least crossing head `x₀`, any such high roof `w ∈ [q, z₀)` forces
   `f q = run reg q j`, `f w = run reg q k` (`j ≤ k`, and `0 < k` if `q < w`),
   and cofinally many non-crossing `Wide` predecessors `x' < x₀` with
   `Fact [x', x₀, run reg q k] 1`.
2. **Sharp crossing-pair roof dichotomy (`crossing_pair_roof_dichotomy`)**: every crossing
   pair `(x, y)` at `H : FirstLossCrossing reg r d` is either:
   - **High-roof / multi-roof**: `x` has cofinally many `Wide` predecessors below `x`
     with roof in `[q, z)` (and at `x = x₀`, non-crossing with roof `run reg q k`), OR
   - **Isolated-slack unique-roof**: `crest reg y < q`, `(x, y)` has NO `Fact [x, y, w] 1`
     for any `w ∈ [q, d)` (equivalently no `UnitLoss` roof in `[b, d)`), AND `(x, y)` has
     a **unique** crossing roof `∃! z, d ≤ z ∧ Fact [x, y, z] 1`.
3. **Unconditional `Width` and roof-bounded reflection (`reflect_width_head_unconditional`,
   `least_head_unconditional_reflection`)**: WITHOUT assuming `Fact [x, y, q] 1` or any
   high roof, reflecting `Fact [x, y, crest reg y] 1` together with `run reg y 0, ..., run reg y (n+1)`
   and `U.guard reg` through ANY crossing triple `Fact [x, y, z] 1` yields `f` with
   `PosCopy x F f`, `f y = x`, `q ≤ f q`, `b < f x < x`, `Fact [f x, x, f (crest reg y)] 1`,
   `run reg x (n + 1) < f (crest reg y) < z`, and `Width reg n (f x) x`.
   At the least crossing head `x₀`, this forces `f (crest reg y₀) < d` (and
   `∀ u ∈ F, u ≤ crest reg y₀ → f u < d`) unconditionally, with exact placement:
   either `f (crest reg y₀) = run reg q k` and `Wide reg (f x₀) x₀`, or
   `f (crest reg y₀) < q` and `¬ UnitLoss reg T (f (crest reg y₀))`.
4. **Refined `PosCoreI P` criterion (`core_of_no_wide_limit_and_no_unique_slack_roof`)**:
   under the first-cut unit-loss hypothesis (`UnitLoss reg T r`, `NextCut D r`),
   `PosCoreI P` follows if no `LossLimit` `d ∈ (r, P]` has a crossing pair `(x, y)`
   that is either a limit of `Wide` predecessors or an isolated slack pair with a unique
   crossing roof above `d`.
-/

namespace LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection

open LogicUnity.CrossRepo.ImageCoreCofinalLift
open LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b b' c d e z z₁ z₂ p q q' r x x₀ y y₀ w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

/-- A crossing triple `Fact [x, y, z] 1` has a high intermediate roof relative to `q`
if some `w ∈ [q, z)` also satisfies `Fact [x, y, w] 1`. -/
def HasHighRoof (q x y z : Ω) : Prop :=
  ∃ w, q ≤ w ∧ w < z ∧ Fact [x, y, w] 1

/-- Generalization of `reflect_wide_head_of_fact_q`: whenever a crossing triple
`Fact [x, y, z] 1` at `H : FirstLossCrossing reg r d` has ANY intermediate roof
`w` with `q ≤ w < z` and `Fact [x, y, w] 1`, guarded reflection through `U.guard reg`
produces cofinally many `Wide` predecessors below `x` with roof `w' ∈ [q, z)`
(and `q < w'` strictly whenever `q < w`). -/
theorem reflect_wide_head_of_high_roof (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (rx : r ≤ x) (xd : x < d) (dz : d ≤ z) (h : Fact [x, y, z] 1)
    (qw : q ≤ w) (wz : w < z) (hxyw : Fact [x, y, w] 1) (ax : a < x) :
    ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x ∧
      ∃ w', q ≤ w' ∧ (q < w → q < w') ∧ w' < z ∧ Fact [x', x, w'] 1 := by
  classical
  obtain ⟨b', q', B', bx', cxy', cyq', e', R', U'⟩ := H.zone reg rx xd dz h
  obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
  have Wxy : Wide reg x y := H.wide reg rx xd dz h
  have xy : x < y := Wxy.pin.lt
  have yz : y < z := (triple_shape h).2
  obtain ⟨Fq, Fq_le, q_mem, Fq_guard⟩ := U.guard reg
  let F := insert a (insert x (insert y (insert w Fq)))
  have a_mem : a ∈ F := by simp [F]
  have x_mem : x ∈ F := by simp [F]
  have y_mem : y ∈ F := by simp [F]
  have w_mem : w ∈ F := by simp [F]
  have q_memF : q ∈ F := by simp [F, q_mem]
  have Fq_sub : Fq ⊆ F := fun u hu => by simp [F, hu]
  have qz : q < z := (lt_crest reg q).trans_le (e.ge.trans dz)
  have F_lt : ∀ u ∈ F, u < z := by
    intro u hu
    simp only [F, Finset.mem_insert] at hu
    rcases hu with rfl | rfl | rfl | rfl | hu
    · exact ax.trans (xy.trans yz)
    · exact xy.trans yz
    · exact yz
    · exact wz
    · exact (Fq_le u hu).trans_lt qz
  obtain ⟨f, hCopy, hfy, hf_lt⟩ := (triple_iff xy yz).mp h F y_mem F_lt
  have Tx : T ≤ x := (B.step_bound reg).trans bx'.le
  have hPosT : PosCopy T Fq f :=
    posCopy_mono_subset (posCopy_mono_param Tx hCopy) Fq_sub
  have q_le_fq : q ≤ f q := Fq_guard f hPosT
  have q_le_fw : q ≤ f w := by
    rcases qw.eq_or_lt with rfl | qlt
    · exact q_le_fq
    · exact q_le_fq.trans (hCopy.1 q q_memF w w_mem qlt).le
  have q_lt_fw : q < w → q < f w := fun qlt =>
    q_le_fq.trans_lt (hCopy.1 q q_memF w w_mem qlt)
  have fa_eq : f a = a := hCopy.2.1 a a_mem ax
  have a_lt_fx : a < f x := fa_eq ▸ hCopy.1 a a_mem x x_mem ax
  have fx_lt_x : f x < x := hfy ▸ hCopy.1 x x_mem y y_mem xy
  have h_fx_x_fw : Fact [f x, x, f w] 1 := by
    have hmap := hCopy.2.2 [x, y, w] 1 (by simp [x_mem, y_mem, w_mem]) hxyw
    simpa [hfy] using hmap
  have cx_le_fw : crest reg x ≤ f w :=
    cxy'.trans ((lt_crest reg y).le.trans (cyq'.trans q_le_fw))
  have W_fx_x : Wide reg (f x) x := Wide.some reg h_fx_x_fw cx_le_fw
  exact ⟨f x, a_lt_fx, fx_lt_x, W_fx_x, f w, q_le_fw, q_lt_fw, hf_lt w w_mem, h_fx_x_fw⟩

/-- Any `UnitLoss` roof `run reg q k` in `[q, d)` triggers cofinal `Wide` predecessors below `x`. -/
theorem reflect_wide_head_of_unitLoss_roof (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (rx : r ≤ x) (xd : x < d) (dz : d ≤ z) (h : Fact [x, y, z] 1)
    (k : ℕ) (hrun : Fact [x, y, run reg q k] 1) (ax : a < x) :
    ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x ∧
      ∃ w', q ≤ w' ∧ w' < z ∧ Fact [x', x, w'] 1 := by
  have wz : run reg q k < z :=
    (run_lt_crest reg q k).trans_le (e.ge.trans dz)
  obtain ⟨x', ax', x'x, W', w', qw', _, w'z, h'⟩ :=
    reflect_wide_head_of_high_roof reg H B R U e rx xd dz h (run_ge reg q k) wz hrun ax
  exact ⟨x', ax', x'x, W', w', qw', w'z, h'⟩

/-- Two distinct crossing roofs `d ≤ z₁ < z₂` for the same pair `(x, y)` trigger cofinal
`Wide` predecessors below `x` — even when `crest reg y < q` (slack). -/
theorem reflect_wide_head_of_two_crossing_roofs (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (rx : r ≤ x) (xd : x < d) (dz₁ : d ≤ z₁) (z₁z₂ : z₁ < z₂)
    (h₁ : Fact [x, y, z₁] 1) (h₂ : Fact [x, y, z₂] 1) (ax : a < x) :
    ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x ∧
      ∃ w', q < w' ∧ w' < z₂ ∧ Fact [x', x, w'] 1 := by
  have qz₁ : q < z₁ := (lt_crest reg q).trans_le (e.ge.trans dz₁)
  obtain ⟨x', ax', x'x, W', w', _, qlt, w'z₂, h'⟩ :=
    reflect_wide_head_of_high_roof reg H B R U e rx xd (dz₁.trans z₁z₂.le) h₂
      qz₁.le z₁z₂ h₁ ax
  exact ⟨x', ax', x'x, W', w', qlt qz₁, w'z₂, h'⟩

/-- Generalization of `least_head_reflection_of_fact_q`: at the least crossing head `x₀`,
if a crossing witness `(y₀, z₀)` admits ANY high roof `w ∈ [q, z₀)` with `Fact [x₀, y₀, w] 1`,
then every guarded reflection on any finite `F ⊆ [0, z₀)` maps `q` to `run reg q j` and `w`
to `run reg q k` (`j ≤ k`, and `0 < k` if `q < w`), maps all of `F ∩ [0, w]` below `d`,
and produces cofinally many non-crossing `Wide` predecessors `x' < x₀` with
`Fact [x', x₀, run reg q k] 1`. -/
theorem least_head_reflection_of_high_roof (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (hx₀ : CrossHead r d x₀) (hmin : ∀ x < x₀, ¬ CrossHead r d x)
    (dz₀ : d ≤ z₀) (h₀ : Fact [x₀, y₀, z₀] 1)
    (qw : q ≤ w) (wz₀ : w < z₀) (hx₀y₀w : Fact [x₀, y₀, w] 1) :
    (∀ F : Finset Ω, (∀ u ∈ F, u < z₀) →
      ∃ f, PosCopy x₀ F f ∧
        (y₀ ∈ F → f y₀ = x₀) ∧
        (q ∈ F → ∃ j : ℕ, f q = run reg q j) ∧
        (w ∈ F → ∃ k : ℕ, f w = run reg q k ∧ (q < w → 0 < k)) ∧
        (∀ u ∈ F, u ≤ w → f u < d)) ∧
    (∀ a < x₀, ∃ x', a < x' ∧ x' < x₀ ∧ Wide reg x' x₀ ∧
      ¬ CrossHead r d x' ∧ ∃ k : ℕ, (q < w → 0 < k) ∧ Fact [x', x₀, run reg q k] 1) := by
  classical
  obtain ⟨rx₀, x₀d, _⟩ := hx₀
  obtain ⟨b', q', B', bx₀, cx₀y₀, cy₀q, e', R', U'⟩ := H.zone reg rx₀ x₀d dz₀ h₀
  obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
  have W₀ : Wide reg x₀ y₀ := H.wide reg rx₀ x₀d dz₀ h₀
  have x₀y₀ : x₀ < y₀ := W₀.pin.lt
  have y₀z₀ : y₀ < z₀ := (triple_shape h₀).2
  obtain ⟨Fq, Fq_le, q_mem, Fq_guard⟩ := U.guard reg
  have hRefl : ∀ F : Finset Ω, (∀ u ∈ F, u < z₀) →
      ∃ f, PosCopy x₀ F f ∧
        (y₀ ∈ F → f y₀ = x₀) ∧
        (q ∈ F → ∃ j : ℕ, f q = run reg q j) ∧
        (w ∈ F → ∃ k : ℕ, f w = run reg q k ∧ (q < w → 0 < k)) ∧
        (∀ u ∈ F, u ≤ w → f u < d) := by
    intro F hF
    let G := insert b (insert x₀ (insert y₀ (insert w (F ∪ Fq))))
    have F_sub : F ⊆ G := fun u hu => by simp [G, hu]
    have Fq_sub : Fq ⊆ G := fun u hu => by simp [G, hu]
    have b_mem : b ∈ G := by simp [G]
    have x₀_mem : x₀ ∈ G := by simp [G]
    have y₀_mem : y₀ ∈ G := by simp [G]
    have w_mem : w ∈ G := by simp [G]
    have q_memG : q ∈ G := by simp [G, q_mem]
    have G_lt : ∀ u ∈ G, u < z₀ := by
      intro u hu
      simp only [G, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | rfl | rfl | rfl | hu | hu
      · exact (bx₀.trans x₀d).trans_le dz₀
      · exact x₀d.trans_le dz₀
      · exact y₀z₀
      · exact wz₀
      · exact hF u hu
      · exact ((Fq_le u hu).trans_lt ((lt_crest reg q).trans_eq e.symm)).trans_le dz₀
    obtain ⟨f, hCopy, hfy₀, _⟩ := (triple_iff x₀y₀ y₀z₀).mp h₀ G y₀_mem G_lt
    have Tx₀ : T ≤ x₀ := (B.step_bound reg).trans bx₀.le
    have hPosT : PosCopy T Fq f :=
      posCopy_mono_subset (posCopy_mono_param Tx₀ hCopy) Fq_sub
    have q_le_fq : q ≤ f q := Fq_guard f hPosT
    have fq_le_fw : f q ≤ f w := by
      rcases qw.eq_or_lt with rfl | qlt
      · exact le_rfl
      · exact (hCopy.1 q q_memG w w_mem qlt).le
    have q_le_fw : q ≤ f w := q_le_fq.trans fq_le_fw
    have fb_eq : f b = b := hCopy.2.1 b b_mem bx₀
    have b_lt_fx₀ : b < f x₀ := fb_eq ▸ hCopy.1 b b_mem x₀ x₀_mem bx₀
    have fx₀_lt_x₀ : f x₀ < x₀ := hfy₀ ▸ hCopy.1 x₀ x₀_mem y₀ y₀_mem x₀y₀
    have h_fx₀_x₀_fw : Fact [f x₀, x₀, f w] 1 := by
      have hmap := hCopy.2.2 [x₀, y₀, w] 1 (by simp [x₀_mem, y₀_mem, w_mem]) hx₀y₀w
      simpa [hfy₀] using hmap
    have fw_lt_d : f w < d := by
      by_contra hge
      push Not at hge
      exact hmin (f x₀) fx₀_lt_x₀
        ⟨(B.start.trans b_lt_fx₀).le, fx₀_lt_x₀.trans x₀d, x₀, f w, hge, h_fx₀_x₀_fw⟩
    have fq_lt_d : f q < d := fq_le_fw.trans_lt fw_lt_d
    obtain ⟨j, hj⟩ := eq_run_of_lt_crest reg q_le_fq (fq_lt_d.trans_eq e)
    obtain ⟨k, hk⟩ := eq_run_of_lt_crest reg q_le_fw (fw_lt_d.trans_eq e)
    have hk_pos : q < w → 0 < k := by
      intro qlt
      have q_lt_fw : q < f w := q_le_fq.trans_lt (hCopy.1 q q_memG w w_mem qlt)
      by_contra hk0
      have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk0'
      rw [hk] at q_lt_fw
      exact (lt_irrefl q) q_lt_fw
    refine ⟨f, posCopy_mono_subset hCopy F_sub, fun _ => hfy₀,
      fun _ => ⟨j, hj⟩, fun _ => ⟨k, hk, hk_pos⟩, ?_⟩
    intro u hu uw
    rcases uw.lt_or_eq with ult | rfl
    · exact (hCopy.1 u (F_sub hu) w w_mem ult).trans fw_lt_d
    · exact fw_lt_d
  have hPred : ∀ a < x₀, ∃ x', a < x' ∧ x' < x₀ ∧ Wide reg x' x₀ ∧
      ¬ CrossHead r d x' ∧ ∃ k : ℕ, (q < w → 0 < k) ∧ Fact [x', x₀, run reg q k] 1 := by
    intro a ax₀
    obtain ⟨x', ax', x'x₀, W', w', qw', qlt', _, h_x'_x₀_w'⟩ :=
      reflect_wide_head_of_high_roof reg H B R U e rx₀ x₀d dz₀ h₀ qw wz₀ hx₀y₀w (max_lt ax₀ bx₀)
    have notC : ¬ CrossHead r d x' := hmin x' x'x₀
    have w'd : w' < d := by
      by_contra hge
      push Not at hge
      have rx' : r ≤ x' := (B.start.trans ((le_max_right a b).trans_lt ax')).le
      exact notC ⟨rx', x'x₀.trans x₀d, x₀, w', hge, h_x'_x₀_w'⟩
    obtain ⟨k, rfl⟩ := eq_run_of_lt_crest reg qw' (w'd.trans_eq e)
    have hk_pos : q < w → 0 < k := by
      intro qlt
      have q_lt_rk : q < run reg q k := qlt' qlt
      by_contra hk0
      have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk0'
      exact (lt_irrefl q) q_lt_rk
    exact ⟨x', (le_max_left a b).trans_lt ax', x'x₀, W', notC, k, hk_pos, h_x'_x₀_w'⟩
  exact ⟨hRefl, hPred⟩

/-- Sharp roof-multiplicity dichotomy for every crossing pair `(x, y)` at `FirstLossCrossing reg r d`.
Either `(x, y)` has a high roof `w ∈ [q, z)` below some crossing roof `z ≥ d` — in which case `x`
has cofinally many `Wide` predecessors below `x` — OR `(x, y)` is an **isolated slack crossing**:
`crest reg y < q`, no `w ∈ [q, d)` satisfies `Fact [x, y, w] 1` (no `UnitLoss` roof in `[b, d)`),
and `(x, y)` has a **unique** crossing roof `z ≥ d`. -/
theorem crossing_pair_roof_dichotomy (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (rx : r ≤ x) (xd : x < d) (hcross : ∃ z, d ≤ z ∧ Fact [x, y, z] 1) :
    (∃ z, d ≤ z ∧ Fact [x, y, z] 1 ∧ HasHighRoof q x y z ∧
      ∀ a < x, ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x ∧
        ∃ w', q ≤ w' ∧ w' < z ∧ Fact [x', x, w'] 1) ∨
    (crest reg y < q ∧
      (∀ w, q ≤ w → w < d → ¬ Fact [x, y, w] 1) ∧
      (∀ k : ℕ, ¬ Fact [x, y, run reg q k] 1) ∧
      ∃! z, d ≤ z ∧ Fact [x, y, z] 1) := by
  by_cases hHR : ∃ z, d ≤ z ∧ Fact [x, y, z] 1 ∧ HasHighRoof q x y z
  · left
    obtain ⟨z, dz, hz, w, qw, wz, hxyw⟩ := hHR
    refine ⟨z, dz, hz, ⟨w, qw, wz, hxyw⟩, fun a ax => ?_⟩
    obtain ⟨x', ax', x'x, W', w', qw', _, w'z, h'⟩ :=
      reflect_wide_head_of_high_roof reg H B R U e rx xd dz hz qw wz hxyw ax
    exact ⟨x', ax', x'x, W', w', qw', w'z, h'⟩
  · right
    push Not at hHR
    obtain ⟨z, dz, hz⟩ := hcross
    obtain ⟨b', q', B', bx', cxy', cyq', e', R', U'⟩ := H.zone reg rx xd dz hz
    obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
    have noHR : ∀ z', d ≤ z' → Fact [x, y, z'] 1 → ∀ w, q ≤ w → w < z' → ¬ Fact [x, y, w] 1 := by
      intro z' dz' hz' w qw wz' hxyw
      exact hHR z' dz' hz' ⟨w, qw, wz', hxyw⟩
    have hno_qd : ∀ w, q ≤ w → w < d → ¬ Fact [x, y, w] 1 := fun w qw wd =>
      noHR z dz hz w qw (wd.trans_le dz)
    have hno_run : ∀ k : ℕ, ¬ Fact [x, y, run reg q k] 1 := fun k =>
      hno_qd (run reg q k) (run_ge reg q k) ((run_lt_crest reg q k).trans_eq e.symm)
    have hslack : crest reg y < q := by
      refine cyq'.lt_of_ne fun htight => ?_
      have hxyq : Fact [x, y, q] 1 := htight ▸ wide_iff.mp (H.wide reg rx xd dz hz)
      exact hno_qd q le_rfl ((lt_crest reg q).trans_eq e.symm) hxyq
    have huniq : ∃! z', d ≤ z' ∧ Fact [x, y, z'] 1 := by
      refine ⟨z, ⟨dz, hz⟩, fun z' ⟨dz', hz'⟩ => ?_⟩
      rcases lt_trichotomy z' z with hlt | rfl | hgt
      · exfalso
        exact noHR z dz hz z' ((lt_crest reg q).le.trans (e.ge.trans dz')) hlt hz'
      · rfl
      · exfalso
        exact noHR z' dz' hz' z ((lt_crest reg q).le.trans (e.ge.trans dz)) hgt hz
    exact ⟨hslack, hno_qd, hno_run, huniq⟩

/-- Unconditional guarded reflection at ANY crossing triple `Fact [x, y, z] 1`
(tight OR slack, unique roof OR multiple roofs): for every finite `F ⊆ [0, z)` and every `n : ℕ`,
reflecting `Fact [x, y, crest reg y] 1`, `run reg y 0, ..., run reg y (n+1)`, and `U.guard reg`
yields `f` with `PosCopy x F f`, `f y = x`, `q ≤ f q`, `b < f x < x`,
`Fact [f x, x, f (crest reg y)] 1`, `run reg x (n + 1) < f (crest reg y) < z`,
`Width reg n (f x) x`, and `Wide reg (f x) x` whenever `crest reg x ≤ f (crest reg y)`. -/
theorem reflect_width_head_unconditional (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (rx : r ≤ x) (xd : x < d) (dz : d ≤ z) (h : Fact [x, y, z] 1)
    (F : Finset Ω) (hF : ∀ u ∈ F, u < z) (n : ℕ) :
    ∃ f, PosCopy x F f ∧
      f y = x ∧
      q ≤ f q ∧
      b < f x ∧ f x < x ∧
      Fact [f x, x, f (crest reg y)] 1 ∧
      run reg x (n + 1) < f (crest reg y) ∧
      f (crest reg y) < z ∧
      Width reg n (f x) x ∧
      (crest reg x ≤ f (crest reg y) → Wide reg (f x) x) := by
  classical
  obtain ⟨b', q', B', bx', cxy', cyq', e', R', U'⟩ := H.zone reg rx xd dz h
  obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
  have Wxy : Wide reg x y := H.wide reg rx xd dz h
  have xy : x < y := Wxy.pin.lt
  have yz : y < z := (triple_shape h).2
  have hxyc : Fact [x, y, crest reg y] 1 := wide_iff.mp Wxy
  have cz : crest reg y < z :=
    cyq'.trans_lt ((lt_crest reg q).trans_le (e.ge.trans dz))
  obtain ⟨Fq, Fq_le, q_mem, Fq_guard⟩ := U.guard reg
  let S : Finset Ω := (Finset.range (n + 2)).image (run reg y)
  let G : Finset Ω := insert b (insert x (insert y (insert (crest reg y) (S ∪ (F ∪ Fq)))))
  have F_sub : F ⊆ G := fun u hu => by simp [G, hu]
  have Fq_sub : Fq ⊆ G := fun u hu => by simp [G, hu]
  have b_mem : b ∈ G := by simp [G]
  have x_mem : x ∈ G := by simp [G]
  have y_mem : y ∈ G := by simp [G]
  have c_mem : crest reg y ∈ G := by simp [G]
  have I (k : ℕ) (hk : k ≤ n + 1) : run reg y k ∈ G := by
    have hS : run reg y k ∈ S :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    simp [G, hS]
  have G_lt : ∀ u ∈ G, u < z := by
    intro u hu
    simp only [G, Finset.mem_insert, Finset.mem_union] at hu
    rcases hu with rfl | rfl | rfl | rfl | hu | hu | hu
    · exact (bx'.trans xd).trans_le dz
    · exact xd.trans_le dz
    · exact yz
    · exact cz
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
      exact (run_lt_crest reg y k).trans cz
    · exact hF u hu
    · exact (Fq_le u hu).trans_lt ((lt_crest reg q).trans_le (e.ge.trans dz))
  obtain ⟨f, hCopy, hfy, hf_lt⟩ := (triple_iff xy yz).mp h G y_mem G_lt
  have Tx : T ≤ x := (B.step_bound reg).trans bx'.le
  have hPosT : PosCopy T Fq f :=
    posCopy_mono_subset (posCopy_mono_param Tx hCopy) Fq_sub
  have q_le_fq : q ≤ f q := Fq_guard f hPosT
  have fb_eq : f b = b := hCopy.2.1 b b_mem bx'
  have b_lt_fx : b < f x := fb_eq ▸ hCopy.1 b b_mem x x_mem bx'
  have fx_lt_x : f x < x := hfy ▸ hCopy.1 x x_mem y y_mem xy
  have h_fx_x_fc : Fact [f x, x, f (crest reg y)] 1 := by
    have hmap := hCopy.2.2 [x, y, crest reg y] 1 (by simp [x_mem, y_mem, c_mem]) hxyc
    simpa [hfy] using hmap
  have hrun_le : run reg x (n + 1) ≤ f (run reg y (n + 1)) :=
    run_le_of_map reg
      (fun k hk => hCopy.1 _ (I k hk.le) _ (I (k + 1) hk) (run_cov reg y k).1)
      (by simpa [run] using hfy.symm.le)
  have hrun_lt_fc : run reg x (n + 1) < f (crest reg y) :=
    hrun_le.trans_lt (hCopy.1 _ (I (n + 1) le_rfl) _ c_mem (run_lt_crest reg y (n + 1)))
  have hWidth : Width reg n (f x) x :=
    ⟨f (crest reg y), (run_cov reg x n).1.trans hrun_lt_fc, h_fx_x_fc⟩
  exact ⟨f, posCopy_mono_subset hCopy F_sub, hfy, q_le_fq, b_lt_fx, fx_lt_x,
    h_fx_x_fc, hrun_lt_fc, hf_lt _ c_mem, hWidth,
    fun hcx => Wide.some reg h_fx_x_fc hcx⟩

/-- Unconditional reflection at the least crossing head `x₀` (covering both tight and slack
crossings without assuming `Fact [x₀, y₀, q] 1`): for every finite `F ⊆ [0, z₀)` and every
`n : ℕ`, there exists `f` with `PosCopy x₀ F f`, `f y₀ = x₀`, `q ≤ f q`,
`b < f x₀ < x₀`, `¬ CrossHead r d (f x₀)`, `Fact [f x₀, x₀, f (crest reg y₀)] 1`,
`run reg x₀ (n + 1) < f (crest reg y₀) < d`, `∀ u ∈ F, u ≤ crest reg y₀ → f u < d`,
`Width reg n (f x₀) x₀`, and exact placement of `f (crest reg y₀)`:
either `∃ k, f (crest reg y₀) = run reg q k ∧ Wide reg (f x₀) x₀`,
or `f (crest reg y₀) < q ∧ ¬ UnitLoss reg T (f (crest reg y₀))`. -/
theorem least_head_unconditional_reflection (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (hx₀ : CrossHead r d x₀) (hmin : ∀ x < x₀, ¬ CrossHead r d x)
    (dz₀ : d ≤ z₀) (h₀ : Fact [x₀, y₀, z₀] 1)
    (F : Finset Ω) (hF : ∀ u ∈ F, u < z₀) (n : ℕ) :
    ∃ f, PosCopy x₀ F f ∧
      f y₀ = x₀ ∧
      q ≤ f q ∧
      b < f x₀ ∧ f x₀ < x₀ ∧ ¬ CrossHead r d (f x₀) ∧
      Fact [f x₀, x₀, f (crest reg y₀)] 1 ∧
      run reg x₀ (n + 1) < f (crest reg y₀) ∧
      f (crest reg y₀) < d ∧
      (∀ u ∈ F, u ≤ crest reg y₀ → f u < d) ∧
      Width reg n (f x₀) x₀ ∧
      ((∃ k : ℕ, f (crest reg y₀) = run reg q k ∧ Wide reg (f x₀) x₀) ∨
        (f (crest reg y₀) < q ∧ ¬ UnitLoss reg T (f (crest reg y₀)))) := by
  classical
  obtain ⟨rx₀, x₀d, _⟩ := hx₀
  obtain ⟨b', q', B', bx₀, cx₀y₀, cy₀q, e', R', U'⟩ := H.zone reg rx₀ x₀d dz₀ h₀
  obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
  have cz₀ : crest reg y₀ < z₀ :=
    cy₀q.trans_lt ((lt_crest reg q).trans_le (e.ge.trans dz₀))
  let F' : Finset Ω := insert (crest reg y₀) F
  have hF' : ∀ u ∈ F', u < z₀ := by
    intro u hu
    simp only [F', Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact cz₀
    · exact hF u hu
  obtain ⟨f, hCopy', hfy₀, q_le_fq, b_lt_fx₀, fx₀_lt_x₀, h_fx₀_x₀_fc,
      hrun_lt_fc, _, hWidth, hWide⟩ :=
    reflect_width_head_unconditional reg H B R U e rx₀ x₀d dz₀ h₀ F' hF' n
  have notC : ¬ CrossHead r d (f x₀) := hmin (f x₀) fx₀_lt_x₀
  have fc_lt_d : f (crest reg y₀) < d := by
    by_contra hge
    push Not at hge
    exact notC ⟨(B.start.trans b_lt_fx₀).le, fx₀_lt_x₀.trans x₀d, x₀, f (crest reg y₀),
      hge, h_fx₀_x₀_fc⟩
  have hle_d : ∀ u ∈ F, u ≤ crest reg y₀ → f u < d := by
    intro u hu uc
    rcases uc.lt_or_eq with ult | rfl
    · exact (hCopy'.1 u (Finset.mem_insert_of_mem hu) (crest reg y₀)
        (Finset.mem_insert_self _ _) ult).trans fc_lt_d
    · exact fc_lt_d
  have hplace :
      (∃ k : ℕ, f (crest reg y₀) = run reg q k ∧ Wide reg (f x₀) x₀) ∨
      (f (crest reg y₀) < q ∧ ¬ UnitLoss reg T (f (crest reg y₀))) := by
    rcases le_or_gt q (f (crest reg y₀)) with qfc | fcq
    · left
      obtain ⟨k, hk⟩ := eq_run_of_lt_crest reg qfc (fc_lt_d.trans_eq e)
      have cx₀_le_fc : crest reg x₀ ≤ f (crest reg y₀) :=
        cx₀y₀.trans ((lt_crest reg y₀).le.trans (cy₀q.trans qfc))
      exact ⟨k, hk, hWide cx₀_le_fc⟩
    · right
      have b_le_fc : b ≤ f (crest reg y₀) :=
        bx₀.le.trans ((run_ge reg x₀ (n + 1)).trans hrun_lt_fc.le)
      have notU : ¬ UnitLoss reg T (f (crest reg y₀)) := by
        rw [unitLoss_iff_ge_on_zone reg B R U b_le_fc (fc_lt_d.trans_eq e)]
        exact fcq.not_ge
      exact ⟨fcq, notU⟩
  exact ⟨f, posCopy_mono_subset hCopy' (Finset.subset_insert _ _), hfy₀, q_le_fq,
    b_lt_fx₀, fx₀_lt_x₀, notC, h_fx₀_x₀_fc, hrun_lt_fc, fc_lt_d, hle_d, hWidth, hplace⟩

/-- Refined `PosCoreI P` criterion under the first-cut unit-loss hypothesis:
`PosCoreI P` holds if no `LossLimit` `d ∈ (r, P]` (with canonical zone `(b, q)`) has a
crossing pair `(x, y)` that is either:
(1) a limit of `Wide` predecessors below `x`, OR
(2) an isolated slack pair (`crest reg y < q`, no `UnitLoss` roof in `[q, d)`) with a unique
    crossing roof above `d`. -/
theorem core_of_no_wide_limit_and_no_unique_slack_roof
    (u : UnitLoss reg T r) (s : NextCut D r)
    (K : ∀ d, r < d → d ≤ P → LossLimit reg d →
      ∀ b q, LossBoundary reg r b → Reach b q → UnitLoss reg T q → d = crest reg q →
      ∀ x y, r ≤ x → x < d → (∃ z, d ≤ z ∧ Fact [x, y, z] 1) →
        ¬ (∀ a < x, ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x) ∧
        ¬ (crest reg y < q ∧ (∀ k : ℕ, ¬ Fact [x, y, run reg q k] 1) ∧
            ∃! z, d ≤ z ∧ Fact [x, y, z] 1)) :
    PosCoreI P := by
  by_contra v
  obtain ⟨d, H⟩ := u.first_crossing reg s v
  obtain ⟨b, q, B, R, U, e, _, _, _, _⟩ := canonical_zone reg H
  obtain ⟨x, y, z, rx, xd, dz, h⟩ := H.hit
  obtain ⟨hNoWide, hNoSlack⟩ := K d H.past H.upper H.supply b q B R U e x y rx xd ⟨z, dz, h⟩
  rcases crossing_pair_roof_dichotomy reg H B R U e rx xd ⟨z, dz, h⟩ with
    ⟨_, _, _, _, hWide⟩ | ⟨hslack, _, hno_run, huniq⟩
  · exact hNoWide fun a ax => by
      obtain ⟨x', ax', x'x, W', _⟩ := hWide a ax
      exact ⟨x', ax', x'x, W'⟩
  · exact hNoSlack ⟨hslack, hno_run, huniq⟩

end LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection

#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection.reflect_wide_head_of_high_roof
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection.reflect_wide_head_of_unitLoss_roof
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection.reflect_wide_head_of_two_crossing_roofs
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection.least_head_reflection_of_high_roof
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection.crossing_pair_roof_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection.reflect_width_head_unconditional
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection.least_head_unconditional_reflection
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection.core_of_no_wide_limit_and_no_unique_slack_roof
