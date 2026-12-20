import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteDepth
import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteGuard

/-!
# Canonical crossing zone, UnitLoss classification, and guarded Wide reflection at a first crossing

For `H : FirstLossCrossing reg r d` (Active #2, I-side, extending A-R2141):
1. Every point in `[q, crest reg q)` is a finite successor `run reg q k`, so no
   `LossLimit` lies in `(b, d)` and the crossing zone `(b, q)` from `H.zone` is
   uniquely determined by `H` (`b` is the greatest `LossLimit` strictly below `d`,
   and `q` is the least `UnitLoss` in `[b, d)`).
2. On `[b, d)`, `UnitLoss reg T w ↔ q ≤ w` (equivalently `∃ k, w = run reg q k`).
3. Every crossing triple `Fact [x, y, z] 1` (`r ≤ x < d ≤ z`) is confined to the
   same canonical zone `(b, q)`: `b < x`, `crest reg x ≤ y`, `crest reg y ≤ q`,
   `Wide reg x y`, and `x` is `crest`-closed (`∀ a < x, crest reg a < x` and
   `∀ a < x, ∀ n, crestTower reg a n < x`).
4. Every crossing triple falls into an exact tight-vs-slack dichotomy relative to `q`:
   - **Tight (`crest reg y = q`, or more generally `Fact [x, y, q] 1`)**:
     reflecting `Fact [x, y, q] 1` through `Fact [x, y, z] 1` with `U.guard reg`
     forces `q ≤ f q` while `f y = x`, yielding cofinally many `Wide` predecessors
     below `x`: `∀ a < x, ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x ∧ ∃ w, q ≤ w ∧ w < z ∧ Fact [x', x, w] 1`.
     At the least crossing head `x₀`, if a crossing witness satisfies `Fact [x₀, y₀, q] 1`
     (in particular if `crest reg y₀ = q`), every guarded reflection on any finite
     `F ⊆ [0, d)` must map `q` into `[q, d)` (`∃ k, f q = run reg q k`), and `x₀`
     has cofinally many non-crossing `Wide` predecessors `x' < x₀` with
     `Fact [x', x₀, run reg q k] 1`.
   - **Slack (`crest reg y < q`)**:
     the `Wide` witness `Fact [x, y, crest reg y] 1` lies strictly inside the
     loss-free interval `(b, q)`, and `¬ UnitLoss reg T (crest reg y)`.
5. Under the first-cut loss hypothesis (`u : UnitLoss reg T r`, `s : NextCut D r`),
   `PosCoreI P` follows if no `crest`-closed point in `(r, P)` has a `Wide` partner
   below `P`.
-/

namespace LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit

open LogicUnity.CrossRepo.ImageCoreCofinalLift
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b b' c d e z p q q' r x y w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

/-- Every element in `[q, run reg q n)` is `run reg q k` for some `k < n`. -/
theorem eq_run_of_lt_run (qw : q ≤ w) (wn : w < run reg q n) :
    ∃ k < n, w = run reg q k := by
  induction n with
  | zero =>
    exact (wn.not_ge qw).elim
  | succ n ih =>
    have wle : w ≤ run reg q n := le_of_not_gt fun h => (run_cov reg q n).2 h wn
    rcases wle.eq_or_lt with rfl | h
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · obtain ⟨k, kn, rfl⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt kn, rfl⟩

/-- Every element in `[q, crest reg q)` is a finite successor `run reg q k`. -/
theorem eq_run_of_lt_crest (qw : q ≤ w) (wc : w < crest reg q) :
    ∃ k : ℕ, w = run reg q k := by
  obtain ⟨n, wn⟩ := before_crest wc
  obtain ⟨k, _, hk⟩ := eq_run_of_lt_run reg qw (wn.trans_lt (run_cov reg q n).1)
  exact ⟨k, hk⟩

/-- No point strictly between `q` and `crest reg q` can be a `LossLimit`. -/
theorem not_lossLimit_of_gt_lt_crest (qw : q < w) (wc : w < crest reg q) :
    ¬ LossLimit reg w := by
  obtain ⟨k, rfl⟩ := eq_run_of_lt_crest reg qw.le wc
  cases k with
  | zero => exact (lt_irrefl q qw).elim
  | succ k => exact fun L => L.limit reg (run reg q k) (run_cov reg q k)

/-- Every `run reg q k` inherits `UnitLoss reg T` from `q`. -/
theorem unitLoss_run_all (U : UnitLoss reg T q) (k : ℕ) :
    UnitLoss reg T (run reg q k) := by
  cases k with
  | zero => exact U
  | succ k => exact U.steps reg (k + 1)

/-- On `[b, crest reg q)`, `UnitLoss reg T w` holds iff `q ≤ w`. -/
theorem unitLoss_iff_ge_on_zone (B : LossBoundary reg r b)
    (R : Reach b q) (U : UnitLoss reg T q)
    (bw : b ≤ w) (wd : w < crest reg q) :
    UnitLoss reg T w ↔ q ≤ w := by
  constructor
  · intro Uw
    by_contra h
    push Not at h
    exact h.ne ((B.below reg R U bw h.le).mp Uw)
  · intro qw
    obtain ⟨k, rfl⟩ := eq_run_of_lt_crest reg qw wd
    exact unitLoss_run_all reg U k

/-- On `[b, crest reg q)`, `UnitLoss reg T w` holds iff `w = run reg q k` for some `k`. -/
theorem unitLoss_iff_eq_run_on_zone (B : LossBoundary reg r b)
    (R : Reach b q) (U : UnitLoss reg T q)
    (bw : b ≤ w) (wd : w < crest reg q) :
    UnitLoss reg T w ↔ ∃ k : ℕ, w = run reg q k := by
  rw [unitLoss_iff_ge_on_zone reg B R U bw wd]
  constructor
  · exact fun qw => eq_run_of_lt_crest reg qw wd
  · rintro ⟨k, rfl⟩
    exact run_ge reg q k

/-- No `LossLimit` lies strictly between `b` and `crest reg q`. -/
theorem no_lossLimit_between (B : LossBoundary reg r b)
    (R : Reach b q) (U : UnitLoss reg T q)
    (bw : b < w) (wd : w < crest reg q) :
    ¬ LossLimit reg w := by
  intro L
  rcases le_or_gt w q with wq | qw
  · obtain ⟨u, bu, uw, Uu⟩ := L b bw
    have uq : u < q := uw.trans_le wq
    exact uq.ne ((B.below reg R U bu.le uq.le).mp Uu)
  · exact not_lossLimit_of_gt_lt_crest reg qw wd L

/-- Uniqueness of the crossing zone `(b, q)` for a fixed endpoint `d = crest reg q`. -/
theorem zone_unique
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (B' : LossBoundary reg r b') (R' : Reach b' q') (U' : UnitLoss reg T q')
    (e : crest reg q = crest reg q') :
    b = b' ∧ q = q' := by
  have hb : b = b' := by
    rcases lt_trichotomy b b' with h | rfl | h
    · exfalso
      have b'd : b' < crest reg q := (R'.1.trans_lt (lt_crest reg q')).trans_eq e.symm
      exact no_lossLimit_between reg B R U h b'd B'.supply
    · rfl
    · exfalso
      have bd : b < crest reg q' := (R.1.trans_lt (lt_crest reg q)).trans_eq e
      exact no_lossLimit_between reg B' R' U' h bd B.supply
  subst hb
  have hq : q = q' := by
    rcases lt_trichotomy q q' with h | rfl | h
    · exact ((B'.below reg R' U' R.1 h.le).mp U)
    · rfl
    · exact ((B.below reg R U R'.1 h.le).mp U').symm
  exact ⟨rfl, hq⟩

/-- Every `Width reg 1` head is `crest`-closed (`∀ a < x, crest reg a < x`)
and strictly bounds every finite `crestTower` iterate. -/
theorem width_one_crest_closed (V : Width reg 1 x y) :
    (∀ a < x, crest reg a < x) ∧ (∀ a < x, ∀ n, crestTower reg a n < x) := by
  have hcrest : ∀ a < x, crest reg a < x := by
    intro a ax
    obtain ⟨u, ux, au, Wu⟩ := V.incoming {a} (by simp [ax])
    have au' : a < u := au a (by simp)
    have unocov : ∀ v, ¬ v ⋖ u := by
      intro v hvu
      obtain ⟨z, _, h⟩ := Wu
      exact no_triple_succ hvu x z h
    exact (crest_le (run_below reg au' unocov)).trans_lt ux
  have htower : ∀ a < x, ∀ n, crestTower reg a n < x := by
    intro a ax n
    induction n with
    | zero => exact ax
    | succ n ih =>
      rw [crestTower_succ]
      exact hcrest _ ih
  exact ⟨hcrest, htower⟩

/-- A `FirstLossCrossing reg r d` determines a unique canonical crossing zone `(b, q)`
that confines every crossing triple at `d` and classifies `LossLimit` and `UnitLoss` below `d`. -/
theorem canonical_zone (H : FirstLossCrossing reg r d) :
    ∃ b q, LossBoundary reg r b ∧ Reach b q ∧ UnitLoss reg T q ∧ d = crest reg q ∧
      (∀ w, b < w → w < d → ¬ LossLimit reg w) ∧
      (∀ w, b ≤ w → w < d → (UnitLoss reg T w ↔ q ≤ w)) ∧
      (∀ w, b ≤ w → w < d → (UnitLoss reg T w ↔ ∃ k : ℕ, w = run reg q k)) ∧
      (∀ x y z, r ≤ x → x < d → d ≤ z → Fact [x, y, z] 1 →
        b < x ∧ crest reg x ≤ y ∧ crest reg y ≤ q ∧ Wide reg x y ∧
          (∀ a < x, crest reg a < x) ∧ (∀ a < x, ∀ n, crestTower reg a n < x)) := by
  obtain ⟨x₀, y₀, z₀, rx₀, x₀d, dz₀, h₀⟩ := H.hit
  obtain ⟨b, q, B, _, _, _, e, R, U⟩ := H.zone reg rx₀ x₀d dz₀ h₀
  refine ⟨b, q, B, R, U, e,
    fun w bw wd => no_lossLimit_between reg B R U bw (wd.trans_eq e),
    fun w bw wd => unitLoss_iff_ge_on_zone reg B R U bw (wd.trans_eq e),
    fun w bw wd => unitLoss_iff_eq_run_on_zone reg B R U bw (wd.trans_eq e), ?_⟩
  intro x y z rx xd dz h
  obtain ⟨b', q', B', b'x, cxy, cyq', e', R', U'⟩ := H.zone reg rx xd dz h
  obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
  have Wxy : Wide reg x y := H.wide reg rx xd dz h
  obtain ⟨hcrest, htower⟩ := width_one_crest_closed reg (Wxy 1)
  exact ⟨b'x, cxy, cyq', Wxy, hcrest, htower⟩

/-- Whenever a crossing triple `Fact [x, y, z] 1` at `H : FirstLossCrossing reg r d`
also satisfies `Fact [x, y, q] 1`, reflecting through `U.guard reg` produces cofinally
many `Wide` predecessors below `x`, together with a witness roof `w ∈ [q, z)`. -/
theorem reflect_wide_head_of_fact_q (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (rx : r ≤ x) (xd : x < d) (dz : d ≤ z) (h : Fact [x, y, z] 1)
    (hxyq : Fact [x, y, q] 1) (ax : a < x) :
    ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x ∧
      ∃ w, q ≤ w ∧ w < z ∧ Fact [x', x, w] 1 := by
  classical
  obtain ⟨b', q', B', bx', cxy', cyq', e', R', U'⟩ := H.zone reg rx xd dz h
  obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
  have Wxy : Wide reg x y := H.wide reg rx xd dz h
  have xy : x < y := Wxy.pin.lt
  have yz : y < z := (triple_shape h).2
  obtain ⟨Fq, Fq_le, q_mem, Fq_guard⟩ := U.guard reg
  let F := insert a (insert x (insert y Fq))
  have y_mem : y ∈ F := by simp [F]
  have x_mem : x ∈ F := by simp [F]
  have a_mem : a ∈ F := by simp [F]
  have q_memF : q ∈ F := by simp [F, q_mem]
  have Fq_sub : Fq ⊆ F := fun u hu => by simp [F, hu]
  have qz : q < z := (lt_crest reg q).trans_le (e.ge.trans dz)
  have F_lt : ∀ u ∈ F, u < z := by
    intro u hu
    simp only [F, Finset.mem_insert] at hu
    rcases hu with rfl | rfl | rfl | hu
    · exact ax.trans (xy.trans yz)
    · exact xy.trans yz
    · exact yz
    · exact (Fq_le u hu).trans_lt qz
  obtain ⟨f, hCopy, hfy, hf_lt⟩ := (triple_iff xy yz).mp h F y_mem F_lt
  have Tx : T ≤ x := (B.step_bound reg).trans bx'.le
  have hPosT : PosCopy T Fq f :=
    posCopy_mono_subset (posCopy_mono_param Tx hCopy) Fq_sub
  have q_le_fq : q ≤ f q := Fq_guard f hPosT
  have fa_eq : f a = a := hCopy.2.1 a a_mem ax
  have a_lt_fx : a < f x := fa_eq ▸ hCopy.1 a a_mem x x_mem ax
  have fx_lt_x : f x < x := hfy ▸ hCopy.1 x x_mem y y_mem xy
  have h_fx_x_fq : Fact [f x, x, f q] 1 := by
    have hmap := hCopy.2.2 [x, y, q] 1 (by simp [x_mem, y_mem, q_memF]) hxyq
    simpa [hfy] using hmap
  have cx_le_fq : crest reg x ≤ f q :=
    cxy'.trans ((lt_crest reg y).le.trans (cyq'.trans q_le_fq))
  have W_fx_x : Wide reg (f x) x := Wide.some reg h_fx_x_fq cx_le_fq
  exact ⟨f x, a_lt_fx, fx_lt_x, W_fx_x, f q, q_le_fq, hf_lt q q_memF, h_fx_x_fq⟩

/-- Tight crossing (`crest reg y = q`): `Fact [x, y, q] 1` holds directly from `Wide reg x y`,
so `x` has cofinally many `Wide` predecessors below `x`. -/
theorem reflect_wide_head_of_tight (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (rx : r ≤ x) (xd : x < d) (dz : d ≤ z) (h : Fact [x, y, z] 1)
    (htight : crest reg y = q) (ax : a < x) :
    ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x ∧
      ∃ w, q ≤ w ∧ w < z ∧ Fact [x', x, w] 1 := by
  have hxyq : Fact [x, y, q] 1 := htight ▸ wide_iff.mp (H.wide reg rx xd dz h)
  exact reflect_wide_head_of_fact_q reg H B R U e rx xd dz h hxyq ax

/-- Exact tight-vs-slack dichotomy for every crossing triple at `H : FirstLossCrossing reg r d`. -/
theorem crossing_dichotomy (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (rx : r ≤ x) (xd : x < d) (dz : d ≤ z) (h : Fact [x, y, z] 1) :
    (crest reg y = q ∧
      ∀ a < x, ∃ x', a < x' ∧ x' < x ∧ Wide reg x' x ∧
        ∃ w, q ≤ w ∧ w < z ∧ Fact [x', x, w] 1) ∨
    (crest reg y < q ∧ b < x ∧ Fact [x, y, crest reg y] 1 ∧
      ¬ UnitLoss reg T (crest reg y)) := by
  obtain ⟨b', q', B', bx', cxy', cyq', e', R', U'⟩ := H.zone reg rx xd dz h
  obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
  rcases cyq'.eq_or_lt with htight | hslack
  · left
    exact ⟨htight, fun a ax => reflect_wide_head_of_tight reg H B R U e rx xd dz h htight ax⟩
  · right
    have Wxy : Wide reg x y := H.wide reg rx xd dz h
    have bcy : b ≤ crest reg y :=
      bx'.le.trans ((lt_crest reg x).le.trans (cxy'.trans (lt_crest reg y).le))
    have notU : ¬ UnitLoss reg T (crest reg y) := by
      rw [unitLoss_iff_ge_on_zone reg B R U bcy (hslack.trans (lt_crest reg q))]
      exact hslack.not_ge
    exact ⟨hslack, bx', wide_iff.mp Wxy, notU⟩

/-- Predicate for a crossing head at `FirstLossCrossing reg r d`. -/
def CrossHead (r d x : Ω) : Prop :=
  r ≤ x ∧ x < d ∧ ∃ y z, d ≤ z ∧ Fact [x, y, z] 1

/-- At the least crossing head `x₀` of `H : FirstLossCrossing reg r d`:
if a crossing witness `(y₀, z₀)` satisfies `Fact [x₀, y₀, q] 1` (in particular
if `crest reg y₀ = q`), then every guarded reflection on any finite `F ⊆ [0, d)`
maps `q` into `[q, d)` (`∃ k, f q = run reg q k`), and `x₀` has cofinally many
non-crossing `Wide` predecessors `x' < x₀` with `Fact [x', x₀, run reg q k] 1`. -/
theorem least_head_reflection_of_fact_q (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (e : d = crest reg q)
    (hx₀ : CrossHead r d x₀) (hmin : ∀ x < x₀, ¬ CrossHead r d x)
    (dz₀ : d ≤ z₀) (h₀ : Fact [x₀, y₀, z₀] 1) (hx₀y₀q : Fact [x₀, y₀, q] 1) :
    (∀ F : Finset Ω, (∀ u ∈ F, u < d) →
      ∃ f, PosCopy x₀ F f ∧
        (y₀ ∈ F → f y₀ = x₀) ∧
        (q ∈ F → ∃ k : ℕ, f q = run reg q k) ∧
        (∀ u ∈ F, u ≤ q → f u < d)) ∧
    (∀ a < x₀, ∃ x', a < x' ∧ x' < x₀ ∧ Wide reg x' x₀ ∧
      ¬ CrossHead r d x' ∧ ∃ k : ℕ, Fact [x', x₀, run reg q k] 1) := by
  classical
  obtain ⟨rx₀, x₀d, _⟩ := hx₀
  obtain ⟨b', q', B', bx₀, cx₀y₀, cy₀q, e', R', U'⟩ := H.zone reg rx₀ x₀d dz₀ h₀
  obtain ⟨rfl, rfl⟩ := zone_unique reg B R U B' R' U' (e.symm.trans e')
  have W₀ : Wide reg x₀ y₀ := H.wide reg rx₀ x₀d dz₀ h₀
  have x₀y₀ : x₀ < y₀ := W₀.pin.lt
  have y₀z₀ : y₀ < z₀ := (triple_shape h₀).2
  obtain ⟨Fq, Fq_le, q_mem, Fq_guard⟩ := U.guard reg
  have hRefl : ∀ F : Finset Ω, (∀ u ∈ F, u < d) →
      ∃ f, PosCopy x₀ F f ∧
        (y₀ ∈ F → f y₀ = x₀) ∧
        (q ∈ F → ∃ k : ℕ, f q = run reg q k) ∧
        (∀ u ∈ F, u ≤ q → f u < d) := by
    intro F hF
    let G := insert b (insert x₀ (insert y₀ (F ∪ Fq)))
    have F_sub : F ⊆ G := fun u hu => by simp [G, hu]
    have Fq_sub : Fq ⊆ G := fun u hu => by simp [G, hu]
    have b_mem : b ∈ G := by simp [G]
    have x₀_mem : x₀ ∈ G := by simp [G]
    have y₀_mem : y₀ ∈ G := by simp [G]
    have q_memG : q ∈ G := by simp [G, q_mem]
    have G_lt : ∀ u ∈ G, u < z₀ := by
      intro u hu
      simp only [G, Finset.mem_insert, Finset.mem_union] at hu
      rcases hu with rfl | rfl | rfl | hu | hu
      · exact (bx₀.trans x₀d).trans_le dz₀
      · exact x₀d.trans_le dz₀
      · exact y₀z₀
      · exact (hF u hu).trans_le dz₀
      · exact ((Fq_le u hu).trans_lt ((lt_crest reg q).trans_eq e.symm)).trans_le dz₀
    obtain ⟨f, hCopy, hfy₀, _⟩ := (triple_iff x₀y₀ y₀z₀).mp h₀ G y₀_mem G_lt
    have Tx₀ : T ≤ x₀ := (B.step_bound reg).trans bx₀.le
    have hPosT : PosCopy T Fq f :=
      posCopy_mono_subset (posCopy_mono_param Tx₀ hCopy) Fq_sub
    have q_le_fq : q ≤ f q := Fq_guard f hPosT
    have fb_eq : f b = b := hCopy.2.1 b b_mem bx₀
    have b_lt_fx₀ : b < f x₀ := fb_eq ▸ hCopy.1 b b_mem x₀ x₀_mem bx₀
    have fx₀_lt_x₀ : f x₀ < x₀ := hfy₀ ▸ hCopy.1 x₀ x₀_mem y₀ y₀_mem x₀y₀
    have h_fx₀_x₀_fq : Fact [f x₀, x₀, f q] 1 := by
      have hmap := hCopy.2.2 [x₀, y₀, q] 1 (by simp [x₀_mem, y₀_mem, q_memG]) hx₀y₀q
      simpa [hfy₀] using hmap
    have fq_lt_d : f q < d := by
      by_contra hge
      push Not at hge
      exact hmin (f x₀) fx₀_lt_x₀
        ⟨(B.start.trans b_lt_fx₀).le, fx₀_lt_x₀.trans x₀d, x₀, f q, hge, h_fx₀_x₀_fq⟩
    obtain ⟨k, hk⟩ := eq_run_of_lt_crest reg q_le_fq (fq_lt_d.trans_eq e)
    refine ⟨f, posCopy_mono_subset hCopy F_sub, fun _ => hfy₀, fun _ => ⟨k, hk⟩, ?_⟩
    intro u hu uq
    rcases uq.lt_or_eq with ult | rfl
    · exact (hCopy.1 u (F_sub hu) q q_memG ult).trans fq_lt_d
    · exact fq_lt_d
  have hPred : ∀ a < x₀, ∃ x', a < x' ∧ x' < x₀ ∧ Wide reg x' x₀ ∧
      ¬ CrossHead r d x' ∧ ∃ k : ℕ, Fact [x', x₀, run reg q k] 1 := by
    intro a ax₀
    obtain ⟨x', ax', x'x₀, W', w, qw, _, h_x'_x₀_w⟩ :=
      reflect_wide_head_of_fact_q reg H B R U e rx₀ x₀d dz₀ h₀ hx₀y₀q (max_lt ax₀ bx₀)
    have notC : ¬ CrossHead r d x' := hmin x' x'x₀
    have wd : w < d := by
      by_contra hge
      push Not at hge
      have rx' : r ≤ x' := (B.start.trans ((le_max_right a b).trans_lt ax')).le
      exact notC ⟨rx', x'x₀.trans x₀d, x₀, w, hge, h_x'_x₀_w⟩
    obtain ⟨k, rfl⟩ := eq_run_of_lt_crest reg qw (wd.trans_eq e)
    exact ⟨x', (le_max_left a b).trans_lt ax', x'x₀, W', notC, k, h_x'_x₀_w⟩
  exact ⟨hRefl, hPred⟩

/-- Every `FirstLossCrossing reg r d` has a unique least crossing head `x₀`. -/
theorem exists_least_crossHead (H : FirstLossCrossing reg r d) :
    ∃ x₀, CrossHead r d x₀ ∧ ∀ x < x₀, ¬ CrossHead r d x := by
  let S := {x | CrossHead r d x}
  have hS : S.Nonempty := by
    obtain ⟨x, y, z, rx, xd, dz, h⟩ := H.hit
    exact ⟨x, rx, xd, y, z, dz, h⟩
  exact ⟨wellFounded_lt.min S hS, wellFounded_lt.min_mem S hS,
    fun x hx hmem => wellFounded_lt.not_lt_min S hmem hx⟩

/-- Under the first-cut loss hypothesis, if no `crest`-closed point in `(r, P)`
has a `Wide` partner below `P`, then `PosCoreI P` holds. -/
theorem core_of_no_crest_closed_wide (u : UnitLoss reg T r) (s : NextCut D r)
    (K : ∀ x y, r < x → y < P → (∀ a < x, crest reg a < x) → ¬ Wide reg x y) :
    PosCoreI P := by
  by_contra v
  obtain ⟨d, H⟩ := u.first_crossing reg s v
  obtain ⟨b, q, B, _, _, e, _, _, _, hconf⟩ := canonical_zone reg H
  obtain ⟨x, y, z, rx, xd, dz, h⟩ := H.hit
  obtain ⟨bx, _, cyq, Wxy, hcrest, _⟩ := hconf x y z rx xd dz h
  have yP : y < P := ((lt_crest reg y).trans_le cyq).trans ((lt_crest reg q).trans_le (e.ge.trans H.upper))
  exact K x y (B.start.trans bx) yP hcrest Wxy

end LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit

#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.eq_run_of_lt_run
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.eq_run_of_lt_crest
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.not_lossLimit_of_gt_lt_crest
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.unitLoss_run_all
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.unitLoss_iff_ge_on_zone
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.unitLoss_iff_eq_run_on_zone
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.no_lossLimit_between
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.zone_unique
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.width_one_crest_closed
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.canonical_zone
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.reflect_wide_head_of_fact_q
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.reflect_wide_head_of_tight
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.crossing_dichotomy
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.exists_least_crossHead
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.least_head_reflection_of_fact_q
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingCanonicalZoneAndWideLimit.core_of_no_crest_closed_wide
