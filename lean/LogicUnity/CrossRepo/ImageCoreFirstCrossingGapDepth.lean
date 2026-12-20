import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitPasteDepth

/-!
# Loss-free gap height and nested loss-gap depth at a first crossing

This module strengthens `ImageCoreCofinalLiftLimitPasteDepth` (A-R2141) on the
`I`-side (`ImageCore`) of `JOINTPINS + stage-1 INVARIANCE`.

Under the first-cut unit-loss hypothesis `UnitLoss reg T r` (`NextCut D r`),
`A-R2141` showed that failure of `PosCoreI P` produces a `FirstLossCrossing reg r d`
with a boundary `b` satisfying `∀ n, LossDepth reg r n b` and `crest reg (crest reg b) ≤ q`
(at least two `ω`-intervals before the next loss `q`).

Here we prove:
1. No `Sparse` point (hence no `Cut` and no `LossBoundary`) can head a `Width 1` pair.
   Consequently, whenever a `LossBoundary` `c` encloses a `Width (n+1)` head `i`
   (`c ≤ i < z`), `c < i` holds strictly.
2. Any `Width n` head `x` strictly above `b` lies at Cantor–Bendixson limit-depth
   `GapDepth b n x` strictly above `b` (and for `n ≥ 1`, `∀ a < x, crest reg a < x`;
   for `n ≥ 2`, `∀ a < x, crestTowerSup reg a < x`).
3. At a `FirstLossCrossing reg r d`, the loss-free gap `(b, q)` contains a crossing
   head `x` with `∀ n, GapDepth b n x` (and cofinally many exact `Width n` markers
   in `(b, x)` for every `n : ℕ`), so in particular
   `crestTowerSup reg b < x < crest reg x ≤ y < crest reg y ≤ q < d = crest reg q`,
   strengthening `crest reg (crest reg b) ≤ q` (`b + ω·2 ≤ q`) to `b + ω² < x < q`
   (and in fact `b + ω^ω ≤ x < q` in terms of `GapDepth`).
4. The boundary `b` satisfies the joint nested hierarchy `LossGapDepth reg r n b`
   for every `n : ℕ`, strengthening `LossDepth` by simultaneously recording that each
   nested `LossBoundary` at depth `k ≥ 1` is followed by a loss-free interval `(c, z)`
   of `GapDepth` at least `k`.
5. Consequently, `PosCoreI P` follows from any of:
   - bounded `LossGapDepth` on `(r, P)`,
   - bounded `GapDepth` inside loss-free gaps after `LossLimit`s in `(r, P)`, or
   - every `LossLimit` `b ∈ (r, P)` having a `UnitLoss` in `[b, crestTowerSup reg b]`.
-/

namespace LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth

open LogicUnity.CrossRepo.ImageCoreCofinalLift
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y w : Ω} {n m k : ℕ}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
local notation "W" => crestTowerSup reg

/-- No sparse point (hence no `Cut` and no `LossBoundary`) can head a `Width 1` pair. -/
theorem not_width_one_of_sparse (S : Sparse a) (V : Width reg 1 a y) : False := by
  obtain ⟨z, hz, h⟩ := V
  have cov : y ⋖ z := S.triple_covBy h
  exact cov.2 (run_cov reg y 0).1 hz

/-- Every `Width (n+1)` head at or above a `Cut` lies strictly above that `Cut`. -/
theorem cut_lt_of_width_succ (K : Cut a) (ax : a ≤ x) (V : Width reg (n + 1) x y) :
    a < x :=
  ax.lt_of_ne fun e =>
    not_width_one_of_sparse reg (e ▸ Cut.sparse K)
      (V.mono (Nat.succ_le_succ (Nat.zero_le n)))

/-- Derived-set limit depth strictly above a base point `b`.
- `GapDepth b 0 x`: `x` is a limit strictly above `b`.
- `GapDepth b (n+1) x`: `GapDepth b n` points are cofinal below `x`. -/
def GapDepth (b : Ω) : ℕ → Ω → Prop
  | 0, x => b < x ∧ ∀ a, ¬ a ⋖ x
  | n + 1, x => b < x ∧ ∀ a < x, ∃ u, a < u ∧ u < x ∧ GapDepth b n u

omit [WellFoundedLT Ω] in
theorem GapDepth.lt (h : GapDepth b n x) : b < x := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.1

omit [WellFoundedLT Ω] in
theorem GapDepth.mono_base (ab : a ≤ b) (h : GapDepth b n x) : GapDepth a n x := by
  induction n generalizing x with
  | zero => exact ⟨ab.trans_lt h.1, h.2⟩
  | succ n ih =>
    refine ⟨ab.trans_lt h.1, fun c cx => ?_⟩
    obtain ⟨u, cu, ux, hu⟩ := h.2 c cx
    exact ⟨u, cu, ux, ih hu⟩

omit [WellFoundedLT Ω] in
theorem GapDepth.pred (h : GapDepth b (n + 1) x) : GapDepth b n x := by
  induction n generalizing x with
  | zero =>
    refine ⟨h.1, fun a cov => ?_⟩
    obtain ⟨u, au, ux, _⟩ := h.2 a cov.1
    exact cov.2 au ux
  | succ n ih =>
    refine ⟨h.1, fun a ax => ?_⟩
    obtain ⟨u, au, ux, hu⟩ := h.2 a ax
    exact ⟨u, au, ux, ih hu⟩

omit [WellFoundedLT Ω] in
theorem GapDepth.mono_depth (mn : m ≤ n) (h : GapDepth b n x) : GapDepth b m x := by
  induction mn with
  | refl => exact h
  | step _ ih => exact ih h.pred

/-- Every `Width n` head strictly above `b` has `GapDepth b n x`. -/
theorem width_gapDepth (bx : b < x) (V : Width reg n x y) : GapDepth b n x := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨z, _, h⟩ := V
    exact ⟨bx, fun a cov => no_triple_succ cov y z h⟩
  | succ n ih =>
    refine ⟨bx, fun a ax => ?_⟩
    classical
    let F : Finset Ω := {a, b}
    have low : ∀ c ∈ F, c < x := by
      intro c hc
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      exacts [ax, bx]
    obtain ⟨u, ux, hF, hu⟩ := V.incoming F low
    have au : a < u := hF a (by simp [F])
    have bu : b < u := hF b (by simp [F])
    exact ⟨u, au, ux, ih bu hu⟩

/-- A `GapDepth b 0` point above `a` lies at or above `crest reg a`. -/
theorem crest_le_of_gapDepth_zero (h : GapDepth b 0 x) (ax : a < x) :
    crest reg a ≤ x := by
  refine le_of_not_gt fun hx => ?_
  obtain ⟨k, hk⟩ := before_crest hx
  obtain ⟨v, hv⟩ := run_limit reg ax hk
  exact h.2 v hv

/-- A `GapDepth b 1` point is closed under `crest`: `a < x → crest reg a < x`. -/
theorem crest_lt_of_gapDepth_one (h : GapDepth b 1 x) (ax : a < x) :
    crest reg a < x := by
  obtain ⟨u, au, ux, hu⟩ := h.2 a ax
  exact (crest_le_of_gapDepth_zero reg hu au).trans_lt ux

/-- Every finite iterated crest `crestTower reg a k` lies below a `GapDepth b 1` point `x > a`. -/
theorem crestTower_lt_of_gapDepth_one (h : GapDepth b 1 x) (ax : a < x) (k : ℕ) :
    crestTower reg a k < x := by
  induction k with
  | zero => simpa [crestTower] using ax
  | succ k ih =>
    rw [crestTower_succ]
    exact crest_lt_of_gapDepth_one reg h ih

/-- The `ω²`-limit `crestTowerSup reg a` lies at or below any `GapDepth b 1` point `x > a`. -/
theorem crestTowerSup_le_of_gapDepth_one (h : GapDepth b 1 x) (ax : a < x) :
    crestTowerSup reg a ≤ x :=
  crestTowerSup_le reg (crestTower_lt_of_gapDepth_one reg h ax)

/-- A `GapDepth b 2` point is closed under `crestTowerSup`: `a < x → crestTowerSup reg a < x`. -/
theorem crestTowerSup_lt_of_gapDepth_two (h : GapDepth b 2 x) (ax : a < x) :
    crestTowerSup reg a < x := by
  obtain ⟨u, au, ux, hu⟩ := h.2 a ax
  exact (crestTowerSup_le_of_gapDepth_one reg hu au).trans_lt ux

/-- Every `Wide` head strictly above `b` satisfies `GapDepth b n x` for all `n : ℕ`
and lies strictly above `crestTowerSup reg b`. -/
theorem wide_gapDepth (bx : b < x) (V : Wide reg x y) :
    (∀ n, GapDepth b n x) ∧ crestTowerSup reg b < x :=
  ⟨fun n => width_gapDepth reg bx (V n),
   crestTowerSup_lt_of_gapDepth_two reg (width_gapDepth reg bx (V 2)) bx⟩

/-- Nested loss-gap depth above `r`:
- At depth `0`: `b > r` is a `LossLimit` followed by a genuine loss-free interval `[b, q)`
  ending at a `UnitLoss` `q`.
- At depth `n + 1`: `b > r` is a `LossLimit` whose loss-free interval `(b, q)` contains a
  point `x` of `GapDepth b (n + 1) x`, AND `LossGapDepth reg r n` points are cofinal below `b`. -/
def LossGapDepth (r : Ω) : ℕ → Ω → Prop
  | 0, b => r < b ∧ LossLimit reg b ∧
      ∃ q, b < q ∧ (∀ p, b ≤ p → p < q → ¬ UnitLoss reg T p) ∧ UnitLoss reg T q
  | n + 1, b => r < b ∧ LossLimit reg b ∧
      (∃ q, b < q ∧ (∀ p, b ≤ p → p < q → ¬ UnitLoss reg T p) ∧ UnitLoss reg T q ∧
        ∃ x, GapDepth b (n + 1) x ∧ x < q) ∧
      ∀ a < b, ∃ c, a < c ∧ c < b ∧ LossGapDepth r n c

/-- `LossGapDepth` refines `LossDepth` from `ImageCoreCofinalLiftLimitPasteDepth`. -/
theorem LossGapDepth.to_lossDepth (h : LossGapDepth reg r n b) :
    LossDepth reg r n b := by
  induction n generalizing b with
  | zero => exact ⟨h.1, h.2.1⟩
  | succ n ih =>
    refine ⟨h.1, h.2.1, fun a ab => ?_⟩
    obtain ⟨c, ac, cb, hc⟩ := h.2.2.2 a ab
    exact ⟨c, ac, cb, ih hc⟩

/-- At a first crossing, any `LossBoundary` interval `[b, q]` enclosing a `Width n` head `x`
satisfies `LossGapDepth reg r n b`. -/
theorem FirstLossCrossing.gap_depth (H : FirstLossCrossing reg r d)
    (B : LossBoundary reg r b) (R : Reach b q) (U : UnitLoss reg T q)
    (qd : q < d) (bx : b ≤ x) (xq : x < q)
    (V : Width reg n x y) : LossGapDepth reg r n b := by
  induction n generalizing b q x y with
  | zero =>
    refine ⟨B.start, B.supply, q, bx.trans_lt xq, ?_, U⟩
    intro p bp pq hu
    exact pq.ne ((B.below reg R U bp pq.le).mp hu)
  | succ n ih =>
    have bx' : b < x := cut_lt_of_width_succ reg (B.cut reg) bx V
    have hgap : GapDepth b (n + 1) x := width_gapDepth reg bx' V
    refine ⟨B.start, B.supply, ⟨q, bx'.trans xq, ?_, U, x, hgap, xq⟩, ?_⟩
    · intro p bp pq hu
      exact pq.ne ((B.below reg R U bp pq.le).mp hu)
    · intro a ab
      obtain ⟨p, m, k, L⟩ := B.supply _ (max_lt ab B.start)
      obtain ⟨i, j, pi, ib, v⟩ := B.reflect_width reg R U bx xq V k
      obtain ⟨t, it, tb, W'⟩ := B.supply _ ib
      obtain ⟨c, z, Y, ci, iz, zt, Z, Q, K⟩ := H.before reg
        (((max_lt_iff.mp m).2.trans pi).le) W' it (tb.trans (R.1.trans_lt qd)) v.pin
      exact ⟨c, (max_lt_iff.mp m).1.trans (K _ pi L), ci.trans_lt ib,
        ih Y Z Q ((zt.trans_lt tb).trans (R.1.trans_lt qd)) ci iz v⟩

/-- Strengthened `FirstLossCrossing.all_depths`: at a first crossing `d`, there exist
`b, q, x, y` with `LossBoundary reg r b`, `LossGapDepth reg r n b` for every `n : ℕ`,
a loss-free interval `[b, q)` ending at `UnitLoss reg T q` with `d = crest reg q`,
a `Wide` pair `(x, y)` inside `(b, q)` with `∀ n, GapDepth b n x`,
`crestTowerSup reg b < x < crest reg x ≤ y < crest reg y ≤ q`,
and cofinally many exact `Width n` markers in `(b, x)` for every `n : ℕ`. -/
theorem FirstLossCrossing.all_gap_depths (H : FirstLossCrossing reg r d) :
    ∃ b q x y, LossBoundary reg r b ∧
      (∀ n, LossGapDepth reg r n b) ∧
      Reach b q ∧ UnitLoss reg T q ∧
      (∀ p, b ≤ p → p < q → ¬ UnitLoss reg T p) ∧
      d = crest reg q ∧
      b < x ∧ crestTowerSup reg b < x ∧
      crest reg x ≤ y ∧ crest reg y ≤ q ∧
      Wide reg x y ∧ (∀ n, GapDepth b n x) ∧
      (∀ n, ∀ a < x, ∃ u, a < u ∧ b < u ∧ u < x ∧
        Width reg n u x ∧ ∀ v, ¬ Width reg (n + 1) u v) := by
  obtain ⟨x, y, z, rx, xd, dz, h⟩ := H.hit
  obtain ⟨b, q, B, bx, hxy, hyq, hd, R, U⟩ := H.zone reg rx xd dz h
  have hw := H.wide reg rx xd dz h
  have qd := (lt_crest reg q).trans_eq hd.symm
  have xq := hw.pin.lt.trans ((lt_crest reg y).trans_le hyq)
  have hwg := wide_gapDepth reg bx hw
  refine ⟨b, q, x, y, B, fun n => FirstLossCrossing.gap_depth reg H B R U qd bx.le xq (hw n),
    R, U, ?_, hd, bx, hwg.2, hxy, hyq, hw, hwg.1, ?_⟩
  · intro p bp pq hu
    exact pq.ne ((B.below reg R U bp pq.le).mp hu)
  · intro n a ax
    classical
    let F : Finset Ω := {a, b}
    have low : ∀ c ∈ F, c < x := by
      intro c hc
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      exacts [ax, bx]
    obtain ⟨u, ux, hF, hu, hmax⟩ := (hw (n + 1)).marker low
    exact ⟨u, hF a (by simp [F]), hF b (by simp [F]), ux, hu, hmax⟩

/-- Bounded `LossGapDepth` on `(r, P)` implies `PosCoreI P`
(strictly weaker hypothesis than bounded `LossDepth` in A-R2141). -/
theorem UnitLoss.core_of_bounded_lossGapDepth (u : UnitLoss reg T r) (s : NextCut D r)
    (K : ∀ b, r < b → b < P → ∃ n, ¬ LossGapDepth reg r n b) : PosCoreI P := by
  by_contra v
  obtain ⟨d, H⟩ := u.first_crossing reg s v
  obtain ⟨b, q, _, _, B, L, R, _, _, hd, _⟩ := FirstLossCrossing.all_gap_depths reg H
  have bP := R.1.trans_lt ((lt_crest reg q).trans_le (hd.ge.trans H.upper))
  obtain ⟨n, N⟩ := K b B.start bP
  exact N (L n)

/-- If no `LossLimit` `b ∈ (r, P)` has a loss-free interval `[b, q)` containing a point `x`
of every finite `GapDepth b n x`, then `PosCoreI P`. -/
theorem UnitLoss.core_of_bounded_gap (u : UnitLoss reg T r) (s : NextCut D r)
    (K : ∀ b q x, r < b → LossLimit reg b → b < x → x < q → q < P →
      (∀ p, b ≤ p → p < q → ¬ UnitLoss reg T p) → UnitLoss reg T q →
      ∃ n, ¬ GapDepth b n x) : PosCoreI P := by
  by_contra v
  obtain ⟨d, H⟩ := u.first_crossing reg s v
  obtain ⟨b, q, x, y, B, _, R, U, hfree, hd, bx, _, _, hyq, hw, hgd, _⟩ :=
    FirstLossCrossing.all_gap_depths reg H
  have qP := (lt_crest reg q).trans_le (hd.ge.trans H.upper)
  have xq := hw.pin.lt.trans ((lt_crest reg y).trans_le hyq)
  obtain ⟨n, N⟩ := K b q x B.start B.supply bx xq qP hfree U
  exact N (hgd n)

/-- If every `LossLimit` `b ∈ (r, P)` has a `UnitLoss` in `[b, crestTowerSup reg b]`
(so no loss-free gap after a limit of losses exceeds `ω²`), then `PosCoreI P`. -/
theorem UnitLoss.core_of_crestTowerSup_loss (u : UnitLoss reg T r) (s : NextCut D r)
    (K : ∀ b, r < b → b < P → LossLimit reg b →
      ∃ p, b ≤ p ∧ p ≤ crestTowerSup reg b ∧ UnitLoss reg T p) : PosCoreI P := by
  by_contra v
  obtain ⟨d, H⟩ := u.first_crossing reg s v
  obtain ⟨b, q, x, y, B, _, R, _, hfree, hd, _, hW, _, hyq, hw, _⟩ :=
    FirstLossCrossing.all_gap_depths reg H
  have bP := R.1.trans_lt ((lt_crest reg q).trans_le (hd.ge.trans H.upper))
  have xq := hw.pin.lt.trans ((lt_crest reg y).trans_le hyq)
  obtain ⟨p, bp, pW, hp⟩ := K b B.start bP B.supply
  exact hfree p bp (pW.trans_lt (hW.trans xq)) hp

end LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth

#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.not_width_one_of_sparse
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.cut_lt_of_width_succ
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.width_gapDepth
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.crest_lt_of_gapDepth_one
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.crestTowerSup_lt_of_gapDepth_two
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.wide_gapDepth
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.LossGapDepth.to_lossDepth
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.FirstLossCrossing.gap_depth
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.FirstLossCrossing.all_gap_depths
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.UnitLoss.core_of_bounded_lossGapDepth
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.UnitLoss.core_of_bounded_gap
#print axioms LogicUnity.CrossRepo.ImageCoreFirstCrossingGapDepth.UnitLoss.core_of_crestTowerSup_loss
