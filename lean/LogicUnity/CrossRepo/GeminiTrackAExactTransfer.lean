import LogicUnity.CrossRepo.GeminiTrackALimitExact2
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RealizeTableNine
import Proofs.III25.FunctionalPrefix
import Lean

/-!
# Track A (Item #28, sub-item of #20): Exact Transfer Structure, Concrete Settled Pairs above 8, and Exhaustion Barriers on `[0, κ₄)`

This file resolves Item #28 of `BLOCKED-OPUS56.md` by analyzing what pairs `(i, n)` with
`9 ≤ n < κ₄` follow from already-settled pairs via the transfer lemmas of
`GeminiTrackALimitExact2` (`care_of_mem_inv`, `uWord_app_mem_inv`, `care_iterU_app`),
and establishing exact structural barriers for `i = 0` and `i = 1`:

1. **General Subalgebra Collapse (`RangeU`)** (any `EmbeddingAlgebra ℕ`):
   - `RangeU z i := { f | ∃ c, f = D.app (uWord D z i) c }` satisfies `RangeU z i ⊆ Inv z i`,
     is closed under `D.app`, contains `uWord D z k` for all `k > i`, and contains
     `iterU z i k c` for all `k ≥ 1`.
   - Composition closure of upper-bound barriers: if `BoundedBelow D B K f` means
     `∀ m, D.act f m < K → D.act f m ≠ m → D.act f m ≤ B`, then `BoundedBelow D B K` is
     closed under `C.comp` for any `ComposeLaws D`. In `initial H`, this lifts any
     single-`LTerm` barrier on `u_i · a` to ALL elements `f ∈ RangeU (root H) i`
     (including arbitrary finite compositions in the Laver envelope).

2. **Pure-Arithmetic Concrete Settled Pairs above `8` (from `Leveled` alone, zero table `decide`)**:
   - `eval17_u2 : evalL 17 (uL 2) = 12` (via `RoadStem256.orbit12`, `left_powers`, `succ_act`).
   - **`(2, 16)`**: `act (u_2 · j) 2 = 16`, giving `Care (root H) 16 2` and `ExactAt (root H) 2 16`.
   - **`(0, 12)` and `(2, 12)`**: `evalL 16 (u_0 · W 3) = evalL 16 (u_2 · W 2) = 14` and
     `actN 257 (W 14) 3 = 12`, giving `Care 12 0`, `ExactAt 0 12`, `Care 12 2`, `ExactAt 2 12`.
   - **`(0, 9)`, `(0, 10)`, and `(0, 11) ↔ (0, 7)`**: `evalL 16 (u_0 · W 4) = 240` and
     `actN 257 (W 240)` maps `5 ↦ 9`, `6 ↦ 10`, `7 ↦ 11`, giving `Care 9 0`, `ExactAt 0 9`,
     `Care 10 0`, `ExactAt 0 10`, and `Care 11 0 ↔ Care 7 0` (`ExactAt 0 11 ↔ ExactAt 0 7`).
   - **`(2, nStar H)`** where `nStar H := (initial H).act ((initial H).app (uWord (initial H) (root H) 2) (root H)) 3`:
     `16 < nStar H < κ₄`, `Care (root H) (nStar H) 2`, and `ExactAt (root H) 2 (nStar H)`.

3. **Exact Exhaustion / Barrier Theorems on `[0, κ₄)` for `RangeU (root H) 0` and `RangeU (root H) 1`**:
   - Mod-16 period reduction: for `i ∈ {0, 1, 2}`, every `a : LTerm` either has
     `κ₄ ≤ sig H (.dot (uL i) a)` (fixing all `m < κ₄`) or agrees on `[0, κ₄)` with
     `.dot (uL i) (W r)` for some `1 ≤ r ≤ 15`.
   - **`rangeU_0_boundedBelow_12`**: every `f ∈ RangeU (root H) 0` (arbitrary `c : (initial H).A`)
     and every `m` with `act f m < κ₄` and `act f m ≠ m` satisfies `act f m ≤ 12`.
     Hence NO pair `(0, n)` with `13 ≤ n < κ₄` is reachable by `RangeU (root H) 0` transfer.
   - **`rangeU_1_boundedBelow_7`**: every `f ∈ RangeU (root H) 1` (arbitrary `c : (initial H).A`)
     and every `m` with `act f m < κ₄` and `act f m ≠ m` satisfies `act f m ≤ 7`.
     Hence NO pair `(1, n)` with `8 ≤ n < κ₄` is reachable by `RangeU (root H) 1` transfer.
-/

namespace LogicUnity.CrossRepo.GeminiTrackAExactTransfer

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables
open RealizeQiUniversality RealizeQiSource RealizeLaverLists AppFiniteCriticalAction AppFiniteSourceSupply
open RealizeTapePointwise RealizeTapePointwise.Width
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.GeminiTrackALimitExact2
open Proofs.III25 (value value_source value_range dyadic_projection PositiveResidue
  positiveResidue_identity fPrefixesCheck fReadTable fReadTable_sound_given_rows fPrefix_sound)

section General

universe w
variable {D : EmbeddingAlgebra.{0, w} ℕ} (z : D.A)

/-- The left-application image of `u_i`: elements of the form `u_i · c`. -/
def RangeU (i : ℕ) : Set D.A :=
  { f : D.A | ∃ c : D.A, f = D.app (uWord D z i) c }

theorem rangeU_subset_inv {i : ℕ} : RangeU z i ⊆ Inv z i := by
  rintro f ⟨c, rfl⟩
  exact uWord_app_mem_inv z i c

theorem app_mem_rangeU {i : ℕ} {f g : D.A} (hf : f ∈ RangeU z i) (hg : g ∈ RangeU z i) :
    D.app f g ∈ RangeU z i := by
  rcases hf with ⟨a, rfl⟩
  rcases hg with ⟨b, rfl⟩
  exact ⟨D.app a b, (D.ld (uWord D z i) a b).symm⟩

theorem uWord_mem_rangeU {i k : ℕ} (hk : i < k) : uWord D z k ∈ RangeU z i := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact ⟨uWord D z k, rfl⟩
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨c, hc⟩ := ih (by omega : i < k)
      refine ⟨D.app z c, ?_⟩
      change D.app z (uWord D z k) = D.app (D.app z (uWord D z i)) (D.app z c)
      rw [hc, D.ld]

theorem iterU_mem_rangeU {i k : ℕ} (hk : 0 < k) (c : D.A) :
    iterU z i k c ∈ RangeU z i := by
  cases k with
  | zero => omega
  | succ k => exact ⟨iterU z i k c, rfl⟩

theorem care_of_mem_rangeU {i : ℕ} {f : D.A} (hf : f ∈ RangeU z i) (m : ℕ) :
    Care z (D.act f m) i ↔ Care z m i :=
  care_of_mem_inv z (rangeU_subset_inv z hf) m

theorem exactAt_of_mem_rangeU {i : ℕ} {f : D.A} (hf : f ∈ RangeU z i) {m : ℕ}
    (hm : Care z m i) : ExactAt z i (D.act f m) :=
  fun hnc => absurd ((care_of_mem_rangeU z hf m).mpr hm) hnc

/-- An element `f` has no non-trivial image in `(B, K)`. -/
def BoundedBelow (D : EmbeddingAlgebra.{0, w} ℕ) (B K : ℕ) (f : D.A) : Prop :=
  ∀ m : ℕ, D.act f m < K → D.act f m ≠ m → D.act f m ≤ B

theorem boundedBelow_of_fix {B K : ℕ} {f : D.A}
    (hfix : ∀ m < K, D.act f m = m) : BoundedBelow D B K f := by
  intro m hlt hne
  have hm : m < K := lt_of_le_of_lt ((D.act_strictMono f).id_le m) hlt
  exact absurd (hfix m hm) hne

theorem boundedBelow_comp {B K : ℕ} {f g fg : D.A}
    (hcomp : ∀ m, D.act fg m = D.act f (D.act g m))
    (hf : BoundedBelow D B K f) (hg : BoundedBelow D B K g) :
    BoundedBelow D B K fg := by
  intro m hlt hne
  rw [hcomp] at hlt hne ⊢
  set y := D.act g m
  by_cases hfy : D.act f y = y
  · rw [hfy] at hlt hne ⊢
    exact hg m hlt hne
  · exact hf y hlt hfy

end General

section PureArithmeticSettled

private theorem value_period_add {M a p : ℕ} (ha : 0 < a) (haM : a < M)
    (hp : 0 < p) (hhit : value M a p = M) :
    ∀ k, 0 < k → k + p ≤ M → value M a (k + p) = value M a k := by
  intro k hk hkp
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkp'
    · rw [Nat.one_add, (value_source M).next ha haM hp (by omega), hhit,
          (value_source M).top (by omega) (by omega),
          (value_source M).first ha haM]
    · rw [Nat.succ_add, (value_source M).next ha haM (by omega) (by omega),
          ih hkp' (by omega), ← (value_source M).next ha haM hkp' (by omega)]

private theorem value_top_of_actN {N a k : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ N) (hk : k ≤ N)
    (hact : actN N (RoadStem256.W a) k = N) :
    value (2 ^ N) a (2 ^ k) = 2 ^ N := by
  have h1 : evalL N (.dot (RoadStem256.W a) (dyadic k)) = value (2 ^ N) a (2 ^ k) := by
    change value (2 ^ N) (evalL N (RoadStem256.W a)) (evalL N (dyadic k)) = _
    rw [numeral_at ha haN, dyadic_eval,
        positiveResidue_identity (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) hk)]
  have hdvd : 2 ^ N ∣ value (2 ^ N) a (2 ^ k) := by
    rw [← h1]
    exact (eval_dvd _ le_rfl).mpr ((sigN_zero _ le_rfl).mpr hact.ge)
  have hr := value_range ha haN (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) hk)
  exact le_antisymm hr.2.1 (Nat.le_of_dvd hr.1 hdvd)

private theorem actN_257_W11_2 : actN 257 (RoadStem256.W 11) 2 = 256 := by
  obtain ⟨_, g₀, g₁, g₂, _⟩ := generator_small (N := 257) (by decide)
  obtain ⟨_, o₂, o₄⟩ := RoadStem256.orbit12
  have s8 : sigN 257 (RoadStem256.W 8) = 3 :=
    (pair_actions (N := 257) (show 3 < 4 by decide) (by decide)).1
  have x₀ : actN 257 (RoadStem256.W 8) 0 = 0 := actN_fix (by rw [s8]; decide)
  have x₁ : actN 257 (RoadStem256.W 8) 1 = 1 := actN_fix (by rw [s8]; decide)
  have x₂ : actN 257 (RoadStem256.W 8) 2 = 2 := actN_fix (by rw [s8]; decide)
  have b₀ := RoadStem256.succ_act (N := 257) (n := 8) (by decide) 0
  rw [x₀, g₀, x₁] at b₀
  have b₁ := RoadStem256.succ_act (N := 257) (n := 8) (by decide) 1
  rw [x₁, g₁, x₂] at b₁
  have s10 := RoadStem256.succ_sig (N := 257) (n := 9) (by decide)
  rw [(generator_small (N := 257) (by decide)).1, b₀] at s10
  have d₀ : actN 257 (RoadStem256.W 10) 0 = 0 := actN_fix (by rw [s10]; decide)
  have d₁ := RoadStem256.succ_act (N := 257) (n := 9) (by decide) 0
  rw [b₀, g₀, b₁] at d₁
  have e₀ := RoadStem256.succ_act (N := 257) (n := 10) (by decide) 0
  rw [d₀, g₀, d₁] at e₀
  have f₁ := RoadStem256.succ_act (N := 257) (n := 11) (by decide) 0
  rw [e₀, o₂, g₀] at f₁
  have f₂ := RoadStem256.succ_act (N := 257) (n := 11) (by decide) 1
  rw [← f₁, o₄, g₁] at f₂
  exact f₂.symm

private theorem actN_257_W10_2 : actN 257 (RoadStem256.W 10) 2 = 256 := by
  obtain ⟨_, g₀, g₁, _, _⟩ := generator_small (N := 257) (by decide)
  have s8 : sigN 257 (RoadStem256.W 8) = 3 :=
    (pair_actions (N := 257) (show 3 < 4 by decide) (by decide)).1
  have x₀ : actN 257 (RoadStem256.W 8) 0 = 0 := actN_fix (by rw [s8]; decide)
  have x₁ : actN 257 (RoadStem256.W 8) 1 = 1 := actN_fix (by rw [s8]; decide)
  have x₂ : actN 257 (RoadStem256.W 8) 2 = 2 := actN_fix (by rw [s8]; decide)
  have b₀ := RoadStem256.succ_act (N := 257) (n := 8) (by decide) 0
  rw [x₀, g₀, x₁] at b₀
  have b₁ := RoadStem256.succ_act (N := 257) (n := 8) (by decide) 1
  rw [x₁, g₁, x₂] at b₁
  have d₁ := RoadStem256.succ_act (N := 257) (n := 9) (by decide) 0
  rw [b₀, g₀, b₁] at d₁
  have e₂ := RoadStem256.succ_act (N := 257) (n := 10) (by decide) 1
  rw [d₁, g₁, actN_257_W11_2] at e₂
  exact e₂.symm

private theorem actN_257_W9_2 : actN 257 (RoadStem256.W 9) 2 = 256 := by
  obtain ⟨_, _, g₁, _, _⟩ := generator_small (N := 257) (by decide)
  have s8 : sigN 257 (RoadStem256.W 8) = 3 :=
    (pair_actions (N := 257) (show 3 < 4 by decide) (by decide)).1
  have x₁ : actN 257 (RoadStem256.W 8) 1 = 1 := actN_fix (by rw [s8]; decide)
  have x₂ : actN 257 (RoadStem256.W 8) 2 = 2 := actN_fix (by rw [s8]; decide)
  have b₁ := RoadStem256.succ_act (N := 257) (n := 8) (by decide) 1
  rw [x₁, g₁, x₂] at b₁
  have d₂ := RoadStem256.succ_act (N := 257) (n := 9) (by decide) 1
  rw [b₁, g₁, actN_257_W10_2] at d₂
  exact d₂.symm

private theorem actN_17_W7_2 : actN 17 (RoadStem256.W 7) 2 = 17 := by
  rw [actN_project (M := 17) (N := 257) (by decide)]
  change min 17 (actN 257 (shiftWord 6) 2) = 17
  rw [RoadStem256.left_powers.1]
  decide

private theorem actN_17_W6_2 : actN 17 (RoadStem256.W 6) 2 = 17 := by
  obtain ⟨_, _, g₁, _, _⟩ := generator_small (N := 17) (by decide)
  have p6 : actN 17 (RoadStem256.W 6) 1 = 3 :=
    (pair_actions (N := 17) (show 1 < 3 by decide) (by decide)).2
  have h := RoadStem256.succ_act (N := 17) (n := 6) (by decide) 1
  rw [g₁, p6] at h
  have hge : actN 17 (RoadStem256.W 7) 2 ≤ actN 17 (RoadStem256.W 7) 3 :=
    actN_mono 17 (RoadStem256.W 7) (by decide)
  rw [actN_17_W7_2] at hge
  exact le_antisymm (sigN_le _ _) (h.symm ▸ hge)

private theorem actN_17_W5_2 : actN 17 (RoadStem256.W 5) 2 = 17 := by
  obtain ⟨_, g₀, g₁, _, _⟩ := generator_small (N := 17) (by decide)
  have p6 : actN 17 (RoadStem256.W 6) 1 = 3 :=
    (pair_actions (N := 17) (show 1 < 3 by decide) (by decide)).2
  have p5_0 : actN 17 (RoadStem256.W 5) 0 = 1 := by
    have hv : evalL 17 (.dot (RoadStem256.W 5) (dyadic 0)) = 6 := by
      change value (2 ^ 17) (evalL 17 (RoadStem256.W 5)) (evalL 17 (dyadic 0)) = 6
      rw [numeral_at (by decide) (by decide), dyadic_eval,
          positiveResidue_identity (by decide) (by decide)]
      exact (value_source (2 ^ 17)).first (by decide) (by decide)
    change sigN 17 (.dot (RoadStem256.W 5) (dyadic 0)) = 1
    apply le_antisymm
    · by_contra hgt
      have h2 : 2 ≤ sigN 17 (.dot (RoadStem256.W 5) (dyadic 0)) := by omega
      have hd := (eval_dvd _ (by decide : 2 ≤ 17)).mpr ((sigN_zero _ (by decide)).mpr h2)
      rw [hv] at hd
      exact absurd hd (by decide)
    · exact (sigN_zero _ (by decide)).mp ((eval_dvd _ (by decide : 1 ≤ 17)).mp (hv ▸ (by decide)))
  have h0 := RoadStem256.succ_act (N := 17) (n := 5) (by decide) 0
  rw [g₀, p5_0, p6] at h0
  have h1 := RoadStem256.succ_act (N := 17) (n := 5) (by decide) 1
  rw [g₁, ← h0] at h1
  have hge : actN 17 (RoadStem256.W 6) 2 ≤ actN 17 (RoadStem256.W 6) 3 :=
    actN_mono 17 (RoadStem256.W 6) (by decide)
  rw [actN_17_W6_2] at hge
  exact le_antisymm (sigN_le _ _) (h1.symm ▸ hge)

private theorem v17_step_mod4 {a b : ℕ} (ha : 0 < a) (haM : a < 2 ^ 17)
    (hhit : value (2 ^ 17) a 4 = 2 ^ 17) (hb : b = 5 ∨ b = 9) :
    value (2 ^ 17) a b = a + 1 := by
  have hp := value_period_add ha haM (by decide) hhit
  rcases hb with rfl | rfl
  · rw [show (5 : ℕ) = 1 + 4 by decide, hp 1 (by decide) (by decide)]
    exact (value_source (2 ^ 17)).first ha haM
  · rw [show (9 : ℕ) = 5 + 4 by decide, hp 5 (by decide) (by decide),
        show (5 : ℕ) = 1 + 4 by decide, hp 1 (by decide) (by decide)]
    exact (value_source (2 ^ 17)).first ha haM

/-- Pure-arithmetic evaluation `evalL 17 (uL 2) = 12` (zero table `decide`). -/
theorem eval17_u2 : evalL 17 (uL 2) = 12 := by
  have h9 : value (2 ^ 17) 9 4 = 2 ^ 17 :=
    value_top_of_actN (N := 17) (a := 9) (k := 2) (by decide) (by decide) (by decide)
      (by rw [actN_project (M := 17) (N := 257) (by decide), actN_257_W9_2]; decide)
  have h10 : value (2 ^ 17) 10 4 = 2 ^ 17 :=
    value_top_of_actN (N := 17) (a := 10) (k := 2) (by decide) (by decide) (by decide)
      (by rw [actN_project (M := 17) (N := 257) (by decide), actN_257_W10_2]; decide)
  have h11 : value (2 ^ 17) 11 4 = 2 ^ 17 :=
    value_top_of_actN (N := 17) (a := 11) (k := 2) (by decide) (by decide) (by decide)
      (by rw [actN_project (M := 17) (N := 257) (by decide), actN_257_W11_2]; decide)
  have h5 : value (2 ^ 17) 5 4 = 2 ^ 17 :=
    value_top_of_actN (N := 17) (a := 5) (k := 2) (by decide) (by decide) (by decide) actN_17_W5_2
  have h6 : value (2 ^ 17) 6 4 = 2 ^ 17 :=
    value_top_of_actN (N := 17) (a := 6) (k := 2) (by decide) (by decide) (by decide) actN_17_W6_2
  have h7 : value (2 ^ 17) 7 4 = 2 ^ 17 :=
    value_top_of_actN (N := 17) (a := 7) (k := 2) (by decide) (by decide) (by decide) actN_17_W7_2
  have v8_1 : value (2 ^ 17) 8 1 = 9 := (value_source (2 ^ 17)).first (by decide) (by decide)
  have v8_2 : value (2 ^ 17) 8 2 = 10 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v8_1]
    exact v17_step_mod4 (by decide) (by decide) h9 (Or.inr rfl)
  have v8_3 : value (2 ^ 17) 8 3 = 11 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v8_2]
    exact v17_step_mod4 (by decide) (by decide) h10 (Or.inr rfl)
  have v8_4 : value (2 ^ 17) 8 4 = 12 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v8_3]
    exact v17_step_mod4 (by decide) (by decide) h11 (Or.inr rfl)
  have v4_1 : value (2 ^ 17) 4 1 = 5 := (value_source (2 ^ 17)).first (by decide) (by decide)
  have v4_2 : value (2 ^ 17) 4 2 = 6 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v4_1]
    exact v17_step_mod4 (by decide) (by decide) h5 (Or.inl rfl)
  have v4_3 : value (2 ^ 17) 4 3 = 7 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v4_2]
    exact v17_step_mod4 (by decide) (by decide) h6 (Or.inl rfl)
  have v4_4 : value (2 ^ 17) 4 4 = 8 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v4_3]
    exact v17_step_mod4 (by decide) (by decide) h7 (Or.inl rfl)
  have v3_1 : value (2 ^ 17) 3 1 = 4 := (value_source (2 ^ 17)).first (by decide) (by decide)
  have v3_2 : value (2 ^ 17) 3 2 = 8 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v3_1]
    exact v4_4
  have v3_3 : value (2 ^ 17) 3 3 = 12 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v3_2]
    exact v8_4
  have v2_1 : value (2 ^ 17) 2 1 = 3 := (value_source (2 ^ 17)).first (by decide) (by decide)
  have v2_2 : value (2 ^ 17) 2 2 = 12 := by
    rw [(value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v2_1]
    exact v3_3
  have v1_1 : value (2 ^ 17) 1 1 = 2 := (value_source (2 ^ 17)).first (by decide) (by decide)
  change value (2 ^ 17) 1 (value (2 ^ 17) 1 1) = 12
  rw [v1_1, (value_source (2 ^ 17)).next (by decide) (by decide) (by decide) (by decide), v1_1]
  exact v2_2

private theorem eval16_u2 : evalL 16 (uL 2) = 12 := by
  have h := evalL_proj 16 (uL 2)
  rw [eval17_u2, positiveResidue_identity (show 0 < 12 by decide) (show 12 ≤ 2 ^ 16 by decide)] at h
  exact h.symm

private theorem value_project {m n a b v : ℕ} (hmn : m ≤ n)
    (ha : 0 < a) (haM : a ≤ 2 ^ m) (hb : 0 < b) (hbM : b ≤ 2 ^ m)
    (hv : 0 < v) (hvM : v ≤ 2 ^ m)
    (hcell : value (2 ^ n) a b = v) :
    value (2 ^ m) a b = v := by
  have haN : a ≤ 2 ^ n := le_trans haM (Nat.pow_le_pow_right (by decide) hmn)
  have hbN : b ≤ 2 ^ n := le_trans hbM (Nat.pow_le_pow_right (by decide) hmn)
  have hom := dyadic_projection (N := 2 ^ n) m (pow_dvd_pow 2 hmn) a b ha haN hb hbN
  rw [hcell, positiveResidue_identity hv hvM, positiveResidue_identity ha haM,
      positiveResidue_identity hb hbM] at hom
  exact hom.symm

private theorem actN_257_W13_2 : actN 257 (RoadStem256.W 13) 2 = 16 := by
  obtain ⟨_, g₀, g₁, _, _⟩ := generator_small (N := 257) (by decide)
  obtain ⟨_, b₁, b₄, _⟩ := RoadStem256.orbit14
  obtain ⟨s12, _, _⟩ := RoadStem256.orbit12
  have x₀ : actN 257 (RoadStem256.W 12) 0 = 0 := actN_fix (by rw [s12]; decide)
  have x₁ : actN 257 (RoadStem256.W 12) 1 = 1 := actN_fix (by rw [s12]; decide)
  have y₀ := RoadStem256.succ_act (N := 257) (n := 12) (by decide) 0
  rw [x₀, g₀, x₁] at y₀
  have y₁ := RoadStem256.succ_act (N := 257) (n := 13) (by decide) 0
  rw [y₀, g₀, b₁] at y₁
  have y₂ := RoadStem256.succ_act (N := 257) (n := 13) (by decide) 1
  rw [← y₁, g₁, b₄] at y₂
  exact y₂.symm

private theorem eval16_u2_W2 : evalL 16 (.dot (uL 2) (RoadStem256.W 2)) = 14 := by
  have h14_14 : value (2 ^ 16) 14 14 = 65520 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) RoadStem256.fourteen
  have h65520_14 : value (2 ^ 16) 65520 14 = 65534 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) RoadStem256.top_row.1
  have h65535_all : ∀ b, 0 < b → b ≤ 2 ^ 16 → value (2 ^ 16) 65535 b = 2 ^ 16 := by
    intro b hb hbM
    induction b with
    | zero => omega
    | succ b ih =>
      rcases Nat.eq_zero_or_pos b with rfl | hbp
      · exact (value_source (2 ^ 16)).first (by decide) (by decide)
      · rw [(value_source (2 ^ 16)).next (by decide) (by decide) hbp (by omega),
            ih hbp (by omega), (value_source (2 ^ 16)).top (by decide) (by decide)]
        decide
  have h65534_2 : value (2 ^ 16) 65534 2 = 2 ^ 16 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide),
        (value_source (2 ^ 16)).first (by decide) (by decide)]
    exact h65535_all 65535 (by decide) (by decide)
  have h65534_14 : value (2 ^ 16) 65534 14 = 2 ^ 16 := by
    have hp := value_period_add (M := 2 ^ 16) (a := 65534) (p := 2)
      (by decide) (by decide) (by decide) h65534_2
    rw [show (14 : ℕ) = 12 + 2 by decide, hp 12 (by decide) (by decide),
        show (12 : ℕ) = 10 + 2 by decide, hp 10 (by decide) (by decide),
        show (10 : ℕ) = 8 + 2 by decide, hp 8 (by decide) (by decide),
        show (8 : ℕ) = 6 + 2 by decide, hp 6 (by decide) (by decide),
        show (6 : ℕ) = 4 + 2 by decide, hp 4 (by decide) (by decide),
        show (4 : ℕ) = 2 + 2 by decide, hp 2 (by decide) (by decide)]
    exact h65534_2
  have h13_1 : value (2 ^ 16) 13 1 = 14 := (value_source (2 ^ 16)).first (by decide) (by decide)
  have h13_2 : value (2 ^ 16) 13 2 = 65520 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h13_1]
    exact h14_14
  have h13_3 : value (2 ^ 16) 13 3 = 65534 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h13_2]
    exact h65520_14
  have h13_4 : value (2 ^ 16) 13 4 = 2 ^ 16 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h13_3]
    exact h65534_14
  have h13_13 : value (2 ^ 16) 13 13 = 14 := by
    have hp := value_period_add (M := 2 ^ 16) (a := 13) (p := 4)
      (by decide) (by decide) (by decide) h13_4
    rw [show (13 : ℕ) = 9 + 4 by decide, hp 9 (by decide) (by decide),
        show (9 : ℕ) = 5 + 4 by decide, hp 5 (by decide) (by decide),
        show (5 : ℕ) = 1 + 4 by decide, hp 1 (by decide) (by decide)]
    exact h13_1
  change value (2 ^ 16) (evalL 16 (uL 2)) (evalL 16 (RoadStem256.W 2)) = 14
  rw [eval16_u2, numeral_at (by decide) (by decide),
      (value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide),
      (value_source (2 ^ 16)).first (by decide) (by decide)]
  exact h13_13

private theorem eval16_u0_W3 : evalL 16 (.dot (uL 0) (RoadStem256.W 3)) = 14 := by
  have h12 : value (2 ^ 16) 1 2 = 12 := by
    have h := eval16_u2
    change value (2 ^ 16) 1 (value (2 ^ 16) 1 1) = 12 at h
    rw [(value_source (2 ^ 16)).first (by decide) (by decide)] at h
    exact h
  have h12_2 : value (2 ^ 16) 12 2 = 14 := by
    have h := eval16_u2_W2
    change value (2 ^ 16) (evalL 16 (uL 2)) (evalL 16 (RoadStem256.W 2)) = 14 at h
    rw [eval16_u2, numeral_at (by decide) (by decide)] at h
    exact h
  change value (2 ^ 16) 1 (evalL 16 (RoadStem256.W 3)) = 14
  rw [numeral_at (by decide) (by decide),
      (value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide),
      h12]
  exact h12_2

private theorem eval16_u0_W4 : evalL 16 (.dot (uL 0) (RoadStem256.W 4)) = 240 := by
  have h13 : value (2 ^ 16) 1 3 = 14 := by
    have h := eval16_u0_W3
    change value (2 ^ 16) 1 (evalL 16 (RoadStem256.W 3)) = 14 at h
    rw [numeral_at (by decide) (by decide)] at h
    exact h
  have h15_15 : value (2 ^ 16) 15 15 = 240 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) RoadStem256.rows.1
  change value (2 ^ 16) 1 (evalL 16 (RoadStem256.W 4)) = 240
  rw [numeral_at (by decide) (by decide),
      (value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide),
      h13, (value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide),
      (value_source (2 ^ 16)).first (by decide) (by decide)]
  exact h15_15

private theorem v16_14_8 : value (2 ^ 16) 14 8 = 61440 := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, _⟩ := RoadStem256.rows
  have p1 : value (2 ^ 16) 15 15 = 240 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r1
  have p2 : value (2 ^ 16) 240 15 = 255 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r2
  have p3 : value (2 ^ 16) 255 15 = 3840 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r3
  have p4 : value (2 ^ 16) 3840 15 = 3855 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r4
  have p5 : value (2 ^ 16) 3855 15 = 4080 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r5
  have p6 : value (2 ^ 16) 4080 15 = 4095 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r6
  have p7 : value (2 ^ 16) 4095 15 = 61440 :=
    value_project (m := 16) (n := 257) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r7
  have h1 : value (2 ^ 16) 14 1 = 15 := (value_source (2 ^ 16)).first (by decide) (by decide)
  have h2 : value (2 ^ 16) 14 2 = 240 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h1]; exact p1
  have h3 : value (2 ^ 16) 14 3 = 255 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h2]; exact p2
  have h4 : value (2 ^ 16) 14 4 = 3840 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h3]; exact p3
  have h5 : value (2 ^ 16) 14 5 = 3855 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h4]; exact p4
  have h6 : value (2 ^ 16) 14 6 = 4080 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h5]; exact p5
  have h7 : value (2 ^ 16) 14 7 = 4095 := by
    rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h6]; exact p6
  rw [(value_source (2 ^ 16)).next (by decide) (by decide) (by decide) (by decide), h7]
  exact p7

set_option exponentiation.threshold 300 in
private theorem actN_257_W240_add4 {u : ℕ} (hu : u < 4) :
    actN 257 (RoadStem256.W 240) (4 + u) = 8 + u := by
  have hbig : ∀ n < 2 ^ 17, n ≤ 2 ^ 257 := fun n hn =>
    le_trans hn.le (Nat.pow_le_pow_right (by decide) (by decide : 17 ≤ 257))
  obtain ⟨_, hpa⟩ := RoadStem256.prod_act (N := 257) (a := 240) (g := 15) (c := 255)
    ⟨by decide, hbig 240 (by decide)⟩ ⟨by decide, hbig 15 (by decide)⟩
    ⟨by decide, hbig 255 (by decide)⟩ RoadStem256.rows.2.1
  have s240 : sigN 257 (RoadStem256.W 240) = 4 :=
    RoadStem256.sig_num (N := 257) (y := 240) (v := 4) ⟨by decide, hbig 240 (by decide)⟩
      (by decide) (by decide) (by decide)
  have hfix : actN 257 (RoadStem256.W 240) u = u := actN_fix (by rw [s240]; omega)
  have h15 : actN 257 (RoadStem256.W 15) u = 4 + u :=
    RoadStem256.jump_slide (N := 257) 2 (by decide) (by omega : u ≤ 2 ^ 2)
  have h255 : actN 257 (RoadStem256.W 255) u = 8 + u :=
    RoadStem256.jump_slide (N := 257) 3 (by decide) (by omega : u ≤ 2 ^ 3)
  have h := hpa u
  rw [hfix, h15, h255] at h
  exact h.symm

variable (H : Leveled)

private theorem sigN_eq_min' (N : ℕ) (a : LTerm) :
    sigN N a = min N (sig H a) := by
  apply le_antisymm
  · exact le_min (sigN_le N a)
      ((sig_zero H a (sigN N a)).mp ((sigN_zero a (sigN_le N a)).mpr le_rfl))
  · exact (sigN_zero a (min_le_left N (sig H a))).mp
      ((sig_zero H a (min N (sig H a))).mpr (min_le_right N (sig H a)))

private theorem actN_eq_min' (N : ℕ) (a : LTerm) (k : ℕ) :
    actN N a k = min N (action H a k) :=
  sigN_eq_min' H N (.dot a (dyadic k))

private theorem sig_eq_of_eval_table' (N : ℕ) (a : LTerm) (m v : ℕ)
    (hm : m + 1 ≤ N) (hv : evalL N a = v) (hdvd : 2 ^ m ∣ v) (hndvd : ¬ 2 ^ (m + 1) ∣ v) :
    sig H a = m := by
  have lo : m ≤ sig H a := (sig_zero H a m).mp ((eval_dvd a (by omega)).mp (hv ▸ hdvd))
  have hi : ¬ m + 1 ≤ sig H a := fun h =>
    hndvd (hv ▸ (eval_dvd a hm).mpr ((sig_zero H a (m + 1)).mpr h))
  omega

private theorem eval_dot_dyadic' (N : ℕ) (a : LTerm) (k : ℕ) (hk : k ≤ N) :
    evalL N (.dot a (dyadic k)) = value (2 ^ N) (evalL N a) (2 ^ k) := by
  change value (2 ^ N) (evalL N a) (evalL N (dyadic k)) = _
  rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) hk)]

private theorem initial_term_act' (a : LTerm) (k : ℕ) :
    (initial H).act (term (initial H) (root H) a) k = action H a k := by
  have h1 : term (initial H) (root H) a =
      RealizeLaverLists.single (canonicalAlgebra H) (Quotient.mk termSetoid a) := by
    rw [← eval_pure (C := ops H) (j := root H) a]
    exact gen_term H a
  rw [h1]
  rfl

private theorem uWord_app_term (i : ℕ) (a : LTerm) :
    (initial H).app (uWord (initial H) (root H) i) (term (initial H) (root H) a) =
      term (initial H) (root H) (.dot (uL i) a) := by
  rw [← u_eval (initial H) (root H) i]
  rfl

/-- Concrete action `(u_2 · j)(2) = 16` (pure arithmetic via `eval17_u2` and `RoadStem256.orbit14`). -/
theorem act_u2_j_2 :
    (initial H).act ((initial H).app (uWord (initial H) (root H) 2) (root H)) 2 = 16 := by
  change (initial H).act ((initial H).app (uWord (initial H) (root H) 2)
    (term (initial H) (root H) .gen)) 2 = 16
  rw [uWord_app_term H 2 .gen, initial_term_act' H]
  have heq17 : evalL 17 (.dot (uL 2) .gen) = evalL 17 (RoadStem256.W 13) := by
    change value (2 ^ 17) (evalL 17 (uL 2)) 1 = evalL 17 (RoadStem256.W 13)
    rw [eval17_u2, (value_source (2 ^ 17)).first (by decide) (by decide),
        numeral_at (by decide) (by decide)]
  have hact17 : actN 17 (.dot (uL 2) .gen) 2 = actN 17 (RoadStem256.W 13) 2 :=
    congrFun (RoadStem256.act_congr heq17) 2
  have hw13_17 : actN 17 (RoadStem256.W 13) 2 = 16 := by
    rw [actN_project (M := 17) (N := 257) (by decide), actN_257_W13_2]
    decide
  have hmin := actN_eq_min' H 17 (.dot (uL 2) .gen) 2
  rw [hact17, hw13_17] at hmin
  omega

/-- Settled pair **`(2, 16)`**: `16` cares about coordinate `2`. -/
theorem care_root_16_2 : Care (D := initial H) (root H) 16 2 := by
  rw [← act_u2_j_2 H]
  exact (care_of_mem_rangeU (root H) ⟨root H, rfl⟩ 2).mpr
    (care_last (D := initial H) (root H) (by rw [kappa_root_2 H])
      (by rw [kappa_root_3 H]; decide))

theorem exactAt_root_2_16 : ExactAt (D := initial H) (root H) 2 16 :=
  fun hnc => absurd (care_root_16_2 H) hnc

/-- Concrete actions `(u_0 · W 3)(3) = 12` and `(u_2 · W 2)(3) = 12`. -/
theorem act_u0_W3_3 :
    (initial H).act ((initial H).app (uWord (initial H) (root H) 0)
      (term (initial H) (root H) (RoadStem256.W 3))) 3 = 12 := by
  rw [uWord_app_term H 0 (RoadStem256.W 3), initial_term_act' H]
  exact sig_eq_of_eval_table' H 16 (.dot (.dot (uL 0) (RoadStem256.W 3)) (dyadic 3)) 12 61440
    (by decide)
    (by rw [eval_dot_dyadic' 16 _ 3 (by decide), eval16_u0_W3]; exact v16_14_8)
    (by decide) (by decide)

theorem act_u2_W2_3 :
    (initial H).act ((initial H).app (uWord (initial H) (root H) 2)
      (term (initial H) (root H) (RoadStem256.W 2))) 3 = 12 := by
  rw [uWord_app_term H 2 (RoadStem256.W 2), initial_term_act' H]
  exact sig_eq_of_eval_table' H 16 (.dot (.dot (uL 2) (RoadStem256.W 2)) (dyadic 3)) 12 61440
    (by decide)
    (by rw [eval_dot_dyadic' 16 _ 3 (by decide), eval16_u2_W2]; exact v16_14_8)
    (by decide) (by decide)

/-- Settled pair **`(0, 12)`**: `12` cares about coordinate `0`. -/
theorem care_root_12_0 : Care (D := initial H) (root H) 12 0 := by
  rw [← act_u0_W3_3 H]
  exact (care_of_mem_rangeU (root H) ⟨term (initial H) (root H) (RoadStem256.W 3), rfl⟩ 3).mpr
    (care_root_3_0 H)

theorem exactAt_root_0_12 : ExactAt (D := initial H) (root H) 0 12 :=
  fun hnc => absurd (care_root_12_0 H) hnc

/-- Settled pair **`(2, 12)`**: `12` cares about coordinate `2`. -/
theorem care_root_12_2 : Care (D := initial H) (root H) 12 2 := by
  rw [← act_u2_W2_3 H]
  exact (care_of_mem_rangeU (root H) ⟨term (initial H) (root H) (RoadStem256.W 2), rfl⟩ 3).mpr
    (care_root_3_2 H)

theorem exactAt_root_2_12 : ExactAt (D := initial H) (root H) 2 12 :=
  fun hnc => absurd (care_root_12_2 H) hnc

/-- Concrete actions `(u_0 · W 4)(4 + u) = 8 + u` for `u < 4` (sending `5 ↦ 9, 6 ↦ 10, 7 ↦ 11`). -/
theorem act_u0_W4_add4 {u : ℕ} (hu : u < 4) :
    (initial H).act ((initial H).app (uWord (initial H) (root H) 0)
      (term (initial H) (root H) (RoadStem256.W 4))) (4 + u) = 8 + u := by
  rw [uWord_app_term H 0 (RoadStem256.W 4), initial_term_act' H]
  have heq16 : evalL 16 (.dot (uL 0) (RoadStem256.W 4)) = evalL 16 (RoadStem256.W 240) := by
    rw [eval16_u0_W4, numeral_at (by decide) (by decide)]
  have hact16 : actN 16 (.dot (uL 0) (RoadStem256.W 4)) (4 + u) =
      actN 16 (RoadStem256.W 240) (4 + u) :=
    congrFun (RoadStem256.act_congr heq16) (4 + u)
  have hw240_16 : actN 16 (RoadStem256.W 240) (4 + u) = 8 + u := by
    rw [actN_project (M := 16) (N := 257) (by decide), actN_257_W240_add4 hu]
    omega
  have hmin := actN_eq_min' H 16 (.dot (uL 0) (RoadStem256.W 4)) (4 + u)
  rw [hact16, hw240_16] at hmin
  omega

/-- `Care (root H) 5 0` (since `5 = step 2 3` and `Care 3 0`). -/
theorem care_root_5_0 : Care (D := initial H) (root H) 5 0 := by
  rw [← step_root_2_3 H]
  have h := care_skip (D := initial H) (root H) 3 2 0
  rw [skipAt, if_pos (by decide)] at h
  exact h.mpr (care_root_3_0 H)

/-- `Care (root H) 6 0` (since `6 = step 1 3` and `Care 3 0`). -/
theorem care_root_6_0 : Care (D := initial H) (root H) 6 0 := by
  rw [← step_root_1_3 H]
  have h := care_skip (D := initial H) (root H) 3 1 0
  rw [skipAt, if_pos (by decide)] at h
  exact h.mpr (care_root_3_0 H)

/-- Settled pair **`(0, 9)`**: `9` cares about coordinate `0`. -/
theorem care_root_9_0 : Care (D := initial H) (root H) 9 0 := by
  have h := act_u0_W4_add4 H (u := 1) (by decide)
  rw [show (4 : ℕ) + 1 = 5 by decide, show (8 : ℕ) + 1 = 9 by decide] at h
  rw [← h]
  exact (care_of_mem_rangeU (root H) ⟨term (initial H) (root H) (RoadStem256.W 4), rfl⟩ 5).mpr
    (care_root_5_0 H)

theorem exactAt_root_0_9 : ExactAt (D := initial H) (root H) 0 9 :=
  fun hnc => absurd (care_root_9_0 H) hnc

/-- Settled pair **`(0, 10)`**: `10` cares about coordinate `0`. -/
theorem care_root_10_0 : Care (D := initial H) (root H) 10 0 := by
  have h := act_u0_W4_add4 H (u := 2) (by decide)
  rw [show (4 : ℕ) + 2 = 6 by decide, show (8 : ℕ) + 2 = 10 by decide] at h
  rw [← h]
  exact (care_of_mem_rangeU (root H) ⟨term (initial H) (root H) (RoadStem256.W 4), rfl⟩ 6).mpr
    (care_root_6_0 H)

theorem exactAt_root_0_10 : ExactAt (D := initial H) (root H) 0 10 :=
  fun hnc => absurd (care_root_10_0 H) hnc

/-- **Equivalence `(0, 11) ↔ (0, 7)`**: `Care 11 0 ↔ Care 7 0` and `ExactAt 0 11 ↔ ExactAt 0 7`. -/
theorem care_root_11_0_iff_7_0 :
    Care (D := initial H) (root H) 11 0 ↔ Care (D := initial H) (root H) 7 0 := by
  have h := act_u0_W4_add4 H (u := 3) (by decide)
  rw [show (4 : ℕ) + 3 = 7 by decide, show (8 : ℕ) + 3 = 11 by decide] at h
  rw [← h]
  exact care_of_mem_rangeU (root H) ⟨term (initial H) (root H) (RoadStem256.W 4), rfl⟩ 7

theorem not_mem_range_step_of_gt_step3 {i n : ℕ} (hi : i ≤ 2)
    (hlo : step (D := initial H) (root H) i 3 < n)
    (hhi : n < kappa (initial H) (root H) 4) :
    n ∉ Set.range (step (D := initial H) (root H) i) := by
  rintro ⟨m, hm⟩
  by_cases hm3 : m ≤ 3
  · have hle := (increasing (D := initial H) (root H) i).monotone hm3
    omega
  · have hm4 : kappa (initial H) (root H) 3 ≤ m := by rw [kappa_root_3 H]; omega
    have hge := (increasing (D := initial H) (root H) i).monotone hm4
    rw [base (D := initial H) (root H) i 3, skipAt, if_neg (by omega),
        show (3 : ℕ) + 1 = 4 by decide] at hge
    omega

theorem exactAt_root_0_11_iff_0_7 :
    ExactAt (D := initial H) (root H) 0 11 ↔ ExactAt (D := initial H) (root H) 0 7 := by
  have h11 : (11 : ℕ) ∉ Set.range (step (D := initial H) (root H) 0) :=
    not_mem_range_step_of_gt_step3 H (by decide) (by rw [step_root_0_3 H]; decide)
      (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))
  have h7 : (7 : ℕ) ∉ Set.range (step (D := initial H) (root H) 0) := by
    rintro ⟨m, hm⟩
    by_cases hm2 : m ≤ 2
    · have hle := (increasing (D := initial H) (root H) 0).monotone hm2
      rw [step_root_0_2 H] at hle
      omega
    · have hge := (increasing (D := initial H) (root H) 0).monotone (show 3 ≤ m by omega)
      rw [step_root_0_3 H] at hge
      omega
  constructor
  · intro h hnc
    exact absurd (h (fun hc => hnc ((care_root_11_0_iff_7_0 H).mp hc))) h11
  · intro h hnc
    exact absurd (h (fun hc => hnc ((care_root_11_0_iff_7_0 H).mpr hc))) h7

/-- The sixth settled pair above `8`: `n_* := (u_2 · j)(3)` satisfies `16 < n_* < κ₄`,
`Care (root H) n_* 2`, and `ExactAt (root H) 2 n_*`. -/
noncomputable def nStar : ℕ :=
  (initial H).act ((initial H).app (uWord (initial H) (root H) 2) (root H)) 3

theorem nStar_gt_16 : 16 < nStar H := by
  rw [← act_u2_j_2 H]
  exact (initial H).act_strictMono _ (by decide : 2 < 3)

theorem nStar_lt_kappa4 : nStar H < kappa (initial H) (root H) 4 := by
  have hlt : nStar H <
      (initial H).act ((initial H).app (uWord (initial H) (root H) 2) (root H)) 4 :=
    (initial H).act_strictMono _ (by decide : 3 < 4)
  have h2 : (initial H).act (uWord (initial H) (root H) 2) 2 = 4 := by
    have hb := base (D := initial H) (root H) 2 2
    rw [kappa_root_2 H, skipAt, if_neg (by decide), show (2 : ℕ) + 1 = 3 by decide,
        kappa_root_3 H] at hb
    exact hb
  have h02 : (initial H).act (root H) 2 = 4 := step_root_0_2 H
  have h4 : (initial H).act ((initial H).app (uWord (initial H) (root H) 2) (root H)) 4 =
      kappa (initial H) (root H) 4 := by
    have hact := (initial H).act_app (uWord (initial H) (root H) 2) (root H) 2
    rw [h2, h02] at hact
    rw [hact]
    have hb := base (D := initial H) (root H) 2 3
    rw [kappa_root_3 H, skipAt, if_neg (by decide)] at hb
    exact hb
  omega

theorem care_root_nStar_2 : Care (D := initial H) (root H) (nStar H) 2 :=
  (care_of_mem_rangeU (root H) ⟨root H, rfl⟩ 3).mpr (care_root_3_2 H)

theorem exactAt_root_2_nStar : ExactAt (D := initial H) (root H) 2 (nStar H) :=
  fun hnc => absurd (care_root_nStar_2 H) hnc

end PureArithmeticSettled

section ExhaustionBarriers

open Lean Elab Command in
set_option maxHeartbeats 2000000 in
run_cmd do
  let size := 16
  let mut t : Array (Array Nat) := Array.replicate size #[]
  for i in [1:size] do
    let x := size - i
    let mut y := x + 1
    let mut r := #[y]
    for _ in [1:size] do
      if y == size then break
      let p := t[y]!
      y := p[x % p.size]!
      r := r.push y
    t := t.set! x r
  let table := t
  let arg := mkIdent `a
  let rec branch (lo : Nat) : Nat → CommandElabM Term
    | 0 => do
      let vals : Array Term := table[lo]!.map fun x => quote x
      `(some #[$[$vals],*])
    | d + 1 => do
      let mid := lo + 2 ^ d
      let l ← branch lo d
      let r ← branch mid d
      `(if $arg < $(quote mid) then $l else $r)
  let expr ← branch 0 4
  elabCommand (← `(private def $(mkIdent `cand16) ($arg : ℕ) : Option (Array ℕ) := $expr))

private theorem verified16 : fPrefixesCheck 16 cand16 = true := by decide +kernel

private theorem cell16 {a b v : ℕ} (ha : 0 < a) (hA : a < 16) (hb : 0 < b)
    (hB : b ≤ 16) (r : fReadTable 16 cand16 a b = some v) :
    value 16 a b = v := by
  apply fReadTable_sound_given_rows (value_source 16) ha hA.le hb hB _ r
  intro xs e
  exact fPrefix_sound (value_source 16) verified16 ha hA e

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let size := 256
  let mut t : Array (Array Nat) := Array.replicate size #[]
  for i in [1:size] do
    let x := size - i
    let mut y := x + 1
    let mut r := #[y]
    for _ in [1:size] do
      if y == size then break
      let p := t[y]!
      y := p[x % p.size]!
      r := r.push y
    t := t.set! x r
  let table := t
  let arg := mkIdent `a
  let rec branch (lo : Nat) : Nat → CommandElabM Term
    | 0 => do
      let vals : Array Term := table[lo]!.map fun x => quote x
      `(some #[$[$vals],*])
    | d + 1 => do
      let mid := lo + 2 ^ d
      let l ← branch lo d
      let r ← branch mid d
      `(if $arg < $(quote mid) then $l else $r)
  let expr ← branch 0 8
  elabCommand (← `(private def $(mkIdent `cand256) ($arg : ℕ) : Option (Array ℕ) := $expr))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem verified256 : fPrefixesCheck 256 cand256 = true := by decide +kernel

private theorem cell256 {a b v : ℕ} (ha : 0 < a) (hA : a < 256) (hb : 0 < b)
    (hB : b ≤ 256) (r : fReadTable 256 cand256 a b = some v) :
    value 256 a b = v := by
  apply fReadTable_sound_given_rows (value_source 256) ha hA.le hb hB _ r
  intro xs e
  exact fPrefix_sound (value_source 256) verified256 ha hA e

private theorem value_period_mul {M a p : ℕ} (ha : 0 < a) (haM : a < M)
    (hp : 0 < p) (hhit : value M a p = M) :
    ∀ q r, 0 < r → r + q * p ≤ M → value M a (r + q * p) = value M a r := by
  intro q
  induction q with
  | zero => intro r _ _; simp
  | succ q ih =>
    intro r hr hle
    have hstep : r + (q + 1) * p = (r + q * p) + p := by ring
    rw [hstep, value_period_add ha haM hp hhit (r + q * p) (by omega) (by omega),
        ih r hr (by omega)]

private theorem positiveResidue_decomp {p x : ℕ} (hp : 0 < p) (hx : 0 < x) :
    ∃ q, x = PositiveResidue p x + q * p ∧ 0 < PositiveResidue p x ∧ PositiveResidue p x ≤ p := by
  unfold PositiveResidue
  refine ⟨(x - 1) / p, ?_, Nat.succ_pos _, ?_⟩
  · have hdiv := Nat.div_add_mod (x - 1) p
    have hmul : p * ((x - 1) / p) = (x - 1) / p * p := Nat.mul_comm _ _
    omega
  · exact Nat.succ_le_of_lt (Nat.mod_lt (x - 1) hp)

variable (H : Leveled)

private theorem action_fix_of_lt_sig {a : LTerm} {m : ℕ} (hm : m < sig H a) :
    action H a m = m := by
  have hs : sigN (m + 1) a = m + 1 := by
    rw [sigN_eq_min' H (m + 1) a]; omega
  have hfix : actN (m + 1) a m = m := actN_fix (by rw [hs]; omega)
  have hmin := actN_eq_min' H (m + 1) a m
  rw [hfix] at hmin
  omega

private theorem action_uL_4 {i : ℕ} (hi : i ≤ 2) :
    action H (uL i) 4 = kappa (initial H) (root H) 4 := by
  have hb := base (D := initial H) (root H) i 3
  rw [read_critical, kappa_root_3 H, skipAt, if_neg (by omega)] at hb
  exact hb

/-- **Mod-16 period reduction on `[0, κ₄)`**: for `i ≤ 2`, every `LTerm` `a` either makes
`u_i · a` fix all `m < κ₄`, or makes `u_i · a` agree on `[0, κ₄)` with `u_i · W r` for some
`1 ≤ r ≤ 15`. -/
theorem mod16_reduction {i : ℕ} (hi : i ≤ 2) (a : LTerm) :
    (∀ m < kappa (initial H) (root H) 4, action H (.dot (uL i) a) m = m) ∨
    (∃ r : ℕ, 1 ≤ r ∧ r ≤ 15 ∧
      ∀ m, min (kappa (initial H) (root H) 4) (action H (.dot (uL i) a) m) =
           min (kappa (initial H) (root H) 4) (action H (.dot (uL i) (RoadStem256.W r)) m)) := by
  set K := kappa (initial H) (root H) 4
  have hK256 : 256 ≤ K := kappa_root_4_ge_256 H
  have h4K : 4 ≤ K := by omega
  have hact4 : action H (uL i) 4 = K := action_uL_4 H hi
  have hhit : value (2 ^ K) (evalL K (uL i)) 16 = 2 ^ K := by
    have h1 : evalL K (.dot (uL i) (dyadic 4)) = value (2 ^ K) (evalL K (uL i)) 16 := by
      change value (2 ^ K) (evalL K (uL i)) (evalL K (dyadic 4)) = _
      rw [dyadic_eval, positiveResidue_identity (by decide) (Nat.pow_le_pow_right (by decide) h4K)]
    have hdvd : 2 ^ K ∣ value (2 ^ K) (evalL K (uL i)) 16 := by
      rw [← h1]
      exact (eval_dvd _ le_rfl).mpr ((sig_zero H _ K).mpr hact4.ge)
    have hr := evalL_range K (uL i)
    have hvr := value_range hr.1 hr.2 (by decide : 0 < 16)
      (show 16 ≤ 2 ^ K from le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4K))
    exact le_antisymm hvr.2.1 (Nat.le_of_dvd hvr.1 hdvd)
  have hu_lt : evalL K (uL i) < 2 ^ K := by
    have hr := evalL_range K (uL i)
    rcases lt_or_eq_of_le hr.2 with hlt | heq
    · exact hlt
    · exfalso
      have hsig : K ≤ sig H (uL i) :=
        (sig_zero H (uL i) K).mp ((eval_dvd (uL i) le_rfl).mp (heq ▸ dvd_rfl))
      have hfix : action H (uL i) 4 = 4 := action_fix_of_lt_sig H (by omega)
      omega
  obtain ⟨hapos, hale⟩ := evalL_range K a
  obtain ⟨q, hq, hrpos, hrle⟩ := positiveResidue_decomp (by decide : 0 < 16) hapos
  set r := PositiveResidue 16 (evalL K a)
  have heval : evalL K (.dot (uL i) a) = value (2 ^ K) (evalL K (uL i)) r := by
    change value (2 ^ K) (evalL K (uL i)) (evalL K a) = _
    rw [hq]
    exact value_period_mul (evalL_range K (uL i)).1 hu_lt (by decide) hhit q r hrpos (by omega)
  by_cases hr16 : r = 16
  · left
    rw [hr16, hhit] at heval
    have hsig : K ≤ sig H (.dot (uL i) a) :=
      (sig_zero H _ K).mp ((eval_dvd _ le_rfl).mp (heval ▸ dvd_rfl))
    intro m hm
    exact action_fix_of_lt_sig H (by omega)
  · right
    refine ⟨r, hrpos, by omega, fun m => ?_⟩
    have hrK : r ≤ 2 ^ K := le_trans hrle
      (le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4K))
    have heq : evalL K (.dot (uL i) a) = evalL K (.dot (uL i) (RoadStem256.W r)) := by
      rw [heval]
      change _ = value (2 ^ K) (evalL K (uL i)) (evalL K (RoadStem256.W r))
      rw [numeral_at hrpos hrK]
    rw [← actN_eq_min' H K, ← actN_eq_min' H K]
    exact congrFun (RoadStem256.act_congr heq) m

private theorem action_ge_4_of_v16 {r k : ℕ} (hr : 0 < r) (hr16 : r < 16) (hk : k ≤ 4)
    (hv : value 16 r (2 ^ k) = 16) : 4 ≤ action H (RoadStem256.W r) k := by
  have hev : evalL 4 (.dot (RoadStem256.W r) (dyadic k)) = 16 := by
    rw [eval_dot_dyadic' 4 _ k hk, numeral_at hr hr16.le]
    exact hv
  have hsig : 4 ≤ sig H (.dot (RoadStem256.W r) (dyadic k)) :=
    (sig_zero H _ 4).mp ((eval_dvd _ le_rfl).mp (hev ▸ dvd_rfl))
  exact hsig

private theorem m_lt_step_of_v16 {i r k m : ℕ} (hi : i ≤ 2) (hr : 0 < r) (hr16 : r < 16)
    (hk : k ≤ 4) (hv : value 16 r (2 ^ k) = 16)
    (hlt : action H (.dot (uL i) (RoadStem256.W r)) m < kappa (initial H) (root H) 4) :
    m < step (D := initial H) (root H) i k := by
  have hge4 : 4 ≤ action H (RoadStem256.W r) k := action_ge_4_of_v16 H hr hr16 hk hv
  have hact_ge : kappa (initial H) (root H) 4 ≤
      action H (.dot (uL i) (RoadStem256.W r)) (step (D := initial H) (root H) i k) := by
    have h1 := (initial H).act_app (uWord (initial H) (root H) i)
      (term (initial H) (root H) (RoadStem256.W r)) k
    rw [uWord_app_term H i (RoadStem256.W r), initial_term_act' H, initial_term_act' H] at h1
    change action H (.dot (uL i) (RoadStem256.W r)) (step (D := initial H) (root H) i k) =
      step (D := initial H) (root H) i (action H (RoadStem256.W r) k) at h1
    rw [h1]
    have hmono := (increasing (D := initial H) (root H) i).monotone hge4
    rw [read_critical, action_uL_4 H hi] at hmono
    rw [read_critical]
    exact hmono
  by_contra hge
  have hmono : action H (.dot (uL i) (RoadStem256.W r)) (step (D := initial H) (root H) i k) ≤
      action H (.dot (uL i) (RoadStem256.W r)) m := by
    have hsm := (initial H).act_strictMono (term (initial H) (root H) (.dot (uL i) (RoadStem256.W r)))
    have hle := hsm.monotone (Nat.le_of_not_lt hge)
    rwa [initial_term_act' H, initial_term_act' H] at hle
  omega

private theorem action_le_of_act8 {a : LTerm} {m B : ℕ} (hB : B < 8)
    (hndvd : ¬ 2 ^ (B + 1) ∣ evalL 8 (.dot a (dyadic m))) :
    action H a m ≤ B := by
  change sig H (.dot a (dyadic m)) ≤ B
  by_contra hgt
  have hge : B + 1 ≤ sig H (.dot a (dyadic m)) := by omega
  have hdvd := (eval_dvd (.dot a (dyadic m)) (by omega : B + 1 ≤ 8)).mpr
    ((sig_zero H _ (B + 1)).mpr hge)
  exact hndvd hdvd

private theorem eval8_u0 : evalL 8 (uL 0) = 1 := rfl
private theorem eval8_u1 : evalL 8 (uL 1) = 2 := by
  change value 256 1 1 = 2
  exact (value_source 256).first (by decide) (by decide)

private theorem bound_u0_via_8 {r k mmax v w B : ℕ}
    (hr : 0 < r) (hr16 : r < 16) (hk : k ≤ 4) (hB : B < 8) (hmmax : mmax ≤ 8)
    (hv16 : value 16 r (2 ^ k) = 16)
    (hstep : step (D := initial H) (root H) 0 k = mmax + 1)
    (hv : value 256 1 r = v) (hw : value 256 v (2 ^ mmax) = w)
    (hndvd : ¬ 2 ^ (B + 1) ∣ w) :
    ∀ m, action H (.dot (uL 0) (RoadStem256.W r)) m < kappa (initial H) (root H) 4 →
      action H (.dot (uL 0) (RoadStem256.W r)) m ≤ B := by
  intro m hlt
  have hmlt := m_lt_step_of_v16 H (by decide) hr hr16 hk hv16 hlt
  rw [hstep] at hmlt
  have hmono : action H (.dot (uL 0) (RoadStem256.W r)) m ≤
      action H (.dot (uL 0) (RoadStem256.W r)) mmax := by
    have hsm := (initial H).act_strictMono (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W r)))
    have hle := hsm.monotone (by omega : m ≤ mmax)
    rwa [initial_term_act' H, initial_term_act' H] at hle
  have htop : action H (.dot (uL 0) (RoadStem256.W r)) mmax ≤ B := by
    apply action_le_of_act8 H hB
    rw [eval_dot_dyadic' 8 _ mmax hmmax]
    change ¬ 2 ^ (B + 1) ∣ value 256 (value 256 (evalL 8 (uL 0)) (evalL 8 (RoadStem256.W r))) (2 ^ mmax)
    rw [eval8_u0, numeral_at hr (by omega : r ≤ 2 ^ 8), hv, hw]
    exact hndvd
  omega

private theorem bound_u1_via_8 {r k mmax v w B : ℕ}
    (hr : 0 < r) (hr16 : r < 16) (hk : k ≤ 4) (hB : B < 8) (hmmax : mmax ≤ 8)
    (hv16 : value 16 r (2 ^ k) = 16)
    (hstep : step (D := initial H) (root H) 1 k = mmax + 1)
    (hv : value 256 2 r = v) (hw : value 256 v (2 ^ mmax) = w)
    (hndvd : ¬ 2 ^ (B + 1) ∣ w) :
    ∀ m, action H (.dot (uL 1) (RoadStem256.W r)) m < kappa (initial H) (root H) 4 →
      action H (.dot (uL 1) (RoadStem256.W r)) m ≤ B := by
  intro m hlt
  have hmlt := m_lt_step_of_v16 H (by decide) hr hr16 hk hv16 hlt
  rw [hstep] at hmlt
  have hmono : action H (.dot (uL 1) (RoadStem256.W r)) m ≤
      action H (.dot (uL 1) (RoadStem256.W r)) mmax := by
    have hsm := (initial H).act_strictMono (term (initial H) (root H) (.dot (uL 1) (RoadStem256.W r)))
    have hle := hsm.monotone (by omega : m ≤ mmax)
    rwa [initial_term_act' H, initial_term_act' H] at hle
  have htop : action H (.dot (uL 1) (RoadStem256.W r)) mmax ≤ B := by
    apply action_le_of_act8 H hB
    rw [eval_dot_dyadic' 8 _ mmax hmmax]
    change ¬ 2 ^ (B + 1) ∣ value 256 (value 256 (evalL 8 (uL 1)) (evalL 8 (RoadStem256.W r))) (2 ^ mmax)
    rw [eval8_u1, numeral_at hr (by omega : r ≤ 2 ^ 8), hv, hw]
    exact hndvd
  omega

private theorem step_root_1_0 : step (D := initial H) (root H) 1 0 = 0 :=
  fixed (D := initial H) (root H) (by rw [kappa_root_1 H]; decide)

private theorem step_root_1_1 : step (D := initial H) (root H) 1 1 = 2 := by
  have hb := base (D := initial H) (root H) 1 1
  rw [kappa_root_1 H, skipAt, if_neg (by decide), show (1 : ℕ) + 1 = 2 by decide,
      kappa_root_2 H] at hb
  exact hb

private theorem step_root_1_2 : step (D := initial H) (root H) 1 2 = 4 := by
  have hb := base (D := initial H) (root H) 1 2
  rw [kappa_root_2 H, skipAt, if_neg (by decide), show (2 : ℕ) + 1 = 3 by decide,
      kappa_root_3 H] at hb
  exact hb

private theorem u0_dot_W4_fix {m : ℕ} (hm : m < 4) :
    action H (.dot (uL 0) (RoadStem256.W 4)) m = m := by
  have hsig : 4 ≤ sig H (.dot (uL 0) (RoadStem256.W 4)) :=
    (sig_zero H _ 4).mp ((eval_dvd _ (by decide : 4 ≤ 16)).mp (eval16_u0_W4 ▸ (by decide)))
  exact action_fix_of_lt_sig H (by omega)

private theorem u0_dot_W_factor {r s : ℕ} (hr : 1 ≤ r) (hr15 : r ≤ 15) (hs : 1 ≤ s) (hs15 : s ≤ 15)
    (h4 : value 16 4 s = r) (m : ℕ) :
    min (kappa (initial H) (root H) 4) (action H (.dot (uL 0) (RoadStem256.W r)) m) =
    min (kappa (initial H) (root H) 4)
      (action H (.dot (.dot (uL 0) (RoadStem256.W 4)) (.dot (uL 0) (RoadStem256.W s))) m) := by
  set K := kappa (initial H) (root H) 4
  have hK256 : 256 ≤ K := kappa_root_4_ge_256 H
  have h4K : 4 ≤ K := by omega
  have hhit : value (2 ^ K) (evalL K (uL 0)) 16 = 2 ^ K := by
    have h1 : evalL K (.dot (uL 0) (dyadic 4)) = value (2 ^ K) (evalL K (uL 0)) 16 := by
      change value (2 ^ K) (evalL K (uL 0)) (evalL K (dyadic 4)) = _
      rw [dyadic_eval, positiveResidue_identity (by decide) (Nat.pow_le_pow_right (by decide) h4K)]
    have hdvd : 2 ^ K ∣ value (2 ^ K) (evalL K (uL 0)) 16 := by
      rw [← h1]
      exact (eval_dvd _ le_rfl).mpr ((sig_zero H _ K).mpr (action_uL_4 H (by decide)).ge)
    have hvr := value_range (by decide : 0 < 1) (Nat.one_le_two_pow) (by decide : 0 < 16)
      (le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4K))
    exact le_antisymm hvr.2.1 (Nat.le_of_dvd hvr.1 hdvd)
  have hld : (initial H).app
      (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 4)))
      (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W s))) =
      term (initial H) (root H) (.dot (uL 0) (.dot (RoadStem256.W 4) (RoadStem256.W s))) := by
    change (initial H).app
      ((initial H).app (term (initial H) (root H) (uL 0)) (term (initial H) (root H) (RoadStem256.W 4)))
      ((initial H).app (term (initial H) (root H) (uL 0)) (term (initial H) (root H) (RoadStem256.W s))) = _
    rw [← (initial H).ld]
    rfl
  have hact_ld : action H (.dot (.dot (uL 0) (RoadStem256.W 4)) (.dot (uL 0) (RoadStem256.W s))) m =
      action H (.dot (uL 0) (.dot (RoadStem256.W 4) (RoadStem256.W s))) m := by
    rw [← initial_term_act' H, ← initial_term_act' H]
    exact congrArg (fun x => (initial H).act x m) hld
  rw [hact_ld, ← actN_eq_min' H K, ← actN_eq_min' H K]
  have hproj : PositiveResidue 16 (evalL K (.dot (RoadStem256.W 4) (RoadStem256.W s))) = r := by
    have hom := dyadic_projection (N := 2 ^ K) 4 (pow_dvd_pow 2 h4K)
      (evalL K (RoadStem256.W 4)) (evalL K (RoadStem256.W s))
      (evalL_range K _).1 (evalL_range K _).2 (evalL_range K _).1 (evalL_range K _).2
    have h4K' : 4 ≤ 2 ^ K := le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4K)
    have hsK' : s ≤ 2 ^ K := le_trans (by omega : s ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4K)
    change PositiveResidue (2 ^ 4) (value (2 ^ K) (evalL K (RoadStem256.W 4)) (evalL K (RoadStem256.W s))) = r
    rw [hom, numeral_at (by decide) h4K', numeral_at hs hsK',
        positiveResidue_identity (by decide) (by decide : 4 ≤ 2 ^ 4),
        positiveResidue_identity hs (by omega : s ≤ 2 ^ 4)]
    exact h4
  obtain ⟨q, hq, _, _⟩ := positiveResidue_decomp (by decide : 0 < 16) (evalL_range K (.dot (RoadStem256.W 4) (RoadStem256.W s))).1
  rw [hproj] at hq
  have heq : evalL K (.dot (uL 0) (RoadStem256.W r)) =
      evalL K (.dot (uL 0) (.dot (RoadStem256.W 4) (RoadStem256.W s))) := by
    change value (2 ^ K) (evalL K (uL 0)) (evalL K (RoadStem256.W r)) =
      value (2 ^ K) (evalL K (uL 0)) (evalL K (.dot (RoadStem256.W 4) (RoadStem256.W s)))
    have hrK : r ≤ 2 ^ K := le_trans (by omega : r ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) h4K)
    have hu0 : evalL K (uL 0) = 1 := rfl
    rw [numeral_at hr hrK, hq, hu0]
    exact (value_period_mul (by decide) (by
      have : 1 < 2 ^ 4 := by decide
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) h4K))
      (by decide) (hu0 ▸ hhit) q r hr (by rw [← hq]; exact (evalL_range K _).2)).symm
  exact congrFun (RoadStem256.act_congr heq) m

private theorem single_u0_boundedBelow_12 (a : LTerm) :
    BoundedBelow (initial H) 12 (kappa (initial H) (root H) 4)
      (term (initial H) (root H) (.dot (uL 0) a)) := by
  rcases mod16_reduction H (by decide : 0 ≤ 2) a with hfix | ⟨r, hr1, hr15, hred⟩
  · exact boundedBelow_of_fix (fun m hm => by rw [initial_term_act' H]; exact hfix m hm)
  · intro m hlt hne
    rw [initial_term_act' H] at hlt hne ⊢
    have hm_eq : action H (.dot (uL 0) a) m = action H (.dot (uL 0) (RoadStem256.W r)) m := by
      have hr := hred m
      omega
    rw [hm_eq] at hlt hne ⊢
    interval_cases r
    · -- r = 1: u_0 · W 1 = u_1
      have hmlt : m < 4 := by
        by_contra hge
        have hmono : action H (uL 1) 4 ≤ action H (uL 1) m := by
          have hsm := (initial H).act_strictMono (term (initial H) (root H) (uL 1))
          have hle := hsm.monotone (Nat.le_of_not_lt hge)
          rwa [initial_term_act' H, initial_term_act' H] at hle
        rw [action_uL_4 H (by decide)] at hmono
        change action H (uL 1) m < kappa (initial H) (root H) 4 at hlt
        omega
      have hmono : action H (uL 1) m ≤ action H (uL 1) 3 := by
        have hsm := (initial H).act_strictMono (term (initial H) (root H) (uL 1))
        have hle := hsm.monotone (by omega : m ≤ 3)
        rwa [initial_term_act' H, initial_term_act' H] at hle
      have h3 : action H (uL 1) 3 = 6 := by rw [← read_critical]; exact step_root_1_3 H
      change action H (uL 1) m ≤ 12
      omega
    · -- r = 2: u_0 · W 2 agrees with u_2
      have heq : action H (.dot (uL 0) (RoadStem256.W 2)) m = action H (uL 2) m := rfl
      rw [heq] at hlt ⊢
      have hmlt : m < 4 := by
        by_contra hge
        have hmono : action H (uL 2) 4 ≤ action H (uL 2) m := by
          have hsm := (initial H).act_strictMono (term (initial H) (root H) (uL 2))
          have hle := hsm.monotone (Nat.le_of_not_lt hge)
          rwa [initial_term_act' H, initial_term_act' H] at hle
        rw [action_uL_4 H (by decide)] at hmono
        omega
      have hmono : action H (uL 2) m ≤ action H (uL 2) 3 := by
        have hsm := (initial H).act_strictMono (term (initial H) (root H) (uL 2))
        have hle := hsm.monotone (by omega : m ≤ 3)
        rwa [initial_term_act' H, initial_term_act' H] at hle
      have h3 : action H (uL 2) 3 = 5 := by rw [← read_critical]; exact step_root_2_3 H
      omega
    · -- r = 3: k_3 = 2, step 0 2 = 4, act 3 = 12
      have hmlt := m_lt_step_of_v16 H (k := 2) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) hlt
      rw [step_root_0_2 H] at hmlt
      have hmono : action H (.dot (uL 0) (RoadStem256.W 3)) m ≤
          action H (.dot (uL 0) (RoadStem256.W 3)) 3 := by
        have hsm := (initial H).act_strictMono (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 3)))
        have hle := hsm.monotone (by omega : m ≤ 3)
        rwa [initial_term_act' H, initial_term_act' H] at hle
      have h3 : action H (.dot (uL 0) (RoadStem256.W 3)) 3 = 12 := by
        have h := act_u0_W3_3 H
        rwa [uWord_app_term H 0 (RoadStem256.W 3), initial_term_act' H] at h
      omega
    · -- r = 4: k_4 = 3, step 0 3 = 8, act 7 = 11
      have hmlt := m_lt_step_of_v16 H (k := 3) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) hlt
      rw [step_root_0_3 H] at hmlt
      have hmono : action H (.dot (uL 0) (RoadStem256.W 4)) m ≤
          action H (.dot (uL 0) (RoadStem256.W 4)) 7 := by
        have hsm := (initial H).act_strictMono (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 4)))
        have hle := hsm.monotone (by omega : m ≤ 7)
        rwa [initial_term_act' H, initial_term_act' H] at hle
      have h7 : action H (.dot (uL 0) (RoadStem256.W 4)) 7 = 11 := by
        have h := act_u0_W4_add4 H (u := 3) (by decide)
        rwa [uWord_app_term H 0 (RoadStem256.W 4), initial_term_act' H] at h
      omega
    · -- r = 5: 4 ⋆ 1 = 5 in A_4, k_5 = 2, m ≤ 3, act 3 = 10
      have hmlt := m_lt_step_of_v16 H (k := 2) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) hlt
      rw [step_root_0_2 H] at hmlt
      have hmono : action H (.dot (uL 0) (RoadStem256.W 5)) m ≤
          action H (.dot (uL 0) (RoadStem256.W 5)) 3 := by
        have hsm := (initial H).act_strictMono (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 5)))
        have hle := hsm.monotone (by omega : m ≤ 3)
        rwa [initial_term_act' H, initial_term_act' H] at hle
      have hfac := u0_dot_W_factor H (r := 5) (s := 1) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) 3
      have hval : action H (.dot (.dot (uL 0) (RoadStem256.W 4)) (.dot (uL 0) (RoadStem256.W 1))) 3 = 10 := by
        have happ := (initial H).act_app
          (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 4)))
          (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 1))) 3
        change (initial H).act (term (initial H) (root H)
          (.dot (.dot (uL 0) (RoadStem256.W 4)) (.dot (uL 0) (RoadStem256.W 1))))
          ((initial H).act (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 4))) 3) = _ at happ
        rw [initial_term_act' H, initial_term_act' H, initial_term_act' H, initial_term_act' H,
            u0_dot_W4_fix H (by decide : 3 < 4)] at happ
        rw [happ]
        have h3 : action H (.dot (uL 0) (RoadStem256.W 1)) 3 = 6 := by
          change action H (uL 1) 3 = 6; rw [← read_critical]; exact step_root_1_3 H
        rw [h3]
        have h6 := act_u0_W4_add4 H (u := 2) (by decide)
        rwa [uWord_app_term H 0 (RoadStem256.W 4), initial_term_act' H] at h6
      rw [hval] at hfac
      have hK := kappa_root_4_ge_256 H
      omega
    · -- r = 6: 4 ⋆ 2 = 6 in A_4, k_6 = 2, m ≤ 3, act 3 = 9
      have hmlt := m_lt_step_of_v16 H (k := 2) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) hlt
      rw [step_root_0_2 H] at hmlt
      have hmono : action H (.dot (uL 0) (RoadStem256.W 6)) m ≤
          action H (.dot (uL 0) (RoadStem256.W 6)) 3 := by
        have hsm := (initial H).act_strictMono (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 6)))
        have hle := hsm.monotone (by omega : m ≤ 3)
        rwa [initial_term_act' H, initial_term_act' H] at hle
      have hfac := u0_dot_W_factor H (r := 6) (s := 2) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) 3
      have hval : action H (.dot (.dot (uL 0) (RoadStem256.W 4)) (.dot (uL 0) (RoadStem256.W 2))) 3 = 9 := by
        have happ := (initial H).act_app
          (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 4)))
          (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 2))) 3
        change (initial H).act (term (initial H) (root H)
          (.dot (.dot (uL 0) (RoadStem256.W 4)) (.dot (uL 0) (RoadStem256.W 2))))
          ((initial H).act (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 4))) 3) = _ at happ
        rw [initial_term_act' H, initial_term_act' H, initial_term_act' H, initial_term_act' H,
            u0_dot_W4_fix H (by decide : 3 < 4)] at happ
        rw [happ]
        have h3 : action H (.dot (uL 0) (RoadStem256.W 2)) 3 = 5 := by
          change action H (uL 2) 3 = 5; rw [← read_critical]; exact step_root_2_3 H
        rw [h3]
        have h5 := act_u0_W4_add4 H (u := 1) (by decide)
        rwa [uWord_app_term H 0 (RoadStem256.W 4), initial_term_act' H] at h5
      rw [hval] at hfac
      have hK := kappa_root_4_ge_256 H
      omega
    · -- r = 7: 4 ⋆ 3 = 7 in A_4, k_7 = 1, m ≤ 1, act 1 = 8
      have hmlt := m_lt_step_of_v16 H (k := 1) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) hlt
      rw [step_root_0_1 H] at hmlt
      have hmono : action H (.dot (uL 0) (RoadStem256.W 7)) m ≤
          action H (.dot (uL 0) (RoadStem256.W 7)) 1 := by
        have hsm := (initial H).act_strictMono (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 7)))
        have hle := hsm.monotone (by omega : m ≤ 1)
        rwa [initial_term_act' H, initial_term_act' H] at hle
      have hfac := u0_dot_W_factor H (r := 7) (s := 3) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) 1
      have hval : action H (.dot (.dot (uL 0) (RoadStem256.W 4)) (.dot (uL 0) (RoadStem256.W 3))) 1 = 8 := by
        have happ := (initial H).act_app
          (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 4)))
          (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 3))) 1
        change (initial H).act (term (initial H) (root H)
          (.dot (.dot (uL 0) (RoadStem256.W 4)) (.dot (uL 0) (RoadStem256.W 3))))
          ((initial H).act (term (initial H) (root H) (.dot (uL 0) (RoadStem256.W 4))) 1) = _ at happ
        rw [initial_term_act' H, initial_term_act' H, initial_term_act' H, initial_term_act' H,
            u0_dot_W4_fix H (by decide : 1 < 4)] at happ
        rw [happ]
        have h1 : action H (.dot (uL 0) (RoadStem256.W 3)) 1 = 4 := by
          have heq16 : evalL 16 (.dot (uL 0) (RoadStem256.W 3)) = evalL 16 (RoadStem256.W 14) := by
            rw [eval16_u0_W3, numeral_at (by decide) (by decide)]
          have hact16 := congrFun (RoadStem256.act_congr heq16) 1
          have hw14_16 : actN 16 (RoadStem256.W 14) 1 = 4 := by
            rw [actN_project (M := 16) (N := 257) (by decide), RoadStem256.orbit14.2.1]; decide
          have hmin := actN_eq_min' H 16 (.dot (uL 0) (RoadStem256.W 3)) 1
          rw [hact16, hw14_16] at hmin
          omega
        rw [h1]
        have h4 := act_u0_W4_add4 H (u := 0) (by decide)
        rwa [uWord_app_term H 0 (RoadStem256.W 4), initial_term_act' H] at h4
      rw [hval] at hfac
      have hK := kappa_root_4_ge_256 H
      omega
    · -- r = 8: evalL 8 (u_0 · W 8) = 256, so fixes all m < 8; and m < step 0 3 = 8!
      have hmlt := m_lt_step_of_v16 H (k := 3) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) hlt
      rw [step_root_0_3 H] at hmlt
      have hev8 : evalL 8 (.dot (uL 0) (RoadStem256.W 8)) = 256 := by
        change value 256 1 (evalL 8 (RoadStem256.W 8)) = 256
        rw [numeral_at (by decide) (by decide)]
        apply cell256 <;> decide +kernel
      have hsig : 8 ≤ sig H (.dot (uL 0) (RoadStem256.W 8)) :=
        (sig_zero H _ 8).mp ((eval_dvd _ le_rfl).mp (hev8 ▸ dvd_rfl))
      have hfix := action_fix_of_lt_sig H (a := .dot (uL 0) (RoadStem256.W 8)) (by omega : m < sig H _)
      omega
    · -- r = 9
      exact le_trans (bound_u0_via_8 H (r := 9) (k := 2) (mmax := 3) (v := 2) (w := 192) (B := 6)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_0_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 10
      exact le_trans (bound_u0_via_8 H (r := 10) (k := 2) (mmax := 3) (v := 12) (w := 224) (B := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_0_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 11
      exact le_trans (bound_u0_via_8 H (r := 11) (k := 1) (mmax := 1) (v := 14) (w := 240) (B := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_0_1 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 12
      exact le_trans (bound_u0_via_8 H (r := 12) (k := 2) (mmax := 3) (v := 240) (w := 248) (B := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_0_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 13
      exact le_trans (bound_u0_via_8 H (r := 13) (k := 1) (mmax := 1) (v := 242) (w := 252) (B := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_0_1 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 14
      exact le_trans (bound_u0_via_8 H (r := 14) (k := 1) (mmax := 1) (v := 252) (w := 254) (B := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_0_1 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 15
      exact le_trans (bound_u0_via_8 H (r := 15) (k := 0) (mmax := 0) (v := 254) (w := 255) (B := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_0_0 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)

private theorem single_u1_boundedBelow_7 (a : LTerm) :
    BoundedBelow (initial H) 7 (kappa (initial H) (root H) 4)
      (term (initial H) (root H) (.dot (uL 1) a)) := by
  rcases mod16_reduction H (by decide : 1 ≤ 2) a with hfix | ⟨r, hr1, hr15, hred⟩
  · exact boundedBelow_of_fix (fun m hm => by rw [initial_term_act' H]; exact hfix m hm)
  · intro m hlt hne
    rw [initial_term_act' H] at hlt hne ⊢
    have hm_eq : action H (.dot (uL 1) a) m = action H (.dot (uL 1) (RoadStem256.W r)) m := by
      have hr := hred m
      omega
    rw [hm_eq] at hlt hne ⊢
    interval_cases r
    · -- r = 1
      exact le_trans (bound_u1_via_8 H (r := 1) (k := 2) (mmax := 3) (v := 3) (w := 224) (B := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 2
      exact le_trans (bound_u1_via_8 H (r := 2) (k := 2) (mmax := 3) (v := 12) (w := 224) (B := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 3
      exact bound_u1_via_8 H (r := 3) (k := 2) (mmax := 3) (v := 15) (w := 128) (B := 7)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt
    · -- r = 4
      exact bound_u1_via_8 H (r := 4) (k := 3) (mmax := 5) (v := 48) (w := 128) (B := 7)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_3 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt
    · -- r = 5
      exact bound_u1_via_8 H (r := 5) (k := 2) (mmax := 3) (v := 51) (w := 128) (B := 7)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt
    · -- r = 6
      exact bound_u1_via_8 H (r := 6) (k := 2) (mmax := 3) (v := 60) (w := 128) (B := 7)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt
    · -- r = 7
      exact bound_u1_via_8 H (r := 7) (k := 1) (mmax := 1) (v := 63) (w := 128) (B := 7)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_1 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt
    · -- r = 8
      exact le_trans (bound_u1_via_8 H (r := 8) (k := 3) (mmax := 5) (v := 192) (w := 224) (B := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_3 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 9
      exact le_trans (bound_u1_via_8 H (r := 9) (k := 2) (mmax := 3) (v := 195) (w := 224) (B := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 10
      exact le_trans (bound_u1_via_8 H (r := 10) (k := 2) (mmax := 3) (v := 204) (w := 224) (B := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 11
      exact le_trans (bound_u1_via_8 H (r := 11) (k := 1) (mmax := 1) (v := 207) (w := 224) (B := 5)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_1 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 12
      exact le_trans (bound_u1_via_8 H (r := 12) (k := 2) (mmax := 3) (v := 240) (w := 248) (B := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_2 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 13
      exact le_trans (bound_u1_via_8 H (r := 13) (k := 1) (mmax := 1) (v := 243) (w := 248) (B := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_1 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 14
      exact le_trans (bound_u1_via_8 H (r := 14) (k := 1) (mmax := 1) (v := 252) (w := 254) (B := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) (step_root_1_1 H)
        (by apply cell256 <;> decide +kernel) (by apply cell256 <;> decide +kernel) (by decide) m hlt) (by decide)
    · -- r = 15: k_15 = 0, step 1 0 = 0, m < 0 impossible!
      have hmlt := m_lt_step_of_v16 H (k := 0) (by decide) (by decide) (by decide) (by decide)
        (by apply cell16 <;> decide +kernel) hlt
      rw [step_root_1_0 H] at hmlt
      omega

private theorem initial_app_comp (x a b : (initial H).A) :
    (initial H).app x ((ops H).comp a b) =
      (ops H).comp ((initial H).app x a) ((initial H).app x b) :=
  (RealizeLaverLists.laver (canonicalAlgebra H)).right x a b

private theorem rangeU_boundedBelow_of_single {i B K : ℕ}
    (hsingle : ∀ a : LTerm, BoundedBelow (initial H) B K (term (initial H) (root H) (.dot (uL i) a)))
    {f : (initial H).A} (hf : f ∈ RangeU (root H) i) :
    BoundedBelow (initial H) B K f := by
  rcases hf with ⟨c, rfl⟩
  induction c using RealizeLaverLists.induction with
  | base x =>
    change Canonical at x
    exact Quotient.inductionOn x fun a => by
      have h1 : RealizeLaverLists.single (canonicalAlgebra H) (Quotient.mk termSetoid a) =
          term (initial H) (root H) a := by
        rw [← eval_pure (C := ops H) (j := root H) a]
        exact (gen_term H a).symm
      change BoundedBelow (initial H) B K
        ((initial H).app (uWord (initial H) (root H) i)
          (RealizeLaverLists.single (canonicalAlgebra H) (Quotient.mk termSetoid a)))
      rw [h1, uWord_app_term H i a]
      exact hsingle a
  | step a b ha hb =>
    change BoundedBelow (initial H) B K
      ((initial H).app (uWord (initial H) (root H) i) ((ops H).comp a b))
    rw [initial_app_comp H]
    exact boundedBelow_comp (fun m => (ops H).act_comp _ _ m) ha hb

/-- **Exact Exhaustion Barrier for `i = 0`**: every `f ∈ RangeU (root H) 0` (including arbitrary
finite compositions in the Laver envelope `initial H`) has NO non-trivial image in `(12, κ₄)`. -/
theorem rangeU_0_boundedBelow_12 {f : (initial H).A} (hf : f ∈ RangeU (root H) 0) :
    BoundedBelow (initial H) 12 (kappa (initial H) (root H) 4) f :=
  rangeU_boundedBelow_of_single H (single_u0_boundedBelow_12 H) hf

/-- **Exact Exhaustion Barrier for `i = 1`**: every `f ∈ RangeU (root H) 1` (including arbitrary
finite compositions in the Laver envelope `initial H`) has NO non-trivial image in `(7, κ₄)`. -/
theorem rangeU_1_boundedBelow_7 {f : (initial H).A} (hf : f ∈ RangeU (root H) 1) :
    BoundedBelow (initial H) 7 (kappa (initial H) (root H) 4) f :=
  rangeU_boundedBelow_of_single H (single_u1_boundedBelow_7 H) hf

/-- Corollary: no `n` with `13 ≤ n < κ₄` is a non-trivial image of any `f ∈ RangeU (root H) 0`. -/
theorem no_rangeU_0_transfer_above_12 {f : (initial H).A} (hf : f ∈ RangeU (root H) 0)
    {m n : ℕ} (hact : (initial H).act f m = n) (hmn : m < n)
    (hn : n < kappa (initial H) (root H) 4) : n ≤ 12 := by
  have hb := rangeU_0_boundedBelow_12 H hf m (hact.symm ▸ hn) (by omega)
  rwa [hact] at hb

/-- Corollary: no `n` with `8 ≤ n < κ₄` is a non-trivial image of any `f ∈ RangeU (root H) 1`. -/
theorem no_rangeU_1_transfer_above_7 {f : (initial H).A} (hf : f ∈ RangeU (root H) 1)
    {m n : ℕ} (hact : (initial H).act f m = n) (hmn : m < n)
    (hn : n < kappa (initial H) (root H) 4) : n ≤ 7 := by
  have hb := rangeU_1_boundedBelow_7 H hf m (hact.symm ▸ hn) (by omega)
  rwa [hact] at hb

end ExhaustionBarriers

end LogicUnity.CrossRepo.GeminiTrackAExactTransfer

#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.rangeU_subset_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.app_mem_rangeU
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.uWord_mem_rangeU
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.iterU_mem_rangeU
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.boundedBelow_comp
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.eval17_u2
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_2_16
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_0_12
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_2_12
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_0_9
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_0_10
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_0_11_iff_0_7
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.nStar_gt_16
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.nStar_lt_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.exactAt_root_2_nStar
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.mod16_reduction
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.rangeU_0_boundedBelow_12
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.rangeU_1_boundedBelow_7
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.no_rangeU_0_transfer_above_12
#print axioms LogicUnity.CrossRepo.GeminiTrackAExactTransfer.no_rangeU_1_transfer_above_7
