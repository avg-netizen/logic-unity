import LogicUnity.CrossRepo.JointPinsFullLimitProfile
import LogicUnity.CrossRepo.JointPinsFullLimitNoExtra
import LogicUnity.CrossRepo.JointPinsWellorderPieceAll
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RealizeTableNine

/-!
# Track A (Item #20, Round 2): `Inv` Closure, Iterated `u_i` Invariance, Sharp Concrete Bounds, and Pointwise $I3$ Equivalence for `Limit.Exact`

This file continues the investigation of `Limit.Exact (D := initial H) (root H)`
(item #20 of `BLOCKED-OPUS56.md`), strengthening Round 1 (`GeminiTrackALimitExact.lean`):

1. **General `Inv z i` subalgebra and iterated `u_i` invariance** (any `EmbeddingAlgebra ℕ`):
   - `Inv z i := { f : D.A | D.app (uWord D z i) f = D.app (uWord D z (i + 1)) f }` is closed under
     `D.app`, contains `uWord D z k` for all `k > i` and `D.app (uWord D z i) c` for all `c`,
     and every `f ∈ Inv z i` preserves `Care z · i` and `ExactAt z i`.
   - For `k`-fold left application `iterU D z i k c`, `iterU D z i k c ∈ Inv z j` for every
     `i ≤ j < i + k`, hence `Care z (D.act (iterU D z i k c) m) j ↔ Care z m j` on the entire
     block `[i, i + k)`.
   - **Cross-Coordinate Separation Lemma**: if `w ∈ Inv z (i + 1)` and there is `r` with
     `step z (i + 1) m < step z (i + 2) r`, `D.act w r ≤ step z i m`, and `step z (i + 1) m ≤ D.act w m`,
     then `step z (i + 1) (D.act w m) < step z i (D.act w m)` and hence `Care z (D.act w m) i`.

2. **Sharp concrete verification for `root H` (from `Leveled` alone)**:
   - Proves `256 ≤ kappa (initial H) (root H) 4` via `RoadMixedMinima.triple_256`.
   - Proves `step (root H) 0 3 = 8` via `RealizeTapePointwise.generator_small`, yielding
     `Good (root H) 8`.
   - Proves `(initial H).act (iterU (initial H) (root H) 1 2 (root H)) 3 = 7` via pure arithmetic
     (`value 256 2 3 = 15` and `RoadStem256.jump_slide`, with no large table checks), yielding
     `Care (root H) 7 1`, `Care (root H) 7 2` (eliminating `(2, 7)` via `care_iterU_app`),
     `Care (root H) 7 3`, and `ExactAt (root H) i 7` for all `i ≠ 0`.
   - Upgrades the finite-table barrier to `step (root H) i n < 256 → ExactAt (root H) i n`
     (and `< kappa 4`) and narrows the unique smallest open test pair to `(i, n) = (0, 7)`.

3. **Pointwise $I3$ characterization**:
   - Under `z : (universeAlgebra ho).A` and `L : Leveled`:
     `Care (root L) n i ↔ γ n ∉ Set.range (U i)` and
     `ExactAt (root L) i n ↔ ∀ a, U i a = γ n → a ∈ Set.range γ`.
   - For the unique smallest open pair `(0, 7)`:
     `ExactAt (root L) 0 7 ↔ Care (root L) 7 0 ↔ γ 7 ∉ Set.range (U 0) ↔ ∀ a, γ 2 < a → a < γ 3 → U 0 a ≠ γ 7`.
-/

namespace LogicUnity.CrossRepo.GeminiTrackALimitExact2

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables
open RealizeQiUniversality
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit

section General

universe w
variable {D : EmbeddingAlgebra.{0, w} ℕ} (z : D.A)

/-- Pointwise exactness at coordinate `i` and natural number `n`. -/
def ExactAt (i n : ℕ) : Prop :=
  ¬Care z n i → n ∈ Set.range (step z i)

/-- `n` satisfies exactness at every coordinate `i`. -/
def Good (n : ℕ) : Prop :=
  ∀ i, ExactAt z i n

/-- The `i`-invariance subalgebra: elements fixed between `u_i` and `u_{i+1}`. -/
def Inv (i : ℕ) : Set D.A :=
  { f : D.A | D.app (uWord D z i) f = D.app (uWord D z (i + 1)) f }

/-- `k`-fold left application of `uWord D z i` to `c`. -/
def iterU (i : ℕ) : ℕ → D.A → D.A
  | 0, c => c
  | k + 1, c => D.app (uWord D z i) (iterU i k c)

theorem exactAt_of_lt_kappa_succ {i n : ℕ} (hn : n < kappa D z (i + 1)) : ExactAt z i n := by
  intro hnc
  by_cases h : n < kappa D z i
  · exact ⟨n, fixed z h⟩
  · exact absurd (care_last z (Nat.le_of_not_lt h) hn) hnc

theorem good_step {n : ℕ} (hn : Good z n) (j : ℕ) : Good z (step z j n) := by
  intro i hnc
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hskip : skipAt j i = i := by rw [skipAt, if_pos hij]
    have hnc' : ¬Care z n i := by
      rw [← care_skip z n j i, hskip]
      exact hnc
    obtain ⟨m, hm⟩ := hn i hnc'
    refine ⟨step z (j - 1) m, ?_⟩
    have hij' : i ≤ j - 1 := by omega
    have hsub : j - 1 + 1 = j := by omega
    have hd := diamond z hij' m
    rw [hsub] at hd
    rw [← hd, hm]
  · exact ⟨n, rfl⟩
  · have hskip : skipAt j (i - 1) = i := by
      rw [skipAt, if_neg (by omega)]
      omega
    have hnc' : ¬Care z n (i - 1) := by
      rw [← care_skip z n j (i - 1), hskip]
      exact hnc
    obtain ⟨m, hm⟩ := hn (i - 1) hnc'
    refine ⟨step z j m, ?_⟩
    have hsub : i - 1 + 1 = i := by omega
    have hd := diamond z (by omega : j ≤ i - 1) m
    rw [hsub] at hd
    rw [hd, hm]

theorem good_kappa (k : ℕ) : Good z (kappa D z k) := by
  intro i hnc
  by_cases h : k < i
  · exact ⟨kappa D z k, fixed z ((kappa_strictMono D z) h)⟩
  · by_cases heq : k = i
    · subst heq
      exact absurd (care_last z le_rfl ((kappa_strictMono D z) (Nat.lt_succ_self k))) hnc
    · refine ⟨kappa D z (k - 1), ?_⟩
      rw [base z i (k - 1), skipAt, if_neg (by omega)]
      congr 1
      omega

/-- Every `f ∈ Inv z i` preserves `Care z · i`. -/
theorem care_of_mem_inv {i : ℕ} {f : D.A} (hf : f ∈ Inv z i) (m : ℕ) :
    Care z (D.act f m) i ↔ Care z m i := by
  have h1 : step z i (D.act f m) = D.act (D.app (uWord D z (i + 1)) f) (step z i m) := by
    unfold step
    rw [← D.act_app, hf]
  have h2 : step z (i + 1) (D.act f m) = D.act (D.app (uWord D z (i + 1)) f) (step z (i + 1) m) := by
    unfold step
    rw [← D.act_app]
  unfold Care
  rw [h1, h2]
  exact (D.act_strictMono _).injective.ne_iff

/-- Every `f ∈ Inv z i` preserves `ExactAt z i` when `f = u_i · c` or more generally whenever
a preimage exists; here we state the `Care` transfer and closure laws of `Inv z i`. -/
theorem uWord_mem_inv {i k : ℕ} (hik : i < k) : uWord D z k ∈ Inv z i := by
  change D.app (uWord D z i) (uWord D z k) = D.app (uWord D z (i + 1)) (uWord D z k)
  rw [Products.Abstract.jj z (Nat.le_of_lt hik), Products.Abstract.jj z hik]

theorem uWord_app_mem_inv (i : ℕ) (c : D.A) : D.app (uWord D z i) c ∈ Inv z i := by
  change D.app (uWord D z i) (D.app (uWord D z i) c) =
    D.app (uWord D z (i + 1)) (D.app (uWord D z i) c)
  rw [D.ld, Products.Abstract.jj z le_rfl]

theorem app_mem_inv {i : ℕ} {f g : D.A} (hf : f ∈ Inv z i) (hg : g ∈ Inv z i) :
    D.app f g ∈ Inv z i := by
  change D.app (uWord D z i) (D.app f g) = D.app (uWord D z (i + 1)) (D.app f g)
  rw [D.ld (uWord D z i), D.ld (uWord D z (i + 1)), hf, hg]

theorem iterU_eq_uWord_app_and_mem_inv (i : ℕ) :
    ∀ (k : ℕ) (c : D.A),
      (∀ j, i ≤ j → j < i + k → iterU z i k c ∈ Inv z j) ∧
      (∀ d ≤ k, iterU z i (k + 1) c = D.app (uWord D z (i + d)) (iterU z i k c))
  | 0, c => by
    refine ⟨fun j h1 h2 => by omega, fun d hd => ?_⟩
    have hd0 : d = 0 := by omega
    subst hd0
    rfl
  | k + 1, c => by
    have hprev_all := iterU_eq_uWord_app_and_mem_inv i k c
    have hstep : ∀ d ≤ k + 1,
        iterU z i (k + 2) c = D.app (uWord D z (i + d)) (iterU z i (k + 1) c) := by
      intro d hd
      induction d with
      | zero => rfl
      | succ d ih =>
        have hprev := ih (by omega)
        have hmem : iterU z i (k + 1) c ∈ Inv z (i + d) := by
          rw [hprev_all.2 d (by omega)]
          exact uWord_app_mem_inv z (i + d) (iterU z i k c)
        rw [hprev]
        exact hmem
    refine ⟨fun j hj1 hj2 => ?_, hstep⟩
    have hsub : i + (j - i) = j := by omega
    have heq := hprev_all.2 (j - i) (by omega)
    rw [hsub] at heq
    rw [heq]
    exact uWord_app_mem_inv z j (iterU z i k c)

/-- **`k`-fold `u_i` invariance**: `iterU z i k c` lies in `Inv z j` for every `i ≤ j < i + k`. -/
theorem iterU_mem_inv (i k : ℕ) (c : D.A) {j : ℕ} (h1 : i ≤ j) (h2 : j < i + k) :
    iterU z i k c ∈ Inv z j :=
  (iterU_eq_uWord_app_and_mem_inv z i k c).1 j h1 h2

/-- **`k`-fold `Care` invariance**: applying `iterU z i k c` preserves `Care z · j`
simultaneously across the entire coordinate block `i ≤ j < i + k`. -/
theorem care_iterU_app (i k : ℕ) (c : D.A) (m : ℕ) {j : ℕ} (h1 : i ≤ j) (h2 : j < i + k) :
    Care z (D.act (iterU z i k c) m) j ↔ Care z m j :=
  care_of_mem_inv z (iterU_mem_inv z i k c h1 h2) m

/-- **Cross-coordinate separation lemma**: if `w ∈ Inv z (i + 1)` and `r` separates
`step z (i + 1) m < step z (i + 2) r` with `D.act w r ≤ step z i m` and
`step z (i + 1) m ≤ D.act w m`, then `step z (i + 1) (D.act w m) < step z i (D.act w m)`. -/
theorem step_succ_lt_of_inv {i m r : ℕ} {w : D.A}
    (hinv : w ∈ Inv z (i + 1))
    (h1 : step z (i + 1) m < step z (i + 2) r)
    (h2 : D.act w r ≤ step z i m)
    (h3 : step z (i + 1) m ≤ D.act w m) :
    step z (i + 1) (D.act w m) < step z i (D.act w m) := by
  have lhs : step z (i + 1) (D.act w m) =
      D.act (D.app (uWord D z (i + 2)) w) (step z (i + 1) m) := by
    unfold step
    rw [← D.act_app, hinv]
  have mid : D.act (D.app (uWord D z (i + 2)) w) (step z (i + 1) m) <
      D.act (D.app (uWord D z (i + 2)) w) (step z (i + 2) r) :=
    D.act_strictMono _ h1
  have rhs1 : D.act (D.app (uWord D z (i + 2)) w) (step z (i + 2) r) =
      step z (i + 2) (D.act w r) :=
    D.act_app (uWord D z (i + 2)) w r
  have rhs2 : step z (i + 2) (D.act w r) ≤ step z (i + 2) (step z i m) :=
    (increasing z (i + 2)).monotone h2
  have rhs3 : step z (i + 2) (step z i m) = step z i (step z (i + 1) m) :=
    diamond z (Nat.le_succ i) m
  have rhs4 : step z i (step z (i + 1) m) ≤ step z i (D.act w m) :=
    (increasing z i).monotone h3
  omega

theorem care_of_inv_bound {i m r : ℕ} {w : D.A}
    (hinv : w ∈ Inv z (i + 1))
    (h1 : step z (i + 1) m < step z (i + 2) r)
    (h2 : D.act w r ≤ step z i m)
    (h3 : step z (i + 1) m ≤ D.act w m) :
    Care z (D.act w m) i :=
  Nat.ne_of_gt (step_succ_lt_of_inv z hinv h1 h2 h3)

end General

section ConcreteRoot

open Proofs.III25 AppFiniteCriticalAction RealizeTapePointwise

/-! ### Pure-arithmetic evaluation of `value 256 2 3 = 15` (no `A_8` table needed) -/

private theorem proj_value {N M a b v : ℕ} (hMN : M ≤ N)
    (ha : 0 < a) (haM : a ≤ 2 ^ M) (hb : 0 < b) (hbM : b ≤ 2 ^ M)
    (hv : 0 < v) (hvM : v ≤ 2 ^ M) (heq : value (2 ^ N) a b = v) :
    value (2 ^ M) a b = v := by
  have h2MN : 2 ^ M ∣ 2 ^ N := pow_dvd_pow 2 hMN
  have haN : a ≤ 2 ^ N := le_trans haM (Nat.pow_le_pow_right (by decide) hMN)
  have hbN : b ≤ 2 ^ N := le_trans hbM (Nat.pow_le_pow_right (by decide) hMN)
  have hproj := dyadic_projection (N := 2 ^ N) M h2MN a b ha haN hb hbN
  rw [positiveResidue_identity ha haM, positiveResidue_identity hb hbM, heq,
      positiveResidue_identity hv hvM] at hproj
  exact hproj.symm

private theorem v256_1_1 : value 256 1 1 = 2 :=
  (value_source 256).first (by decide) (by decide)

private theorem v256_1_2 : value 256 1 2 = 12 :=
  proj_value (N := 9) (M := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) RealizeTableNine.generator.2.1

private theorem v256_2_1 : value 256 2 1 = 3 :=
  (value_source 256).first (by decide) (by decide)

private theorem v256_2_2 : value 256 2 2 = 12 := by
  have hnext := (value_source 256).next (a := 1) (b := 1) (by decide) (by decide) (by decide) (by decide)
  rw [v256_1_1, v256_1_2] at hnext
  exact hnext.symm

private theorem v256_15_15 : value 256 15 15 = 240 :=
  proj_value (N := 257) (M := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) RoadStem256.rows.1

private theorem v256_240_15 : value 256 240 15 = 255 :=
  proj_value (N := 257) (M := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) RoadStem256.rows.2.1

private theorem v256_240_14 : value 256 240 14 = 254 := by
  have h255_0 : actN 17 (RoadStem256.W 255) 0 = 8 := RoadStem256.w255 le_rfl 0 (by decide)
  have h255_8 : actN 17 (RoadStem256.W 255) 8 = 16 := RoadStem256.w255 le_rfl 8 (by decide)
  have h255_16 : actN 17 (RoadStem256.W 255) 16 = 17 := by
    have s := actN_strict_active (a := RoadStem256.W 255) (N := 17) (by decide : 8 < 16)
      (by rw [h255_8]; decide)
    rw [h255_8] at s
    exact le_antisymm (sigN_le _ _) s
  have C0 := RoadStem256.ctx0 (N := 17) le_rfl
  have s15 : sigN 17 (RoadStem256.W (240 + 15 * 2 ^ 0)) = 0 :=
    RoadStem256.sig_y (N := 17) (b := 0) (k := 240) (v := 0) (z := 15)
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
  obtain ⟨r14, a14₀, a14₁, a14₂, a14₄⟩ := RoadStem256.down C0 (y := 240 + 14 * 2 ^ 0)
    (y' := 240 + 15 * 2 ^ 0) (by ring) (by decide) (by decide) (by norm_num)
    (by rw [s15]; change actN 17 (RoadStem256.W 255) (actN 17 (RoadStem256.W 255) (actN 17 (RoadStem256.W 255) 0)) = 17; rw [h255_0, h255_8, h255_16])
  rw [s15] at a14₁
  have R13 := RoadStem256.chase C0 (k := 240) (by norm_num) (by norm_num)
    (O1 := 8) (O2 := 17)
    (by rw [← h255_0]; exact a14₁) (by decide)
    (RoadStem256.sat a14₄ (by decide)) (actN_cap 17 _)
  have R : ∀ z, 1 ≤ z → z ≤ 14 →
      Width.cell 17 (240 + z * 2 ^ 0) (2 ^ 0) = 240 + (z + 1) * 2 ^ 0 ∧
        actN 17 (RoadStem256.W (240 + z * 2 ^ 0)) (0 + 4) = 17 := by
    intro z l u
    rcases (show z ≤ 13 ∨ z = 14 by omega) with h | rfl
    · exact R13 z l h
    · exact ⟨r14, a14₄⟩
  have hrun : Width.cell 17 240 14 = 254 :=
    RoadStem256.row C0 (k := 240) (by norm_num) (by decide) (m := 14) (by norm_num) R 14
      (by decide) (by decide)
  exact proj_value (N := 17) (M := 8) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hrun

private theorem v256_255_all : ∀ b, 0 < b → b ≤ 256 → value 256 255 b = 256 := by
  intro b hb hb256
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hbp
    · exact (value_source 256).first (by decide) (by decide)
    · rw [(value_source 256).next (by decide) (by decide) hbp (by omega),
          ih hbp (by omega), (value_source 256).top (by decide) (by decide)]

private theorem v256_period_add {a p : ℕ} (ha : 0 < a) (haN : a < 256)
    (hp : 0 < p) (hpN : p ≤ 256) (hhit : value 256 a p = 256) :
    ∀ k, 0 < k → k + p ≤ 256 → value 256 a (k + p) = value 256 a k := by
  intro k hk hkp
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkp'
    · rw [Nat.one_add, (value_source 256).next ha haN hp (by omega), hhit,
          (value_source 256).top (by omega) (by omega),
          (value_source 256).first ha haN]
    · rw [Nat.succ_add, (value_source 256).next ha haN (by omega) (by omega),
          ih hkp' (by omega), ← (value_source 256).next ha haN hkp' (by omega)]

private theorem v256_14_4 : value 256 14 4 = 256 := by
  have h1 : value 256 14 1 = 15 := (value_source 256).first (by decide) (by decide)
  have h2 : value 256 14 2 = 240 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h1]
    exact v256_15_15
  have h3 : value 256 14 3 = 255 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h2]
    exact v256_240_15
  rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h3]
  exact v256_255_all 15 (by decide) (by decide)

private theorem v256_14_13 : value 256 14 13 = 15 := by
  have hp := v256_period_add (a := 14) (p := 4) (by decide) (by decide) (by decide) (by decide) v256_14_4
  rw [show (13 : ℕ) = 9 + 4 by decide, hp 9 (by decide) (by decide),
      show (9 : ℕ) = 5 + 4 by decide, hp 5 (by decide) (by decide),
      show (5 : ℕ) = 1 + 4 by decide, hp 1 (by decide) (by decide)]
  exact (value_source 256).first (by decide) (by decide)

private theorem v256_14_14 : value 256 14 14 = 240 := by
  have hp := v256_period_add (a := 14) (p := 4) (by decide) (by decide) (by decide) (by decide) v256_14_4
  rw [show (14 : ℕ) = 10 + 4 by decide, hp 10 (by decide) (by decide),
      show (10 : ℕ) = 6 + 4 by decide, hp 6 (by decide) (by decide),
      show (6 : ℕ) = 2 + 4 by decide, hp 2 (by decide) (by decide)]
  rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide),
      (value_source 256).first (by decide) (by decide)]
  exact v256_15_15

private theorem v256_254_2 : value 256 254 2 = 256 := by
  rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide),
      (value_source 256).first (by decide) (by decide)]
  exact v256_255_all 255 (by decide) (by decide)

private theorem v256_254_14 : value 256 254 14 = 256 := by
  have hp := v256_period_add (a := 254) (p := 2) (by decide) (by decide) (by decide) (by decide) v256_254_2
  rw [show (14 : ℕ) = 12 + 2 by decide, hp 12 (by decide) (by decide),
      show (12 : ℕ) = 10 + 2 by decide, hp 10 (by decide) (by decide),
      show (10 : ℕ) = 8 + 2 by decide, hp 8 (by decide) (by decide),
      show (8 : ℕ) = 6 + 2 by decide, hp 6 (by decide) (by decide),
      show (6 : ℕ) = 4 + 2 by decide, hp 4 (by decide) (by decide),
      show (4 : ℕ) = 2 + 2 by decide, hp 2 (by decide) (by decide)]
  exact v256_254_2

private theorem v256_13_4 : value 256 13 4 = 256 := by
  have h1 : value 256 13 1 = 14 := (value_source 256).first (by decide) (by decide)
  have h2 : value 256 13 2 = 240 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h1]
    exact v256_14_14
  have h3 : value 256 13 3 = 254 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h2]
    exact v256_240_14
  rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h3]
  exact v256_254_14

private theorem v256_13_13 : value 256 13 13 = 14 := by
  have hp := v256_period_add (a := 13) (p := 4) (by decide) (by decide) (by decide) (by decide) v256_13_4
  rw [show (13 : ℕ) = 9 + 4 by decide, hp 9 (by decide) (by decide),
      show (9 : ℕ) = 5 + 4 by decide, hp 5 (by decide) (by decide),
      show (5 : ℕ) = 1 + 4 by decide, hp 1 (by decide) (by decide)]
  exact (value_source 256).first (by decide) (by decide)

private theorem v256_2_3 : value 256 2 3 = 15 := by
  have h12_1 : value 256 12 1 = 13 := (value_source 256).first (by decide) (by decide)
  have h12_2 : value 256 12 2 = 14 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h12_1]
    exact v256_13_13
  have h12_3 : value 256 12 3 = 15 := by
    rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), h12_2]
    exact v256_14_13
  rw [(value_source 256).next (by decide) (by decide) (by decide) (by decide), v256_2_2]
  exact h12_3

private theorem sigN_eq_min (H : Leveled) (N : ℕ) (a : LTerm) :
    sigN N a = min N (sig H a) := by
  apply le_antisymm
  · exact le_min (sigN_le N a)
      ((sig_zero H a (sigN N a)).mp ((sigN_zero a (sigN_le N a)).mpr le_rfl))
  · exact (sigN_zero a (min_le_left N (sig H a))).mp
      ((sig_zero H a (min N (sig H a))).mpr (min_le_right N (sig H a)))

private theorem actN_eq_min (H : Leveled) (N : ℕ) (a : LTerm) (k : ℕ) :
    actN N a k = min N (action H a k) :=
  sigN_eq_min H N (.dot a (dyadic k))

private theorem sig_eq_of_eval_table (H : Leveled) (N : ℕ) (a : LTerm) (m v : ℕ)
    (hm : m + 1 ≤ N) (hv : evalL N a = v) (hdvd : 2 ^ m ∣ v) (hndvd : ¬ 2 ^ (m + 1) ∣ v) :
    sig H a = m := by
  have lo : m ≤ sig H a := (sig_zero H a m).mp ((eval_dvd a (by omega)).mp (hv ▸ hdvd))
  have hi : ¬ m + 1 ≤ sig H a := fun h =>
    hndvd (hv ▸ (eval_dvd a hm).mpr ((sig_zero H a (m + 1)).mpr h))
  omega

private theorem eval_dot_dyadic (N : ℕ) (a : LTerm) (k : ℕ) (hk : k ≤ N) :
    evalL N (.dot a (dyadic k)) = value (2 ^ N) (evalL N a) (2 ^ k) := by
  change value (2 ^ N) (evalL N a) (evalL N (dyadic k)) = _
  rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) hk)]

private theorem eval9_u0 : evalL 9 (uL 0) = 1 := rfl
private theorem eval9_u1 : evalL 9 (uL 1) = 2 := RealizeTableNine.generator.1
private theorem eval9_u2 : evalL 9 (uL 2) = 12 := by
  change value 512 1 (evalL 9 (uL 1)) = 12
  rw [eval9_u1]
  exact RealizeTableNine.generator.2.1

private theorem eval8_u1 : evalL 8 (uL 1) = 2 := v256_1_1

private theorem eval8_w7 : evalL 8 (.dot (uL 1) (.dot (uL 1) .gen)) = 15 := by
  change value 256 (evalL 8 (uL 1)) (value 256 (evalL 8 (uL 1)) 1) = 15
  rw [eval8_u1, v256_2_1]
  exact v256_2_3

variable (H : Leveled)

theorem step_root_0_0 : step (D := initial H) (root H) 0 0 = 1 := by
  have h := actN_eq_min H 9 .gen 0
  rw [(generator_small (N := 9) le_rfl).2.1] at h
  rw [read_critical]
  change action H .gen 0 = 1
  omega

theorem step_root_0_1 : step (D := initial H) (root H) 0 1 = 2 := by
  have h := actN_eq_min H 9 .gen 1
  rw [(generator_small (N := 9) le_rfl).2.2.1] at h
  rw [read_critical]
  change action H .gen 1 = 2
  omega

theorem step_root_0_2 : step (D := initial H) (root H) 0 2 = 4 := by
  have h := actN_eq_min H 9 .gen 2
  rw [(generator_small (N := 9) le_rfl).2.2.2.1] at h
  rw [read_critical]
  change action H .gen 2 = 4
  omega

/-- **Exact value `step 0 3 = 8`** (Lean-checked via `generator_small`, no `rows256` needed). -/
theorem step_root_0_3 : step (D := initial H) (root H) 0 3 = 8 := by
  have h := actN_eq_min H 9 .gen 3
  rw [(generator_small (N := 9) le_rfl).2.2.2.2] at h
  rw [read_critical]
  change action H .gen 3 = 8
  omega

theorem step_root_1_3 : step (D := initial H) (root H) 1 3 = 6 := by
  rw [read_critical]
  exact sig_eq_of_eval_table H 9 (.dot (uL 1) (dyadic 3)) 6 448 (by decide)
    (by rw [eval_dot_dyadic 9 _ 3 (by decide), eval9_u1]; exact RealizeTableNine.intermediate.2.2)
    (by decide) (by decide)

theorem step_root_2_3 : step (D := initial H) (root H) 2 3 = 5 := by
  rw [read_critical]
  exact sig_eq_of_eval_table H 9 (.dot (uL 2) (dyadic 3)) 5 480 (by decide)
    (by rw [eval_dot_dyadic 9 _ 3 (by decide), eval9_u2]; exact RealizeTableNine.next_intermediate.2)
    (by decide) (by decide)

theorem kappa_root_0 : kappa (initial H) (root H) 0 = 0 := by
  by_contra h
  have hfix : step (D := initial H) (root H) 0 0 = 0 := fixed (root H) (Nat.pos_of_ne_zero h)
  rw [step_root_0_0 H] at hfix
  omega

theorem kappa_root_1 : kappa (initial H) (root H) 1 = 1 := by
  have hb := base (D := initial H) (root H) 0 0
  rw [kappa_root_0 H, step_root_0_0 H, skipAt, if_neg (by decide)] at hb
  exact hb.symm

theorem kappa_root_2 : kappa (initial H) (root H) 2 = 2 := by
  have hb := base (D := initial H) (root H) 0 1
  rw [kappa_root_1 H, step_root_0_1 H, skipAt, if_neg (by decide)] at hb
  exact hb.symm

theorem kappa_root_3 : kappa (initial H) (root H) 3 = 4 := by
  have hb := base (D := initial H) (root H) 0 2
  rw [kappa_root_2 H, step_root_0_2 H, skipAt, if_neg (by decide)] at hb
  exact hb.symm

/-- **Sharp lower bound `256 ≤ κ_4`** from `Leveled` alone (via `RoadMixedMinima.triple_256`). -/
theorem kappa_root_4_ge_256 : 256 ≤ kappa (initial H) (root H) 4 := by
  have hk2 : sig H (uL 2) = 2 :=
    sig_eq_of_eval_table H 9 (uL 2) 2 12 (by decide) eval9_u2 (by decide) (by decide)
  have hk3 : action H (uL 2) 2 = 4 := by
    have hb := base (D := initial H) (root H) 2 2
    rw [read_critical, kappa_root_2 H, skipAt, if_neg (by decide)] at hb
    rw [show (2 : ℕ) + 1 = 3 by decide, kappa_root_3 H] at hb
    exact hb
  have hk4 : action H (uL 2) 4 = kappa (initial H) (root H) 4 := by
    have hb := base (D := initial H) (root H) 2 3
    rw [read_critical, kappa_root_3 H, skipAt, if_neg (by decide)] at hb
    exact hb
  have h4lt : 4 < kappa (initial H) (root H) 4 := by
    simpa [kappa_root_3 H] using kappa_strictMono (initial H) (root H) (show 3 < 4 by decide)
  let N := kappa (initial H) (root H) 4 + 1
  have htrip : Triple 2 4 (kappa (initial H) (root H) 4) := by
    refine (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨uL 2, ?_, ?_, ?_⟩
    · rw [sigN_eq_min H N (uL 2), hk2]; omega
    · rw [actN_eq_min H N (uL 2) 2, hk3]; omega
    · rw [actN_eq_min H N (uL 2) 4, hk4]; omega
  exact RoadMixedMinima.triple_256 htrip

theorem care_root_3_0 : Care (D := initial H) (root H) 3 0 := by
  unfold Care
  rw [step_root_0_3 H, step_root_1_3 H]
  decide

theorem care_root_3_1 : Care (D := initial H) (root H) 3 1 := by
  unfold Care
  rw [step_root_1_3 H, step_root_2_3 H]
  decide

theorem care_root_3_2 : Care (D := initial H) (root H) 3 2 :=
  care_last (D := initial H) (root H) (by rw [kappa_root_2 H]; decide) (by rw [kappa_root_3 H]; decide)

theorem good_root_3 : Good (D := initial H) (root H) 3 := by
  intro i
  match i with
  | 0 => intro hnc; exact absurd (care_root_3_0 H) hnc
  | 1 => intro hnc; exact absurd (care_root_3_1 H) hnc
  | i + 2 =>
    apply exactAt_of_lt_kappa_succ (D := initial H) (root H)
    have hle : kappa (initial H) (root H) 3 ≤ kappa (initial H) (root H) (i + 2 + 1) :=
      (kappa_strictMono (initial H) (root H)).monotone (by omega)
    rw [kappa_root_3 H] at hle
    omega

theorem good_root_0 : Good (D := initial H) (root H) 0 := by
  rw [← kappa_root_0 H]; exact good_kappa (D := initial H) (root H) 0

theorem good_root_1 : Good (D := initial H) (root H) 1 := by
  rw [← kappa_root_1 H]; exact good_kappa (D := initial H) (root H) 1

theorem good_root_2 : Good (D := initial H) (root H) 2 := by
  rw [← kappa_root_2 H]; exact good_kappa (D := initial H) (root H) 2

theorem good_root_4 : Good (D := initial H) (root H) 4 := by
  rw [← kappa_root_3 H]; exact good_kappa (D := initial H) (root H) 3

theorem good_root_5 : Good (D := initial H) (root H) 5 := by
  rw [← step_root_2_3 H]; exact good_step (D := initial H) (root H) (good_root_3 H) 2

theorem good_root_6 : Good (D := initial H) (root H) 6 := by
  rw [← step_root_1_3 H]; exact good_step (D := initial H) (root H) (good_root_3 H) 1

/-- **`Good (root H) 8`** (Lean-checked via `step_root_0_3 = 8`). -/
theorem good_root_8 : Good (D := initial H) (root H) 8 := by
  rw [← step_root_0_3 H]; exact good_step (D := initial H) (root H) (good_root_3 H) 0

private theorem initial_term_act (a : LTerm) (k : ℕ) :
    (initial H).act (term (initial H) (root H) a) k = action H a k := by
  have h1 : term (initial H) (root H) a =
      RealizeLaverLists.single (canonicalAlgebra H) (Quotient.mk termSetoid a) := by
    rw [← eval_pure (C := ops H) (j := root H) a]
    exact gen_term H a
  rw [h1]
  rfl

/-- **Exact witness for `7`**: `(u_1 · (u_1 · root H))(3) = 7` (Lean-checked via pure arithmetic
on `A_8` + `RoadStem256.jump_slide`, no `rows256` table needed). -/
theorem act_iterU1_2_3 :
    (initial H).act (iterU (root H) 1 2 (root H)) 3 = 7 := by
  have hu : uWord (initial H) (root H) 1 = term (initial H) (root H) (uL 1) :=
    (u_eval (initial H) (root H) 1).symm
  have hroot : root H = term (initial H) (root H) .gen := rfl
  change (initial H).act
    ((initial H).app (uWord (initial H) (root H) 1)
      ((initial H).app (uWord (initial H) (root H) 1) (root H))) 3 = 7
  rw [hu, hroot]
  change (initial H).act (term (initial H) (root H) (.dot (uL 1) (.dot (uL 1) .gen))) 3 = 7
  rw [initial_term_act H]
  have heq8 : evalL 8 (.dot (uL 1) (.dot (uL 1) .gen)) = evalL 8 (RoadStem256.W 15) := by
    rw [eval8_w7]
    exact (numeral_at (N := 8) (x := 15) (by decide) (by decide)).symm
  have hact8 : actN 8 (.dot (uL 1) (.dot (uL 1) .gen)) 3 = actN 8 (RoadStem256.W 15) 3 :=
    congrFun (RoadStem256.act_congr heq8) 3
  have hw15_9 : actN 9 (RoadStem256.W 15) 3 = 7 :=
    RoadStem256.jump_slide (N := 9) 2 (by decide) (by decide : 3 ≤ 2 ^ 2)
  have hw15_8 : actN 8 (RoadStem256.W 15) 3 = 7 := by
    rw [actN_project (M := 8) (N := 9) (by decide), hw15_9]; decide
  have hmin := actN_eq_min H 8 (.dot (uL 1) (.dot (uL 1) .gen)) 3
  rw [hact8, hw15_8] at hmin
  omega

/-- `7` cares about coordinate `1` (via `iterU` invariance with `i = 1, k = 2, j = 1`). -/
theorem care_root_7_1 : Care (D := initial H) (root H) 7 1 := by
  rw [← act_iterU1_2_3 H, care_iterU_app (root H) 1 2 (root H) 3 (by decide) (by decide)]
  exact care_root_3_1 H

/-- `7` cares about coordinate `2` (eliminates `(2, 7)` via `iterU` invariance with `i = 1, k = 2, j = 2`). -/
theorem care_root_7_2 : Care (D := initial H) (root H) 7 2 := by
  rw [← act_iterU1_2_3 H, care_iterU_app (root H) 1 2 (root H) 3 (by decide) (by decide)]
  exact care_root_3_2 H

/-- `7` cares about coordinate `3` (since `κ_3 = 4 ≤ 7 < 256 ≤ κ_4`). -/
theorem care_root_7_3 : Care (D := initial H) (root H) 7 3 :=
  care_last (D := initial H) (root H)
    (by rw [kappa_root_3 H]; decide)
    (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

/-- `ExactAt (root H) i 7` holds for every `i ≠ 0`; `(0, 7)` is the unique open coordinate at `n = 7`. -/
theorem exactAt_root_7_of_ne_zero {i : ℕ} (hi : i ≠ 0) :
    ExactAt (D := initial H) (root H) i 7 := by
  match i with
  | 0 => exact absurd rfl hi
  | 1 => intro hnc; exact absurd (care_root_7_1 H) hnc
  | 2 => intro hnc; exact absurd (care_root_7_2 H) hnc
  | 3 => intro hnc; exact absurd (care_root_7_3 H) hnc
  | i + 4 =>
    apply exactAt_of_lt_kappa_succ (D := initial H) (root H)
    have h4 : kappa (initial H) (root H) 4 ≤ kappa (initial H) (root H) (i + 4 + 1) :=
      (kappa_strictMono (initial H) (root H)).monotone (by omega)
    have h256 := kappa_root_4_ge_256 H
    omega

/-- **Finite-table barrier (κ₄ level)**: no `(i, n)` with `step i n < κ₄` can fail `ExactAt`. -/
theorem exactAt_root_of_step_lt_kappa_4 {i n : ℕ}
    (hlt : step (D := initial H) (root H) i n < kappa (initial H) (root H) 4) :
    ExactAt (D := initial H) (root H) i n := by
  by_cases hn4 : n < 4
  · interval_cases n
    · exact good_root_0 H i
    · exact good_root_1 H i
    · exact good_root_2 H i
    · exact good_root_3 H i
  · have hge4 : kappa (initial H) (root H) 3 ≤ n := by
      rw [kappa_root_3 H]; omega
    by_cases hi : i ≤ 3
    · exfalso
      have h1 : step (D := initial H) (root H) i (kappa (initial H) (root H) 3) ≤
          step (D := initial H) (root H) i n :=
        (increasing (D := initial H) (root H) i).monotone hge4
      rw [base (D := initial H) (root H) i 3, skipAt, if_neg (by omega),
          show (3 : ℕ) + 1 = 4 by decide] at h1
      omega
    · apply exactAt_of_lt_kappa_succ (D := initial H) (root H)
      have hns : n ≤ step (D := initial H) (root H) i n :=
        (increasing (D := initial H) (root H) i).id_le n
      have hk : kappa (initial H) (root H) 4 ≤ kappa (initial H) (root H) (i + 1) :=
        (kappa_strictMono (initial H) (root H)).monotone (by omega)
      omega

/-- **Finite-table barrier (explicit 256 bound)**: no `(i, n)` with `step i n < 256` can fail `ExactAt`. -/
theorem exactAt_root_of_step_lt_256 {i n : ℕ}
    (hlt : step (D := initial H) (root H) i n < 256) :
    ExactAt (D := initial H) (root H) i n :=
  exactAt_root_of_step_lt_kappa_4 H (lt_of_lt_of_le hlt (kappa_root_4_ge_256 H))

/-- **Upgraded counterexample lower bound**: any failure `¬ExactAt (root H) i n` satisfies
`256 ≤ step i n`, `κ₄ ≤ step i n`, `7 ≤ n`, `n ≠ 8`, and `n = 7 → i = 0`. -/
theorem counterexample_lower_bound {i n : ℕ}
    (hfail : ¬ExactAt (D := initial H) (root H) i n) :
    256 ≤ step (D := initial H) (root H) i n ∧
    kappa (initial H) (root H) 4 ≤ step (D := initial H) (root H) i n ∧
    7 ≤ n ∧
    n ≠ 8 ∧
    (n = 7 → i = 0) := by
  have hk4 : kappa (initial H) (root H) 4 ≤ step (D := initial H) (root H) i n := by
    by_contra hlt
    exact hfail (exactAt_root_of_step_lt_kappa_4 H (Nat.lt_of_not_ge hlt))
  have h256 : 256 ≤ step (D := initial H) (root H) i n :=
    le_trans (kappa_root_4_ge_256 H) hk4
  have hn7 : 7 ≤ n := by
    by_contra hlt
    have hlt7 : n < 7 := Nat.lt_of_not_ge hlt
    interval_cases n
    · exact hfail (good_root_0 H i)
    · exact hfail (good_root_1 H i)
    · exact hfail (good_root_2 H i)
    · exact hfail (good_root_3 H i)
    · exact hfail (good_root_4 H i)
    · exact hfail (good_root_5 H i)
    · exact hfail (good_root_6 H i)
  have hne8 : n ≠ 8 := by
    rintro rfl
    exact hfail (good_root_8 H i)
  have hi7 : n = 7 → i = 0 := by
    rintro rfl
    by_contra hi0
    exact hfail (exactAt_root_7_of_ne_zero H hi0)
  exact ⟨h256, hk4, hn7, hne8, hi7⟩

end ConcreteRoot

section I3Pointwise

open Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A) (L : Leveled)

/-- **Pointwise $I3$ characterization of `Care`**: `Care (root L) n i` holds iff
`γ n` is NOT in the range of `U i`. -/
theorem care_root_iff_not_mem_range_U (n i : ℕ) :
    Care (D := initial L) (root L) n i ↔
      RealizeAbstractTables.gamma (universeAlgebra ho) z n ∉
        Set.range ((universeAlgebra ho).act (uWord (universeAlgebra ho) z i)) := by
  constructor
  · intro hc ⟨a, ha⟩
    have hsupp : i ∈ supp (anchor (D := initial L) (root L) n) :=
      (anchor_support (D := initial L) (root L) n i).mpr hc
    have hw := (weight_active z L (anchor (D := initial L) (root L) n) i).mpr hsupp
    rw [← decode_weight, decode_anchor, ← ha, demand_hole] at hw
    exact hw rfl
  · intro hnot
    by_contra hnc
    have hnsupp : i ∉ supp (anchor (D := initial L) (root L) n) := fun hs =>
      ((anchor_support (D := initial L) (root L) n i).mp hs) hnc
    have hg : ∀ c ∈ supp (anchor (D := initial L) (root L) n), c ∈ Set.range (skipEmb i) := by
      intro c hc
      rcases lt_trichotomy c i with hlt | rfl | hgt
      · exact ⟨c, show skipAt i c = c from if_pos hlt⟩
      · exact (hnsupp hc).elim
      · refine ⟨c - 1, show skipAt i (c - 1) = c from ?_⟩
        rw [skipAt, if_neg (by omega)]
        omega
    obtain ⟨v, hv⟩ := supp_cond (skipEmb i) (anchor (D := initial L) (root L) n) hg
    have hd :
        RealizeAbstractTables.gamma (universeAlgebra ho) z n =
          (universeAlgebra ho).act (uWord (universeAlgebra ho) z i) (decode z L v) := by
      rw [← decode_anchor z L n, ← hv, decode_skip]
    exact hnot ⟨decode z L v, hd.symm⟩

private theorem U_gamma_eq_gamma_step (i m : ℕ) :
    (universeAlgebra ho).act (uWord (universeAlgebra ho) z i)
      (RealizeAbstractTables.gamma (universeAlgebra ho) z m) =
    RealizeAbstractTables.gamma (universeAlgebra ho) z (step (D := initial L) (root L) i m) := by
  have h1 :
      decode z L (relabel (D := initial L) (root L) (skipEmb i) (anchor (D := initial L) (root L) m)) =
      (universeAlgebra ho).act (uWord (universeAlgebra ho) z i)
        (decode z L (anchor (D := initial L) (root L) m)) :=
    decode_skip z L (anchor (D := initial L) (root L) m) i
  rw [decode_anchor] at h1
  rw [← h1, anchor_step, decode_anchor]

/-- **Pointwise $I3$ characterization of `ExactAt`**: `ExactAt (root L) i n` holds iff
every `U i`-preimage of `γ n` in `Set.Iio o` is itself a critical point `γ m`. -/
theorem exactAt_root_iff_preimage_in_gamma (i n : ℕ) :
    ExactAt (D := initial L) (root L) i n ↔
      ∀ a : Set.Iio o,
        (universeAlgebra ho).act (uWord (universeAlgebra ho) z i) a =
          RealizeAbstractTables.gamma (universeAlgebra ho) z n →
        a ∈ Set.range (RealizeAbstractTables.gamma (universeAlgebra ho) z) := by
  constructor
  · intro hex a ha
    have hnc : ¬Care (D := initial L) (root L) n i := by
      rw [care_root_iff_not_mem_range_U z L n i]
      exact fun hnot => hnot ⟨a, ha⟩
    obtain ⟨m, hm⟩ := hex hnc
    refine ⟨m, ?_⟩
    apply ((universeAlgebra ho).act_strictMono (uWord (universeAlgebra ho) z i)).injective
    rw [U_gamma_eq_gamma_step z L i m, hm, ha]
  · intro hpre hnc
    have hmem :
        RealizeAbstractTables.gamma (universeAlgebra ho) z n ∈
          Set.range ((universeAlgebra ho).act (uWord (universeAlgebra ho) z i)) := by
      by_contra hnot
      exact hnc ((care_root_iff_not_mem_range_U z L n i).mpr hnot)
    obtain ⟨a, ha⟩ := hmem
    obtain ⟨m, rfl⟩ := hpre a ha
    refine ⟨m, ?_⟩
    apply (RealizeAbstractTables.strict (universeAlgebra ho) z).injective
    exact (U_gamma_eq_gamma_step z L i m).symm.trans ha

/-- **Exact $I3$ characterization of the unique smallest open pair `(0, 7)`**:
`ExactAt (root L) 0 7` holds iff `Care (root L) 7 0`, iff `γ 7 ∉ Set.range (U 0)`,
iff no ordinal `a` strictly between `γ 2` and `γ 3` satisfies `U 0 a = γ 7`. -/
theorem exactAt_root_0_7_iff :
    ExactAt (D := initial L) (root L) 0 7 ↔
      ∀ a : Set.Iio o,
        RealizeAbstractTables.gamma (universeAlgebra ho) z 2 < a →
        a < RealizeAbstractTables.gamma (universeAlgebra ho) z 3 →
        (universeAlgebra ho).act (uWord (universeAlgebra ho) z 0) a ≠
          RealizeAbstractTables.gamma (universeAlgebra ho) z 7 := by
  rw [exactAt_root_iff_preimage_in_gamma z L 0 7]
  have hU2 :
      (universeAlgebra ho).act (uWord (universeAlgebra ho) z 0)
        (RealizeAbstractTables.gamma (universeAlgebra ho) z 2) =
      RealizeAbstractTables.gamma (universeAlgebra ho) z 4 := by
    rw [U_gamma_eq_gamma_step z L 0 2, step_root_0_2 L]
  have hU3 :
      (universeAlgebra ho).act (uWord (universeAlgebra ho) z 0)
        (RealizeAbstractTables.gamma (universeAlgebra ho) z 3) =
      RealizeAbstractTables.gamma (universeAlgebra ho) z 8 := by
    rw [U_gamma_eq_gamma_step z L 0 3, step_root_0_3 L]
  have hγ_strict := RealizeAbstractTables.strict (universeAlgebra ho) z
  have hU_strict := (universeAlgebra ho).act_strictMono (uWord (universeAlgebra ho) z 0)
  constructor
  · intro hpre a ha2 ha3 heq
    obtain ⟨m, rfl⟩ := hpre a heq
    have hm2 : 2 < m := hγ_strict.lt_iff_lt.mp ha2
    have hm3 : m < 3 := hγ_strict.lt_iff_lt.mp ha3
    omega
  · intro hno a heq
    exfalso
    have h47 :
        RealizeAbstractTables.gamma (universeAlgebra ho) z 4 <
          RealizeAbstractTables.gamma (universeAlgebra ho) z 7 := hγ_strict (by decide)
    have h78 :
        RealizeAbstractTables.gamma (universeAlgebra ho) z 7 <
          RealizeAbstractTables.gamma (universeAlgebra ho) z 8 := hγ_strict (by decide)
    have ha2 : RealizeAbstractTables.gamma (universeAlgebra ho) z 2 < a :=
      hU_strict.lt_iff_lt.mp (by rw [hU2, heq]; exact h47)
    have ha3 : a < RealizeAbstractTables.gamma (universeAlgebra ho) z 3 :=
      hU_strict.lt_iff_lt.mp (by rw [hU3, heq]; exact h78)
    exact hno a ha2 ha3 heq

end I3Pointwise

end LogicUnity.CrossRepo.GeminiTrackALimitExact2

#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.care_of_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.uWord_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.uWord_app_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.app_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.iterU_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.care_iterU_app
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.step_succ_lt_of_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.care_of_inv_bound
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.step_root_0_3
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.kappa_root_4_ge_256
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.good_root_8
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.act_iterU1_2_3
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.care_root_7_1
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.care_root_7_2
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.care_root_7_3
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.exactAt_root_7_of_ne_zero
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.exactAt_root_of_step_lt_256
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.counterexample_lower_bound
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.care_root_iff_not_mem_range_U
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.exactAt_root_iff_preimage_in_gamma
#print axioms LogicUnity.CrossRepo.GeminiTrackALimitExact2.exactAt_root_0_7_iff
