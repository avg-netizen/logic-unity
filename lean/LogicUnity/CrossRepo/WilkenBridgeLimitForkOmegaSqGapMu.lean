import LogicUnity.CrossRepo.WilkenBridgeNestedForkGapMu
import LogicUnity.CrossRepo.WilkenBridgePhiTwoOmegaExactWalls
import LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
import LogicUnity.CrossRepo.RnVeblenOmega
import R1Calculator

/-!
# WILKEN-BRIDGE: Limit-Indexed Nested Forks, Unconditional `GapMuBound R n (φ(n + 1, ω^2))`,
and Unconditional Resolution of `ε_(φ(2, ω) + ω)`

Advances `ROADMAP.md` Queue #2 (`WILKEN-BRIDGE`) unconditionally in pure `R₂`
(`hR : presents (· ≤ 2) false R`), using only `[propext, Classical.choice, Quot.sound]`.

## Main Results

1. **Limit-indexed nested `(n + 1)`-fork `Σ₁` term engine (`Section 1`):**
   - `NestedLimitForkBase rows n m c e` (`k = 0`, representing `φ(n + 1, ω * m)`):
     - `m = 0`: `ForkPos rows n c e`.
     - `m = 1`: `∃ b < e, ForkPos rows n c b ∧ rows 1 c e`.
     - `m + 2`: `∃ b < e, ForkPos rows n c b ∧ rows 1 c e ∧ ∃ c' b', c < c' ∧ NestedLimitForkBase rows n (m + 1) c' b' ∧ b' < b`.
   - `NestedLimitFork rows n m k c e` (representing `φ(n + 1, ω * m + k)`):
     - `k = 0`: `NestedLimitForkBase rows n m c e`.
     - `k + 1`: `ForkPos rows n c e ∧ ∃ c' b', c < c' ∧ NestedLimitFork rows n m k c' b' ∧ b' < e`.
   - `nestedLimitFork_bootstrap`: **reflection bootstrapping** at limit indices —
     `NestedLimitFork rows n (m + 1) 0 c e → ∃ b < e, ∀ k : ℕ, NestedLimitFork rows n m (k + 1) c b`.
   - `ETm2`, `valE2`, `CovE2`, `PatPosE2`, `domE2`, `rankE2`, `veblen_le_source_E2`.

2. **Shift invariance & existence at every `φ(n + 1, ω * m + k)` (`Section 2`):**
   - `nestedLimitForkBase_shift`, `nestedLimitFork_shift`.
   - `exists_nestedLimitFork_at_veblen_omega_mul_add`: for every `n, m, k : ℕ`, at
     `p = φ(n + 1, ω * m + k)`, there exist `0 < c₀ < e₀ ≤ lhVal p` satisfying
     `NestedLimitFork R n m k c₀ e₀`.

3. **Unconditional `GapMuBound R n (φ(n + 1, ω^2))` for every `n ≥ 1` (`Section 3`):**
   - `native_mu_lt_power_between_omega_mul_add_succ`: for every `n ≥ 1`, `m, k : ℕ`, and epsilon `a`
     with `φ(n + 1, ω * m + k) < a < φ(n + 1, ω * m + k + 1)`, `muVal R a < ω ^ (n + 1)`.
   - `gapMuBound_at_veblen_omega_sq`: `GapMuBound R n (φ(n + 1, ω^2))` holds unconditionally in
     pure `R₂` for every `n ≥ 1`.

4. **Unconditional resolution of `ε_(φ(2, ω) + ω)` and full 5-way agreement through `φ(n + 1, ω^2)` (`Section 4`):**
   - `phi_two_omega_plus_omega_unconditional`: unconditionally resolves the `A-R2189` frontier
     `e = ε_(φ(2, ω) + ω)`: `muVal R e = ω`, `lhVal e = e * (ω + 1) + 1`, `ExactWall e`, and `Agreement R e`.
   - `finite_band_omega_mul_add_full_agreement`: full 5-way agreement and exact native wall at every
     `φ(n + 1, ω * m + k)` (`n ≥ 1, m, k : ℕ`).
   - `finite_band_omega_sq_full_agreement`: full 5-way agreement and exact `+ 2` native wall
     `lhVal (φ(n + 1, ω^2)) = φ(n + 1, ω^2) * ω^(n + 1) + φ(n + 1, ω^2) * (n + 1) + 2` at every `φ(n + 1, ω^2)` (`n ≥ 1`).
   - `below_phi_two_omega_sq_nonfixed_mu_eq_omega`: exact `κ`/`μ`/`ν` agreement (`muVal R a = ω`)
     across every non-`φ(2, ·)` epsilon `< φ(2, ω^2)`.

5. **`R1Calculator` `< ε₀` kernel checks (`by decide`, `Section 5`) and `#print axioms`.**
-/

namespace LogicUnity.CrossRepo.WilkenBridgeLimitForkOmegaSqGapMu

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RnSerialCalibration (rows2_rows1)
open DotWilkenHeight
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open RnVeblenOmega (ForkPos ForkPos.lt ForkPos.rowTwo ForkPos.ex rowOne_refl
  opow_veblen_of_pos isSuccLimit_veblen_of_pos succ_lt_veblen_of_pos
  iterate_veblen_lt veblen_succ_split veblen_add_one_zero_eq_iSup)
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge
  all_eps_below_gamma0_repaired_global_wall)
open WilkenBridgeFiniteVeblenNativeWalls (GapMuBound veblen_lt_forkBase_succ
  finite_band_native_wall_lower finite_band_native_wall_exact_of_gapMu
  finite_band_full_agreement_of_gapMu finite_band_succ_full_agreement_of_gapMu)
open WilkenBridgeNestedForkGapMu (Ex.and forkPos_at_exact_power_block_explicit forkPos_shift)
open WilkenBridgePhiTwoOmegaExactWalls (phi2Omega phi_two_omega_plus_omega_four_way_equivalence)
open WilkenLocation (ExactWall Agreement)

noncomputable section
set_option maxHeartbeats 4000000

/-! ### Section 1: Limit-Indexed Nested-Fork `Σ₁` Term Engine -/

section LimitNestedForkEngine

variable {rows : Rows}

/-- Limit-level base predicate `NestedLimitForkBase rows n m c e`, witnessing value `φ(n + 1, ω * m)`. -/
def NestedLimitForkBase (rows : Rows) (n : ℕ) : ℕ → Ord → Ord → Prop
  | 0 => ForkPos rows n
  | 1 => fun c e => ∃ b < e, ForkPos rows n c b ∧ rows 1 c e
  | m + 2 => fun c e =>
      ∃ b < e, ForkPos rows n c b ∧ rows 1 c e ∧
        ∃ c' b', c < c' ∧ NestedLimitForkBase rows n (m + 1) c' b' ∧ b' < b

/-- Full limit-indexed nested `(n + 1)`-fork predicate `NestedLimitFork rows n m k c e`,
witnessing value `φ(n + 1, ω * m + k)`. -/
def NestedLimitFork (rows : Rows) (n : ℕ) (m : ℕ) : ℕ → Ord → Ord → Prop
  | 0 => NestedLimitForkBase rows n m
  | k + 1 => fun c b =>
      ForkPos rows n c b ∧ ∃ c' b', c < c' ∧ NestedLimitFork rows n m k c' b' ∧ b' < b

theorem NestedLimitForkBase.lt {n : ℕ} :
    ∀ {m : ℕ} {c e : Ord}, NestedLimitForkBase rows n m c e → c < e
  | 0, _, _, h => ForkPos.lt h
  | 1, _, _, ⟨_, hbe, hf, _⟩ => (ForkPos.lt hf).trans hbe
  | _ + 2, _, _, ⟨_, hbe, hf, _, _⟩ => (ForkPos.lt hf).trans hbe

theorem NestedLimitFork.lt {n m : ℕ} :
    ∀ {k : ℕ} {c e : Ord}, NestedLimitFork rows n m k c e → c < e
  | 0, _, _, h => NestedLimitForkBase.lt h
  | _ + 1, _, _, h => ForkPos.lt h.1

theorem NestedLimitForkBase.ex (n : ℕ) : ∀ m : ℕ, Ex rows (NestedLimitForkBase rows n m)
  | 0 => ForkPos.ex n
  | 1 => by
    have hcomb : Ex rows (fun c e => (∃ b, ForkPos rows n c b ∧ b < e) ∧ rows 1 c e) :=
      ((ForkPos.ex n).comp Ex.lt (fun _ _ h => h.le)).guard (by decide)
    obtain ⟨p, q, hqs, hq⟩ := hcomb
    refine ⟨p, q, hqs, fun c e => ?_⟩
    rw [← hq c e]
    constructor
    · rintro ⟨b, hbe, hf, h1⟩; exact ⟨⟨b, hf, hbe⟩, h1⟩
    · rintro ⟨⟨b, hf, hbe⟩, h1⟩; exact ⟨b, hbe, hf, h1⟩
  | m + 2 => by
    have hinner : Ex rows (fun c b =>
        ∃ b', (∃ c', c < c' ∧ NestedLimitForkBase rows n (m + 1) c' b') ∧ b' < b) :=
      (Ex.lt.comp (NestedLimitForkBase.ex n (m + 1)) (fun _ _ h => h.lt.le)).comp
        Ex.lt (fun _ _ h => h.le)
    have hcb : Ex rows (fun c b =>
        ForkPos rows n c b ∧ ∃ b', (∃ c', c < c' ∧ NestedLimitForkBase rows n (m + 1) c' b') ∧ b' < b) :=
      Ex.and (ForkPos.ex n) hinner
    have hcomb : Ex rows (fun c e =>
        (∃ b, (ForkPos rows n c b ∧
          ∃ b', (∃ c', c < c' ∧ NestedLimitForkBase rows n (m + 1) c' b') ∧ b' < b) ∧ b < e) ∧
        rows 1 c e) :=
      (hcb.comp Ex.lt (fun _ _ h => h.le)).guard (by decide)
    obtain ⟨p, q, hqs, hq⟩ := hcomb
    refine ⟨p, q, hqs, fun c e => ?_⟩
    rw [← hq c e]
    constructor
    · rintro ⟨b, hbe, hf, h1, c', b', hcc', hI, hb'b⟩
      exact ⟨⟨b, ⟨hf, b', ⟨c', hcc', hI⟩, hb'b⟩, hbe⟩, h1⟩
    · rintro ⟨⟨b, ⟨hf, b', ⟨c', hcc', hI⟩, hb'b⟩, hbe⟩, h1⟩
      exact ⟨b, hbe, hf, h1, c', b', hcc', hI, hb'b⟩

theorem NestedLimitFork.ex (n m : ℕ) : ∀ k : ℕ, Ex rows (NestedLimitFork rows n m k)
  | 0 => NestedLimitForkBase.ex n m
  | k + 1 => by
    have hinner : Ex rows (fun c b =>
        ∃ b', (∃ c', c < c' ∧ NestedLimitFork rows n m k c' b') ∧ b' < b) :=
      (Ex.lt.comp (NestedLimitFork.ex n m k) (fun _ _ h => h.lt.le)).comp
        Ex.lt (fun _ _ h => h.le)
    have hcomb := Ex.and (ForkPos.ex n) hinner
    obtain ⟨p, q, hqs, hq⟩ := hcomb
    refine ⟨p, q, hqs, fun c b => ?_⟩
    rw [← hq c b]
    constructor
    · rintro ⟨hf, c', b', hcc', hI, hb'b⟩; exact ⟨hf, b', ⟨c', hcc', hI⟩, hb'b⟩
    · rintro ⟨hf, b', ⟨c', hcc', hI⟩, hb'b⟩; exact ⟨hf, c', b', hcc', hI, hb'b⟩

/-- Single reflection-and-lift step: from `rows 1 c e`, `b < e`, `ForkPos rows n c b`,
and `NestedLimitFork rows n m k c b`, obtain `NestedLimitFork rows n m (k + 1) c b`. -/
theorem nestedLimitFork_step (hR : presents (· ≤ 2) false rows) {n m k : ℕ} {c b e : Ord}
    (hf : ForkPos rows n c b) (hbe : b < e) (h1 : rows 1 c e)
    (hcur : NestedLimitFork rows n m k c b) :
    NestedLimitFork rows n m (k + 1) c b := by
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ NestedLimitFork rows n m k x z) :=
    Ex.lt.comp (NestedLimitFork.ex n m k) (fun _ _ h => h.lt.le)
  have hcof_c : ∀ u < c, ∃ z < c, ∃ x, u < x ∧ NestedLimitFork rows n m k x z :=
    fun u hu => hΦ.reflect hR h1 hu ⟨b, hbe, c, hu, hcur⟩
  have hcof_b := hΦ.lift hR (ForkPos.rowTwo hf) hcof_c
  obtain ⟨b', hb'b, c', hcc', hI'⟩ := hcof_b c (ForkPos.lt hf)
  exact ⟨hf, c', b', hcc', hI', hb'b⟩

/-- **Reflection bootstrapping at limit indices**:
`NestedLimitFork rows n (m + 1) 0 c e` yields `b < e` satisfying
`NestedLimitFork rows n m (k + 1) c b` for EVERY `k : ℕ`. -/
theorem nestedLimitFork_bootstrap (hR : presents (· ≤ 2) false rows) {n m : ℕ} {c e : Ord}
    (h : NestedLimitFork rows n (m + 1) 0 c e) :
    ∃ b < e, ∀ k : ℕ, NestedLimitFork rows n m (k + 1) c b := by
  cases m with
  | zero =>
    obtain ⟨b, hbe, hf, h1⟩ := h
    refine ⟨b, hbe, fun k => ?_⟩
    induction k with
    | zero => exact nestedLimitFork_step hR hf hbe h1 hf
    | succ k ih => exact nestedLimitFork_step hR hf hbe h1 ih
  | succ m' =>
    obtain ⟨b, hbe, hf, h1, c', b', hcc', hI', hb'b⟩ := h
    refine ⟨b, hbe, fun k => ?_⟩
    induction k with
    | zero => exact ⟨hf, c', b', hcc', hI', hb'b⟩
    | succ k ih => exact nestedLimitFork_step hR hf hbe h1 ih

/-- Extended Veblen terms with limit-indexed nested `(n + 1)`-fork generators
`φ(n + 1, ω * m + k) + r`. -/
inductive ETm2 where
  | nil
  | veb (n : ℕ) (a r : ETm2)
  | inLimFork (n m k : ℕ) (r : ETm2)

/-- Cover predicate for `ETm2` in `(u, y]`. -/
def CovE2 (rows : Rows) : ETm2 → Ord → Ord → Prop
  | .nil => fun u y => u ≤ y
  | .veb 0 a r => fun u y =>
      ∃ z, (∃ x, u < x ∧ (CovE2 rows a x z ∧ rows 1 x z)) ∧ CovE2 rows r z y
  | .veb (k + 1) a r => fun u y =>
      ∃ e, (∃ c, u < c ∧ ((∃ b, ForkPos rows k c b ∧ CovE2 rows a b e) ∧ rows 1 c e)) ∧
        CovE2 rows r e y
  | .inLimFork n m k r => fun u y =>
      ∃ e, (∃ c, u < c ∧ NestedLimitFork rows n m k c e) ∧ CovE2 rows r e y

/-- A `(k + 1)`-fork pattern `(c, e)` carrying `CovE2 rows a` above its top `b`. -/
def PatPosE2 (rows : Rows) (k : ℕ) (a : ETm2) (c e : Ord) : Prop :=
  (∃ b, ForkPos rows k c b ∧ CovE2 rows a b e) ∧ rows 1 c e

theorem CovE2.le : ∀ {t : ETm2} {u y : Ord}, CovE2 rows t u y → u ≤ y
  | .nil, _, _, h => h
  | .veb 0 _ _, _, _, ⟨_, ⟨_, h1, h2, _⟩, h3⟩ => (h1.le.trans (CovE2.le h2)).trans (CovE2.le h3)
  | .veb (_ + 1) _ _, _, _, ⟨_, ⟨_, h1, ⟨⟨_, hf, h3⟩, _⟩⟩, h4⟩ =>
      ((h1.le.trans (ForkPos.lt hf).le).trans (CovE2.le h3)).trans (CovE2.le h4)
  | .inLimFork _ _ _ _, _, _, ⟨_, ⟨_, h1, hI⟩, h3⟩ =>
      (h1.le.trans hI.lt.le).trans (CovE2.le h3)

theorem PatPosE2.lt {k : ℕ} {a : ETm2} {c e : Ord} : PatPosE2 rows k a c e → c < e
  | ⟨⟨_, hf, hC⟩, _⟩ => (ForkPos.lt hf).trans_le hC.le

theorem CovE2.ex : ∀ t : ETm2, Ex rows (CovE2 rows t)
  | .nil => Ex.le
  | .veb 0 a r =>
      (Ex.lt.comp ((CovE2.ex a).guard (by decide)) (fun _ _ h => h.1.le)).comp
        (CovE2.ex r) (fun _ _ h => h.le)
  | .veb (k + 1) a r =>
      (Ex.lt.comp (((ForkPos.ex k).comp (CovE2.ex a) (fun _ _ h => h.le)).guard (by decide))
        (fun _ _ h => (PatPosE2.lt h).le)).comp
        (CovE2.ex r) (fun _ _ h => h.le)
  | .inLimFork n m k r =>
      (Ex.lt.comp (NestedLimitFork.ex n m k) (fun _ _ h => h.lt.le)).comp
        (CovE2.ex r) (fun _ _ h => h.le)

theorem PatPosE2.ex (k : ℕ) (a : ETm2) : Ex rows (PatPosE2 rows k a) :=
  ((ForkPos.ex k).comp (CovE2.ex a) (fun _ _ h => h.le)).guard (by decide)

/-- Ordinal value of an `ETm2` term. -/
noncomputable def valE2 : ETm2 → Ord
  | .nil => 0
  | .veb n a r => veblen (n : Ord) (valE2 a) + valE2 r
  | .inLimFork n m k r => veblen ((n + 1 : ℕ) : Ord) (ω * (m : Ord) + (k : Ord)) + valE2 r

/-- `m` consecutive copies of `.veb 0 c .nil` (`ω^(valE2 c) * m`). -/
def repE2 (c : ETm2) : ℕ → ETm2
  | 0 => .nil
  | m + 1 => .veb 0 c (repE2 c m)

theorem valE2_repE2 (c : ETm2) : ∀ m : ℕ, valE2 (repE2 c m) = ω ^ valE2 c * (m : Ord)
  | 0 => by simp [repE2, valE2]
  | m + 1 => by
    rw [repE2, valE2, Nat.cast_zero, veblen_zero_apply, valE2_repE2 c m,
      RnSigmaOmegaOmega.natCast_succ_eq, mul_add, mul_one]

/-- `m`-fold iteration of `φ(k, ·)` starting at `s`. -/
def iterVebE2 (k : ℕ) (s : ETm2) : ℕ → ETm2
  | 0 => s
  | m + 1 => .veb k (iterVebE2 k s m) .nil

theorem valE2_iterVebE2 (k : ℕ) (s : ETm2) :
    ∀ m : ℕ, valE2 (iterVebE2 k s m) = (veblen (k : Ord))^[m] (valE2 s)
  | 0 => rfl
  | m + 1 => by
    rw [iterVebE2, valE2, valE2_iterVebE2 k s m, Function.iterate_succ_apply']
    simp [valE2]

theorem wrap_reflect_E2 (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : ETm2}
    (hxy : rows 1 x y) (hz : z < y) (hC : CovE2 rows c x z) {u : Ord} (hu : u < x) :
    ∃ z' < x, ∃ x', u < x' ∧ (CovE2 rows c x' z' ∧ rows 1 x' z') := by
  have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (CovE2 rows c x z ∧ rows 1 x z)) :=
    Ex.lt.comp ((CovE2.ex c).guard (by decide)) (fun _ _ h => h.1.le)
  exact hΦ.reflect hR hxy hu
    ⟨z, hz, x, hu, hC, rowOne_between hR (by decide) hC.le hz.le hxy⟩

theorem repE2_cofinal (hR : presents (· ≤ 2) false rows) {x y z : Ord} {c : ETm2}
    (hxy : rows 1 x y) (hz : z < y) (hC : CovE2 rows c x z) :
    ∀ m : ℕ, ∀ u < x, ∃ y' < x, CovE2 rows (repE2 c m) u y'
  | 0, u, hu => ⟨u, hu, le_rfl⟩
  | m + 1, u, hu => by
    obtain ⟨z', hz', hx'⟩ := wrap_reflect_E2 hR hxy hz hC hu
    obtain ⟨y', hy', h⟩ := repE2_cofinal hR hxy hz hC m z' hz'
    exact ⟨y', hy', z', hx', h⟩

theorem covE2_add_one_of_isSuccLimit (hR : presents (· ≤ 2) false rows) {c : Ord}
    (hlim : Order.IsSuccLimit c) {z : Ord} (hz : z < c) :
    ∃ y < c, CovE2 rows (.veb 0 .nil .nil) z y :=
  ⟨Order.succ z, hlim.succ_lt hz, Order.succ z,
    ⟨Order.succ z, Order.lt_succ z, le_rfl, rowOne_refl hR _⟩, le_rfl⟩

/-- Uniform fork iteration lemma for `ETm2`. -/
theorem fork_iter_cofinal_E2 (hR : presents (· ≤ 2) false rows) {k : ℕ} {c b : Ord}
    (hf : ForkPos rows k c b) {s : ETm2}
    (hs : (∀ u < c, ∃ y < c, CovE2 rows s u y) ∧ (∀ u < b, ∃ y < b, CovE2 rows s u y)) :
    ∀ m : ℕ, (∀ u < c, ∃ y < c, CovE2 rows (iterVebE2 k s m) u y) ∧
      (∀ u < b, ∃ y < b, CovE2 rows (iterVebE2 k s m) u y)
  | 0 => hs
  | m + 1 => by
    have ih := fork_iter_cofinal_E2 hR hf hs m
    have h2 : rows 2 c b := ForkPos.rowTwo hf
    have h1 : rows 1 c b := rowOne_of_rowTwo hR h2
    have hcb : c < b := ForkPos.lt hf
    cases k with
    | zero =>
      have hc : ∀ u < c, ∃ y < c, CovE2 rows (iterVebE2 0 s (m + 1)) u y := by
        intro u hu
        obtain ⟨z, hz, hCz⟩ := ih.2 c hcb
        have hcz : rows 1 c z := rowOne_between hR (by decide) hCz.le hz.le h1
        have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ (CovE2 rows (iterVebE2 0 s m) x z ∧ rows 1 x z)) :=
          Ex.lt.comp ((CovE2.ex (iterVebE2 0 s m)).guard (by decide)) (fun _ _ h => h.1.le)
        obtain ⟨z', hz', hx'⟩ := hΦ.reflect hR h1 hu ⟨z, hz, c, hu, hCz, hcz⟩
        exact ⟨z', hz', z', hx', le_rfl⟩
      exact ⟨hc, (CovE2.ex _).lift hR h2 hc⟩
    | succ j =>
      obtain ⟨⟨b', hfj, hb'b⟩, _⟩ := hf
      have hc : ∀ u < c, ∃ y < c, CovE2 rows (iterVebE2 (j + 1) s (m + 1)) u y := by
        intro u hu
        obtain ⟨z, hz, hCz⟩ := ih.2 b' hb'b
        have hcz : rows 1 c z :=
          rowOne_between hR (by decide) ((ForkPos.lt hfj).le.trans hCz.le) hz.le h1
        have hP : PatPosE2 rows j (iterVebE2 (j + 1) s m) c z := ⟨⟨b', hfj, hCz⟩, hcz⟩
        have hΦ : Ex rows (fun u z => ∃ x, u < x ∧ PatPosE2 rows j (iterVebE2 (j + 1) s m) x z) :=
          Ex.lt.comp (PatPosE2.ex j (iterVebE2 (j + 1) s m)) (fun _ _ h => h.lt.le)
        obtain ⟨z', hz', hx'⟩ := hΦ.reflect hR h1 hu ⟨z, hz, c, hu, hP⟩
        exact ⟨z', hz', z', hx', le_rfl⟩
      exact ⟨hc, (CovE2.ex _).lift hR h2 hc⟩

/-- **Domination for `ETm2` (by structural induction on `ETm2`).** -/
theorem domE2 (hR : presents (· ≤ 2) false rows) : ∀ (t : ETm2) (u y : Ord), CovE2 rows t u y →
    ∀ β < valE2 t, ∃ s z, β ≤ valE2 s ∧ valE2 s < valE2 t ∧ z < y ∧ CovE2 rows s u z := by
  intro t
  induction t with
  | nil => intro u y _ β hβ; exact absurd hβ (not_lt.2 zero_le)
  | veb n a r iha ihr =>
    cases n with
    | zero =>
      rintro u y ⟨z₁, ⟨x, hux, hCa, hx⟩, hCr⟩ β hβ
      rw [valE2, Nat.cast_zero, veblen_zero_apply] at hβ ⊢
      have hwa : ω ^ valE2 a ≤ ω ^ valE2 a + valE2 r := le_self_add
      rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
      · rcases eq_or_ne (valE2 a) 0 with h0 | h0
        · rw [h0, opow_zero] at h
          obtain rfl : β = 0 := Order.lt_one_iff.1 h
          refine ⟨.nil, u, le_rfl, ?_, hux.trans_le (hCa.le.trans hCr.le), le_rfl⟩
          exact (opow_pos _ omega0_pos).trans_le hwa
        · obtain ⟨γ, hγ, m, hm⟩ := (lt_omega0_opow h0).1 h
          obtain ⟨c, z, hγc, hca, hz, hCc⟩ := iha x z₁ hCa γ hγ
          obtain ⟨y', hy', hrep⟩ := repE2_cofinal hR hx hz hCc m u hux
          refine ⟨repE2 c m, y', ?_, ?_, hy'.trans_le (hCa.le.trans hCr.le), hrep⟩
          · rw [valE2_repE2]
            exact hm.le.trans (mul_le_mul' (opow_le_opow_right omega0_pos hγc) le_rfl)
          · rw [valE2_repE2]
            exact (opow_mul_lt_opow (natCast_lt_omega0 m) hca).trans_le hwa
      · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr z₁ y hCr β' hβ'
        refine ⟨.veb 0 a s, z, ?_, ?_, hz, z₁, ⟨x, hux, hCa, hx⟩, hCs⟩
        · rw [valE2, Nat.cast_zero, veblen_zero_apply]; exact add_le_add le_rfl hs1
        · rw [valE2, Nat.cast_zero, veblen_zero_apply]; exact (add_lt_add_iff_left _).2 hs2
    | succ k =>
      rintro u y ⟨e, ⟨c, huc, hP⟩, hCr⟩ β hβ
      rw [valE2, Nat.cast_succ] at hβ ⊢
      rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
      · obtain ⟨⟨b, hf, hCa⟩, h1⟩ := hP
        have hcb : c < b := ForkPos.lt hf
        have h2 : rows 2 c b := ForkPos.rowTwo hf
        have hlimc : Order.IsSuccLimit c :=
          Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
        rcases veblen_succ_split (k : Ord) (valE2 a) β h with h0 | ⟨ν, hν, hb⟩
        · rw [veblen_add_one_zero_eq_iSup, Ordinal.lt_iSup_iff] at h0
          obtain ⟨m, hm⟩ := h0
          have hnil : (∀ w < c, ∃ z < c, CovE2 rows .nil w z) ∧
              (∀ w < b, ∃ z < b, CovE2 rows .nil w z) :=
            ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
          obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal_E2 hR hf hnil m).1 u huc
          refine ⟨iterVebE2 k .nil m, z, by rw [valE2_iterVebE2, valE2]; exact hm.le, ?_,
            hzc.trans ((hcb.trans_le hCa.le).trans_le hCr.le), hCz⟩
          rw [valE2_iterVebE2, valE2]
          exact (iterate_veblen_lt (veblen_pos (o := (k : Ord) + 1) (a := valE2 a)) m).trans_le
            le_self_add
        · obtain ⟨s₀, z₀, hνs, hsa, hz₀, hCs₀⟩ := iha b e hCa ν hν
          have h1z₀ : rows 1 c z₀ :=
            rowOne_between hR (by decide) (hcb.le.trans hCs₀.le) hz₀.le h1
          have hPs₀ : PatPosE2 rows k s₀ c z₀ := ⟨⟨b, hf, hCs₀⟩, h1z₀⟩
          have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatPosE2 rows k s₀ x z) :=
            Ex.lt.comp (PatPosE2.ex k s₀) (fun _ _ h => h.lt.le)
          let sb : ETm2 := .veb (k + 1) s₀ (.veb 0 .nil .nil)
          have hsb_val : valE2 sb = Order.succ (veblen ((k : Ord) + 1) (valE2 s₀)) := by
            simp [sb, valE2, Nat.cast_succ, Order.succ_eq_add_one]
          have hsb_c : ∀ w < c, ∃ z < c, CovE2 rows sb w z := by
            intro w hw
            obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1 hw ⟨z₀, hz₀, c, hw, hPs₀⟩
            obtain ⟨z₂, hz₂, hC1⟩ := covE2_add_one_of_isSuccLimit hR hlimc hz₁
            exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
          have hsb_cof : (∀ w < c, ∃ z < c, CovE2 rows sb w z) ∧
              (∀ w < b, ∃ z < b, CovE2 rows sb w z) :=
            ⟨hsb_c, (CovE2.ex sb).lift hR h2 hsb_c⟩
          have hb' : β < veblen ((k : Ord) + 1) (Order.succ (valE2 s₀)) :=
            hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνs))
          rw [veblen_add_one, deriv_succ, lt_nfp_iff] at hb'
          obtain ⟨m, hm⟩ := hb'
          rw [← veblen_add_one] at hm
          obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal_E2 hR hf hsb_cof m).1 u huc
          refine ⟨iterVebE2 k sb m, z, by rw [valE2_iterVebE2, hsb_val]; exact hm.le, ?_,
            hzc.trans ((hcb.trans_le hCa.le).trans_le hCr.le), hCz⟩
          rw [valE2_iterVebE2, hsb_val]
          have hpos : (0 : Ord) < (k : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
          have hlt0 : Order.succ (veblen ((k : Ord) + 1) (valE2 s₀)) <
              veblen ((k : Ord) + 1) (valE2 a) :=
            succ_lt_veblen_of_pos hpos (veblen_lt_veblen_iff_right.2 hsa)
          exact (iterate_veblen_lt hlt0 m).trans_le le_self_add
      · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
        refine ⟨.veb (k + 1) a s, z, ?_, ?_, hz, e, ⟨c, huc, hP⟩, hCs⟩
        · rw [valE2, Nat.cast_succ]; exact add_le_add le_rfl hs1
        · rw [valE2, Nat.cast_succ]; exact (add_lt_add_iff_left _).2 hs2
  | inLimFork n m k r ihr =>
    rintro u y ⟨e, ⟨c, huc, hI⟩, hCr⟩ β hβ
    rw [valE2] at hβ ⊢
    rcases lt_add_cases hβ with h | ⟨β', hβ', rfl⟩
    · cases k with
      | zero =>
        cases m with
        | zero =>
          -- `φ(n + 1, 0)` from `ForkPos rows n c e`
          have hf : ForkPos rows n c e := hI
          have hce : c < e := ForkPos.lt hf
          simp only [Nat.cast_zero, mul_zero, add_zero] at h
          rw [Nat.cast_succ, veblen_add_one_zero_eq_iSup, Ordinal.lt_iSup_iff] at h
          obtain ⟨j, hj⟩ := h
          have hnil : (∀ w < c, ∃ z < c, CovE2 rows .nil w z) ∧
              (∀ w < e, ∃ z < e, CovE2 rows .nil w z) :=
            ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
          obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal_E2 hR hf hnil j).1 u huc
          refine ⟨iterVebE2 n .nil j, z, by rw [valE2_iterVebE2, valE2]; exact hj.le, ?_,
            hzc.trans (hce.trans_le hCr.le), hCz⟩
          rw [valE2_iterVebE2, valE2]
          simp only [Nat.cast_zero, mul_zero, add_zero, Nat.cast_succ]
          exact (iterate_veblen_lt (veblen_pos (o := (n : Ord) + 1) (a := (0 : Ord))) j).trans_le
            le_self_add
        | succ m' =>
          -- Limit index `φ(n + 1, ω * (m' + 1))` via reflection bootstrapping!
          obtain ⟨b, hbe, hboot⟩ := nestedLimitFork_bootstrap hR hI
          have hlim : Order.IsSuccLimit (ω * ((m' + 1 : ℕ) : Ord)) :=
            Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 (by exact_mod_cast Nat.succ_pos m')
          simp only [Nat.cast_zero, add_zero] at h
          rw [(isNormal_veblen ((n + 1 : ℕ) : Ord)).apply_of_isSuccLimit hlim,
            Ordinal.lt_iSup_iff] at h
          obtain ⟨⟨γ, hγ⟩, hβγ⟩ := h
          have hγ' : γ < ω * (m' : Ord) + ω := by
            simpa only [Nat.cast_succ, mul_add_one] using Set.mem_Iio.1 hγ
          have hex_k : ∃ k : ℕ, γ < ω * (m' : Ord) + ((k + 1 : ℕ) : Ord) := by
            rcases lt_add_cases hγ' with hlt | ⟨δ, hδ, rfl⟩
            · exact ⟨0, hlt.trans (lt_add_of_pos_right _ (by exact_mod_cast Nat.succ_pos 0))⟩
            · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hδ
              exact ⟨k, (add_lt_add_iff_left _).2 (by rw [Nat.cast_succ]; exact lt_add_one _)⟩
          obtain ⟨k, hk⟩ := hex_k
          have hβ_lt : β < veblen ((n + 1 : ℕ) : Ord) (ω * (m' : Ord) + ((k + 1 : ℕ) : Ord)) :=
            hβγ.trans (veblen_right_strictMono _ hk)
          have hlt_top : ω * (m' : Ord) + ((k + 1 : ℕ) : Ord) < ω * ((m' + 1 : ℕ) : Ord) := by
            rw [Nat.cast_succ m', mul_add_one]
            exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 (k + 1))
          refine ⟨.inLimFork n m' (k + 1) .nil, b, ?_, ?_, hbe.trans_le hCr.le,
            b, ⟨c, huc, hboot k⟩, le_rfl⟩
          · rw [valE2, valE2, add_zero]; exact hβ_lt.le
          · rw [valE2, valE2, add_zero]
            simp only [Nat.cast_zero, add_zero]
            exact (veblen_right_strictMono _ hlt_top).trans_le le_self_add
      | succ k' =>
        -- Successor index `φ(n + 1, ω * m + (k' + 1))`
        obtain ⟨hf, c', b', hcc', hI', hb'e⟩ := hI
        have hce : c < e := ForkPos.lt hf
        have h2 : rows 2 c e := ForkPos.rowTwo hf
        have h1 : rows 1 c e := rowOne_of_rowTwo hR h2
        have hlimc : Order.IsSuccLimit c :=
          Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hce h2
        let sb : ETm2 := .inLimFork n m k' (.veb 0 .nil .nil)
        have hsb_val : valE2 sb = Order.succ (veblen ((n + 1 : ℕ) : Ord) (ω * (m : Ord) + (k' : Ord))) := by
          simp [sb, valE2, Order.succ_eq_add_one]
        have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ NestedLimitFork rows n m k' x z) :=
          Ex.lt.comp (NestedLimitFork.ex n m k') (fun _ _ h => h.lt.le)
        have hsb_c : ∀ w < c, ∃ z < c, CovE2 rows sb w z := by
          intro w hw
          obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1 hw ⟨b', hb'e, c', hw.trans hcc', hI'⟩
          obtain ⟨z₂, hz₂, hC1⟩ := covE2_add_one_of_isSuccLimit hR hlimc hz₁
          exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
        have hsb_cof : (∀ w < c, ∃ z < c, CovE2 rows sb w z) ∧
            (∀ w < e, ∃ z < e, CovE2 rows sb w z) :=
          ⟨hsb_c, (CovE2.ex sb).lift hR h2 hsb_c⟩
        have hb' : β < veblen ((n : Ord) + 1) (Order.succ (ω * (m : Ord) + (k' : Ord))) := by
          rw [Order.succ_eq_add_one, add_assoc]
          simpa only [Nat.cast_succ] using h
        rw [veblen_add_one, deriv_succ, lt_nfp_iff] at hb'
        obtain ⟨j, hj⟩ := hb'
        rw [← veblen_add_one] at hj
        obtain ⟨z, hzc, hCz⟩ := (fork_iter_cofinal_E2 hR hf hsb_cof j).1 u huc
        refine ⟨iterVebE2 n sb j, z, ?_, ?_, hzc.trans (hce.trans_le hCr.le), hCz⟩
        · rw [valE2_iterVebE2, hsb_val]
          simpa only [Nat.cast_succ] using hj.le
        · rw [valE2_iterVebE2, hsb_val, Nat.cast_succ]
          have hpos : (0 : Ord) < (n : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
          have hlt0 : Order.succ (veblen ((n : Ord) + 1) (ω * (m : Ord) + (k' : Ord))) <
              veblen ((n : Ord) + 1) (ω * (m : Ord) + ((k' + 1 : ℕ) : Ord)) :=
            succ_lt_veblen_of_pos hpos (veblen_lt_veblen_iff_right.2
              (by rw [Nat.cast_succ, ← add_assoc]; exact lt_add_one _))
          simpa only [Nat.cast_succ] using (iterate_veblen_lt hlt0 j).trans_le le_self_add
    · obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := ihr e y hCr β' hβ'
      refine ⟨.inLimFork n m k s, z, ?_, ?_, hz, e, ⟨c, huc, hI⟩, hCs⟩
      · rw [valE2]; exact add_le_add le_rfl hs1
      · rw [valE2]; exact (add_lt_add_iff_left _).2 hs2

/-- **General rank lemma for `ETm2`**: `rows 1 x y → CovE2 rows t x y → ω ^ valE2 t ∣ x`. -/
theorem rankE2 (hR : presents (· ≤ 2) false rows) : ∀ v : Ord, ∀ t : ETm2, valE2 t = v →
    ∀ x y, rows 1 x y → CovE2 rows t x y → ω ^ v ∣ x := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v IH =>
    intro t ht x y hxy hC
    refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
    obtain ⟨s, z, hs1, hs2, hz, hCs⟩ := domE2 hR t x y hC β (by rw [ht]; exact hβ)
    obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect_E2 hR hxy hz hCs hu
    exact ⟨x', hux, hCx.le.trans_lt hz', (opow_dvd_opow ω hs1).trans
      (IH (valE2 s) (ht ▸ hs2) s rfl x' z' hx hCx)⟩

theorem patPosE2_dominate_at_source (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : ETm2}
    {c e : Ord} (hP : PatPosE2 rows k a c e) {β : Ord}
    (hβ : β < veblen ((k : Ord) + 1) (valE2 a)) :
    ∃ b, ForkPos rows k c b ∧ ∃ s : ETm2, β ≤ valE2 s ∧ ∃ z₂ < b, CovE2 rows s c z₂ := by
  obtain ⟨⟨b, hf, hCa⟩, h1⟩ := hP
  have hcb : c < b := ForkPos.lt hf
  have h2 : rows 2 c b := ForkPos.rowTwo hf
  have hlimc : Order.IsSuccLimit c :=
    Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide) hcb h2
  refine ⟨b, hf, ?_⟩
  rcases veblen_succ_split (k : Ord) (valE2 a) β hβ with h0 | ⟨ν, hν, hb⟩
  · rw [veblen_add_one_zero_eq_iSup, Ordinal.lt_iSup_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hnil : (∀ w < c, ∃ z < c, CovE2 rows .nil w z) ∧
        (∀ w < b, ∃ z < b, CovE2 rows .nil w z) :=
      ⟨fun w hw => ⟨w, hw, le_rfl⟩, fun w hw => ⟨w, hw, le_rfl⟩⟩
    obtain ⟨z₂, hz₂, hCz₂⟩ := (fork_iter_cofinal_E2 hR hf hnil m).2 c hcb
    exact ⟨iterVebE2 k .nil m, by rw [valE2_iterVebE2, valE2]; exact hm.le, z₂, hz₂, hCz₂⟩
  · obtain ⟨s₀, z₀, hνs, -, hz₀, hCs₀⟩ := domE2 hR a b e hCa ν hν
    have h1z₀ : rows 1 c z₀ :=
      rowOne_between hR (by decide) (hcb.le.trans hCs₀.le) hz₀.le h1
    have hPs₀ : PatPosE2 rows k s₀ c z₀ := ⟨⟨b, hf, hCs₀⟩, h1z₀⟩
    have hΦ : Ex rows (fun w z => ∃ x, w < x ∧ PatPosE2 rows k s₀ x z) :=
      Ex.lt.comp (PatPosE2.ex k s₀) (fun _ _ h => h.lt.le)
    let sb : ETm2 := .veb (k + 1) s₀ (.veb 0 .nil .nil)
    have hsb_val : valE2 sb = Order.succ (veblen ((k : Ord) + 1) (valE2 s₀)) := by
      simp [sb, valE2, Nat.cast_succ, Order.succ_eq_add_one]
    have hsb_c : ∀ w < c, ∃ z < c, CovE2 rows sb w z := by
      intro w hw
      obtain ⟨z₁, hz₁, hx₁⟩ := hΦ.reflect hR h1 hw ⟨z₀, hz₀, c, hw, hPs₀⟩
      obtain ⟨z₂, hz₂, hC1⟩ := covE2_add_one_of_isSuccLimit hR hlimc hz₁
      exact ⟨z₂, hz₂, z₁, hx₁, hC1⟩
    have hsb_cof : (∀ w < c, ∃ z < c, CovE2 rows sb w z) ∧
        (∀ w < b, ∃ z < b, CovE2 rows sb w z) :=
      ⟨hsb_c, (CovE2.ex sb).lift hR h2 hsb_c⟩
    have hb' : β < veblen ((k : Ord) + 1) (Order.succ (valE2 s₀)) :=
      hb.trans_le (veblen_le_veblen_iff_right.2 (Order.succ_le_succ hνs))
    rw [veblen_add_one, deriv_succ, lt_nfp_iff] at hb'
    obtain ⟨m, hm⟩ := hb'
    rw [← veblen_add_one] at hm
    obtain ⟨z₂, hz₂, hCz₂⟩ := (fork_iter_cofinal_E2 hR hf hsb_cof m).2 c hcb
    exact ⟨iterVebE2 k sb m, by rw [valE2_iterVebE2, hsb_val]; exact hm.le, z₂, hz₂, hCz₂⟩

/-- `PatPosE2 rows k a c e → veblen (k + 1) (valE2 a) ∣ c`. -/
theorem veblen_dvd_source_E2 (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : ETm2} {c e : Ord}
    (hP : PatPosE2 rows k a c e) : veblen ((k : Ord) + 1) (valE2 a) ∣ c := by
  have hpos : (0 : Ord) < (k : Ord) + 1 := Order.lt_add_one_iff.2 zero_le
  rw [← opow_veblen_of_pos hpos (valE2 a)]
  refine opow_dvd_of_forall_lt fun β hβ => opow_succ_dvd_of_cofinal fun u hu => ?_
  obtain ⟨b, hf, s, hβs, z₂, hz₂, hCz₂⟩ := patPosE2_dominate_at_source hR hP hβ
  have h1' := rowOne_of_rowTwo hR (ForkPos.rowTwo hf)
  obtain ⟨z', hz', x', hux, hCx, hx⟩ := wrap_reflect_E2 hR h1' hz₂ hCz₂ hu
  exact ⟨x', hux, hCx.le.trans_lt hz',
    (opow_dvd_opow ω hβs).trans (rankE2 hR (valE2 s) s rfl x' z' hx hCx)⟩

/-- `PatPosE2 rows k a c e → veblen (k + 1) (valE2 a) ≤ c`. -/
theorem veblen_le_source_E2 (hR : presents (· ≤ 2) false rows) {k : ℕ} {a : ETm2} {c e : Ord}
    (hP : PatPosE2 rows k a c e) : veblen ((k : Ord) + 1) (valE2 a) ≤ c := by
  have ⟨⟨b, hf, _⟩, _⟩ := hP
  have hne : c ≠ 0 :=
    (Proofs.N61.strict_row_source_isLimit hR (by decide : 0 < 2) (by decide)
      (ForkPos.lt hf) (ForkPos.rowTwo hf)).bot_lt.ne'
  exact Ordinal.le_of_dvd hne (veblen_dvd_source_E2 hR hP)

end LimitNestedForkEngine

/-! ### Section 2: Shift Invariance & Existence of `NestedLimitFork` at Every `φ(n + 1, ω * m + k)` -/

private theorem forkBase_lt_gamma0 (n : ℕ) : forkBase n < Γ₀ :=
  veblen_lt_gamma0_of_lt ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local)
    isSuccLimit_gamma0_local.bot_lt

private theorem veblen_isEps_nat (n : ℕ) (t : O) :
    IsEps (veblen ((n + 1 : ℕ) : O) t) :=
  (veblen_zero_apply _).symm.trans
    (veblen_veblen_of_lt (by exact_mod_cast Nat.succ_pos n) t)

private theorem omega_sq_lt_forkBase_succ (n : ℕ) : (ω : O) ^ (2 : O) < forkBase (n + 1) := by
  have heps : IsEps (forkBase (n + 1)) := veblen_isEps_nat (n + 1) 0
  have h2 : (2 : O) < forkBase (n + 1) :=
    (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self heps)
  calc (ω : O) ^ (2 : O)
      < (ω : O) ^ forkBase (n + 1) := (Ordinal.isNormal_opow one_lt_omega0).strictMono h2
    _ = forkBase (n + 1) := heps

private theorem omega_mul_lt_omega_sq (m : ℕ) : (ω : O) * (m : O) < (ω : O) ^ (2 : O) := by
  rw [show (2 : O) = (1 : O) + 1 by norm_num, opow_add, opow_one]
  exact (Ordinal.isNormal_mul_right omega0_pos).strictMono (natCast_lt_omega0 m)

private theorem omega_mul_add_lt_omega_sq (m k : ℕ) :
    (ω : O) * (m : O) + (k : O) < (ω : O) ^ (2 : O) := by
  have h1 : (ω : O) * (m : O) + (k : O) < (ω : O) * ((m + 1 : ℕ) : O) := by
    rw [Nat.cast_succ, mul_add_one]
    exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 k)
  exact h1.trans (omega_mul_lt_omega_sq (m + 1))

private theorem omega_mul_add_lt_forkBase_succ (n m k : ℕ) :
    (ω : O) * (m : O) + (k : O) < forkBase (n + 1) :=
  (omega_mul_add_lt_omega_sq m k).trans (omega_sq_lt_forkBase_succ n)

private theorem logend_omega_mul_succ (m : ℕ) :
    logend ((ω : O) * ((m + 1 : ℕ) : O)) = 1 := by
  have hsp : IsLastSplit ((ω : O) * (m : O)) (ω : O) ((ω : O) * ((m + 1 : ℕ) : O)) :=
    ⟨by rw [Nat.cast_succ, mul_add_one],
      by simpa only [opow_one] using isPrincipal_add_omega0_opow 1,
      omega0_ne_zero, dvd_mul_right _ _⟩
  have hne : (ω : O) * ((m + 1 : ℕ) : O) ≠ 0 :=
    (mul_pos omega0_pos (by exact_mod_cast Nat.succ_pos m)).ne'
  have hop : (ω : O) ^ logend ((ω : O) * ((m + 1 : ℕ) : O)) = (ω : O) ^ (1 : O) := by
    rw [opow_logend hne, lastSplit_eq hsp, opow_one]
  exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective hop

private theorem logend_omega_sq : logend ((ω : O) ^ (2 : O)) = 2 := by
  have hsp : IsLastSplit 0 ((ω : O) ^ (2 : O)) ((ω : O) ^ (2 : O)) :=
    ⟨(zero_add _).symm, isPrincipal_add_omega0_opow 2, (opow_pos 2 omega0_pos).ne', dvd_zero _⟩
  have hop : (ω : O) ^ logend ((ω : O) ^ (2 : O)) = (ω : O) ^ (2 : O) := by
    rw [opow_logend (opow_pos 2 omega0_pos).ne', lastSplit_eq hsp]
  exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective hop

private theorem lhVal_one_eq {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal (1 : O) = 1 := by
  have h1A : (1 : O) < A :=
    (one_lt_of_eps (veblen_isEps_nat 1 0)).trans
      ((forkBase_lt_gamma0 1).trans RnGammaZero.gamma0_lt_canonicalAnswer)
  simpa [lhVal_zero] using WilkenBridgeFirstBandNativeWalls.lhVal_succ_eq hR (j := 0) (by simpa using h1A)

private theorem lhVal_two_eq {R : Rows} (hR : presents (· ≤ 2) false R) :
    lhVal (2 : O) = 2 := by
  have h2A : (2 : O) < A :=
    ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self (veblen_isEps_nat 1 0))).trans
      ((forkBase_lt_gamma0 1).trans RnGammaZero.gamma0_lt_canonicalAnswer)
  have h := WilkenBridgeFirstBandNativeWalls.lhVal_succ_eq hR (j := 1)
    (by simpa only [one_add_one_eq_two] using h2A)
  rw [one_add_one_eq_two, lhVal_one_eq hR, one_add_one_eq_two] at h
  exact h

/-- `smallInterval_recurrence` preserves `NestedLimitForkBase R n m` strictly inside `(0, a)`. -/
theorem nestedLimitForkBase_shift {R : Rows} (hR : presents (· ≤ 2) false R) {a : O}
    (a1 : 1 < a) (aA : a < A) (ai : AddIndecomp a) (ka : kappaVal R a = a) (q : O) {n : ℕ} :
    ∀ {m : ℕ} {u y : O}, 0 < u → y < a → NestedLimitForkBase R n m u y →
      NestedLimitForkBase R n m (a * q + u) (a * q + y)
  | 0, _, _, hu, hy, hf => forkPos_shift hR a1 aA ai ka q hu hy hf
  | 1, u, y, hu, hy, ⟨b, hby, hf, h1⟩ =>
    ⟨a * q + b, (add_lt_add_iff_left _).2 hby,
      forkPos_shift hR a1 aA ai ka q hu (hby.trans hy) hf, by
        have h := (smallInterval_recurrence hR a1 aA ai q u y hu
          ((ForkPos.lt hf).trans hby).le (hy.le.trans_eq ka.symm)).1.2 h1
        simpa only [ka] using h⟩
  | m + 2, u, y, hu, hy, ⟨b, hby, hf, h1, c', b', huc', hI', hb'b⟩ =>
    ⟨a * q + b, (add_lt_add_iff_left _).2 hby,
      forkPos_shift hR a1 aA ai ka q hu (hby.trans hy) hf, by
        have h := (smallInterval_recurrence hR a1 aA ai q u y hu
          ((ForkPos.lt hf).trans hby).le (hy.le.trans_eq ka.symm)).1.2 h1
        simpa only [ka] using h,
      a * q + c', a * q + b',
      (add_lt_add_iff_left _).2 huc',
      nestedLimitForkBase_shift hR a1 aA ai ka q (hu.trans huc') ((hb'b.trans hby).trans hy) hI',
      (add_lt_add_iff_left _).2 hb'b⟩

/-- `smallInterval_recurrence` preserves `NestedLimitFork R n m k` strictly inside `(0, a)`. -/
theorem nestedLimitFork_shift {R : Rows} (hR : presents (· ≤ 2) false R) {a : O}
    (a1 : 1 < a) (aA : a < A) (ai : AddIndecomp a) (ka : kappaVal R a = a) (q : O)
    {n m : ℕ} :
    ∀ {k : ℕ} {u y : O}, 0 < u → y < a → NestedLimitFork R n m k u y →
      NestedLimitFork R n m k (a * q + u) (a * q + y)
  | 0, _, _, hu, hy, h => nestedLimitForkBase_shift hR a1 aA ai ka q hu hy h
  | _ + 1, _, _, hu, hy, ⟨hf, c', b', huc', hI', hb'y⟩ =>
    ⟨forkPos_shift hR a1 aA ai ka q hu hy hf,
      a * q + c', a * q + b',
      (add_lt_add_iff_left _).2 huc',
      nestedLimitFork_shift hR a1 aA ai ka q (hu.trans huc') (hb'y.trans hy) hI',
      (add_lt_add_iff_left _).2 hb'y⟩

/-- **Existence of `NestedLimitForkBase R n m` at every `φ(n + 1, ω * m)` (`n, m : ℕ`)**:
at `p = φ(n + 1, ω * m)`, there exist `0 < c₀ < e₀ ≤ lhVal p` satisfying
`NestedLimitForkBase R n m c₀ e₀`. -/
theorem exists_nestedLimitForkBase_at_veblen_omega_mul {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) :
    ∀ m : ℕ, ∃ c₀ e₀ : O, 0 < c₀ ∧ NestedLimitForkBase R n m c₀ e₀ ∧
      e₀ ≤ lhVal (veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O)))
  | 0 => by
    let d : O := ((n + 1 : ℕ) : O)
    let p : O := veblen d 0
    have pΓ : p < Γ₀ := (veblen_lt_forkBase_succ n (by
      simpa only [Nat.cast_zero, mul_zero, add_zero] using omega_mul_add_lt_forkBase_succ n 0 0)).trans
      (forkBase_lt_gamma0 (n + 1))
    have pA : p < A := pΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have pE : IsEps p := veblen_isEps_nat n 0
    have hμp : (ω : O) ^ d ≤ muVal R p :=
      native_mu_ge_veblen_below_A hR d (by dsimp only [d]; exact_mod_cast Nat.succ_pos n) 0 pA
    obtain ⟨hf, hle, _⟩ := forkPos_at_exact_power_block_explicit hR pΓ pE n hμp
    have hc_pos : 0 < p * (ω : O) ^ d :=
      mul_pos (one_lt_of_eps pE).pos (opow_pos _ omega0_pos)
    simpa only [Nat.cast_zero, mul_zero] using ⟨p * (ω : O) ^ d, p * (ω : O) ^ d + p * d, hc_pos, hf, hle⟩
  | 1 => by
    let d : O := ((n + 1 : ℕ) : O)
    let t : O := (ω : O) * ((1 : ℕ) : O)
    let p : O := veblen d t
    have ht_lt : t < forkBase (n + 1) :=
      (omega_mul_lt_omega_sq 1).trans (omega_sq_lt_forkBase_succ n)
    have pΓ : p < Γ₀ := (veblen_lt_forkBase_succ n ht_lt).trans (forkBase_lt_gamma0 (n + 1))
    have pA : p < A := pΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have pE : IsEps p := veblen_isEps_nat n t
    have kp : kappaVal R p = p :=
      (all_eps_below_gamma0_bridge hR pΓ pE).1.trans (all_eps_below_gamma0_bridge hR pΓ pE).2.1
    have hμp : (ω : O) ^ d ≤ muVal R p :=
      native_mu_ge_veblen_below_A hR d (by dsimp only [d]; exact_mod_cast Nat.succ_pos n) t pA
    obtain ⟨hf, _, _⟩ := forkPos_at_exact_power_block_explicit hR pΓ pE n hμp
    let c₀ : O := p * (ω : O) ^ d
    let b₀ : O := c₀ + p * d
    have hwall : b₀ + 1 ≤ lhVal p := by
      have h := finite_band_native_wall_lower hR n ht_lt
      dsimp only at h
      rw [logend_omega_mul_succ 0, lhVal_one_eq hR] at h
      exact h
    have h1c : R 1 c₀ (b₀ + 1) := by
      obtain ⟨p1, pi⟩ := admissible_epsilon pE
      have hsm : muVal R p < p := (all_eps_below_gamma0_bridge hR pΓ pE).2.2.2.1
      have hnu : nuVal R p ((ω : O) ^ d) = c₀ := by
        have h := nuVal_power_exact_of_small hR pA pE hsm
          (by dsimp only [d]; exact_mod_cast Nat.succ_pos n) hμp
        rwa [kp] at h
      have hV := nuVal_mem_nuSet hR p1 pA pi hμp
      have hlim := isLh_rowOne_eq_lhVal_of_dvd_min2 hR p1 pA pi hV.1 hV.2.1 hV.2.2
      rw [hnu] at hlim
      exact (laws hR).between hlim.1 (le_self_add.trans le_self_add) hwall
    have hc_pos : 0 < c₀ := mul_pos (one_lt_of_eps pE).pos (opow_pos _ omega0_pos)
    exact ⟨c₀, b₀ + 1, hc_pos, ⟨b₀, lt_add_one b₀, hf, h1c⟩, hwall⟩
  | m + 2 => by
    let d : O := ((n + 1 : ℕ) : O)
    let tPrev : O := (ω : O) * ((m + 1 : ℕ) : O)
    let t : O := (ω : O) * ((m + 2 : ℕ) : O)
    let pPrev : O := veblen d tPrev
    let p : O := veblen d t
    have ht_lt : t < forkBase (n + 1) :=
      (omega_mul_lt_omega_sq (m + 2)).trans (omega_sq_lt_forkBase_succ n)
    have hp_lt : pPrev < p :=
      veblen_right_strictMono d ((Ordinal.isNormal_mul_right omega0_pos).strictMono
        (by exact_mod_cast Nat.lt_succ_self (m + 1)))
    have pΓ : p < Γ₀ := (veblen_lt_forkBase_succ n ht_lt).trans (forkBase_lt_gamma0 (n + 1))
    have pA : p < A := pΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have pE : IsEps p := veblen_isEps_nat n t
    obtain ⟨p1, pi⟩ := admissible_epsilon pE
    have kp : kappaVal R p = p :=
      (all_eps_below_gamma0_bridge hR pΓ pE).1.trans (all_eps_below_gamma0_bridge hR pΓ pE).2.1
    have hμp : (ω : O) ^ d ≤ muVal R p :=
      native_mu_ge_veblen_below_A hR d (by dsimp only [d]; exact_mod_cast Nat.succ_pos n) t pA
    obtain ⟨hf, _, _⟩ := forkPos_at_exact_power_block_explicit hR pΓ pE n hμp
    obtain ⟨c₁, e₁, hc₁_pos, hI₁, he₁_le⟩ :=
      exists_nestedLimitForkBase_at_veblen_omega_mul hR n (m + 1)
    have he₁_lt_p : e₁ < p :=
      he₁_le.trans_lt ((lhVal_lt_kappaVal_of_lt hR hp_lt pA).trans_eq kp)
    let c₀ : O := p * (ω : O) ^ d
    let b₀ : O := c₀ + p * d
    have hwall : b₀ + 1 ≤ lhVal p := by
      have h := finite_band_native_wall_lower hR n ht_lt
      dsimp only at h
      rw [logend_omega_mul_succ (m + 1), lhVal_one_eq hR] at h
      exact h
    have h1c : R 1 c₀ (b₀ + 1) := by
      have hsm : muVal R p < p := (all_eps_below_gamma0_bridge hR pΓ pE).2.2.2.1
      have hnu : nuVal R p ((ω : O) ^ d) = c₀ := by
        have h := nuVal_power_exact_of_small hR pA pE hsm
          (by dsimp only [d]; exact_mod_cast Nat.succ_pos n) hμp
        rwa [kp] at h
      have hV := nuVal_mem_nuSet hR p1 pA pi hμp
      have hlim := isLh_rowOne_eq_lhVal_of_dvd_min2 hR p1 pA pi hV.1 hV.2.1 hV.2.2
      rw [hnu] at hlim
      exact (laws hR).between hlim.1 (le_self_add.trans le_self_add) hwall
    have hc₀_pos : 0 < c₀ := mul_pos p1.pos (opow_pos _ omega0_pos)
    have hI_shift : NestedLimitForkBase R n (m + 1) (c₀ + c₁) (c₀ + e₁) :=
      nestedLimitForkBase_shift hR p1 pA pi kp ((ω : O) ^ d) hc₁_pos he₁_lt_p hI₁
    have hc₀_lt : c₀ < c₀ + c₁ := lt_add_of_pos_right c₀ hc₁_pos
    have he₁_lt_b₀ : c₀ + e₁ < b₀ := by
      have hp_le : p ≤ p * d :=
        Ordinal.le_mul_left p (by dsimp only [d]; exact_mod_cast Nat.succ_pos n)
      exact (add_lt_add_iff_left c₀).2 (he₁_lt_p.trans_le hp_le)
    exact ⟨c₀, b₀ + 1, hc₀_pos,
      ⟨b₀, lt_add_one b₀, hf, h1c, c₀ + c₁, c₀ + e₁, hc₀_lt, hI_shift, he₁_lt_b₀⟩, hwall⟩

/-- **Existence of `NestedLimitFork R n m k` at every `φ(n + 1, ω * m + k)` (`n, m, k : ℕ`)**:
at `p = φ(n + 1, ω * m + k)`, there exist `0 < c₀ < e₀ ≤ lhVal p` satisfying
`NestedLimitFork R n m k c₀ e₀`. -/
theorem exists_nestedLimitFork_at_veblen_omega_mul_add {R : Rows}
    (hR : presents (· ≤ 2) false R) (n m : ℕ) :
    ∀ k : ℕ, ∃ c₀ e₀ : O, 0 < c₀ ∧ NestedLimitFork R n m k c₀ e₀ ∧
      e₀ ≤ lhVal (veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + (k : O)))
  | 0 => by
    simpa only [NestedLimitFork, Nat.cast_zero, add_zero] using
      exists_nestedLimitForkBase_at_veblen_omega_mul hR n m
  | k + 1 => by
    let d : O := ((n + 1 : ℕ) : O)
    let tPrev : O := (ω : O) * (m : O) + (k : O)
    let t : O := (ω : O) * (m : O) + ((k + 1 : ℕ) : O)
    let pPrev : O := veblen d tPrev
    let p : O := veblen d t
    have hp_lt : pPrev < p :=
      veblen_right_strictMono d ((add_lt_add_iff_left _).2 (by rw [Nat.cast_succ]; exact lt_add_one _))
    have ht_lt : t < forkBase (n + 1) := omega_mul_add_lt_forkBase_succ n m (k + 1)
    have pΓ : p < Γ₀ := (veblen_lt_forkBase_succ n ht_lt).trans (forkBase_lt_gamma0 (n + 1))
    have pA : p < A := pΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
    have pE : IsEps p := veblen_isEps_nat n t
    obtain ⟨p1, pi⟩ := admissible_epsilon pE
    have kp : kappaVal R p = p :=
      (all_eps_below_gamma0_bridge hR pΓ pE).1.trans (all_eps_below_gamma0_bridge hR pΓ pE).2.1
    have hμp : (ω : O) ^ d ≤ muVal R p :=
      native_mu_ge_veblen_below_A hR d (by dsimp only [d]; exact_mod_cast Nat.succ_pos n) t pA
    obtain ⟨hf, hle, _⟩ := forkPos_at_exact_power_block_explicit hR pΓ pE n hμp
    obtain ⟨c₁, e₁, hc₁_pos, hI₁, he₁_le⟩ :=
      exists_nestedLimitFork_at_veblen_omega_mul_add hR n m k
    have he₁_lt_p : e₁ < p :=
      he₁_le.trans_lt ((lhVal_lt_kappaVal_of_lt hR hp_lt pA).trans_eq kp)
    let c₀ : O := p * (ω : O) ^ d
    let b₀ : O := c₀ + p * d
    have hc₀_pos : 0 < c₀ := mul_pos p1.pos (opow_pos _ omega0_pos)
    have hI_shift : NestedLimitFork R n m k (c₀ + c₁) (c₀ + e₁) :=
      nestedLimitFork_shift hR p1 pA pi kp ((ω : O) ^ d) hc₁_pos he₁_lt_p hI₁
    have hc₀_lt : c₀ < c₀ + c₁ := lt_add_of_pos_right c₀ hc₁_pos
    have he₁_lt_b₀ : c₀ + e₁ < b₀ := by
      have hp_le : p ≤ p * d :=
        Ordinal.le_mul_left p (by dsimp only [d]; exact_mod_cast Nat.succ_pos n)
      exact (add_lt_add_iff_left c₀).2 (he₁_lt_p.trans_le hp_le)
    exact ⟨c₀, b₀, hc₀_pos, ⟨hf, c₀ + c₁, c₀ + e₁, hc₀_lt, hI_shift, he₁_lt_b₀⟩, hle⟩

/-! ### Section 3: Unconditional `GapMuBound R n (φ(n + 1, ω^2))` for Every `n ≥ 1` -/

/-- **Unconditional gap `μ`-bound across every interval `(φ(n + 1, ω * m + k), φ(n + 1, ω * m + k + 1))`**:
for every `n ≥ 1`, every `m, k : ℕ`, and every epsilon ordinal `a` with
`φ(n + 1, ω * m + k) < a < φ(n + 1, ω * m + k + 1)`, `muVal R a < ω ^ (n + 1)`. -/
theorem native_mu_lt_power_between_omega_mul_add_succ {R : Rows}
    (hR : presents (· ≤ 2) false R) (n : ℕ) (hn : 1 ≤ n) (m k : ℕ) {a : O}
    (ha_lo : veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + (k : O)) < a)
    (ha_hi : a < veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + ((k + 1 : ℕ) : O)))
    (ep : IsEps a) :
    muVal R a < (ω : O) ^ ((n + 1 : ℕ) : O) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let d : O := ((j + 1 + 1 : ℕ) : O)
  have aΓ : a < Γ₀ :=
    (ha_hi.trans (veblen_lt_forkBase_succ (j + 1) (omega_mul_add_lt_forkBase_succ (j + 1) m (k + 1)))).trans
      (forkBase_lt_gamma0 (j + 2))
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  obtain ⟨a1, ai⟩ := admissible_epsilon ep
  have ap : 0 < a := a1.pos
  have ka : kappaVal R a = a :=
    (all_eps_below_gamma0_bridge hR aΓ ep).1.trans (all_eps_below_gamma0_bridge hR aΓ ep).2.1
  by_contra! hge
  obtain ⟨hf, _, h1ac⟩ := forkPos_at_exact_power_block_explicit hR aΓ ep (j + 1) hge
  let c : O := a * (ω : O) ^ d
  let b : O := c + a * d
  obtain ⟨c₀, e₀, hc₀_pos, hI₀, he₀_le⟩ :=
    exists_nestedLimitFork_at_veblen_omega_mul_add hR (j + 1) m k
  have he₀_lt_a : e₀ < a :=
    he₀_le.trans_lt ((lhVal_lt_kappaVal_of_lt hR ha_lo aA).trans_eq ka)
  let sb : ETm2 := .inLimFork (j + 1) m k (.veb 0 .nil .nil)
  have hsb_val : valE2 sb = veblen d ((ω : O) * (m : O) + (k : O)) + 1 := by
    simp [sb, d, valE2, veblen_zero_apply]
  have hωd_lim : IsSuccLimit ((ω : O) ^ d) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (by dsimp only [d]; exact_mod_cast (Nat.succ_pos (j + 1)).ne')
  have hsb_c : ∀ w < c, ∃ z < c, CovE2 R sb w z := by
    intro w hw
    let q : O := w / a + 1
    have hw_lt_aq : w < a * q :=
      (Ordinal.lt_mul_iff_div_lt ap.ne').2 (lt_add_one (w / a))
    have hdiv_lt : w / a < (ω : O) ^ d :=
      (Ordinal.lt_mul_iff_div_lt ap.ne').1 hw
    have hq_lt : q < (ω : O) ^ d := hωd_lim.add_one_lt hdiv_lt
    have hq1_lt : q + 1 < (ω : O) ^ d := hωd_lim.add_one_lt hq_lt
    have hI' : NestedLimitFork R (j + 1) m k (a * q + c₀) (a * q + e₀) :=
      nestedLimitFork_shift hR a1 aA ai ka q hc₀_pos he₀_lt_a hI₀
    have ha_lim : IsSuccLimit a := NativeMuFirstLevel.eps_limit ep ap
    have he'_lt_next : (a * q + e₀) + 1 < a * (q + 1) := by
      rw [add_assoc, mul_add_one a q]
      exact (add_lt_add_iff_left (a * q)).2 (ha_lim.add_one_lt he₀_lt_a)
    have hz_lt_c : (a * q + e₀) + 1 < c :=
      he'_lt_next.trans ((Ordinal.isNormal_mul_right ap).strictMono hq1_lt)
    have hwc' : w < a * q + c₀ := hw_lt_aq.trans (lt_add_of_pos_right _ hc₀_pos)
    have hC1 : CovE2 R (.veb 0 .nil .nil) (a * q + e₀) ((a * q + e₀) + 1) :=
      ⟨(a * q + e₀) + 1, ⟨(a * q + e₀) + 1, lt_add_one _, le_rfl, rowOne_refl hR _⟩, le_rfl⟩
    exact ⟨(a * q + e₀) + 1, hz_lt_c, a * q + e₀, ⟨a * q + c₀, hwc', hI'⟩, hC1⟩
  have hsb_b : ∀ w < b, ∃ z < b, CovE2 R sb w z :=
    (CovE2.ex sb).lift hR (ForkPos.rowTwo hf) hsb_c
  have hiter := fork_iter_cofinal_E2 hR hf ⟨hsb_c, hsb_b⟩
  have hbound : ∀ r : ℕ, (veblen ((j + 1 : ℕ) : O))^[r]
      (veblen d ((ω : O) * (m : O) + (k : O)) + 1) ≤ a := by
    intro r
    cases r with
    | zero =>
      simp only [Function.iterate_zero_apply]
      exact (NativeMuFirstLevel.eps_limit ep ap).add_one_lt ha_lo |>.le
    | succ r =>
      have h0c : (0 : O) < c := ap.trans_le (Ordinal.le_mul_left a (opow_pos _ omega0_pos))
      obtain ⟨z, hza, hCz⟩ :=
        (CovE2.ex (iterVebE2 (j + 1) sb (r + 1))).reflect hR h1ac ap ((hiter (r + 1)).1 0 h0c)
      rcases hCz with ⟨e, ⟨x, _, hPat⟩, hez⟩
      have hle : veblen ((j : O) + 1) (valE2 (iterVebE2 (j + 1) sb r)) ≤ x :=
        veblen_le_source_E2 hR hPat
      have hx_lt_a : x < a := ((PatPosE2.lt hPat).trans_le hez).trans hza
      rw [valE2_iterVebE2, hsb_val] at hle
      have hcast : ((j : O) + 1) = ((j + 1 : ℕ) : O) := by simp [Nat.cast_succ]
      rw [hcast, ← Function.iterate_succ_apply' (veblen ((j + 1 : ℕ) : O))] at hle
      exact hle.trans hx_lt_a.le
  have hvk1_le : veblen d ((ω : O) * (m : O) + ((k + 1 : ℕ) : O)) ≤ a := by
    have hcast : d = ((j + 1 : ℕ) : O) + 1 := by simp [d, Nat.cast_succ]
    have hcast_k : (ω : O) * (m : O) + ((k + 1 : ℕ) : O) =
        Order.succ ((ω : O) * (m : O) + (k : O)) := by
      rw [Nat.cast_succ, ← add_assoc, Order.succ_eq_add_one]
    rw [hcast, hcast_k, veblen_add_one, deriv_succ]
    refine Ordinal.nfp_le_iff.2 fun r => ?_
    have h0 : deriv (veblen ((j + 1 : ℕ) : O)) ((ω : O) * (m : O) + (k : O)) =
        veblen d ((ω : O) * (m : O) + (k : O)) := by
      rw [← veblen_add_one, ← hcast]
    rw [h0, Order.succ_eq_add_one]
    exact hbound r
  exact ha_hi.not_ge hvk1_le

private theorem exists_omega_mul_add_bracket_of_lt_veblen_omega_sq (n : ℕ) {β : O}
    (hge : forkBase n ≤ β) (hhi : β < veblen ((n + 1 : ℕ) : O) ((ω : O) ^ (2 : O))) :
    ∃ m k : ℕ, veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + (k : O)) ≤ β ∧
      β < veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + ((k + 1 : ℕ) : O)) := by
  have hω2_lim : IsSuccLimit ((ω : O) ^ (2 : O)) :=
    isSuccLimit_opow_left isSuccLimit_omega0 (by norm_num)
  have hex_m : ∃ m : ℕ, β < veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O)) := by
    rw [(isNormal_veblen ((n + 1 : ℕ) : O)).apply_of_isSuccLimit hω2_lim,
      Ordinal.lt_iSup_iff] at hhi
    obtain ⟨⟨γ, hγ⟩, hβγ⟩ := hhi
    have hγ' : γ < (ω : O) * (ω : O) := by
      rwa [show (2 : O) = (1 : O) + 1 by norm_num, opow_add, opow_one] at hγ
    have hdiv : γ / ω < ω := (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).1 hγ'
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.1 hdiv
    have hγ_lt : γ < (ω : O) * ((m + 1 : ℕ) : O) :=
      (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).2 (by rw [hm, Nat.cast_succ]; exact lt_add_one _)
    exact ⟨m + 1, hβγ.trans (veblen_right_strictMono _ hγ_lt)⟩
  let m₀ := Nat.find hex_m
  have hm₀ : β < veblen ((n + 1 : ℕ) : O) ((ω : O) * (m₀ : O)) := Nat.find_spec hex_m
  cases hm_eq : m₀ with
  | zero =>
    rw [hm_eq, Nat.cast_zero, mul_zero] at hm₀
    exact absurd hge hm₀.not_ge
  | succ m =>
    have hβ_ge_m : veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O)) ≤ β :=
      not_lt.1 (Nat.find_min hex_m (by omega))
    have hβ_lt_m1 : β < veblen ((n + 1 : ℕ) : O) ((ω : O) * ((m + 1 : ℕ) : O)) := hm_eq ▸ hm₀
    have hlim_m1 : IsSuccLimit ((ω : O) * ((m + 1 : ℕ) : O)) :=
      Ordinal.isSuccLimit_mul_left isSuccLimit_omega0 (by exact_mod_cast Nat.succ_pos m)
    have hex_k : ∃ k : ℕ, β < veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + (k : O)) := by
      rw [(isNormal_veblen ((n + 1 : ℕ) : O)).apply_of_isSuccLimit hlim_m1,
        Ordinal.lt_iSup_iff] at hβ_lt_m1
      obtain ⟨⟨γ, hγ⟩, hβγ⟩ := hβ_lt_m1
      have hγ' : γ < (ω : O) * (m : O) + ω := by
        simpa only [Nat.cast_succ, mul_add_one] using Set.mem_Iio.1 hγ
      rcases lt_add_cases hγ' with hlt | ⟨δ, hδ, rfl⟩
      · exact ⟨0, hβγ.trans (veblen_right_strictMono _ (by simpa only [Nat.cast_zero, add_zero] using hlt))⟩
      · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hδ
        exact ⟨k + 1, hβγ.trans (veblen_right_strictMono _
          ((add_lt_add_iff_left _).2 (by rw [Nat.cast_succ]; exact lt_add_one _)))⟩
    let k₀ := Nat.find hex_k
    have hk₀ : β < veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + (k₀ : O)) := Nat.find_spec hex_k
    cases hk_eq : k₀ with
    | zero =>
      rw [hk_eq, Nat.cast_zero, add_zero] at hk₀
      exact absurd hβ_ge_m hk₀.not_ge
    | succ k =>
      have hβ_ge_k : veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + (k : O)) ≤ β :=
        not_lt.1 (Nat.find_min hex_k (by omega))
      exact ⟨m, k, hβ_ge_k, hk_eq ▸ hk₀⟩

/-- **Unconditional `GapMuBound R n (φ(n + 1, ω^2))` for EVERY `n ≥ 1`**:
no epsilon ordinal `< φ(n + 1, ω^2)` outside `Set.range (veblen (n + 1))` attains
`muVal R β = ω ^ (n + 1)`. -/
theorem gapMuBound_at_veblen_omega_sq {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    GapMuBound R n (veblen ((n + 1 : ℕ) : O) ((ω : O) ^ (2 : O))) := by
  intro β hβ ep hμ
  rcases lt_or_ge β (forkBase n) with hlt | hge
  · exact absurd hμ (native_mu_lt_power_below_forkBase hR ep n hlt).ne
  · obtain ⟨m, k, hlo, hhi⟩ := exists_omega_mul_add_bracket_of_lt_veblen_omega_sq n hge hβ
    rcases hlo.eq_or_lt with rfl | hstrict
    · exact ⟨(ω : O) * (m : O) + (k : O), rfl⟩
    · exact absurd hμ
        (native_mu_lt_power_between_omega_mul_add_succ hR n hn m k hstrict hhi ep).ne

/-- Unconditional `GapMuBound R n (φ(n + 1, ω * m + k))` for every `n ≥ 1`, `m, k : ℕ`. -/
theorem gapMuBound_at_veblen_omega_mul_add {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) (m k : ℕ) :
    GapMuBound R n (veblen ((n + 1 : ℕ) : O) ((ω : O) * (m : O) + (k : O))) :=
  fun β hβ => gapMuBound_at_veblen_omega_sq hR n hn β
    (hβ.trans (veblen_right_strictMono _ (omega_mul_add_lt_omega_sq m k)))

/-! ### Section 4: Unconditional Resolution of `ε_(φ(2, ω) + ω)` & Full 5-Way Agreement Through `φ(n + 1, ω^2)` -/

/-- **Unconditional exact `κ`/`μ`/`ν` agreement across every non-`φ(2, ·)` epsilon `< φ(2, ω^2)`**:
for every epsilon ordinal `a < φ(2, ω^2)` outside `Set.range (veblen 2)`,
`kappaVal R a = fixedOps.kappa [] a = a`, `muVal R a = ω = muBase 1 a`, and
`∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ`. -/
theorem below_phi_two_omega_sq_nonfixed_mu_eq_omega {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (ha : a < veblen 2 ((ω : O) ^ (2 : O))) (ep : IsEps a)
    (hnf : a ∉ Set.range (veblen 2)) :
    kappaVal R a = fixedOps.kappa [] a ∧
    fixedOps.kappa [] a = a ∧
    muVal R a = ω ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ ω, nuVal R a ξ = fixedOps.nu [a] ξ) := by
  have ha_lt_fb : a < forkBase 2 :=
    ha.trans (veblen_lt_forkBase_succ 1 (omega_sq_lt_forkBase_succ 1))
  have aΓ : a < Γ₀ := ha_lt_fb.trans (forkBase_lt_gamma0 2)
  have aA : a < A := aΓ.trans RnGammaZero.gamma0_lt_canonicalAnswer
  have hbridge := all_eps_below_gamma0_bridge hR aΓ ep
  have hμ_lt : muVal R a < (ω : O) ^ (2 : O) := by
    rcases lt_or_ge a (forkBase 1) with hlt | hge
    · simpa only [show ((1 + 1 : ℕ) : O) = 2 by norm_num] using
        native_mu_lt_power_below_forkBase hR ep 1 hlt
    · obtain ⟨m, k, hlo, hhi⟩ := exists_omega_mul_add_bracket_of_lt_veblen_omega_sq 1 hge
        (by simpa only [show ((1 + 1 : ℕ) : O) = 2 by norm_num] using ha)
      rcases hlo.eq_or_lt with rfl | hstrict
      · exact absurd ⟨(ω : O) * (m : O) + (k : O), by simp⟩ hnf
      · simpa only [show ((1 + 1 : ℕ) : O) = 2 by norm_num] using
          native_mu_lt_power_between_omega_mul_add_succ hR 1 le_rfl m k hstrict hhi ep
  obtain ⟨η, ηp, hη⟩ := muVal_exists_opow hR aA ep
  have hη_ge : (1 : O) ≤ η := Order.one_le_iff_pos.2 ηp
  have hη_lt : η < 2 := (opow_lt_opow_iff_right one_lt_omega0).1 (hη ▸ hμ_lt)
  have hη_eq : η = 1 := le_antisymm
    (Order.lt_add_one_iff.1 (by simpa only [one_add_one_eq_two] using hη_lt)) hη_ge
  have hμ_eq : muVal R a = ω := by rw [hη, hη_eq, opow_one]
  have hμW_le : muBase 1 a ≤ ω := hμ_eq ▸ hbridge.2.2.1
  have hμW_ge : (ω : O) ≤ muBase 1 a := by
    obtain ⟨γ, _, gp, _, _, hμW, _, _⟩ := all_eps_below_gamma0_repaired_global_wall aΓ ep
    rw [hμW]
    simpa only [opow_one] using opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 gp)
  have hμW_eq : muBase 1 a = ω := le_antisymm hμW_le hμW_ge
  refine ⟨hbridge.1, hbridge.2.1, hμ_eq, hμ_eq.trans hμW_eq.symm, ?_⟩
  intro ξ hξ
  exact hbridge.2.2.2.2.1 ξ (hμW_eq.symm ▸ hξ)

/-- **Unconditional resolution of the `A-R2189` frontier `ε_(φ(2, ω) + ω)`**:
at `e = ε_(φ(2, ω) + ω)`, all four properties hold unconditionally in pure `R₂`:
`muVal R e = ω`, `lhVal e = e * (ω + 1) + 1`, `ExactWall e`, and `Agreement R e`. -/
theorem phi_two_omega_plus_omega_unconditional {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := ε_ (phi2Omega + ω)
    muVal R e = ω ∧
    lhVal e = e * (ω + 1) + 1 ∧
    ExactWall e ∧
    Agreement R e := by
  dsimp only
  let e := ε_ (phi2Omega + ω)
  have he_eq : e = veblen 1 (phi2Omega + ω) := (HeightThetaGammaZero.veblen_one_eq_epsilon _).symm
  have he_lo : phi2Omega < e := by
    have h1 : phi2Omega < phi2Omega + ω := lt_add_of_pos_right _ omega0_pos
    rw [he_eq]
    exact h1.trans_le ((veblen_right_strictMono 1).id_le _)
  have he_hi : e < veblen 2 (ω + 1) := by
    have hφ1 : veblen 2 (ω + 1) = veblen 1 (veblen 2 (ω + 1)) :=
      (veblen_veblen_of_lt one_lt_two (ω + 1)).symm
    have hlt : phi2Omega + ω < veblen 2 (ω + 1) := by
      have hlo : phi2Omega < veblen 2 (ω + 1) :=
        veblen_right_strictMono 2 (lt_add_one ω)
      have hω : (ω : O) < veblen 2 (ω + 1) :=
        (omega0_le_of_opow_self (veblen_isEps_nat 1 ω)).trans_lt hlo
      have hprin : IsPrincipal (· + ·) (veblen 2 (ω + 1)) := by
        have heps : (ω : O) ^ veblen 2 (ω + 1) = veblen 2 (ω + 1) := veblen_isEps_nat 1 (ω + 1)
        rw [← heps]
        exact isPrincipal_add_omega0_opow _
      exact hprin hlo hω
    rw [he_eq, hφ1]
    exact veblen_right_strictMono 1 hlt
  have hnf : e ∉ Set.range (veblen 2) := by
    rintro ⟨t, ht⟩
    have ht_gt : (ω : O) < t := (veblen_right_strictMono 2).lt_iff_lt.1 (ht.symm ▸ he_lo)
    have ht_lt : t < ω + 1 := (veblen_right_strictMono 2).lt_iff_lt.1 (ht.symm ▸ he_hi)
    exact (Order.lt_add_one_iff.1 ht_lt).not_gt ht_gt
  have he_lt_sq : e < veblen 2 ((ω : O) ^ (2 : O)) :=
    he_hi.trans (veblen_right_strictMono 2 (by
      simpa only [Nat.cast_one, mul_one] using omega_mul_add_lt_omega_sq 1 1))
  have hμ : muVal R e = ω :=
    (below_phi_two_omega_sq_nonfixed_mu_eq_omega hR he_lt_sq (omega0_opow_epsilon _) hnf).2.2.1
  have h4 := phi_two_omega_plus_omega_four_way_equivalence hR
  dsimp only at h4
  have hlh : lhVal e = e * (ω + 1) + 1 := h4.1.1 hμ
  have hew : ExactWall e := h4.2.1.1 hlh
  have hag : Agreement R e := h4.2.2.1 hew
  exact ⟨hμ, hlh, hew, hag⟩

/-- **Unconditional full 5-way agreement and exact native wall at every `φ(n + 1, ω * m + k)` (`n ≥ 1, m, k : ℕ`)**:
exact `κ`, `μ`, full `ν`, `ExactWall`, exact native wall
`lhVal a = a * ω^(n + 1) + a * (n + 1) + (if m > 0 ∧ k = 0 then 1 else 0)`,
exact terminal `lh2`, and `WilkenLocation.Agreement R a`. -/
theorem finite_band_omega_mul_add_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) (m k : ℕ) :
    let d : O := ((n + 1 : ℕ) : O)
    let a := veblen d ((ω : O) * (m : O) + (k : O))
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    ExactWall a ∧
    lhVal a = a * (ω : O) ^ d + a * d + (if 0 < m ∧ k = 0 then 1 else 0) ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ d + a * d ∧
    Agreement R a := by
  dsimp only
  cases k with
  | zero =>
    cases m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero, lt_self_iff_false, false_and, ↓reduceIte]
      have h := WilkenBridgeNestedForkGapMu.finite_band_nat_full_agreement hR n hn 0
      simpa only [Nat.cast_zero] using h
    | succ m' =>
      simp only [Nat.cast_zero, add_zero, Nat.succ_pos, true_and, ↓reduceIte]
      have ht : (ω : O) * ((m' + 1 : ℕ) : O) < forkBase (n + 1) :=
        (omega_mul_lt_omega_sq (m' + 1)).trans (omega_sq_lt_forkBase_succ n)
      have hGap : GapMuBound R n (veblen ((n + 1 : ℕ) : O) ((ω : O) * ((m' + 1 : ℕ) : O))) := by
        simpa only [Nat.cast_zero, add_zero] using
          gapMuBound_at_veblen_omega_mul_add hR n hn (m' + 1) 0
      have hlog : logend ((ω : O) * ((m' + 1 : ℕ) : O)) = 1 := logend_omega_mul_succ m'
      have h1lt : (1 : O) < veblen 2 0 := one_lt_of_eps (veblen_isEps_nat 1 0)
      have hLog : ExactWall (logend ((ω : O) * ((m' + 1 : ℕ) : O))) := by
        rw [hlog]; exact (WilkenBridgeFirstBandNativeWalls.below_phi_two_unconditional hR 1 h1lt).2
      have hF := finite_band_full_agreement_of_gapMu hR n ht hGap hLog
      have hlh := finite_band_native_wall_exact_of_gapMu hR n _ ht hGap
      dsimp only at hlh
      rw [hlog, lhVal_one_eq hR] at hlh
      exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hlh, hF.2.2.2.2.1, hF.2.2.2.2.2⟩
  | succ s =>
    simp only [Nat.succ_ne_zero, and_false, ↓reduceIte, add_zero]
    have hs1 : ((ω : O) * (m : O) + (s : O)) + 1 < forkBase (n + 1) := by
      rw [add_assoc, ← Nat.cast_succ]
      exact omega_mul_add_lt_forkBase_succ n m (s + 1)
    have hGap : GapMuBound R n (veblen ((n + 1 : ℕ) : O) (((ω : O) * (m : O) + (s : O)) + 1)) := by
      rw [add_assoc, ← Nat.cast_succ]
      exact gapMuBound_at_veblen_omega_mul_add hR n hn m (s + 1)
    have hF := finite_band_succ_full_agreement_of_gapMu hR n hs1 hGap
    simpa only [add_assoc, ← Nat.cast_succ] using hF

/-- **Unconditional full 5-way agreement and exact `+ 2` native wall at every `φ(n + 1, ω^2)` (`n ≥ 1`)**:
`lhVal (φ(n + 1, ω^2)) = φ(n + 1, ω^2) * ω^(n + 1) + φ(n + 1, ω^2) * (n + 1) + 2`,
together with exact `κ`, `μ`, full `ν`, `ExactWall`, exact `lh2`, and `WilkenLocation.Agreement`. -/
theorem finite_band_omega_sq_full_agreement {R : Rows} (hR : presents (· ≤ 2) false R)
    (n : ℕ) (hn : 1 ≤ n) :
    let d : O := ((n + 1 : ℕ) : O)
    let a := veblen d ((ω : O) ^ (2 : O))
    kappaVal R a = fixedOps.kappa [] a ∧
    muVal R a = muBase 1 a ∧
    (∀ ξ ≤ muVal R a, nuVal R a ξ = fixedOps.nu [a] ξ) ∧
    ExactWall a ∧
    lhVal a = a * (ω : O) ^ d + a * d + 2 ∧
    lh2 R (nuVal R a (muVal R a)) = a * (ω : O) ^ d + a * d ∧
    Agreement R a := by
  dsimp only
  have hω2lt : (ω : O) ^ (2 : O) < forkBase (n + 1) := omega_sq_lt_forkBase_succ n
  have hGap := gapMuBound_at_veblen_omega_sq hR n hn
  have h2lt : (2 : O) < veblen 2 0 :=
    (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self (veblen_isEps_nat 1 0))
  have hLog : ExactWall (logend ((ω : O) ^ (2 : O))) := by
    rw [logend_omega_sq]
    exact (WilkenBridgeFirstBandNativeWalls.below_phi_two_unconditional hR 2 h2lt).2
  have hF := finite_band_full_agreement_of_gapMu hR n hω2lt hGap hLog
  have hlh := finite_band_native_wall_exact_of_gapMu hR n _ hω2lt hGap
  dsimp only at hlh
  rw [logend_omega_sq, lhVal_two_eq hR] at hlh
  exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hlh, hF.2.2.2.2.1, hF.2.2.2.2.2⟩

/-! ### Section 5: `R1Calculator` `< ε₀` Kernel Checks (`by decide`) -/

section R1CalculatorChecks
open R1Calculator

private def n0 : NONote := NONote.ofNat 0
private def n1 : NONote := NONote.ofNat 1
private def n2 : NONote := NONote.ofNat 2
private def nW : NONote := NONote.oadd n1 1 0 ONote.NFBelow.zero
private def nW1 : NONote := nW + n1
private def nW2 : NONote := NONote.oadd n1 2 0 ONote.NFBelow.zero
private def nW2_1 : NONote := nW2 + n1
private def nWSq : NONote := NONote.oadd n2 1 0 ONote.NFBelow.zero
private def nWSq2 : NONote := nWSq + n2

theorem r1calc_nat_endpoints :
    endpoint n0.val = n0.val ∧ endpoint n1.val = n1.val ∧ endpoint n2.val = n2.val := by decide

theorem r1calc_omega_wall :
    endpoint nW.val = nW1.val ∧ intervalCheck nW nW1 = true := by decide

theorem r1calc_omega_mul_two_wall :
    endpoint nW2.val = nW2_1.val ∧ intervalCheck nW2 nW2_1 = true := by decide

theorem r1calc_omega_sq_wall :
    endpoint nWSq.val = nWSq2.val ∧ intervalCheck nWSq nWSq2 = true := by decide

end R1CalculatorChecks

#print axioms nestedLimitFork_step
#print axioms nestedLimitFork_bootstrap
#print axioms domE2
#print axioms rankE2
#print axioms veblen_le_source_E2
#print axioms exists_nestedLimitForkBase_at_veblen_omega_mul
#print axioms exists_nestedLimitFork_at_veblen_omega_mul_add
#print axioms native_mu_lt_power_between_omega_mul_add_succ
#print axioms gapMuBound_at_veblen_omega_sq
#print axioms gapMuBound_at_veblen_omega_mul_add
#print axioms below_phi_two_omega_sq_nonfixed_mu_eq_omega
#print axioms phi_two_omega_plus_omega_unconditional
#print axioms finite_band_omega_mul_add_full_agreement
#print axioms finite_band_omega_sq_full_agreement
#print axioms r1calc_nat_endpoints
#print axioms r1calc_omega_wall
#print axioms r1calc_omega_mul_two_wall
#print axioms r1calc_omega_sq_wall

end
end LogicUnity.CrossRepo.WilkenBridgeLimitForkOmegaSqGapMu
