import LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift
import LogicUnity.CrossRepo.GeminiRecoverTowerMonoidMulti

/-!
# RECOVER: Universal Black-Box Active Lower-Critical Lifting Theorem (`[Finite I]`) and Multi-Block Active Tower-Monoid Invariance

This file proves:

1. **Remainder-Separated Ordinal Scaling Family (`scalePtN`)**:
   For any critical point `c` in `V_o` and any `n : ℕ`, the map
   `scalePtN hc n y := (c * ω) * y + c * (n + 1)`
   is strictly monotone, `≥ y`, preserves `< K` for every critical point `K > c`, commutes with
   every strong mover `v` with `c < crit v`, kills every strong mover `h` with `crit h ≤ c` on
   its range, and has pairwise disjoint ranges as `n` varies over `ℕ`.

2. **Universal Black-Box Active Lower-Critical Lifting Theorem (`[Finite I]`)**:
   Given an upper-critical code set `W_high` (`w_hi ∈ W_high`, all crits `≥ crit w_hi`) that is
   `[Finite I]`-invariant and a finite lower-critical code set `W_low` (all crits `< crit w_hi`)
   with `[Finite I]`-invariant bounded realizations below `crit w_hi`, the union `W_low ∪ W_high`
   is `[Finite I]`-invariant on every pattern `P` whose strict `W_low`-move edges
   do not land in the `w_hi`-moved region (strictly generalizing `GeminiRecoverPassiveLowerLift`
   from passive `W_low` to fully active `W_low`). The same proof preserves any upper critical
   bound `crit w_top`, enabling multi-block induction.

3. **Exact Bounded Realization for `IsTowerMonoid w` below Any Critical Point**:
   Every finite pattern realized by `IsTowerMonoid w` below a critical point `crit w_top` in `z`
   is realized by `IsTowerMonoid w` below `crit w_top` in `z'`, proved via critical-point closure
   of the polynomial primitives `primPoly` from `GeminiRecoverTowerMonoidMulti`.

4. **All-`n` Multi-Point Invariance for Active Two-Block and `m`-Block Tower Monoids** (header corrected when filed,
   N:integrate-gemini-12: under the condition on `P` of (2), for each two neighbouring blocks, and with critical points of a block
   below the word of the next; `hno_high_move`, `ChainNoHighMove`, `ValidTowerChain`):
   Combining (2) and (3) yields all-`n` `[Finite I]` pattern invariance for active
   two-block unions `W_lo ∪ W_hi`, arbitrary finite chains `W_0 ∪ ... ∪ W_{m-1}` of active
   tower-monoid blocks, and their left-application prefix lifts `appPrefixList l '' (W_lo ∪ W_hi)`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverTowerMonoid GeminiRecoverSelfAppSemigroup
open GeminiRecoverBandSeparatedPowers GeminiRecoverAppPrefixCancel
open GeminiRecoverTowerMonoidMulti GeminiRecoverPassiveLowerLift
open scoped Classical

universe u v w

/-! ## Section 1. Remainder-Separated Ordinal Scaling Family `scalePtN` -/

section ScalingFamily

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

theorem mul_nat_succ_lt_mul_omega {c : Set.Iio o} (hc : IsCrit ho c) (n : ℕ) :
    c.val * ((n + 1 : ℕ) : Ordinal.{u}) < c.val * Ordinal.omega0 :=
  (mul_lt_mul_iff_right₀ (pos_of_isCrit' hc)).2 (Ordinal.natCast_lt_omega0 (n + 1))

theorem mul_nat_succ_pos {c : Set.Iio o} (hc : IsCrit ho c) (n : ℕ) :
    (0 : Ordinal.{u}) < c.val * ((n + 1 : ℕ) : Ordinal.{u}) :=
  mul_pos (pos_of_isCrit' hc) (by exact_mod_cast Nat.succ_pos n)

theorem mul_omega_add_mul_nat_lt_isCrit {c K : Set.Iio o} (hc : IsCrit ho c) (hK : IsCrit ho K)
    (hcK : c < K) (n : ℕ) {y : Set.Iio o} (hyK : y < K) :
    (c.val * Ordinal.omega0) * y.val + c.val * ((n + 1 : ℕ) : Ordinal.{u}) < K.val := by
  have hDK : c.val * Ordinal.omega0 < K.val := mul_omega_lt_of_isCrit_lt hK hcK
  have hmul_lt : (c.val * Ordinal.omega0) * y.val < K.val :=
    mul_lt_of_isCrit hK
      (α := ⟨c.val * Ordinal.omega0, hDK.trans K.prop⟩)
      (Subtype.coe_lt_coe.mp hDK) hyK
  have hrem_lt : c.val * ((n + 1 : ℕ) : Ordinal.{u}) < K.val :=
    (mul_nat_succ_lt_mul_omega hc n).trans hDK
  exact add_lt_of_isCrit' hK
    (α := ⟨(c.val * Ordinal.omega0) * y.val, hmul_lt.trans K.prop⟩)
    (β := ⟨c.val * ((n + 1 : ℕ) : Ordinal.{u}), hrem_lt.trans K.prop⟩)
    (Subtype.coe_lt_coe.mp hmul_lt) (Subtype.coe_lt_coe.mp hrem_lt)

theorem mul_omega_add_mul_nat_lt_o {c : Set.Iio o} (hc : IsCrit ho c) (n : ℕ) (y : Set.Iio o) :
    (c.val * Ordinal.omega0) * y.val + c.val * ((n + 1 : ℕ) : Ordinal.{u}) < o := by
  have ⟨u₀, _⟩ := hc
  obtain ⟨r, hr⟩ := orbit_cofinal u₀ (max c y)
  have hK : IsCrit ho (kappa Alg u₀ r) := isCrit_kappa u₀ r
  have hcK : c < kappa Alg u₀ r := lt_of_le_of_lt (le_max_left c y) hr
  have hyK : y < kappa Alg u₀ r := lt_of_le_of_lt (le_max_right c y) hr
  exact (mul_omega_add_mul_nat_lt_isCrit hc hK hcK n hyK).trans (kappa Alg u₀ r).prop

/-- The parameterized ordinal-scaling map `y ↦ (c * ω) * y + c * (n + 1)` inside `Set.Iio o`. -/
noncomputable def scalePtN {c : Set.Iio o} (hc : IsCrit ho c) (n : ℕ) (y : Set.Iio o) :
    Set.Iio o :=
  ⟨(c.val * Ordinal.omega0) * y.val + c.val * ((n + 1 : ℕ) : Ordinal.{u}),
    mul_omega_add_mul_nat_lt_o hc n y⟩

theorem scalePtN_strictMono {c : Set.Iio o} (hc : IsCrit ho c) (n : ℕ) :
    StrictMono (scalePtN hc n) := by
  intro y₁ y₂ hy
  change (c.val * Ordinal.omega0) * y₁.val + c.val * ((n + 1 : ℕ) : Ordinal.{u}) <
    (c.val * Ordinal.omega0) * y₂.val + c.val * ((n + 1 : ℕ) : Ordinal.{u})
  have hstep1 : (c.val * Ordinal.omega0) * y₁.val + c.val * ((n + 1 : ℕ) : Ordinal.{u}) <
      (c.val * Ordinal.omega0) * y₁.val + (c.val * Ordinal.omega0) :=
    (add_lt_add_iff_left _).2 (mul_nat_succ_lt_mul_omega hc n)
  have hstep2 : (c.val * Ordinal.omega0) * y₁.val + (c.val * Ordinal.omega0) =
      (c.val * Ordinal.omega0) * (y₁.val + 1) := by
    rw [mul_add, mul_one]
  have hstep3 : (c.val * Ordinal.omega0) * (y₁.val + 1) ≤ (c.val * Ordinal.omega0) * y₂.val :=
    mul_le_mul_right (Order.add_one_le_of_lt (Subtype.coe_lt_coe.mpr hy)) _
  exact (hstep1.trans_eq hstep2).trans_le (hstep3.trans le_self_add)

theorem scalePtN_ge {c : Set.Iio o} (hc : IsCrit ho c) (n : ℕ) (y : Set.Iio o) :
    y ≤ scalePtN hc n y := by
  change y.val ≤ (c.val * Ordinal.omega0) * y.val + c.val * ((n + 1 : ℕ) : Ordinal.{u})
  have hD_ge1 : (1 : Ordinal.{u}) ≤ c.val * Ordinal.omega0 := by
    have hpos : (0 : Ordinal.{u}) < c.val * Ordinal.omega0 :=
      mul_pos (pos_of_isCrit' hc) Ordinal.omega0_pos
    exact (Order.add_one_le_of_lt hpos).trans' (by simp)
  have h1 : y.val ≤ (c.val * Ordinal.omega0) * y.val := by
    simpa using mul_le_mul_left hD_ge1 y.val
  exact h1.trans le_self_add

theorem scalePtN_lt_of_isCrit {c K : Set.Iio o} (hc : IsCrit ho c) (hK : IsCrit ho K)
    (hcK : c < K) (n : ℕ) {y : Set.Iio o} (hyK : y < K) :
    scalePtN hc n y < K :=
  Subtype.coe_lt_coe.mp (mul_omega_add_mul_nat_lt_isCrit hc hK hcK n hyK)

/-- Any strong mover `v` with `c < crit v` commutes with `scalePtN hc n`. -/
theorem act_scalePtN_of_lt_crit {c : Set.Iio o} (hc : IsCrit ho c) (n : ℕ) (v : Self ho)
    (hcv : c < (Alg).crit v) (y : Set.Iio o) :
    (Alg).act v (scalePtN hc n y) = scalePtN hc n ((Alg).act v y) := by
  have hD_lt_v : c.val * Ordinal.omega0 < ((Alg).crit v).val :=
    mul_omega_lt_of_isCrit_lt (isCrit_crit v) hcv
  have hD_lt_o : c.val * Ordinal.omega0 < o := hD_lt_v.trans ((Alg).crit v).prop
  have hrem_lt_v : c.val * ((n + 1 : ℕ) : Ordinal.{u}) < ((Alg).crit v).val :=
    (mul_nat_succ_lt_mul_omega hc n).trans hD_lt_v
  have hrem_lt_o : c.val * ((n + 1 : ℕ) : Ordinal.{u}) < o := hrem_lt_v.trans ((Alg).crit v).prop
  have hDy_lt_o : (c.val * Ordinal.omega0) * y.val < o :=
    (le_self_add : (c.val * Ordinal.omega0) * y.val ≤
      (c.val * Ordinal.omega0) * y.val + c.val * ((n + 1 : ℕ) : Ordinal.{u})).trans_lt
      (mul_omega_add_mul_nat_lt_o hc n y)
  have hvD : ((Alg).act v ⟨c.val * Ordinal.omega0, hD_lt_o⟩).val = c.val * Ordinal.omega0 :=
    congrArg Subtype.val ((Alg).crit_fix v _ (Subtype.coe_lt_coe.mp hD_lt_v))
  have hvrem : ((Alg).act v ⟨c.val * ((n + 1 : ℕ) : Ordinal.{u}), hrem_lt_o⟩).val =
      c.val * ((n + 1 : ℕ) : Ordinal.{u}) :=
    congrArg Subtype.val ((Alg).crit_fix v _ (Subtype.coe_lt_coe.mp hrem_lt_v))
  apply Subtype.ext
  change ((Alg).act v ⟨((c.val * Ordinal.omega0) * y.val) + c.val * ((n + 1 : ℕ) : Ordinal.{u}),
      mul_omega_add_mul_nat_lt_o hc n y⟩).val =
    (c.val * Ordinal.omega0) * ((Alg).act v y).val + c.val * ((n + 1 : ℕ) : Ordinal.{u})
  rw [GeminiRecoverUnrelatedMovers2.act_add v ⟨(c.val * Ordinal.omega0) * y.val, hDy_lt_o⟩
        ⟨c.val * ((n + 1 : ℕ) : Ordinal.{u}), hrem_lt_o⟩ (mul_omega_add_mul_nat_lt_o hc n y),
      GeminiRecoverTowerMonoid.act_mul v ⟨c.val * Ordinal.omega0, hD_lt_o⟩ y hDy_lt_o,
      hvD, hvrem]

/-- **Universal Disjoint-Range Scaling Law (Parameterized)**: any strong mover `h` with
    `crit h ≤ c` never maps any `scalePtN hc n y₁` to any `scalePtN hc n y₂`. -/
theorem act_scalePtN_ne_of_crit_le {c : Set.Iio o} (hc : IsCrit ho c) (n : ℕ) (h : Self ho)
    (hhc : (Alg).crit h ≤ c) (y₁ y₂ : Set.Iio o) :
    (Alg).act h (scalePtN hc n y₁) ≠ scalePtN hc n y₂ := by
  intro heq
  have hval := congrArg Subtype.val heq
  set D : Ordinal.{u} := c.val * Ordinal.omega0
  set R : Ordinal.{u} := c.val * ((n + 1 : ℕ) : Ordinal.{u})
  have hc_lt_hc : c < (Alg).act h c :=
    lt_of_le_of_ne ((Alg).act_strictMono h).le_apply
      (fun hfix => hhc.not_gt ((RoadRecover.fixed_iff h c).mp hfix.symm))
  have hhc_crit : IsCrit ho ((Alg).act h c) := isCrit_act h hc
  obtain ⟨q, hq⟩ := mul_omega_dvd_of_isCrit_lt hc hhc_crit hc_lt_hc
  have hD_lt_o : D < o :=
    (mul_omega_lt_of_isCrit_lt hhc_crit hc_lt_hc).trans ((Alg).act h c).prop
  have hR_lt_o : R < o := (mul_nat_succ_lt_mul_omega hc n).trans hD_lt_o
  have hDy₁_lt_o : D * y₁.val < o :=
    (le_self_add : D * y₁.val ≤ D * y₁.val + R).trans_lt (mul_omega_add_mul_nat_lt_o hc n y₁)
  have hω_lt_o : Ordinal.omega0 < o := omega_lt_o h
  have hn_lt_o : ((n + 1 : ℕ) : Ordinal.{u}) < o := nat_lt_o' h (n + 1)
  have hhD : ((Alg).act h ⟨D, hD_lt_o⟩).val = ((Alg).act h c).val * Ordinal.omega0 := by
    change ((Alg).act h ⟨c.val * Ordinal.omega0, hD_lt_o⟩).val = _
    rw [GeminiRecoverTowerMonoid.act_mul h c ⟨Ordinal.omega0, hω_lt_o⟩ hD_lt_o, act_omega h]
  have hhR : ((Alg).act h ⟨R, hR_lt_o⟩).val = ((Alg).act h c).val * ((n + 1 : ℕ) : Ordinal.{u}) := by
    change ((Alg).act h ⟨c.val * ((n + 1 : ℕ) : Ordinal.{u}), hR_lt_o⟩).val = _
    rw [GeminiRecoverTowerMonoid.act_mul h c ⟨((n + 1 : ℕ) : Ordinal.{u}), hn_lt_o⟩ hR_lt_o,
      act_nat' h (n + 1) hn_lt_o]
  have hlhs : ((Alg).act h (scalePtN hc n y₁)).val =
      D * (q * Ordinal.omega0 * ((Alg).act h y₁).val + q * ((n + 1 : ℕ) : Ordinal.{u})) := by
    change ((Alg).act h ⟨D * y₁.val + R, mul_omega_add_mul_nat_lt_o hc n y₁⟩).val = _
    rw [GeminiRecoverUnrelatedMovers2.act_add h ⟨D * y₁.val, hDy₁_lt_o⟩ ⟨R, hR_lt_o⟩
          (mul_omega_add_mul_nat_lt_o hc n y₁),
        GeminiRecoverTowerMonoid.act_mul h ⟨D, hD_lt_o⟩ y₁ hDy₁_lt_o,
        hhD, hhR, ← hq]
    dsimp only [D]
    simp only [mul_assoc, mul_add]
  change ((Alg).act h (scalePtN hc n y₁)).val = D * y₂.val + R at hval
  rw [hlhs] at hval
  set Q : Ordinal.{u} := q * Ordinal.omega0 * ((Alg).act h y₁).val + q * ((n + 1 : ℕ) : Ordinal.{u})
  rcases le_or_gt Q y₂.val with hle | hgt
  · have h1 : D * Q ≤ D * y₂.val := mul_le_mul_right hle D
    have h2 : D * y₂.val < D * y₂.val + R := by
      simpa [R] using (add_lt_add_iff_left (D * y₂.val)).2 (mul_nat_succ_pos hc n)
    exact (h1.trans_lt h2).ne hval
  · have h1 : D * y₂.val + R < D * y₂.val + D :=
      (add_lt_add_iff_left _).2 (mul_nat_succ_lt_mul_omega hc n)
    have h2 : D * y₂.val + D = D * (y₂.val + 1) := by rw [mul_add, mul_one]
    have h3 : D * (y₂.val + 1) ≤ D * Q := mul_le_mul_right (Order.add_one_le_of_lt hgt) D
    exact ((h1.trans_eq h2).trans_le h3).ne' hval

/-- Distinct remainder indices `n₁ ≠ n₂` produce pairwise disjoint ranges of `scalePtN hc`. -/
theorem scalePtN_ne_of_ne {c : Set.Iio o} (hc : IsCrit ho c) {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    (y₁ y₂ : Set.Iio o) :
    scalePtN hc n₁ y₁ ≠ scalePtN hc n₂ y₂ := by
  intro heq
  have hval := congrArg Subtype.val heq
  change (c.val * Ordinal.omega0) * y₁.val + c.val * ((n₁ + 1 : ℕ) : Ordinal.{u}) =
    (c.val * Ordinal.omega0) * y₂.val + c.val * ((n₂ + 1 : ℕ) : Ordinal.{u}) at hval
  set D : Ordinal.{u} := c.val * Ordinal.omega0
  rcases lt_trichotomy y₁.val y₂.val with hlt | hyeq | hgt
  · have h1 : D * y₁.val + c.val * ((n₁ + 1 : ℕ) : Ordinal.{u}) < D * y₁.val + D :=
      (add_lt_add_iff_left _).2 (mul_nat_succ_lt_mul_omega hc n₁)
    have h2 : D * y₁.val + D = D * (y₁.val + 1) := by rw [mul_add, mul_one]
    have h3 : D * (y₁.val + 1) ≤ D * y₂.val := mul_le_mul_right (Order.add_one_le_of_lt hlt) D
    exact ((h1.trans_eq h2).trans_le (h3.trans le_self_add)).ne hval
  · rw [hyeq] at hval
    have hrem : c.val * ((n₁ + 1 : ℕ) : Ordinal.{u}) = c.val * ((n₂ + 1 : ℕ) : Ordinal.{u}) :=
      add_left_cancel hval
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · have hord : ((n₁ + 1 : ℕ) : Ordinal.{u}) < ((n₂ + 1 : ℕ) : Ordinal.{u}) := by
        exact_mod_cast Nat.add_lt_add_right hlt 1
      exact ((mul_lt_mul_iff_right₀ (pos_of_isCrit' hc)).2 hord).ne hrem
    · exact hne rfl
    · have hord : ((n₂ + 1 : ℕ) : Ordinal.{u}) < ((n₁ + 1 : ℕ) : Ordinal.{u}) := by
        exact_mod_cast Nat.add_lt_add_right hgt 1
      exact ((mul_lt_mul_iff_right₀ (pos_of_isCrit' hc)).2 hord).ne' hrem
  · have h1 : D * y₂.val + c.val * ((n₂ + 1 : ℕ) : Ordinal.{u}) < D * y₂.val + D :=
      (add_lt_add_iff_left _).2 (mul_nat_succ_lt_mul_omega hc n₂)
    have h2 : D * y₂.val + D = D * (y₂.val + 1) := by rw [mul_add, mul_one]
    have h3 : D * (y₂.val + 1) ≤ D * y₁.val := mul_le_mul_right (Order.add_one_le_of_lt hgt) D
    exact ((h1.trans_eq h2).trans_le (h3.trans le_self_add)).ne' hval

/-- Finite pigeonhole over remainder indices: for any finite set `S : Finset (Set.Iio o)`,
    some `n : ℕ` makes `range (scalePtN hc n)` completely disjoint from `S`. -/
theorem exists_scalePtN_disjoint_finset {c : Set.Iio o} (hc : IsCrit ho c)
    (S : Finset (Set.Iio o)) :
    ∃ n : ℕ, ∀ s ∈ S, ∀ y : Set.Iio o, s ≠ scalePtN hc n y := by
  classical
  by_contra hall
  push Not at hall
  -- Every `n ∈ Finset.range (S.card + 1)` hits some `s_n ∈ S`.
  choose s_of hs_mem y_of hs_eq using hall
  have hinj : Set.InjOn s_of ↑(Finset.range (S.card + 1)) := by
    intro n₁ _ n₂ _ hseq
    by_contra hne
    have h1 := hs_eq n₁
    have h2 := hs_eq n₂
    rw [hseq] at h1
    exact scalePtN_ne_of_ne hc hne (y_of n₁) (y_of n₂) (h1.symm.trans h2)
  have hcard_le : (Finset.range (S.card + 1)).card ≤ S.card := by
    calc (Finset.range (S.card + 1)).card
        = ((Finset.range (S.card + 1)).image s_of).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card (fun x hx => by
          obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
          exact hs_mem n)
  rw [Finset.card_range] at hcard_le
  omega

end ScalingFamily

/-! ## Section 2. Universal Black-Box Active Lower-Critical Lifting Theorem (`[Finite I]`) -/

section ActiveLowerLift

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

/-- Bounded observation: `P` is realized by a tuple `x : ι → α` with every point strictly below `B`. -/
def ObservesBelow {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    {ι : Type*} (C : ComposeLaws E) (j : E.A) (W : Set Code) (B : α) (P : Pattern ι) : Prop :=
  ∃ x : ι → α, Shows C j W P x ∧ ∀ i : ι, x i < B

/-- Core black-box active gluing lemma: combines a bounded realization `y_low` of `W_low` below
    `crit w_hi'` with any realization `y_high` of `W_high` via `scalePtN`, preserving any upper
    critical bound `K' ≥ crit w_hi'`. -/
theorem fin_glue_active_lower_crits
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w_hi : Code)
    {W_low W_high : Set Code}
    (hw_hi : w_hi ∈ W_high)
    (hW_high_crit : ∀ v ∈ W_high,
      (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤ (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hW_low_fin : W_low.Finite)
    (hW_low_crit : ∀ u ∈ W_low,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w_hi))
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_low, ∀ i j : I, ¬ P.move w_hi j j → P.lt i j → ¬ P.move u i j)
    {x : I → Set.Iio o} (hx : Shows Cmp z (W_low ∪ W_high) P x)
    {y_low : { i : I // x i < (Alg).crit (RealizeQiSource.eval Cmp z w_hi) } → Set.Iio o'}
    (hy_low : Shows Cmp' z' W_low
      { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 } y_low)
    (hy_low_lt : ∀ i, y_low i < (Alg').crit (RealizeQiSource.eval Cmp' z' w_hi))
    {y_high : { i : I // (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤ x i } → Set.Iio o'}
    (hy_high : Shows Cmp' z' W_high
      { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 } y_high) :
    ∃ y : I → Set.Iio o',
      Shows Cmp' z' (W_low ∪ W_high) P y ∧
      ∀ K' : Set.Iio o', IsCrit ho' K' →
        (Alg').crit (RealizeQiSource.eval Cmp' z' w_hi) ≤ K' →
        (∀ j, y_high j < K') → ∀ i : I, y i < K' := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  let c_hi := (Alg).crit (RealizeQiSource.eval Cmp z w_hi)
  let c_hi' := (Alg').crit (RealizeQiSource.eval Cmp' z' w_hi)
  have hW_high_crit' : ∀ v ∈ W_high,
      c_hi' ≤ (Alg').crit (RealizeQiSource.eval Cmp' z' v) :=
    fun v hv => crit_le_transfer z z' w_hi v (hW_high_crit v hv)
  have hW_low_crit' : ∀ u ∈ W_low,
      (Alg').crit (RealizeQiSource.eval Cmp' z' u) < c_hi' :=
    fun u hu => crit_lt_transfer z z' u w_hi (hW_low_crit u hu)
  -- Every `y_high j` is `≥ c_hi'`.
  have hy_high_ge : ∀ j : { i : I // c_hi ≤ x i }, c_hi' ≤ y_high j := by
    intro j
    by_contra hlt
    push Not at hlt
    have hfix' : (Alg').act (RealizeQiSource.eval Cmp' z' w_hi) (y_high j) = y_high j :=
      (Alg').crit_fix _ _ hlt
    have hPjj : P.move w_hi j.1 j.1 := (hy_high.2 w_hi hw_hi j j).mp hfix'
    have hfix : (Alg).act (RealizeQiSource.eval Cmp z w_hi) (x j.1) = x j.1 :=
      (hx.2 w_hi (Set.mem_union_right W_low hw_hi) j.1 j.1).mpr hPjj
    exact (not_lt.mpr j.2) ((RoadRecover.fixed_iff _ _).mp hfix)
  -- No `u ∈ W_low` has any `P.move u i j` with `c_hi ≤ x j`.
  have hno_u_to_high : ∀ u ∈ W_low, ∀ i j : I, c_hi ≤ x j → ¬ P.move u i j := by
    intro u hu i j hxj hmove
    have hact : (Alg).act (RealizeQiSource.eval Cmp z u) (x i) = x j :=
      (hx.2 u (Set.mem_union_left W_high hu) i j).mpr hmove
    have hnot_fix_w : ¬ P.move w_hi j j := by
      intro hfix_w
      have hfix : (Alg).act (RealizeQiSource.eval Cmp z w_hi) (x j) = x j :=
        (hx.2 w_hi (Set.mem_union_right W_low hw_hi) j j).mpr hfix_w
      exact (not_lt.mpr hxj) ((RoadRecover.fixed_iff _ _).mp hfix)
    rcases lt_trichotomy (x i) (x j) with hlt | heq | hgt
    · exact hno_high_move u hu i j hnot_fix_w ((hx.1 i j).mp hlt) hmove
    · have hlt_u : (Alg).crit (RealizeQiSource.eval Cmp z u) ≤ x i := by
        rw [heq]; exact (hW_low_crit u hu).le.trans hxj
      have hmove_gt : x i < (Alg).act (RealizeQiSource.eval Cmp z u) (x i) :=
        lt_of_le_of_ne ((Alg).act_strictMono _).le_apply
          (fun hfix => hlt_u.not_gt ((RoadRecover.fixed_iff _ _).mp hfix.symm))
      rw [hact, heq] at hmove_gt
      exact lt_irrefl _ hmove_gt
    · have hle : x i ≤ (Alg).act (RealizeQiSource.eval Cmp z u) (x i) :=
        ((Alg).act_strictMono _).le_apply
      rw [hact] at hle
      exact (hgt.trans_le hle).false
  by_cases hW_empty : W_low = ∅
  · -- Empty `W_low`: glue `y_low` and `y_high` directly without scaling.
    let y : I → Set.Iio o' := fun i =>
      if hi : x i < c_hi then y_low ⟨i, hi⟩ else y_high ⟨i, not_lt.mp hi⟩
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · intro i k
      by_cases hi : x i < c_hi <;> by_cases hk : x k < c_hi
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        exact hy_low.1 ⟨i, hi⟩ ⟨k, hk⟩
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        have h1 : y_low ⟨i, hi⟩ < y_high ⟨k, not_lt.mp hk⟩ :=
          (hy_low_lt ⟨i, hi⟩).trans_le (hy_high_ge ⟨k, not_lt.mp hk⟩)
        have h2 : P.lt i k := (hx.1 i k).mp (hi.trans_le (not_lt.mp hk))
        simp [h1, h2]
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        have h1 : ¬ y_high ⟨i, not_lt.mp hi⟩ < y_low ⟨k, hk⟩ :=
          not_lt.mpr ((hy_low_lt ⟨k, hk⟩).le.trans (hy_high_ge ⟨i, not_lt.mp hi⟩))
        have h2 : ¬ P.lt i k := fun h =>
          (not_lt.mpr (hk.le.trans (not_lt.mp hi))) ((hx.1 i k).mpr h)
        simp [h1, h2]
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        exact hy_high.1 ⟨i, not_lt.mp hi⟩ ⟨k, not_lt.mp hk⟩
    · intro v hv i k
      have hv_hi : v ∈ W_high := by simpa [hW_empty] using hv
      by_cases hi : x i < c_hi <;> by_cases hk : x k < c_hi
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        have hv_fix' : (Alg').act (RealizeQiSource.eval Cmp' z' v) (y_low ⟨i, hi⟩) =
            y_low ⟨i, hi⟩ :=
          (Alg').crit_fix _ _ ((hy_low_lt ⟨i, hi⟩).trans_le (hW_high_crit' v hv_hi))
        have hv_fix : (Alg).act (RealizeQiSource.eval Cmp z v) (x i) = x i :=
          (Alg).crit_fix _ _ (hi.trans_le (hW_high_crit v hv_hi))
        rw [hv_fix', ← hx.2 v hv i k, hv_fix]
        constructor
        · intro heq
          rcases lt_trichotomy (x i) (x k) with hlt | hxeq | hgt
          · exact (((hy_low.1 ⟨i, hi⟩ ⟨k, hk⟩).mpr ((hx.1 i k).mp hlt)).ne heq).elim
          · exact hxeq
          · exact (((hy_low.1 ⟨k, hk⟩ ⟨i, hi⟩).mpr ((hx.1 k i).mp hgt)).ne' heq).elim
        · intro hxeq
          rcases lt_trichotomy (y_low ⟨i, hi⟩) (y_low ⟨k, hk⟩) with hlt | hyeq | hgt
          · exact (((hx.1 i k).mpr ((hy_low.1 ⟨i, hi⟩ ⟨k, hk⟩).mp hlt)).ne hxeq).elim
          · exact hyeq
          · exact (((hx.1 k i).mpr ((hy_low.1 ⟨k, hk⟩ ⟨i, hi⟩).mp hgt)).ne' hxeq).elim
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        have hv_fix' : (Alg').act (RealizeQiSource.eval Cmp' z' v) (y_low ⟨i, hi⟩) =
            y_low ⟨i, hi⟩ :=
          (Alg').crit_fix _ _ ((hy_low_lt ⟨i, hi⟩).trans_le (hW_high_crit' v hv_hi))
        have hv_fix : (Alg).act (RealizeQiSource.eval Cmp z v) (x i) = x i :=
          (Alg).crit_fix _ _ (hi.trans_le (hW_high_crit v hv_hi))
        have h1 : y_low ⟨i, hi⟩ ≠ y_high ⟨k, not_lt.mp hk⟩ :=
          ne_of_lt ((hy_low_lt ⟨i, hi⟩).trans_le (hy_high_ge ⟨k, not_lt.mp hk⟩))
        have h2 : ¬ P.move v i k := by
          rw [← hx.2 v hv i k, hv_fix]
          exact ne_of_lt (hi.trans_le (not_lt.mp hk))
        rw [hv_fix']; simp [h1, h2]
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        have h1 : (Alg').act (RealizeQiSource.eval Cmp' z' v) (y_high ⟨i, not_lt.mp hi⟩) ≠
            y_low ⟨k, hk⟩ :=
          ne_of_gt ((hy_low_lt ⟨k, hk⟩).trans_le
            ((hy_high_ge ⟨i, not_lt.mp hi⟩).trans ((Alg').act_strictMono _).le_apply))
        have h2 : ¬ P.move v i k := by
          rw [← hx.2 v hv i k]
          exact ne_of_gt (hk.trans_le ((not_lt.mp hi).trans ((Alg).act_strictMono _).le_apply))
        simp [h1, h2]
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        exact hy_high.2 v hv_hi ⟨i, not_lt.mp hi⟩ ⟨k, not_lt.mp hk⟩
    · intro K' _ hcK' hyK' i
      dsimp [y]
      split_ifs with hi
      · exact (hy_low_lt ⟨i, hi⟩).trans_le hcK'
      · exact hyK' ⟨i, not_lt.mp hi⟩
  · -- Nonempty finite `W_low`: pick maximum critical point `c_max'` and pigeonhole `n : ℕ`.
    have hW_ne : W_low.Nonempty := Set.nonempty_iff_ne_empty.mpr hW_empty
    let S_low : Finset Code := hW_low_fin.toFinset
    have hS_ne : S_low.Nonempty := by
      obtain ⟨u, hu⟩ := hW_ne
      exact ⟨u, hW_low_fin.mem_toFinset.mpr hu⟩
    let c_max' : Set.Iio o' :=
      S_low.sup' hS_ne (fun u => (Alg').crit (RealizeQiSource.eval Cmp' z' u))
    obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ :=
      Finset.exists_mem_eq_sup' hS_ne (fun u => (Alg').crit (RealizeQiSource.eval Cmp' z' u))
    have hc_max'_crit : IsCrit ho' c_max' := ⟨RealizeQiSource.eval Cmp' z' u₀, hu₀_eq.symm⟩
    have hc_max'_ge : ∀ u ∈ W_low,
        (Alg').crit (RealizeQiSource.eval Cmp' z' u) ≤ c_max' := fun u hu =>
      Finset.le_sup' (fun u => (Alg').crit (RealizeQiSource.eval Cmp' z' u))
        (hW_low_fin.mem_toFinset.mpr hu)
    have hc_max'_lt : c_max' < c_hi' := by
      dsimp only [c_max']
      rw [hu₀_eq]
      exact hW_low_crit' u₀ (hW_low_fin.mem_toFinset.mp hu₀_mem)
    -- Collect all finite cross-image points `u'(y_low i)` and pick a disjoint remainder index `n`.
    let I_low := { i : I // x i < c_hi }
    let S_cross : Finset (Set.Iio o') :=
      (S_low ×ˢ (Finset.univ : Finset I_low)).image
        (fun p => (Alg').act (RealizeQiSource.eval Cmp' z' p.1) (y_low p.2))
    obtain ⟨n, hn_disj⟩ := exists_scalePtN_disjoint_finset hc_max'_crit S_cross
    let y : I → Set.Iio o' := fun i =>
      if hi : x i < c_hi then y_low ⟨i, hi⟩
      else scalePtN hc_max'_crit n (y_high ⟨i, not_lt.mp hi⟩)
    have hy_scaled_ge : ∀ j : { i : I // c_hi ≤ x i },
        c_hi' ≤ scalePtN hc_max'_crit n (y_high j) := fun j =>
      (hy_high_ge j).trans (scalePtN_ge hc_max'_crit n (y_high j))
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · -- Order preservation
      intro i k
      by_cases hi : x i < c_hi <;> by_cases hk : x k < c_hi
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        exact hy_low.1 ⟨i, hi⟩ ⟨k, hk⟩
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        have h1 : y_low ⟨i, hi⟩ < scalePtN hc_max'_crit n (y_high ⟨k, not_lt.mp hk⟩) :=
          (hy_low_lt ⟨i, hi⟩).trans_le (hy_scaled_ge ⟨k, not_lt.mp hk⟩)
        have h2 : P.lt i k := (hx.1 i k).mp (hi.trans_le (not_lt.mp hk))
        simp [h1, h2]
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        have h1 : ¬ scalePtN hc_max'_crit n (y_high ⟨i, not_lt.mp hi⟩) < y_low ⟨k, hk⟩ :=
          not_lt.mpr ((hy_low_lt ⟨k, hk⟩).le.trans (hy_scaled_ge ⟨i, not_lt.mp hi⟩))
        have h2 : ¬ P.lt i k := fun h =>
          (not_lt.mpr (hk.le.trans (not_lt.mp hi))) ((hx.1 i k).mpr h)
        simp [h1, h2]
      · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
        rw [(scalePtN_strictMono hc_max'_crit n).lt_iff_lt]
        exact hy_high.1 ⟨i, not_lt.mp hi⟩ ⟨k, not_lt.mp hk⟩
    · -- Move preservation for `W_low ∪ W_high`
      intro c hc i k
      rcases hc with hu | hv
      · -- `c = u ∈ W_low`
        by_cases hi : x i < c_hi <;> by_cases hk : x k < c_hi
        · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
          exact hy_low.2 c hu ⟨i, hi⟩ ⟨k, hk⟩
        · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
          have hmem : (Alg').act (RealizeQiSource.eval Cmp' z' c) (y_low ⟨i, hi⟩) ∈ S_cross :=
            Finset.mem_image.mpr ⟨(c, ⟨i, hi⟩),
              Finset.mem_product.mpr ⟨hW_low_fin.mem_toFinset.mpr hu, Finset.mem_univ _⟩, rfl⟩
          have h1 : (Alg').act (RealizeQiSource.eval Cmp' z' c) (y_low ⟨i, hi⟩) ≠
              scalePtN hc_max'_crit n (y_high ⟨k, not_lt.mp hk⟩) :=
            hn_disj _ hmem (y_high ⟨k, not_lt.mp hk⟩)
          have h2 : ¬ P.move c i k := hno_u_to_high c hu i k (not_lt.mp hk)
          simp [h1, h2]
        · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
          have h1 : (Alg').act (RealizeQiSource.eval Cmp' z' c)
              (scalePtN hc_max'_crit n (y_high ⟨i, not_lt.mp hi⟩)) ≠ y_low ⟨k, hk⟩ :=
            ne_of_gt ((hy_low_lt ⟨k, hk⟩).trans_le
              ((hy_scaled_ge ⟨i, not_lt.mp hi⟩).trans ((Alg').act_strictMono _).le_apply))
          have h2 : ¬ P.move c i k := by
            rw [← hx.2 c (Set.mem_union_left W_high hu) i k]
            exact ne_of_gt (hk.trans_le ((not_lt.mp hi).trans ((Alg).act_strictMono _).le_apply))
          simp [h1, h2]
        · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
          have h1 : (Alg').act (RealizeQiSource.eval Cmp' z' c)
              (scalePtN hc_max'_crit n (y_high ⟨i, not_lt.mp hi⟩)) ≠
              scalePtN hc_max'_crit n (y_high ⟨k, not_lt.mp hk⟩) :=
            act_scalePtN_ne_of_crit_le hc_max'_crit n (RealizeQiSource.eval Cmp' z' c)
              (hc_max'_ge c hu) (y_high ⟨i, not_lt.mp hi⟩) (y_high ⟨k, not_lt.mp hk⟩)
          have h2 : ¬ P.move c i k := hno_u_to_high c hu i k (not_lt.mp hk)
          simp [h1, h2]
      · -- `c = v ∈ W_high`
        by_cases hi : x i < c_hi <;> by_cases hk : x k < c_hi
        · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
          have hv_fix' : (Alg').act (RealizeQiSource.eval Cmp' z' c) (y_low ⟨i, hi⟩) =
              y_low ⟨i, hi⟩ :=
            (Alg').crit_fix _ _ ((hy_low_lt ⟨i, hi⟩).trans_le (hW_high_crit' c hv))
          have hv_fix : (Alg).act (RealizeQiSource.eval Cmp z c) (x i) = x i :=
            (Alg).crit_fix _ _ (hi.trans_le (hW_high_crit c hv))
          rw [hv_fix', ← hx.2 c (Set.mem_union_right W_low hv) i k, hv_fix]
          constructor
          · intro heq
            rcases lt_trichotomy (x i) (x k) with hlt | hxeq | hgt
            · exact (((hy_low.1 ⟨i, hi⟩ ⟨k, hk⟩).mpr ((hx.1 i k).mp hlt)).ne heq).elim
            · exact hxeq
            · exact (((hy_low.1 ⟨k, hk⟩ ⟨i, hi⟩).mpr ((hx.1 k i).mp hgt)).ne' heq).elim
          · intro hxeq
            rcases lt_trichotomy (y_low ⟨i, hi⟩) (y_low ⟨k, hk⟩) with hlt | hyeq | hgt
            · exact (((hx.1 i k).mpr ((hy_low.1 ⟨i, hi⟩ ⟨k, hk⟩).mp hlt)).ne hxeq).elim
            · exact hyeq
            · exact (((hx.1 k i).mpr ((hy_low.1 ⟨k, hk⟩ ⟨i, hi⟩).mp hgt)).ne' hxeq).elim
        · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
          have hv_fix' : (Alg').act (RealizeQiSource.eval Cmp' z' c) (y_low ⟨i, hi⟩) =
              y_low ⟨i, hi⟩ :=
            (Alg').crit_fix _ _ ((hy_low_lt ⟨i, hi⟩).trans_le (hW_high_crit' c hv))
          have hv_fix : (Alg).act (RealizeQiSource.eval Cmp z c) (x i) = x i :=
            (Alg).crit_fix _ _ (hi.trans_le (hW_high_crit c hv))
          have h1 : y_low ⟨i, hi⟩ ≠ scalePtN hc_max'_crit n (y_high ⟨k, not_lt.mp hk⟩) :=
            ne_of_lt ((hy_low_lt ⟨i, hi⟩).trans_le (hy_scaled_ge ⟨k, not_lt.mp hk⟩))
          have h2 : ¬ P.move c i k := by
            rw [← hx.2 c (Set.mem_union_right W_low hv) i k, hv_fix]
            exact ne_of_lt (hi.trans_le (not_lt.mp hk))
          rw [hv_fix']; simp [h1, h2]
        · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
          have h1 : (Alg').act (RealizeQiSource.eval Cmp' z' c)
              (scalePtN hc_max'_crit n (y_high ⟨i, not_lt.mp hi⟩)) ≠ y_low ⟨k, hk⟩ :=
            ne_of_gt ((hy_low_lt ⟨k, hk⟩).trans_le
              ((hy_scaled_ge ⟨i, not_lt.mp hi⟩).trans ((Alg').act_strictMono _).le_apply))
          have h2 : ¬ P.move c i k := by
            rw [← hx.2 c (Set.mem_union_right W_low hv) i k]
            exact ne_of_gt (hk.trans_le ((not_lt.mp hi).trans ((Alg).act_strictMono _).le_apply))
          simp [h1, h2]
        · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
          rw [act_scalePtN_of_lt_crit hc_max'_crit n (RealizeQiSource.eval Cmp' z' c)
                (hc_max'_lt.trans_le (hW_high_crit' c hv)) (y_high ⟨i, not_lt.mp hi⟩),
              (scalePtN_strictMono hc_max'_crit n).injective.eq_iff]
          exact hy_high.2 c hv ⟨i, not_lt.mp hi⟩ ⟨k, not_lt.mp hk⟩
    · -- Preservation of any upper critical bound `K' ≥ c_hi'`
      intro K' hK' hcK' hyK' i
      dsimp [y]
      split_ifs with hi
      · exact (hy_low_lt ⟨i, hi⟩).trans_le hcK'
      · exact scalePtN_lt_of_isCrit hc_max'_crit hK' (hc_max'_lt.trans_le hcK') n
          (hyK' ⟨i, not_lt.mp hi⟩)

/-- **Universal Black-Box Active Lower-Critical Transfer Theorem (`[Finite I]`)**. -/
theorem fin_transfer_union_active_lower_crits
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w_hi : Code)
    {W_low W_high : Set Code}
    (hw_hi : w_hi ∈ W_high)
    (hW_high_crit : ∀ v ∈ W_high,
      (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤ (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hW_low_fin : W_low.Finite)
    (hW_low_crit : ∀ u ∈ W_low,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w_hi))
    (hlow : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      ObservesBelow Cmp z W_low ((Alg).crit (RealizeQiSource.eval Cmp z w_hi)) Q →
      ObservesBelow Cmp' z' W_low ((Alg').crit (RealizeQiSource.eval Cmp' z' w_hi)) Q)
    (hhigh : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      Observes Cmp z W_high Q → Observes Cmp' z' W_high Q)
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_low, ∀ i j : I, ¬ P.move w_hi j j → P.lt i j → ¬ P.move u i j) :
    Observes Cmp z (W_low ∪ W_high) P → Observes Cmp' z' (W_low ∪ W_high) P := by
  rintro ⟨x, hx⟩
  let I_low := { i : I // x i < (Alg).crit (RealizeQiSource.eval Cmp z w_hi) }
  let I_high := { i : I // (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤ x i }
  let Q_low : Pattern I_low := { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 }
  let Q_high : Pattern I_high := { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 }
  have hQ_low : ObservesBelow Cmp z W_low ((Alg).crit (RealizeQiSource.eval Cmp z w_hi)) Q_low :=
    ⟨fun i => x i.1,
      ⟨fun i j => hx.1 i.1 j.1, fun u hu i j => hx.2 u (Set.mem_union_left W_high hu) i.1 j.1⟩,
      fun i => i.2⟩
  have hQ_high : Observes Cmp z W_high Q_high :=
    ⟨fun i => x i.1,
      ⟨fun i j => hx.1 i.1 j.1, fun v hv i j => hx.2 v (Set.mem_union_right W_low hv) i.1 j.1⟩⟩
  obtain ⟨y_low, hy_low, hy_low_lt⟩ := hlow I_low Q_low hQ_low
  obtain ⟨y_high, hy_high⟩ := hhigh I_high Q_high hQ_high
  obtain ⟨y, hy, _⟩ := fin_glue_active_lower_crits z z' w_hi hw_hi hW_high_crit
    hW_low_fin hW_low_crit P hno_high_move hx hy_low hy_low_lt hy_high
  exact ⟨y, hy⟩

/-- **Universal Black-Box Active Lower-Critical Invariance Theorem (`[Finite I]`)**:
    Two-sided version of `fin_transfer_union_active_lower_crits`. -/
theorem fin_invariant_union_active_lower_crits
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w_hi : Code)
    {W_low W_high : Set Code}
    (hw_hi : w_hi ∈ W_high)
    (hW_high_crit : ∀ v ∈ W_high,
      (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤ (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hW_low_fin : W_low.Finite)
    (hW_low_crit : ∀ u ∈ W_low,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w_hi))
    (hlow : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      ObservesBelow Cmp z W_low ((Alg).crit (RealizeQiSource.eval Cmp z w_hi)) Q ↔
      ObservesBelow Cmp' z' W_low ((Alg').crit (RealizeQiSource.eval Cmp' z' w_hi)) Q)
    (hhigh : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      Observes Cmp z W_high Q ↔ Observes Cmp' z' W_high Q)
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_low, ∀ i j : I, ¬ P.move w_hi j j → P.lt i j → ¬ P.move u i j) :
    Observes Cmp z (W_low ∪ W_high) P ↔ Observes Cmp' z' (W_low ∪ W_high) P :=
  ⟨fin_transfer_union_active_lower_crits z z' w_hi hw_hi hW_high_crit hW_low_fin hW_low_crit
      (fun J _ Q => (hlow J Q).mp) (fun J _ Q => (hhigh J Q).mp) P hno_high_move,
   fin_transfer_union_active_lower_crits z' z w_hi hw_hi
      (fun v hv => crit_le_transfer z z' w_hi v (hW_high_crit v hv))
      hW_low_fin
      (fun u hu => crit_lt_transfer z z' u w_hi (hW_low_crit u hu))
      (fun J _ Q => (hlow J Q).mpr) (fun J _ Q => (hhigh J Q).mpr) P hno_high_move⟩

/-- **Bounded Universal Black-Box Active Lower-Critical Transfer Theorem (`[Finite I]`)**:
    Preserves any upper critical bound `crit w_top` (`crit w_hi ≤ crit w_top`), enabling
    arbitrary-depth multi-block induction. -/
theorem fin_transfer_union_active_lower_crits_below
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w_hi w_top : Code)
    {W_low W_high : Set Code}
    (hw_hi : w_hi ∈ W_high)
    (hhi_top : (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z w_top))
    (hW_high_crit : ∀ v ∈ W_high,
      (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤ (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hW_low_fin : W_low.Finite)
    (hW_low_crit : ∀ u ∈ W_low,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w_hi))
    (hlow : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      ObservesBelow Cmp z W_low ((Alg).crit (RealizeQiSource.eval Cmp z w_hi)) Q →
      ObservesBelow Cmp' z' W_low ((Alg').crit (RealizeQiSource.eval Cmp' z' w_hi)) Q)
    (hhigh : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      ObservesBelow Cmp z W_high ((Alg).crit (RealizeQiSource.eval Cmp z w_top)) Q →
      ObservesBelow Cmp' z' W_high ((Alg').crit (RealizeQiSource.eval Cmp' z' w_top)) Q)
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_low, ∀ i j : I, ¬ P.move w_hi j j → P.lt i j → ¬ P.move u i j) :
    ObservesBelow Cmp z (W_low ∪ W_high) ((Alg).crit (RealizeQiSource.eval Cmp z w_top)) P →
    ObservesBelow Cmp' z' (W_low ∪ W_high) ((Alg').crit (RealizeQiSource.eval Cmp' z' w_top)) P := by
  rintro ⟨x, hx, hx_lt⟩
  let I_low := { i : I // x i < (Alg).crit (RealizeQiSource.eval Cmp z w_hi) }
  let I_high := { i : I // (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤ x i }
  let Q_low : Pattern I_low := { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 }
  let Q_high : Pattern I_high := { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 }
  have hQ_low : ObservesBelow Cmp z W_low ((Alg).crit (RealizeQiSource.eval Cmp z w_hi)) Q_low :=
    ⟨fun i => x i.1,
      ⟨fun i j => hx.1 i.1 j.1, fun u hu i j => hx.2 u (Set.mem_union_left W_high hu) i.1 j.1⟩,
      fun i => i.2⟩
  have hQ_high : ObservesBelow Cmp z W_high ((Alg).crit (RealizeQiSource.eval Cmp z w_top)) Q_high :=
    ⟨fun i => x i.1,
      ⟨fun i j => hx.1 i.1 j.1, fun v hv i j => hx.2 v (Set.mem_union_right W_low hv) i.1 j.1⟩,
      fun i => hx_lt i.1⟩
  obtain ⟨y_low, hy_low, hy_low_lt⟩ := hlow I_low Q_low hQ_low
  obtain ⟨y_high, hy_high, hy_high_lt⟩ := hhigh I_high Q_high hQ_high
  obtain ⟨y, hy, hy_bnd⟩ := fin_glue_active_lower_crits z z' w_hi hw_hi hW_high_crit
    hW_low_fin hW_low_crit P hno_high_move hx hy_low hy_low_lt hy_high
  exact ⟨y, hy, hy_bnd _ (isCrit_crit _) (crit_le_transfer z z' w_hi w_top hhi_top) hy_high_lt⟩

/-- **Bounded Universal Black-Box Active Lower-Critical Invariance Theorem (`[Finite I]`)**. -/
theorem fin_invariant_union_active_lower_crits_below
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w_hi w_top : Code)
    {W_low W_high : Set Code}
    (hw_hi : w_hi ∈ W_high)
    (hhi_top : (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z w_top))
    (hW_high_crit : ∀ v ∈ W_high,
      (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤ (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hW_low_fin : W_low.Finite)
    (hW_low_crit : ∀ u ∈ W_low,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w_hi))
    (hlow : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      ObservesBelow Cmp z W_low ((Alg).crit (RealizeQiSource.eval Cmp z w_hi)) Q ↔
      ObservesBelow Cmp' z' W_low ((Alg').crit (RealizeQiSource.eval Cmp' z' w_hi)) Q)
    (hhigh : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      ObservesBelow Cmp z W_high ((Alg).crit (RealizeQiSource.eval Cmp z w_top)) Q ↔
      ObservesBelow Cmp' z' W_high ((Alg').crit (RealizeQiSource.eval Cmp' z' w_top)) Q)
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_low, ∀ i j : I, ¬ P.move w_hi j j → P.lt i j → ¬ P.move u i j) :
    ObservesBelow Cmp z (W_low ∪ W_high) ((Alg).crit (RealizeQiSource.eval Cmp z w_top)) P ↔
    ObservesBelow Cmp' z' (W_low ∪ W_high) ((Alg').crit (RealizeQiSource.eval Cmp' z' w_top)) P :=
  ⟨fin_transfer_union_active_lower_crits_below z z' w_hi w_top hw_hi hhi_top hW_high_crit
      hW_low_fin hW_low_crit (fun J _ Q => (hlow J Q).mp) (fun J _ Q => (hhigh J Q).mp)
      P hno_high_move,
   fin_transfer_union_active_lower_crits_below z' z w_hi w_top hw_hi
      (crit_le_transfer z z' w_hi w_top hhi_top)
      (fun v hv => crit_le_transfer z z' w_hi v (hW_high_crit v hv))
      hW_low_fin
      (fun u hu => crit_lt_transfer z z' u w_hi (hW_low_crit u hu))
      (fun J _ Q => (hlow J Q).mpr) (fun J _ Q => (hhigh J Q).mpr)
      P hno_high_move⟩

end ActiveLowerLift

/-! ## Section 3. Exact Bounded Realization for `IsTowerMonoid w` below Any Critical Point -/

section TowerMonoidBounded

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

theorem ordPow_lt_of_isCrit {K : Set.Iio o'} (hK : IsCrit ho' K) {x : Set.Iio o'}
    (hx : x < K) : ∀ d : ℕ, ordPow x.val d < K.val
  | 0 => (show (1 : Ordinal.{v}) < Ordinal.omega0 by simp).trans (omega_lt_of_isCrit hK)
  | d + 1 =>
    have hd : ordPow x.val d < K.val := ordPow_lt_of_isCrit hK hx d
    mul_lt_of_isCrit hK (α := ⟨ordPow x.val d, hd.trans K.prop⟩)
      (Subtype.coe_lt_coe.mp hd) hx

theorem evalFaceAct_primPoly_lt_of_isCrit (g' : Self ho') (R : ℕ) {r : ℕ}
    (π : Equiv.Perm (Fin r)) (B : ℕ → ℕ) (U : Finset ℕ)
    {K' : Set.Iio o'} (hK' : IsCrit ho' K')
    (hκ : kappa Alg' g' (faceMap U r) < K') :
    evalFaceAct g' U (primPoly g' R π B) < K' := by
  let b := faceMap U r
  let D := 2 * R + 1
  let L := coeffListFrom g' π B 0
  let LU := L.map (fun a => (evalFaceAct g' U a).val)
  have hbase : kappa Alg' g' r < kappa Alg' g' (r + 1) :=
    GeminiRecoverTowerMonoid.kappa_strictMono g' (Nat.lt_succ_self r)
  have hL : ∀ a ∈ L, a < kappa Alg' g' (r + 1) := fun a ha =>
    (coeffListFrom_mem_lt g' π B 0 a ha).trans hbase
  have hpl : evalPoly (kappa Alg' g' r).val D (L.map Subtype.val) < (kappa Alg' g' (r + 1)).val :=
    evalPoly_lt_kappa g' (r + 1) hbase D L hL
  have hval_eq : (evalFaceAct g' U (primPoly g' R π B)).val =
      evalPoly (kappa Alg' g' b).val D LU + (evalFaceAct g' U (kappaTail g' r)).val := by
    have ha := evalFaceAct_add g' U
      ⟨evalPoly (kappa Alg' g' r).val D (L.map Subtype.val), hpl.trans (kappa Alg' g' (r + 1)).prop⟩
      (kappaTail g' r) (primPoly g' R π B).prop
    change (evalFaceAct g' U ⟨evalPoly (kappa Alg' g' r).val D (L.map Subtype.val) + (kappaTail g' r).val,
      (primPoly g' R π B).prop⟩).val = _
    rw [ha, evalFaceAct_evalPoly g' U (r + 1) hbase D L hL, evalFaceAct_kappa]
  have hLU_lt : ∀ a ∈ LU, a < (kappa Alg' g' b).val := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hx_lt : x < kappa Alg' g' r := coeffListFrom_mem_lt g' π B 0 x hx
    have := evalFaceAct_strictMono g' U hx_lt
    rwa [evalFaceAct_kappa] at this
  have hpoly_lt_K : evalPoly (kappa Alg' g' b).val D LU < K'.val :=
    (evalPoly_lt_ordPow (kappa_pos g' b) D LU hLU_lt).trans (ordPow_lt_of_isCrit hK' hκ (D + 1))
  have htail_lt_K : (evalFaceAct g' U (kappaTail g' r)).val < K'.val := by
    have ht : evalFaceAct g' U (kappaTail g' r) < kappa Alg' g' b := by
      have := evalFaceAct_strictMono g' U
        (show kappaTail g' r < kappa Alg' g' r from kappaTailOrd_lt_kappa g' r)
      rwa [evalFaceAct_kappa] at this
    exact (ht.trans hκ)
  change (evalFaceAct g' U (primPoly g' R π B)).val < K'.val
  rw [hval_eq]
  exact add_lt_of_isCrit' hK'
    (α := ⟨evalPoly (kappa Alg' g' b).val D LU, hpoly_lt_K.trans K'.prop⟩)
    (β := evalFaceAct g' U (kappaTail g' r))
    (Subtype.coe_lt_coe.mp hpoly_lt_K)
    (Subtype.coe_lt_coe.mp htail_lt_K)

private theorem primPoly_act_lt_iff_local (g : Self ho) (g' : Self ho')
    {m : ℕ} (p : Fin m → Set.Iio o) (hp_prim : ∀ c, IsPrimitive g (p c))
    (hp_inj : Function.Injective p)
    (R : ℕ) (hR : ∀ c, band g (p c) ≤ R)
    (π : ∀ c, Equiv.Perm (Fin (band g (p c)))) (B : Fin m → ℕ → ℕ)
    (hclass : ∀ c d (f : Inc (band g (p c))) (f' : Inc (band g (p d))),
      primLt g p ⟨c, f⟩ ⟨d, f'⟩ ↔
        List.Lex (· < ·) (keyListFrom π B c f 0) (keyListFrom π B d f' 0))
    (c d : Fin m) (U V : Finset ℕ) :
    evalFaceAct g' U (primPoly g' R (π c) (B c)) < evalFaceAct g' V (primPoly g' R (π d) (B d)) ↔
    evalFaceAct g U (p c) < evalFaceAct g V (p d) := by
  have hp'_band : ∀ k : Fin m, band g' (primPoly g' R (π k) (B k)) = band g (p k) := fun k =>
    (primPoly_band_and_primitive g' R (π k) (B k)).1
  have hp'_prim : ∀ k : Fin m, IsPrimitive g' (primPoly g' R (π k) (B k)) := fun k =>
    (primPoly_band_and_primitive g' R (π k) (B k)).2
  have hge_c : kappa Alg g 0 ≤ evalFaceAct g U (p c) :=
    (hp_prim c).1.trans (evalFaceAct_strictMono g U).le_apply
  have hge_d : kappa Alg g 0 ≤ evalFaceAct g V (p d) :=
    (hp_prim d).1.trans (evalFaceAct_strictMono g V).le_apply
  have hge_c' : kappa Alg' g' 0 ≤ evalFaceAct g' U (primPoly g' R (π c) (B c)) :=
    (hp'_prim c).1.trans (evalFaceAct_strictMono g' U).le_apply
  have hge_d' : kappa Alg' g' 0 ≤ evalFaceAct g' V (primPoly g' R (π d) (B d)) :=
    (hp'_prim d).1.trans (evalFaceAct_strictMono g' V).le_apply
  have hbc : band g (evalFaceAct g U (p c)) = faceMap U (band g (p c)) :=
    band_evalFaceAct g U (hp_prim c).1
  have hbd : band g (evalFaceAct g V (p d)) = faceMap V (band g (p d)) :=
    band_evalFaceAct g V (hp_prim d).1
  have hbc' : band g' (evalFaceAct g' U (primPoly g' R (π c) (B c))) = faceMap U (band g (p c)) := by
    rw [band_evalFaceAct g' U (hp'_prim c).1, hp'_band c]
  have hbd' : band g' (evalFaceAct g' V (primPoly g' R (π d) (B d))) = faceMap V (band g (p d)) := by
    rw [band_evalFaceAct g' V (hp'_prim d).1, hp'_band d]
  rcases lt_trichotomy (faceMap U (band g (p c))) (faceMap V (band g (p d))) with hlt | hfeq | hgt
  · exact ⟨fun _ => lt_of_band_lt g hge_c hge_d (by rw [hbc, hbd]; exact hlt),
           fun _ => lt_of_band_lt g' hge_c' hge_d' (by rw [hbc', hbd']; exact hlt)⟩
  · rw [evalFaceAct_lt_iff_primLt_of_band_eq g p hp_prim hfeq]
    have H := primLt_isMultiMonoOrdInv g p hp_prim hp_inj
    rcases H.total ⟨c, incOfFace U (band g (p c))⟩ ⟨d, incOfFace V (band g (p d))⟩ with hlt | heq | hgt
    · have hlex := (hclass c d (incOfFace U (band g (p c))) (incOfFace V (band g (p d)))).mp hlt
      exact ⟨fun _ => hlt, fun _ => evalFaceAct_primPoly_lt_of_lex g' R hR π B hfeq hlex⟩
    · have hcd : c = d := congrArg Sigma.fst heq
      subst hcd
      have hinc : incOfFace U (band g (p c)) = incOfFace V (band g (p c)) :=
        eq_of_heq (Sigma.mk.inj heq).2
      have hact_eq : evalFaceAct g' U (primPoly g' R (π c) (B c)) =
          evalFaceAct g' V (primPoly g' R (π c) (B c)) := by
        apply evalFaceAct_eq_of_faceMap_eq g' (hp'_prim c).1
        intro j hj
        rw [hp'_band c] at hj
        rcases hj.eq_or_lt with rfl | hlt_j
        · exact hfeq
        · exact congrArg (fun f : Inc (band g (p c)) => f.val ⟨j, hlt_j⟩) hinc
      rw [hact_eq, hinc]
      exact ⟨fun h => (lt_irrefl _ h).elim, fun h => (H.irrefl _ h).elim⟩
    · have hlex := (hclass d c (incOfFace V (band g (p d))) (incOfFace U (band g (p c)))).mp hgt
      have hgt' := evalFaceAct_primPoly_lt_of_lex g' R hR π B hfeq.symm hlex
      exact ⟨fun h => (h.trans hgt').false.elim, fun h => (H.asym h hgt).elim⟩
  · have hgt1 : evalFaceAct g V (p d) < evalFaceAct g U (p c) :=
      lt_of_band_lt g hge_d hge_c (by rw [hbc, hbd]; exact hgt)
    have hgt2 : evalFaceAct g' V (primPoly g' R (π d) (B d)) <
        evalFaceAct g' U (primPoly g' R (π c) (B c)) :=
      lt_of_band_lt g' hge_d' hge_c' (by rw [hbc', hbd']; exact hgt)
    exact ⟨fun h => (h.trans hgt2).false.elim, fun h => (h.trans hgt1).false.elim⟩

/-- **Bounded Multi-Point Tower-Monoid Realization Theorem**:
    Given `K < o` and a critical point `K' < o'` with `∀ r, κ_r(g) < K → κ_r(g') < K'`,
    any finite tuple `x : I → Set.Iio o` lying strictly below `K` transfers to a tuple
    `y : I → Set.Iio o'` lying strictly below `K'` that preserves `<` and all `evalFaceAct · S`. -/
theorem realize_family_towerMonoid_below (g : Self ho) (g' : Self ho')
    {K : Set.Iio o} {K' : Set.Iio o'} (hK' : IsCrit ho' K')
    (hκ : ∀ r : ℕ, kappa Alg g r < K → kappa Alg' g' r < K')
    {I : Type*} [Finite I] (x : I → Set.Iio o) (hx_lt : ∀ i : I, x i < K) :
    ∃ y : I → Set.Iio o',
      (∀ i k : I, y i < y k ↔ x i < x k) ∧
      (∀ S : Finset ℕ, ∀ i k : I, evalFaceAct g' S (y i) = y k ↔ evalFaceAct g S (x i) = x k) ∧
      (∀ i : I, y i < K') := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  have hez : ∀ i : I, ∃ U : Finset ℕ, ∃ p : Set.Iio o,
      kappa Alg g 0 ≤ x i →
        IsPrimitive g p ∧ U ⊆ Finset.range (faceMap U (band g p)) ∧ x i = evalFaceAct g U p := by
    intro i
    by_cases hx : kappa Alg g 0 ≤ x i
    · obtain ⟨U, p, hp, hU, hxeq⟩ := exists_ez_normal_form g hx
      have hU' : U ⊆ Finset.range (faceMap U (band g p)) := by
        rwa [hxeq, band_evalFaceAct g U hp.1] at hU
      exact ⟨U, p, fun _ => ⟨hp, hU', hxeq⟩⟩
    · exact ⟨∅, kappa Alg g 0, fun h => (hx h).elim⟩
  choose U_x p_x h_ez using hez
  let Pset : Finset (Set.Iio o) :=
    (Finset.univ.filter (fun i : I => kappa Alg g 0 ≤ x i)).image p_x
  let m : ℕ := Pset.card
  let eP : Pset ≃ Fin m := Finset.equivFin Pset
  let p : Fin m → Set.Iio o := fun c => (eP.symm c).val
  have hp_inj : Function.Injective p := fun c d hcd => eP.symm.injective (Subtype.ext hcd)
  have hp_prim : ∀ c : Fin m, IsPrimitive g (p c) := by
    intro c
    have hmem : p c ∈ Pset := (eP.symm c).prop
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    rw [← heq]
    exact (h_ez i (Finset.mem_filter.mp hi).2).1
  obtain ⟨π, B, hclass⟩ := classify_multi_order (primLt_isMultiMonoOrdInv g p hp_prim hp_inj)
  let R : ℕ := Finset.univ.sup (fun c : Fin m => band g (p c))
  have hR : ∀ c : Fin m, band g (p c) ≤ R := fun c =>
    Finset.le_sup (f := fun c : Fin m => band g (p c)) (Finset.mem_univ c)
  let p' : Fin m → Set.Iio o' := fun c => primPoly g' R (π c) (B c)
  have hp'_band : ∀ c : Fin m, band g' (p' c) = band g (p c) := fun c =>
    (primPoly_band_and_primitive g' R (π c) (B c)).1
  have hp'_prim : ∀ c : Fin m, IsPrimitive g' (p' c) := fun c =>
    (primPoly_band_and_primitive g' R (π c) (B c)).2
  have hact_lt_iff : ∀ (c d : Fin m) (U V : Finset ℕ),
      evalFaceAct g' U (p' c) < evalFaceAct g' V (p' d) ↔
      evalFaceAct g U (p c) < evalFaceAct g V (p d) :=
    primPoly_act_lt_iff_local g g' p hp_prim hp_inj R hR π B hclass
  have hp'_inj : Function.Injective p' := by
    intro c d hcd
    by_contra hne
    have hpne : p c ≠ p d := fun h => hne (hp_inj h)
    rcases lt_trichotomy (p c) (p d) with hlt | heq | hgt
    · have := (hact_lt_iff c d ∅ ∅).mpr (by simpa [evalFaceAct_empty] using hlt)
      simp only [evalFaceAct_empty, hcd] at this
      exact lt_irrefl _ this
    · exact hpne heq
    · have := (hact_lt_iff d c ∅ ∅).mpr (by simpa [evalFaceAct_empty] using hgt)
      simp only [evalFaceAct_empty, hcd] at this
      exact lt_irrefl _ this
  let belowRank : I → ℕ := fun i => (Finset.univ.filter (fun j : I => x j < x i)).card
  have hbelow_lt : ∀ i k : I, belowRank i < belowRank k ↔ x i < x k := by
    intro i k
    constructor
    · intro hcard
      by_contra hle
      have hsub : Finset.univ.filter (fun j : I => x j < x k) ⊆
          Finset.univ.filter (fun j : I => x j < x i) := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans_le (not_lt.mp hle)⟩
      exact (lt_of_lt_of_le hcard (Finset.card_le_card hsub)).false
    · intro hlt
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hlt⟩,
        fun heq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j : I => x j < x k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [← heq] at hi
      exact (Finset.mem_filter.mp hi).2.false
  let cOf : (i : I) → kappa Alg g 0 ≤ x i → Fin m := fun i hi =>
    eP ⟨p_x i, Finset.mem_image_of_mem p_x (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  have hp_cOf : ∀ (i : I) (hi : kappa Alg g 0 ≤ x i), p (cOf i hi) = p_x i := by
    intro i hi; dsimp [p, cOf]; simp
  let y : I → Set.Iio o' := fun i =>
    if hi : kappa Alg g 0 ≤ x i then evalFaceAct g' (U_x i) (p' (cOf i hi))
    else natIio g' (belowRank i)
  refine ⟨y, ?_, ?_, ?_⟩
  · -- Order preservation
    intro i k
    by_cases hi : kappa Alg g 0 ≤ x i <;> by_cases hk : kappa Alg g 0 ≤ x k
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      rw [hact_lt_iff (cOf i hi) (cOf k hk) (U_x i) (U_x k), hp_cOf i hi, hp_cOf k hk,
        ← (h_ez i hi).2.2, ← (h_ez k hk).2.2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      have h1 : ¬ x i < x k := not_lt.mpr ((not_le.mp hk).le.trans hi)
      have h2 : ¬ evalFaceAct g' (U_x i) (p' (cOf i hi)) < natIio g' (belowRank k) :=
        not_lt.mpr ((natIio_lt_kappa_zero g' _).le.trans
          ((hp'_prim (cOf i hi)).1.trans (evalFaceAct_strictMono g' (U_x i)).le_apply))
      simp [h1, h2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      have h1 : x i < x k := (not_le.mp hi).trans_le hk
      have h2 : natIio g' (belowRank i) < evalFaceAct g' (U_x k) (p' (cOf k hk)) :=
        (natIio_lt_kappa_zero g' _).trans_le
          ((hp'_prim (cOf k hk)).1.trans (evalFaceAct_strictMono g' (U_x k)).le_apply)
      simp [h1, h2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      rw [natIio_lt_iff, hbelow_lt]
  · -- Action equality preservation
    intro S i k
    by_cases hi : kappa Alg g 0 ≤ x i <;> by_cases hk : kappa Alg g 0 ≤ x k
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      have hUi : U_x i ⊆ Finset.range (faceMap (U_x i) (band g (p (cOf i hi)))) := by
        rw [hp_cOf i hi]; exact (h_ez i hi).2.1
      have hUk : U_x k ⊆ Finset.range (faceMap (U_x k) (band g (p (cOf k hk)))) := by
        rw [hp_cOf k hk]; exact (h_ez k hk).2.1
      have hUi' : U_x i ⊆ Finset.range (faceMap (U_x i) (band g' (p' (cOf i hi)))) := by
        rw [hp'_band (cOf i hi)]; exact hUi
      have hUk' : U_x k ⊆ Finset.range (faceMap (U_x k) (band g' (p' (cOf k hk)))) := by
        rw [hp'_band (cOf k hk)]; exact hUk
      have hxi : x i = evalFaceAct g (U_x i) (p (cOf i hi)) := by
        rw [hp_cOf i hi]; exact (h_ez i hi).2.2
      have hxk : x k = evalFaceAct g (U_x k) (p (cOf k hk)) := by
        rw [hp_cOf k hk]; exact (h_ez k hk).2.2
      conv_rhs => rw [hxi, hxk]
      rw [evalFaceAct_eq_iff_ez g' S (hp'_prim (cOf i hi)) (hp'_prim (cOf k hk)) hUi' hUk',
        evalFaceAct_eq_iff_ez g S (hp_prim (cOf i hi)) (hp_prim (cOf k hk)) hUi hUk,
        hp'_band (cOf i hi), hp'_inj.eq_iff, hp_inj.eq_iff]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      have h1 : evalFaceAct g S (x i) ≠ x k :=
        ne_of_gt ((not_le.mp hk).trans_le (hi.trans (evalFaceAct_strictMono g S).le_apply))
      have h2 : evalFaceAct g' S (evalFaceAct g' (U_x i) (p' (cOf i hi))) ≠ natIio g' (belowRank k) :=
        ne_of_gt ((natIio_lt_kappa_zero g' _).trans_le
          (((hp'_prim (cOf i hi)).1.trans (evalFaceAct_strictMono g' (U_x i)).le_apply).trans
            (evalFaceAct_strictMono g' S).le_apply))
      simp [h1, h2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      rw [evalFaceAct_natIio, evalFaceAct_fix_of_lt_kappa_zero g S (not_le.mp hi)]
      have h1 : x i ≠ x k := ne_of_lt ((not_le.mp hi).trans_le hk)
      have h2 : natIio g' (belowRank i) ≠ evalFaceAct g' (U_x k) (p' (cOf k hk)) :=
        ne_of_lt ((natIio_lt_kappa_zero g' _).trans_le
          ((hp'_prim (cOf k hk)).1.trans (evalFaceAct_strictMono g' (U_x k)).le_apply))
      simp [h1, h2]
    · dsimp [y]; simp only [hi, hk, ↓reduceDIte]
      rw [evalFaceAct_natIio, evalFaceAct_fix_of_lt_kappa_zero g S (not_le.mp hi)]
      constructor
      · intro heq
        rcases lt_trichotomy (x i) (x k) with hlt | hxeq | hgt
        · exact ((natIio_lt_iff g').mpr ((hbelow_lt i k).mpr hlt) |>.ne heq).elim
        · exact hxeq
        · exact ((natIio_lt_iff g').mpr ((hbelow_lt k i).mpr hgt) |>.ne' heq).elim
      · intro hxeq
        have hbr : belowRank i = belowRank k := by dsimp [belowRank]; rw [hxeq]
        rw [hbr]
  · -- Upper bound `∀ i, y i < K'`
    intro i
    by_cases hi : kappa Alg g 0 ≤ x i
    · dsimp [y]; simp only [hi, ↓reduceDIte]
      have hxi : x i = evalFaceAct g (U_x i) (p (cOf i hi)) := by
        rw [hp_cOf i hi]; exact (h_ez i hi).2.2
      have hband_eq : faceMap (U_x i) (band g (p (cOf i hi))) = band g (x i) := by
        rw [hxi, band_evalFaceAct g (U_x i) (hp_prim (cOf i hi)).1]
      have hκ_lt : kappa Alg g (faceMap (U_x i) (band g (p (cOf i hi)))) < K := by
        rw [hband_eq]
        exact (band_spec g hi).1.trans_lt (hx_lt i)
      exact evalFaceAct_primPoly_lt_of_isCrit g' R (π (cOf i hi)) (B (cOf i hi)) (U_x i)
        hK' (hκ _ hκ_lt)
    · dsimp [y]; simp only [hi, ↓reduceDIte]
      change ((belowRank i : ℕ) : Ordinal.{v}) < K'.val
      exact (Ordinal.natCast_lt_omega0 (belowRank i)).trans (omega_lt_of_isCrit hK')

/-- **One-way bounded transfer for `IsTowerMonoid w` below any critical point `crit w_top`**. -/
theorem fin_transfer_towerMonoid_below
    (z : Self ho) (z' : Self ho') (w w_top : Code)
    (W : Set Code) (hW : ∀ u ∈ W, IsTowerMonoid w u)
    {I : Type*} [Finite I] (P : Pattern I) :
    ObservesBelow Cmp z W ((Alg).crit (RealizeQiSource.eval Cmp z w_top)) P →
    ObservesBelow Cmp' z' W ((Alg').crit (RealizeQiSource.eval Cmp' z' w_top)) P := by
  rintro ⟨x, ⟨hlt_x, hmove_x⟩, hx_lt⟩
  let g := RealizeQiSource.eval Cmp z w
  let g' := RealizeQiSource.eval Cmp' z' w
  obtain ⟨y, hy_lt, hy_act, hy_bnd⟩ := realize_family_towerMonoid_below g g'
    (isCrit_crit (RealizeQiSource.eval Cmp' z' w_top))
    (fun r hr => (kappa_lt_crit_iff z z' w w_top r).mp hr)
    x hx_lt
  refine ⟨y, ⟨fun i k => (hy_lt i k).trans (hlt_x i k), fun u hu i k => ?_⟩, hy_bnd⟩
  obtain ⟨S, hS⟩ := hW u hu
  rw [eval_hasTowerFace_act z' w hS, hy_act S i k, ← eval_hasTowerFace_act z w hS]
  exact hmove_x u hu i k

/-- **Exact Bounded `[Finite I]` Invariance for `IsTowerMonoid w` below Any Critical Point `crit w_top`**. -/
theorem multi_invariant_towerMonoid_below
    (z : Self ho) (z' : Self ho') (w w_top : Code)
    (W : Set Code) (hW : ∀ u ∈ W, IsTowerMonoid w u)
    {I : Type*} [Finite I] (P : Pattern I) :
    ObservesBelow Cmp z W ((Alg).crit (RealizeQiSource.eval Cmp z w_top)) P ↔
    ObservesBelow Cmp' z' W ((Alg').crit (RealizeQiSource.eval Cmp' z' w_top)) P :=
  ⟨fin_transfer_towerMonoid_below z z' w w_top W hW P,
   fin_transfer_towerMonoid_below z' z w w_top W hW P⟩

end TowerMonoidBounded

/-! ## Section 4. Unconditional All-`n` Multi-Point Invariance for Active Two-Block & `m`-Block Tower Monoids -/

section MultiBlockTowerMonoid

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

theorem crit_ge_of_isTowerMonoid (z : Self ho) (w : Code) {u : Code}
    (hu : IsTowerMonoid w u) :
    (Alg).crit (RealizeQiSource.eval Cmp z w) ≤ (Alg).crit (RealizeQiSource.eval Cmp z u) := by
  obtain ⟨S, hS⟩ := hu
  by_contra hlt
  push Not at hlt
  have hfix : (Alg).act (RealizeQiSource.eval Cmp z u)
      ((Alg).crit (RealizeQiSource.eval Cmp z u)) =
      (Alg).crit (RealizeQiSource.eval Cmp z u) := by
    rw [eval_hasTowerFace_act z w hS]
    exact evalFaceAct_fix_of_lt_kappa_zero (RealizeQiSource.eval Cmp z w) S hlt
  exact lt_irrefl _ ((RoadRecover.fixed_iff (RealizeQiSource.eval Cmp z u) _).mp hfix)

/-- **Unconditional All-`n` Multi-Point Invariance for Active Two-Block Tower Monoids**:
    for any `w_lo, w_hi : Code`, finite `W_lo ⊆ IsTowerMonoid w_lo` with all crits `< crit w_hi`,
    arbitrary (finite or infinite) `W_hi ⊆ IsTowerMonoid w_hi` with `w_hi ∈ W_hi`, and any
    `[Finite I]` pattern `P` with no strict `W_lo`-move edges landing in the `w_hi`-moved region,
    `Observes Cmp z (W_lo ∪ W_hi) P ↔ Observes Cmp' z' (W_lo ∪ W_hi) P`. -/
theorem multi_invariant_two_block_towerMonoid
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w_lo w_hi : Code)
    {W_lo W_hi : Set Code}
    (hW_lo_fin : W_lo.Finite)
    (hW_lo : ∀ u ∈ W_lo, IsTowerMonoid w_lo u)
    (hW_lo_crit : ∀ u ∈ W_lo,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w_hi))
    (hw_hi : w_hi ∈ W_hi)
    (hW_hi : ∀ v ∈ W_hi, IsTowerMonoid w_hi v)
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_lo, ∀ i j : I, ¬ P.move w_hi j j → P.lt i j → ¬ P.move u i j) :
    Observes Cmp z (W_lo ∪ W_hi) P ↔ Observes Cmp' z' (W_lo ∪ W_hi) P :=
  fin_invariant_union_active_lower_crits z z' w_hi hw_hi
    (fun v hv => crit_ge_of_isTowerMonoid z w_hi (hW_hi v hv))
    hW_lo_fin hW_lo_crit
    (fun _ _ Q => multi_invariant_towerMonoid_below z z' w_lo w_hi W_lo hW_lo Q)
    (fun _ _ Q => multi_invariant_towerMonoid z z' w_hi W_hi hW_hi Q)
    P hno_high_move

/-- **Bounded Active Two-Block Tower-Monoid Invariance** below any `crit w_top` (`crit w_hi ≤ crit w_top`). -/
theorem multi_invariant_two_block_towerMonoid_below
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w_lo w_hi w_top : Code)
    {W_lo W_hi : Set Code}
    (hhi_top : (Alg).crit (RealizeQiSource.eval Cmp z w_hi) ≤
      (Alg).crit (RealizeQiSource.eval Cmp z w_top))
    (hW_lo_fin : W_lo.Finite)
    (hW_lo : ∀ u ∈ W_lo, IsTowerMonoid w_lo u)
    (hW_lo_crit : ∀ u ∈ W_lo,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w_hi))
    (hw_hi : w_hi ∈ W_hi)
    (hW_hi : ∀ v ∈ W_hi, IsTowerMonoid w_hi v)
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_lo, ∀ i j : I, ¬ P.move w_hi j j → P.lt i j → ¬ P.move u i j) :
    ObservesBelow Cmp z (W_lo ∪ W_hi) ((Alg).crit (RealizeQiSource.eval Cmp z w_top)) P ↔
    ObservesBelow Cmp' z' (W_lo ∪ W_hi) ((Alg').crit (RealizeQiSource.eval Cmp' z' w_top)) P :=
  fin_invariant_union_active_lower_crits_below z z' w_hi w_top hw_hi hhi_top
    (fun v hv => crit_ge_of_isTowerMonoid z w_hi (hW_hi v hv))
    hW_lo_fin hW_lo_crit
    (fun _ _ Q => multi_invariant_towerMonoid_below z z' w_lo w_hi W_lo hW_lo Q)
    (fun _ _ Q => multi_invariant_towerMonoid_below z z' w_hi w_top W_hi hW_hi Q)
    P hno_high_move

/-- Union of all code sets in a list of `(baseCode, codeSet)` blocks. -/
def chainUnion : List (Code × Set Code) → Set Code
  | [] => ∅
  | b :: rest => b.2 ∪ chainUnion rest

/-- A valid ascending chain of active tower-monoid blocks `(w_0, W_0), ..., (w_{m-1}, W_{m-1})`
    where every non-final block `W_a` is finite and strictly below the next block's base `w_{a+1}`. -/
def ValidTowerChain (z : Self ho) : List (Code × Set Code) → Prop
  | [] => True
  | [(w, W)] => w ∈ W ∧ ∀ u ∈ W, IsTowerMonoid w u
  | (w₁, W₁) :: (w₂, W₂) :: rest =>
      w₁ ∈ W₁ ∧ W₁.Finite ∧ (∀ u ∈ W₁, IsTowerMonoid w₁ u) ∧
      (∀ u ∈ W₁, (Alg).crit (RealizeQiSource.eval Cmp z u) <
        (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∧
      ValidTowerChain z ((w₂, W₂) :: rest)

/-- Pattern condition for an ascending tower chain: for each step `(w₁, W₁) :: (w₂, W₂) :: rest`,
    no strict `W₁`-move edge lands in the `w₂`-moved region. -/
def ChainNoHighMove {I : Type w} (P : Pattern I) : List (Code × Set Code) → Prop
  | [] => True
  | [_] => True
  | (_, W₁) :: (w₂, W₂) :: rest =>
      (∀ u ∈ W₁, ∀ i j : I, ¬ P.move w₂ j j → P.lt i j → ¬ P.move u i j) ∧
      ChainNoHighMove P ((w₂, W₂) :: rest)

theorem chainHead_mem_chainUnion (w : Code) (W : Set Code) (rest : List (Code × Set Code))
    (hw : w ∈ W) : w ∈ chainUnion ((w, W) :: rest) :=
  Set.mem_union_left _ hw

theorem validTowerChain_crit_ge (z : Self ho) :
    ∀ (w : Code) (W : Set Code) (rest : List (Code × Set Code)),
      ValidTowerChain z ((w, W) :: rest) →
      ∀ v ∈ chainUnion ((w, W) :: rest),
        (Alg).crit (RealizeQiSource.eval Cmp z w) ≤ (Alg).crit (RealizeQiSource.eval Cmp z v)
  | w, W, [], ⟨_, hW⟩, v, hv => by
      simp only [chainUnion, Set.union_empty] at hv
      exact crit_ge_of_isTowerMonoid z w (hW v hv)
  | w₁, W₁, (w₂, W₂) :: rest, ⟨hw₁, _, hW₁, hlt, hrest⟩, v, hv => by
      rcases hv with hv₁ | hv₂
      · exact crit_ge_of_isTowerMonoid z w₁ (hW₁ v hv₁)
      · have hw₁_lt_w₂ : (Alg).crit (RealizeQiSource.eval Cmp z w₁) <
            (Alg).crit (RealizeQiSource.eval Cmp z w₂) := hlt w₁ hw₁
        exact hw₁_lt_w₂.le.trans (validTowerChain_crit_ge z w₂ W₂ rest hrest v hv₂)

theorem validTowerChain_transfer (z : Self ho) (z' : Self ho') :
    ∀ L : List (Code × Set Code), ValidTowerChain z L → ValidTowerChain z' L
  | [], _ => trivial
  | [(_, _)], h => h
  | (_, _) :: (w₂, W₂) :: rest, ⟨hw₁, hfin, hW₁, hlt, hrest⟩ =>
      ⟨hw₁, hfin, hW₁,
        fun u hu => crit_lt_transfer z z' u w₂ (hlt u hu),
        validTowerChain_transfer z z' ((w₂, W₂) :: rest) hrest⟩

theorem chainNoHighMove_restrict {I : Type w} {P : Pattern I} {p : I → Prop} :
    ∀ L : List (Code × Set Code), ChainNoHighMove P L →
      ChainNoHighMove (I := { i : I // p i })
        { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 } L
  | [], _ => trivial
  | [_], _ => trivial
  | (_, _) :: (_, _) :: rest, ⟨hstep, hrest⟩ =>
      ⟨fun u hu i j hnf hlt => hstep u hu i.1 j.1 hnf hlt,
        chainNoHighMove_restrict ((_, _) :: rest) hrest⟩

/-- **Arbitrary-Depth `m`-Block Active Tower-Monoid Invariance Theorem (`[Finite I]`)**:
    for any nonempty ascending chain `L = (w_0, W_0) :: ... :: (w_{m-1}, W_{m-1})` of active
    tower-monoid blocks (`ValidTowerChain z L`), and any `[Finite I]` pattern `P` with
    `ChainNoHighMove P L`,
    `Observes Cmp z (chainUnion L) P ↔ Observes Cmp' z' (chainUnion L) P`. -/
theorem multi_invariant_towerMonoid_chain
    (z : Self ho) (z' : Self ho') :
    ∀ (L : List (Code × Set Code)), ValidTowerChain z L →
      ∀ {I : Type w} [Finite I] (P : Pattern I), ChainNoHighMove P L →
        (Observes Cmp z (chainUnion L) P ↔ Observes Cmp' z' (chainUnion L) P) := by
  intro L
  match L with
  | [] =>
      intro _ I _ P _
      simp only [chainUnion]
      exact multi_invariant_towerMonoid z z' .gen ∅ (fun _ hu => hu.elim) P
  | [(w, W)] =>
      intro hL I _ P _
      simp only [chainUnion, Set.union_empty]
      exact multi_invariant_towerMonoid z z' w W hL.2 P
  | (w₁, W₁) :: (w₂, W₂) :: rest =>
      intro hL I _ P hno
      rcases hL with ⟨_, hfin₁, hW₁, hlt₁, hrest⟩
      rcases hno with ⟨hstep, hno_rest⟩
      have hw₂_mem : w₂ ∈ chainUnion ((w₂, W₂) :: rest) := by
        cases rest with
        | nil => exact Set.mem_union_left _ hrest.1
        | cons b bs => exact Set.mem_union_left _ hrest.1
      have ih : ∀ (J : Type w) [Finite J] (Q : Pattern J),
          ChainNoHighMove Q ((w₂, W₂) :: rest) →
          (Observes Cmp z (chainUnion ((w₂, W₂) :: rest)) Q ↔
           Observes Cmp' z' (chainUnion ((w₂, W₂) :: rest)) Q) :=
        fun J _ Q hQ => multi_invariant_towerMonoid_chain z z' ((w₂, W₂) :: rest) hrest Q hQ
      change Observes Cmp z (W₁ ∪ chainUnion ((w₂, W₂) :: rest)) P ↔
        Observes Cmp' z' (W₁ ∪ chainUnion ((w₂, W₂) :: rest)) P
      constructor
      · rintro ⟨x, hx⟩
        let I_low := { i : I // x i < (Alg).crit (RealizeQiSource.eval Cmp z w₂) }
        let I_high := { i : I // (Alg).crit (RealizeQiSource.eval Cmp z w₂) ≤ x i }
        let Q_low : Pattern I_low := { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 }
        let Q_high : Pattern I_high := { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 }
        have hQ_low : ObservesBelow Cmp z W₁ ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) Q_low :=
          ⟨fun i => x i.1,
            ⟨fun i j => hx.1 i.1 j.1, fun u hu i j => hx.2 u (Set.mem_union_left _ hu) i.1 j.1⟩,
            fun i => i.2⟩
        have hQ_high : Observes Cmp z (chainUnion ((w₂, W₂) :: rest)) Q_high :=
          ⟨fun i => x i.1,
            ⟨fun i j => hx.1 i.1 j.1, fun v hv i j => hx.2 v (Set.mem_union_right _ hv) i.1 j.1⟩⟩
        obtain ⟨y_low, hy_low, hy_low_lt⟩ :=
          fin_transfer_towerMonoid_below z z' w₁ w₂ W₁ hW₁ Q_low hQ_low
        obtain ⟨y_high, hy_high⟩ :=
          (ih I_high Q_high (chainNoHighMove_restrict ((w₂, W₂) :: rest) hno_rest)).mp hQ_high
        obtain ⟨y, hy, _⟩ := fin_glue_active_lower_crits z z' w₂ hw₂_mem
          (validTowerChain_crit_ge z w₂ W₂ rest hrest) hfin₁ hlt₁ P hstep hx hy_low hy_low_lt hy_high
        exact ⟨y, hy⟩
      · rintro ⟨x', hx'⟩
        have hrest' : ValidTowerChain z' ((w₂, W₂) :: rest) :=
          validTowerChain_transfer z z' ((w₂, W₂) :: rest) hrest
        let I_low := { i : I // x' i < (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) }
        let I_high := { i : I // (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) ≤ x' i }
        let Q_low : Pattern I_low := { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 }
        let Q_high : Pattern I_high := { lt := fun i j => P.lt i.1 j.1, move := fun c i j => P.move c i.1 j.1 }
        have hQ_low : ObservesBelow Cmp' z' W₁ ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) Q_low :=
          ⟨fun i => x' i.1,
            ⟨fun i j => hx'.1 i.1 j.1, fun u hu i j => hx'.2 u (Set.mem_union_left _ hu) i.1 j.1⟩,
            fun i => i.2⟩
        have hQ_high : Observes Cmp' z' (chainUnion ((w₂, W₂) :: rest)) Q_high :=
          ⟨fun i => x' i.1,
            ⟨fun i j => hx'.1 i.1 j.1, fun v hv i j => hx'.2 v (Set.mem_union_right _ hv) i.1 j.1⟩⟩
        obtain ⟨y_low, hy_low, hy_low_lt⟩ :=
          fin_transfer_towerMonoid_below z' z w₁ w₂ W₁ hW₁ Q_low hQ_low
        obtain ⟨y_high, hy_high⟩ :=
          (ih I_high Q_high (chainNoHighMove_restrict ((w₂, W₂) :: rest) hno_rest)).mpr hQ_high
        obtain ⟨y, hy, _⟩ := fin_glue_active_lower_crits z' z w₂ hw₂_mem
          (validTowerChain_crit_ge z' w₂ W₂ rest hrest') hfin₁
          (fun u hu => crit_lt_transfer z z' u w₂ (hlt₁ u hu)) P hstep hx' hy_low hy_low_lt hy_high
        exact ⟨y, hy⟩

/-- **Left-Application Prefix Closure** for active two-block tower monoids
    `appPrefixList l '' (W_lo ∪ W_hi)` (with finite `W_lo, W_hi`). -/
theorem multi_invariant_appPrefixList_two_block_towerMonoid
    {I : Type} [Finite I]
    (z : Self ho) (z' : Self ho') (l : List Code) (w_lo w_hi : Code)
    {W_lo W_hi : Set Code}
    (hW_lo_fin : W_lo.Finite) (hW_hi_fin : W_hi.Finite)
    (hW_lo : ∀ u ∈ W_lo, IsTowerMonoid w_lo u)
    (hW_lo_crit : ∀ u ∈ W_lo,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w_hi))
    (hw_hi : w_hi ∈ W_hi)
    (hW_hi : ∀ v ∈ W_hi, IsTowerMonoid w_hi v)
    (P : Pattern I)
    (hno_high_move : ∀ u ∈ W_lo, ∀ i j : I,
      ¬ P.move (appPrefixList l w_hi) j j → P.lt i j → ¬ P.move (appPrefixList l u) i j) :
    Observes Cmp z (appPrefixList l '' (W_lo ∪ W_hi)) P ↔
      Observes Cmp' z' (appPrefixList l '' (W_lo ∪ W_hi)) P := by
  have hfin : (W_lo ∪ W_hi).Finite := hW_lo_fin.union hW_hi_fin
  rw [observes_image_appPrefixList_iff z l hfin P,
      observes_image_appPrefixList_iff z' l hfin P]
  exact multi_invariant_two_block_towerMonoid z z' w_lo w_hi hW_lo_fin hW_lo hW_lo_crit
    hw_hi hW_hi (pullAppListPattern l P) (fun u hu i j hnf hlt hmv =>
      hno_high_move u hu i j
        (by rwa [← pullAppListPattern_move l P w_hi j j])
        ((pullAppListPattern_lt l P i j).mp hlt)
        ((pullAppListPattern_move l P u i j).mp hmv))

end MultiBlockTowerMonoid

#print axioms scalePtN_ne_of_ne
#print axioms act_scalePtN_ne_of_crit_le
#print axioms fin_invariant_union_active_lower_crits
#print axioms fin_invariant_union_active_lower_crits_below
#print axioms realize_family_towerMonoid_below
#print axioms multi_invariant_towerMonoid_below
#print axioms multi_invariant_two_block_towerMonoid
#print axioms multi_invariant_towerMonoid_chain
#print axioms multi_invariant_appPrefixList_two_block_towerMonoid

end LogicUnity.CrossRepo.GeminiRecoverActiveLowerLift
