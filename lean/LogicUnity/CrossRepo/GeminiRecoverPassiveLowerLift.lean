import LogicUnity.CrossRepo.GeminiRecoverTowerMonoid
import LogicUnity.CrossRepo.GeminiRecoverSelfAppSemigroup
import LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers
import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

/-!
# RECOVER: Universal Black-Box Passive-Lower-Critical Lifting Theorem (`[Finite I]`)
# and Unconditional `IsSelfAppSemigroup w ∪ W_pass` Multi-Point Invariance

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) with a **general, stage-independent (`∀ n`),
black-box multi-point (`[Finite I]`) lifting theorem** (zero `Leveled`, zero stage bounds,
zero internal structure required on the active witness):

1. **Universal Critical-Point Ordinal Scaling & Divisibility Laws** (Section 1):
   For any strong mover critical point `c = crit u₀` in `V_o` and `D := c * ω`:
   - `mul_omega_dvd_of_isCrit_lt`: for any critical point `K > c`, `∃ q, D * q = K`.
   - `scalePt c y := D * y + c` is strictly monotone, `≥ y`, always a limit ordinal,
     commutes with every strong mover `v` with `c < crit v` (`act_scalePt_of_lt_crit`),
     and satisfies `h(scalePt c y₁) ≠ scalePt c y₂` for every strong mover `h` with
     `crit h ≤ c` and every `y₁, y₂ < o` (`act_scalePt_ne_of_crit_le`).
2. **Universal Black-Box Passive-Lower-Critical Lifting Theorem** (Section 2):
   - `fin_transfer_union_passive_lower_crits` & `fin_invariant_union_passive_lower_crits`:
     for any limit ranks `o, o'`, strong movers `z : Self ho`, `z' : Self ho'`, code `w : Code`,
     active code set `W_act` with `w ∈ W_act` and `∀ v ∈ W_act, crit w ≤ crit v`, and any
     **finite** passive set `W_pass` with `∀ u ∈ W_pass, crit u < crit w`:
     if `z` and `z'` observe the same finite patterns on `W_act`, then they observe the same
     `[Finite I]` patterns on `W_act ∪ W_pass` whenever `W_pass` has no cross-point move edges.
3. **All-`n` Multi-Point Corollaries** (Section 3), for patterns in which no word of `W_pass` moves a point `i` to a point `j > i`
   (header corrected when filed, N:integrate-gemini-11: this condition was not said here):
   - `multi_invariant_selfAppSemigroup_union_passive_lower`: unconditional all-`n`, `[Finite I]`
     invariance for `W_act ∪ W_pass` where `W_act ⊆ IsSelfAppSemigroup w` (`w ∈ W_act`) and
     `W_pass` is any finite set of passive lower-critical codes.
   - `multi_invariant_full_selfAppSemigroup_union_passive_lower`: for `{u | IsSelfAppSemigroup w u} ∪ W_pass`.
   - `multi_invariant_appPrefixList_selfAppSemigroup_union_passive_lower`: left-application
     prefix closure `appPrefixList l '' (W_act ∪ W_pass)` for finite `W_act`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverTowerMonoid GeminiRecoverSelfAppSemigroup
open GeminiRecoverBandSeparatedPowers GeminiRecoverAppPrefixCancel
open scoped Classical

universe u v w

/-! ## Section 1. Universal Critical-Point Ordinal Scaling & Divisibility Laws -/

/-- Predicate that an element of `Set.Iio o` is the critical point of some strong mover. -/
def IsCrit {o : Ordinal.{u}} (ho : IsSuccPrelimit o) (c : Set.Iio o) : Prop :=
  ∃ u : Self ho, (universeAlgebra ho).crit u = c

section ScalingLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

theorem isCrit_crit (g : Self ho) : IsCrit ho ((Alg).crit g) :=
  ⟨g, rfl⟩

theorem isCrit_act {c : Set.Iio o} (h : Self ho) (hc : IsCrit ho c) :
    IsCrit ho ((Alg).act h c) := by
  obtain ⟨u, rfl⟩ := hc
  exact ⟨(Alg).app h u, (Alg).crit_app h u⟩

theorem isCrit_kappa (g : Self ho) : ∀ r : ℕ, IsCrit ho (kappa Alg g r)
  | 0 => ⟨g, rfl⟩
  | r + 1 => isCrit_act g (isCrit_kappa g r)

theorem omega_lt_of_isCrit {c : Set.Iio o} (hc : IsCrit ho c) :
    Ordinal.omega0 < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact Strong.above_omega (a := u.val) u.prop

theorem pos_of_isCrit' {c : Set.Iio o} (hc : IsCrit ho c) :
    (0 : Ordinal.{u}) < c.val :=
  Ordinal.omega0_pos.trans (omega_lt_of_isCrit hc)

theorem prelimit_of_isCrit' {c : Set.Iio o} (hc : IsCrit ho c) :
    IsSuccPrelimit c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact Strong.prelimit u.prop

theorem add_lt_of_isCrit' {c : Set.Iio o} (hc : IsCrit ho c)
    {α β : Set.Iio o} (hα : α < c) (hβ : β < c) : α.val + β.val < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact GeminiRecoverUnrelatedMovers2.add_lt_crit u hα hβ

theorem mul_lt_of_isCrit {c : Set.Iio o} (hc : IsCrit ho c)
    {α β : Set.Iio o} (hα : α < c) (hβ : β < c) : α.val * β.val < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact GeminiRecoverTowerMonoid.mul_lt_crit u hα hβ

theorem omega_lt_o (g : Self ho) : Ordinal.omega0 < o :=
  (omega_lt_of_isCrit (isCrit_crit g)).trans ((Alg).crit g).prop

theorem act_omega (g : Self ho) :
    ((Alg).act g ⟨Ordinal.omega0, omega_lt_o g⟩).val = Ordinal.omega0 := by
  have hlt : (⟨Ordinal.omega0, omega_lt_o g⟩ : Set.Iio o) < (Alg).crit g :=
    Subtype.coe_lt_coe.mp (omega_lt_of_isCrit (isCrit_crit g))
  exact congrArg Subtype.val ((Alg).crit_fix g _ hlt)

theorem nat_lt_o' (g : Self ho) (n : ℕ) : (n : Ordinal.{u}) < o :=
  ((Ordinal.natCast_lt_omega0 n).trans (omega_lt_of_isCrit (isCrit_crit g))).trans
    ((Alg).crit g).prop

theorem act_nat' (g : Self ho) (n : ℕ) (hn : (n : Ordinal.{u}) < o) :
    ((Alg).act g ⟨(n : Ordinal.{u}), hn⟩).val = (n : Ordinal.{u}) := by
  have hlt : (⟨(n : Ordinal.{u}), hn⟩ : Set.Iio o) < (Alg).crit g :=
    Subtype.coe_lt_coe.mp ((Ordinal.natCast_lt_omega0 n).trans (omega_lt_of_isCrit (isCrit_crit g)))
  exact congrArg Subtype.val ((Alg).crit_fix g _ hlt)

theorem mul_omega_lt_of_isCrit_lt {c K : Set.Iio o} (hK : IsCrit ho K)
    (hcK : c < K) : c.val * Ordinal.omega0 < K.val := by
  have hω_lt : (⟨Ordinal.omega0, (omega_lt_of_isCrit hK).trans K.prop⟩ : Set.Iio o) < K :=
    Subtype.coe_lt_coe.mp (omega_lt_of_isCrit hK)
  exact mul_lt_of_isCrit hK hcK hω_lt

/-- Every critical point `K` strictly above a critical point `c` is left-divisible by `c * ω`. -/
theorem mul_omega_dvd_of_isCrit_lt {c K : Set.Iio o} (hc : IsCrit ho c) (hK : IsCrit ho K)
    (hcK : c < K) : ∃ q : Ordinal.{u}, (c.val * Ordinal.omega0) * q = K.val := by
  set D : Ordinal.{u} := c.val * Ordinal.omega0
  have hD_pos : (0 : Ordinal.{u}) < D := mul_pos (pos_of_isCrit' hc) Ordinal.omega0_pos
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hD_lt_K : D < K.val := mul_omega_lt_of_isCrit_lt hK hcK
  set q : Ordinal.{u} := K.val / D
  set r : Ordinal.{u} := K.val % D
  have hdecomp : D * q + r = K.val := Ordinal.div_add_mod K.val D
  have hr_lt_D : r < D := Ordinal.mod_lt K.val hD_ne
  by_cases hr0 : r = 0
  · refine ⟨q, ?_⟩
    simpa [hr0] using hdecomp
  · exfalso
    have hr_pos : (0 : Ordinal.{u}) < r := pos_iff_ne_zero.mpr hr0
    have hDq_lt_K : D * q < K.val := by
      rw [← hdecomp]
      exact lt_add_of_pos_right (D * q) hr_pos
    have hr_lt_K : r < K.val := hr_lt_D.trans hD_lt_K
    have hsum_lt : D * q + r < K.val :=
      add_lt_of_isCrit' hK
        (α := ⟨D * q, hDq_lt_K.trans K.prop⟩)
        (β := ⟨r, hr_lt_K.trans K.prop⟩)
        (Subtype.coe_lt_coe.mp hDq_lt_K)
        (Subtype.coe_lt_coe.mp hr_lt_K)
    exact hsum_lt.ne hdecomp

theorem mul_omega_add_lt_o {c : Set.Iio o} (hc : IsCrit ho c) (y : Set.Iio o) :
    (c.val * Ordinal.omega0) * y.val + c.val < o := by
  obtain ⟨u₀, hu₀⟩ := hc
  obtain ⟨r, hr⟩ := orbit_cofinal u₀ (max c y)
  have hK : IsCrit ho (kappa Alg u₀ r) := isCrit_kappa u₀ r
  have hcK : c < kappa Alg u₀ r := lt_of_le_of_lt (le_max_left c y) hr
  have hyK : y < kappa Alg u₀ r := lt_of_le_of_lt (le_max_right c y) hr
  have hDK : c.val * Ordinal.omega0 < (kappa Alg u₀ r).val :=
    mul_omega_lt_of_isCrit_lt hK hcK
  have hmul_lt : (c.val * Ordinal.omega0) * y.val < (kappa Alg u₀ r).val :=
    mul_lt_of_isCrit hK
      (α := ⟨c.val * Ordinal.omega0, hDK.trans (kappa Alg u₀ r).prop⟩)
      (Subtype.coe_lt_coe.mp hDK) hyK
  have hadd_lt : (c.val * Ordinal.omega0) * y.val + c.val < (kappa Alg u₀ r).val :=
    add_lt_of_isCrit' hK
      (α := ⟨(c.val * Ordinal.omega0) * y.val, hmul_lt.trans (kappa Alg u₀ r).prop⟩)
      (Subtype.coe_lt_coe.mp hmul_lt) hcK
  exact hadd_lt.trans (kappa Alg u₀ r).prop

/-- The universal ordinal-scaling map `y ↦ (c * ω) * y + c` inside `Set.Iio o`. -/
noncomputable def scalePt {c : Set.Iio o} (hc : IsCrit ho c) (y : Set.Iio o) : Set.Iio o :=
  ⟨(c.val * Ordinal.omega0) * y.val + c.val, mul_omega_add_lt_o hc y⟩

theorem scalePt_strictMono {c : Set.Iio o} (hc : IsCrit ho c) :
    StrictMono (scalePt hc) := by
  intro y₁ y₂ hy
  change (c.val * Ordinal.omega0) * y₁.val + c.val < (c.val * Ordinal.omega0) * y₂.val + c.val
  have hc_lt_D : c.val < c.val * Ordinal.omega0 := by
    have h1 : (1 : Ordinal.{u}) < Ordinal.omega0 := by
      simp
    have h2 : c.val * 1 < c.val * Ordinal.omega0 :=
      (mul_lt_mul_iff_right₀ (pos_of_isCrit' hc)).2 h1
    simpa using h2
  have hstep1 : (c.val * Ordinal.omega0) * y₁.val + c.val <
      (c.val * Ordinal.omega0) * y₁.val + (c.val * Ordinal.omega0) :=
    (add_lt_add_iff_left _).2 hc_lt_D
  have hstep2 : (c.val * Ordinal.omega0) * y₁.val + (c.val * Ordinal.omega0) =
      (c.val * Ordinal.omega0) * (y₁.val + 1) := by
    rw [mul_add, mul_one]
  have hstep3 : (c.val * Ordinal.omega0) * (y₁.val + 1) ≤ (c.val * Ordinal.omega0) * y₂.val :=
    mul_le_mul_right (Order.add_one_le_of_lt (Subtype.coe_lt_coe.mpr hy)) _
  exact (hstep1.trans_eq hstep2).trans_le (hstep3.trans le_self_add)

theorem scalePt_ge {c : Set.Iio o} (hc : IsCrit ho c) (y : Set.Iio o) :
    y ≤ scalePt hc y := by
  change y.val ≤ (c.val * Ordinal.omega0) * y.val + c.val
  have hD_ge1 : (1 : Ordinal.{u}) ≤ c.val * Ordinal.omega0 := by
    have hpos : (0 : Ordinal.{u}) < c.val * Ordinal.omega0 :=
      mul_pos (pos_of_isCrit' hc) Ordinal.omega0_pos
    exact Order.add_one_le_of_lt hpos |>.trans' (by simp)
  have h1 : y.val ≤ (c.val * Ordinal.omega0) * y.val := by
    simpa using mul_le_mul_left hD_ge1 y.val
  exact h1.trans le_self_add

theorem scalePt_isSuccPrelimit {c : Set.Iio o} (hc : IsCrit ho c) (y : Set.Iio o) :
    IsSuccPrelimit (scalePt hc y).val :=
  isSuccPrelimit_add_of_pos (prelimit_of_isCrit' hc) (pos_of_isCrit' hc)

/-- Any strong mover `v` with `c < crit v` commutes with `scalePt hc`. -/
theorem act_scalePt_of_lt_crit {c : Set.Iio o} (hc : IsCrit ho c) (v : Self ho)
    (hcv : c < (Alg).crit v) (y : Set.Iio o) :
    (Alg).act v (scalePt hc y) = scalePt hc ((Alg).act v y) := by
  have hD_lt_v : c.val * Ordinal.omega0 < ((Alg).crit v).val :=
    mul_omega_lt_of_isCrit_lt (isCrit_crit v) hcv
  have hD_lt_o : c.val * Ordinal.omega0 < o := hD_lt_v.trans ((Alg).crit v).prop
  have hDy_lt_o : (c.val * Ordinal.omega0) * y.val < o :=
    (le_self_add : (c.val * Ordinal.omega0) * y.val ≤
      (c.val * Ordinal.omega0) * y.val + c.val).trans_lt (mul_omega_add_lt_o hc y)
  have hvD : ((Alg).act v ⟨c.val * Ordinal.omega0, hD_lt_o⟩).val = c.val * Ordinal.omega0 :=
    congrArg Subtype.val ((Alg).crit_fix v _ (Subtype.coe_lt_coe.mp hD_lt_v))
  have hvc : ((Alg).act v c).val = c.val :=
    congrArg Subtype.val ((Alg).crit_fix v c hcv)
  apply Subtype.ext
  change ((Alg).act v ⟨((c.val * Ordinal.omega0) * y.val) + c.val, mul_omega_add_lt_o hc y⟩).val =
    (c.val * Ordinal.omega0) * ((Alg).act v y).val + c.val
  rw [GeminiRecoverUnrelatedMovers2.act_add v ⟨(c.val * Ordinal.omega0) * y.val, hDy_lt_o⟩ c
        (mul_omega_add_lt_o hc y),
      GeminiRecoverTowerMonoid.act_mul v ⟨c.val * Ordinal.omega0, hD_lt_o⟩ y hDy_lt_o,
      hvD, hvc]

/-- **Universal Disjoint-Range Scaling Law**: any strong mover `h` with `crit h ≤ c`
    never maps any `scalePt hc y₁` to any `scalePt hc y₂`. -/
theorem act_scalePt_ne_of_crit_le {c : Set.Iio o} (hc : IsCrit ho c) (h : Self ho)
    (hhc : (Alg).crit h ≤ c) (y₁ y₂ : Set.Iio o) :
    (Alg).act h (scalePt hc y₁) ≠ scalePt hc y₂ := by
  intro heq
  have hval := congrArg Subtype.val heq
  set D : Ordinal.{u} := c.val * Ordinal.omega0
  have hc_lt_hc : c < (Alg).act h c :=
    lt_of_le_of_ne ((Alg).act_strictMono h).le_apply
      (fun hfix => hhc.not_gt ((RoadRecover.fixed_iff h c).mp hfix.symm))
  have hhc_crit : IsCrit ho ((Alg).act h c) := isCrit_act h hc
  obtain ⟨q₁, hq₁⟩ := mul_omega_dvd_of_isCrit_lt hc hhc_crit hc_lt_hc
  have hD_lt_o : D < o := by
    have h1 : D < ((Alg).act h c).val := mul_omega_lt_of_isCrit_lt hhc_crit hc_lt_hc
    exact h1.trans ((Alg).act h c).prop
  have hDy_lt_o : D * y₁.val < o :=
    (le_self_add : D * y₁.val ≤ D * y₁.val + c.val).trans_lt (mul_omega_add_lt_o hc y₁)
  have hact_D : ((Alg).act h ⟨D, hD_lt_o⟩).val = ((Alg).act h c).val * Ordinal.omega0 := by
    have hmul := GeminiRecoverTowerMonoid.act_mul h c ⟨Ordinal.omega0, omega_lt_o h⟩ hD_lt_o
    rw [act_omega h] at hmul
    exact hmul
  have hact_lhs : ((Alg).act h (scalePt hc y₁)).val =
      D * (q₁ * Ordinal.omega0 * ((Alg).act h y₁).val + q₁) := by
    change ((Alg).act h ⟨D * y₁.val + c.val, mul_omega_add_lt_o hc y₁⟩).val = _
    rw [GeminiRecoverUnrelatedMovers2.act_add h ⟨D * y₁.val, hDy_lt_o⟩ c (mul_omega_add_lt_o hc y₁),
        GeminiRecoverTowerMonoid.act_mul h ⟨D, hD_lt_o⟩ y₁ hDy_lt_o,
        hact_D, ← hq₁, mul_assoc, mul_assoc, ← mul_add]
    simp only [D, mul_assoc]
  rw [hact_lhs] at hval
  change D * (q₁ * Ordinal.omega0 * ((Alg).act h y₁).val + q₁) = D * y₂.val + c.val at hval
  set Q : Ordinal.{u} := q₁ * Ordinal.omega0 * ((Alg).act h y₁).val + q₁
  rcases le_or_gt Q y₂.val with hle | hgt
  · have h1 : D * Q ≤ D * y₂.val := mul_le_mul_right hle D
    have h2 : D * y₂.val < D * y₂.val + c.val :=
      lt_add_of_pos_right (D * y₂.val) (pos_of_isCrit' hc)
    exact (h1.trans_lt h2).ne hval
  · have hstep : y₂.val + 1 ≤ Q := Order.add_one_le_of_lt hgt
    have hc_lt_D : c.val < D := by
      have h1 : (1 : Ordinal.{u}) < Ordinal.omega0 := by
        simp
      have h2 : c.val * 1 < c.val * Ordinal.omega0 :=
        (mul_lt_mul_iff_right₀ (pos_of_isCrit' hc)).2 h1
      simpa [D] using h2
    have h1 : D * y₂.val + c.val < D * y₂.val + D := (add_lt_add_iff_left _).2 hc_lt_D
    have h2 : D * y₂.val + D = D * (y₂.val + 1) := by rw [mul_add, mul_one]
    have h3 : D * (y₂.val + 1) ≤ D * Q := mul_le_mul_right hstep D
    exact ((h1.trans_eq h2).trans_le h3).ne' hval

end ScalingLaws


/-! ## Section 2. Universal Black-Box Passive-Lower-Critical Lifting Theorem -/

section PassiveLowerLift

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

theorem crit_le_transfer (z : Self ho) (z' : Self ho') (a b : Code)
    (h : (Alg).crit (RealizeQiSource.eval Cmp z a) ≤ (Alg).crit (RealizeQiSource.eval Cmp z b)) :
    (Alg').crit (RealizeQiSource.eval Cmp' z' a) ≤ (Alg').crit (RealizeQiSource.eval Cmp' z' b) := by
  rcases eq_or_lt_of_le h with heq | hlt
  · exact le_of_eq (crit_eq_transfer z z' a b heq)
  · exact le_of_lt (crit_lt_transfer z z' a b hlt)

/-- **Universal Black-Box Passive-Lower-Critical One-Way Lifting Theorem**:
    Given any active code set `W_act` containing a minimum-critical-point code `w` on which
    all finite-index patterns transfer from `z` to `z'`, and any **finite** code set `W_pass`
    whose critical points all lie strictly below `crit (eval z w)`, every `[Finite I]` pattern
    `P` on `W_act ∪ W_pass` with no strict `W_pass`-move edges transfers from `z` to `z'`. -/
theorem fin_transfer_union_passive_lower_crits
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code)
    {W_act W_pass : Set Code}
    (hw_act : w ∈ W_act)
    (hW_act_crit : ∀ v ∈ W_act,
      (Alg).crit (RealizeQiSource.eval Cmp z w) ≤ (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hW_pass_fin : W_pass.Finite)
    (hW_pass_crit : ∀ u ∈ W_pass,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w))
    (hact : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      Observes Cmp z W_act Q → Observes Cmp' z' W_act Q)
    (P : Pattern I)
    (hpass : ∀ u ∈ W_pass, ∀ i j : I, P.lt i j → ¬ P.move u i j) :
    Observes Cmp z (W_act ∪ W_pass) P → Observes Cmp' z' (W_act ∪ W_pass) P := by
  by_cases hEmpty : W_pass = ∅
  · subst hEmpty
    simpa using hact I P
  · have hNE : W_pass.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
    rintro ⟨x, hord, hedge⟩
    letI : Fintype I := Fintype.ofFinite I
    let g := RealizeQiSource.eval Cmp z w
    let g' := RealizeQiSource.eval Cmp' z' w
    let S : Finset Code := hW_pass_fin.toFinset
    have hS_ne : S.Nonempty := by
      obtain ⟨u, hu⟩ := hNE
      exact ⟨u, hW_pass_fin.mem_toFinset.mpr hu⟩
    -- Pick `u_max ∈ S` maximizing `crit (eval z ·)` on `S`.
    obtain ⟨u_max, hu_max_S, hu_max_ge⟩ :=
      Finset.exists_max_image S (fun u => (Alg).crit (RealizeQiSource.eval Cmp z u)) hS_ne
    have hu_max_pass : u_max ∈ W_pass := hW_pass_fin.mem_toFinset.mp hu_max_S
    let c_max' : Set.Iio o' := (Alg').crit (RealizeQiSource.eval Cmp' z' u_max)
    have hc_max'_isCrit : IsCrit ho' c_max' := isCrit_crit (RealizeQiSource.eval Cmp' z' u_max)
    have hc_max'_lt_g' : c_max' < (Alg').crit g' :=
      crit_lt_transfer z z' u_max w (hW_pass_crit u_max hu_max_pass)
    -- Restrict `P` to the high band `I_high := { i : I // crit g ≤ x i }`.
    let I_high := { i : I // (Alg).crit g ≤ x i }
    let Q : Pattern I_high :=
      { lt := fun a b => P.lt a.1 b.1
        move := fun c a b => P.move c a.1 b.1 }
    have hQ_obs : Observes Cmp z W_act Q :=
      ⟨fun a => x a.1, fun a b => hord a.1 b.1, fun c hc a b => hedge c (Or.inl hc) a.1 b.1⟩
    obtain ⟨y_high, hy_high_ord, hy_high_edge⟩ := hact I_high Q hQ_obs
    -- Every `y_high a` lies in the high band `crit g' ≤ y_high a`.
    have hy_high_ge : ∀ a : I_high, (Alg').crit g' ≤ y_high a := by
      intro a
      by_contra hlt
      push Not at hlt
      have hfix' : (Alg').act g' (y_high a) = y_high a := (Alg').crit_fix g' (y_high a) hlt
      have hQ_fix : Q.move w a a := (hy_high_edge w hw_act a a).mp hfix'
      have hfix : (Alg).act g (x a.1) = x a.1 := (hedge w (Or.inl hw_act) a.1 a.1).mpr hQ_fix
      have hlt_z : x a.1 < (Alg).crit g := (RoadRecover.fixed_iff g (x a.1)).mp hfix
      exact a.2.not_gt hlt_z
    -- Rank and lower-critical neighborhood for points in `I_low`.
    let rank : I → ℕ := fun i => (Finset.univ.filter (fun k : I => x k < x i)).card
    let below : I → Finset Code :=
      fun i => S.filter (fun u => (Alg).crit (RealizeQiSource.eval Cmp z u) ≤ x i)
    -- Helper: strict monotonicity of `rank` with respect to `x`.
    have hrank_lt : ∀ {i j : I}, x i < x j → rank i < rank j := by
      intro i j hij
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.trans hij
      · intro heq
        have hi_mem : i ∈ Finset.univ.filter (fun k : I => x k < x j) := by
          simp [hij]
        rw [← heq] at hi_mem
        simp at hi_mem
    have hrank_eq : ∀ {i j : I}, x i = x j → rank i = rank j := by
      intro i j hij
      simp [rank, hij]
    have hbelow_eq : ∀ {i j : I}, x i = x j → below i = below j := by
      intro i j hij
      simp [below, hij]
    have hbelow_sub : ∀ {i j : I}, x i ≤ x j → below i ⊆ below j := by
      intro i j hij u hu
      simp only [below, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans hij⟩
    -- Define the upper-bound helper for `crit (eval z' u) + (rank i + 1) < crit g'`.
    have hlow_add_lt_crit : ∀ (u : Code), u ∈ S → ∀ (k : ℕ),
        ((Alg').crit (RealizeQiSource.eval Cmp' z' u)).val + (k : Ordinal.{v}) <
          ((Alg').crit g').val := by
      intro u huS k
      have hu_lt : (Alg').crit (RealizeQiSource.eval Cmp' z' u) < (Alg').crit g' :=
        crit_lt_transfer z z' u w (hW_pass_crit u (hW_pass_fin.mem_toFinset.mp huS))
      have hk_lt : (k : Ordinal.{v}) < ((Alg').crit g').val :=
        (Ordinal.natCast_lt_omega0 k).trans (omega_lt_of_isCrit (isCrit_crit g'))
      exact add_lt_of_isCrit' (isCrit_crit g') hu_lt
        (β := ⟨(k : Ordinal.{v}), hk_lt.trans ((Alg').crit g').prop⟩)
        (Subtype.coe_lt_coe.mp hk_lt)
    -- For each `i`, if `(below i).Nonempty`, choose `u_i ∈ below i` maximizing `crit (eval z ·)`.
    let uMaxOf : (i : I) → (below i).Nonempty → Code := fun i hne =>
      Classical.choose (Finset.exists_max_image (below i)
        (fun u => (Alg).crit (RealizeQiSource.eval Cmp z u)) hne)
    have huMaxOf_mem : ∀ (i : I) (hne : (below i).Nonempty), uMaxOf i hne ∈ below i :=
      fun i hne => (Classical.choose_spec (Finset.exists_max_image (below i)
        (fun u => (Alg).crit (RealizeQiSource.eval Cmp z u)) hne)).1
    have huMaxOf_ge : ∀ (i : I) (hne : (below i).Nonempty), ∀ u ∈ below i,
        (Alg).crit (RealizeQiSource.eval Cmp z u) ≤
          (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf i hne)) :=
      fun i hne => (Classical.choose_spec (Finset.exists_max_image (below i)
        (fun u => (Alg).crit (RealizeQiSource.eval Cmp z u)) hne)).2
    -- Define the low-band map `y_low : I → Set.Iio o'`.
    let y_low : I → Set.Iio o' := fun i =>
      if hne : (below i).Nonempty then
        ⟨((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf i hne))).val +
            ((rank i + 1 : ℕ) : Ordinal.{v}),
          (hlow_add_lt_crit (uMaxOf i hne) (Finset.mem_filter.mp (huMaxOf_mem i hne)).1
            (rank i + 1)).trans ((Alg').crit g').prop⟩
      else
        ⟨(rank i : Ordinal.{v}), nat_lt_o' g' (rank i)⟩
    -- Every `y_low i` is strictly below `crit g'`.
    have hy_low_lt_g' : ∀ i : I, y_low i < (Alg').crit g' := by
      intro i
      dsimp only [y_low]
      split_ifs with hne
      · exact Subtype.coe_lt_coe.mp (hlow_add_lt_crit (uMaxOf i hne)
          (Finset.mem_filter.mp (huMaxOf_mem i hne)).1 (rank i + 1))
      · exact Subtype.coe_lt_coe.mp
          ((Ordinal.natCast_lt_omega0 (rank i)).trans (omega_lt_of_isCrit (isCrit_crit g')))
    -- Combine low and high bands into `y : I → Set.Iio o'`.
    let y : I → Set.Iio o' := fun i =>
      if h : (Alg).crit g ≤ x i then
        scalePt hc_max'_isCrit (y_high ⟨i, h⟩)
      else
        y_low i
    -- High-band points satisfy `crit g' ≤ y i`.
    have hy_high_band : ∀ (i : I) (h : (Alg).crit g ≤ x i), (Alg').crit g' ≤ y i := by
      intro i h
      simp only [y, dif_pos h]
      exact (hy_high_ge ⟨i, h⟩).trans (scalePt_ge hc_max'_isCrit _)
    -- Low-band points satisfy `y i < crit g'`.
    have hy_low_band : ∀ (i : I) (h : ¬ (Alg).crit g ≤ x i), y i < (Alg').crit g' := by
      intro i h
      simp only [y, dif_neg h]
      exact hy_low_lt_g' i
    -- Strict monotonicity of `y_low` with respect to `x`.
    have hy_low_lt : ∀ {i j : I}, x i < x j → y_low i < y_low j := by
      intro i j hij
      have hri : rank i < rank j := hrank_lt hij
      by_cases hni : (below i).Nonempty <;> by_cases hnj : (below j).Nonempty
      · -- Both `below i` and `below j` nonempty.
        simp only [y_low, dif_pos hni, dif_pos hnj]
        have hui_in_j : uMaxOf i hni ∈ below j := hbelow_sub hij.le (huMaxOf_mem i hni)
        have hcle : (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf i hni)) ≤
            (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf j hnj)) :=
          huMaxOf_ge j hnj (uMaxOf i hni) hui_in_j
        have hcle' : (Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf i hni)) ≤
            (Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj)) :=
          crit_le_transfer z z' _ _ hcle
        rcases eq_or_lt_of_le hcle' with heq' | hlt'
        · apply Subtype.coe_lt_coe.mp
          change ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf i hni))).val +
              ((rank i + 1 : ℕ) : Ordinal.{v}) <
            ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).val +
              ((rank j + 1 : ℕ) : Ordinal.{v})
          rw [congrArg Subtype.val heq']
          exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (Nat.add_lt_add_right hri 1))
        · apply Subtype.coe_lt_coe.mp
          change ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf i hni))).val +
              ((rank i + 1 : ℕ) : Ordinal.{v}) <
            ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).val +
              ((rank j + 1 : ℕ) : Ordinal.{v})
          have hk_lt : ((rank i + 1 : ℕ) : Ordinal.{v}) <
              ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).val :=
            (Ordinal.natCast_lt_omega0 (rank i + 1)).trans
              (omega_lt_of_isCrit (isCrit_crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))))
          have hsum_lt : ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf i hni))).val +
              ((rank i + 1 : ℕ) : Ordinal.{v}) <
              ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).val :=
            add_lt_of_isCrit' (isCrit_crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))) hlt'
              (β := ⟨((rank i + 1 : ℕ) : Ordinal.{v}),
                hk_lt.trans ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).prop⟩)
              (Subtype.coe_lt_coe.mp hk_lt)
          exact hsum_lt.trans_le le_self_add
      · -- `below i` nonempty, `below j` empty: impossible.
        exfalso
        obtain ⟨u, hu⟩ := hni
        exact hnj ⟨u, hbelow_sub hij.le hu⟩
      · -- `below i` empty, `below j` nonempty.
        simp only [y_low, dif_neg hni, dif_pos hnj]
        apply Subtype.coe_lt_coe.mp
        change (rank i : Ordinal.{v}) <
          ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).val +
            ((rank j + 1 : ℕ) : Ordinal.{v})
        have hk_lt : (rank i : Ordinal.{v}) <
            ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).val :=
          (Ordinal.natCast_lt_omega0 (rank i)).trans
            (omega_lt_of_isCrit (isCrit_crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))))
        exact hk_lt.trans_le le_self_add
      · -- Both `below i` and `below j` empty.
        simp only [y_low, dif_neg hni, dif_neg hnj]
        exact Subtype.coe_lt_coe.mp (Nat.cast_lt.mpr hri)
    -- Equality of `y_low` when `x i = x j`.
    have hy_low_eq : ∀ {i j : I}, x i = x j → y_low i = y_low j := by
      intro i j hij
      have hbeq : below i = below j := hbelow_eq hij
      have hreq : rank i = rank j := hrank_eq hij
      by_cases hni : (below i).Nonempty <;> by_cases hnj : (below j).Nonempty
      · simp only [y_low, dif_pos hni, dif_pos hnj]
        apply Subtype.ext
        change ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf i hni))).val +
            ((rank i + 1 : ℕ) : Ordinal.{v}) =
          ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).val +
            ((rank j + 1 : ℕ) : Ordinal.{v})
        have hle1 : (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf i hni)) ≤
            (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf j hnj)) :=
          huMaxOf_ge j hnj (uMaxOf i hni) (hbeq ▸ huMaxOf_mem i hni)
        have hle2 : (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf j hnj)) ≤
            (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf i hni)) :=
          huMaxOf_ge i hni (uMaxOf j hnj) (hbeq.symm ▸ huMaxOf_mem j hnj)
        have hceq' := crit_eq_transfer z z' _ _ (le_antisymm hle1 hle2)
        rw [congrArg Subtype.val hceq', hreq]
      · exact absurd (hbeq ▸ hni) hnj
      · exact absurd (hbeq.symm ▸ hnj) hni
      · simp only [y_low, dif_neg hni, dif_neg hnj]
        apply Subtype.ext
        simp [hreq]
    -- Full order equivalence: `x i < x j ↔ y i < y j`.
    have hxy_lt : ∀ i j : I, x i < x j ↔ y i < y j := by
      intro i j
      by_cases hi : (Alg).crit g ≤ x i <;> by_cases hj : (Alg).crit g ≤ x j
      · simp only [y, dif_pos hi, dif_pos hj]
        rw [(scalePt_strictMono hc_max'_isCrit).lt_iff_lt,
            hy_high_ord ⟨i, hi⟩ ⟨j, hj⟩]
        exact hord i j
      · have h1 : ¬ x i < x j := fun h => hj (hi.trans h.le)
        have h2 : ¬ y i < y j := fun h => (hy_low_band j hj).not_ge ((hy_high_band i hi).trans h.le)
        exact iff_of_false h1 h2
      · have h1 : x i < x j := (lt_of_not_ge hi).trans_le hj
        have h2 : y i < y j := (hy_low_band i hi).trans_le (hy_high_band j hj)
        exact iff_of_true h1 h2
      · simp only [y, dif_neg hi, dif_neg hj]
        constructor
        · exact hy_low_lt
        · intro hlt
          rcases lt_trichotomy (x i) (x j) with h | h | h
          · exact h
          · exact absurd (hy_low_eq h) hlt.ne
          · exact absurd (hy_low_lt h) hlt.asymm
    have hxy_eq : ∀ i j : I, x i = x j ↔ y i = y j := by
      intro i j
      constructor
      · intro heq
        rcases lt_trichotomy (y i) (y j) with h | h | h
        · exact absurd ((hxy_lt i j).mpr h) (by simp [heq])
        · exact h
        · exact absurd ((hxy_lt j i).mpr h) (by simp [heq])
      · intro heq
        rcases lt_trichotomy (x i) (x j) with h | h | h
        · exact absurd ((hxy_lt i j).mp h) (by simp [heq])
        · exact h
        · exact absurd ((hxy_lt j i).mp h) (by simp [heq])
    -- Now assemble `Observes Cmp' z' (W_act ∪ W_pass) P` witnessed by `y`.
    refine ⟨y, fun i j => (hxy_lt i j).symm.trans (hord i j), ?_⟩
    intro c hc i j
    rcases hc with hc_act | hc_pass
    · -- Case 1: `c ∈ W_act`.
      have hcrit_c : (Alg).crit g ≤ (Alg).crit (RealizeQiSource.eval Cmp z c) :=
        hW_act_crit c hc_act
      have hcrit_c' : (Alg').crit g' ≤ (Alg').crit (RealizeQiSource.eval Cmp' z' c) :=
        crit_le_transfer z z' w c hcrit_c
      by_cases hi : (Alg).crit g ≤ x i
      · by_cases hj : (Alg).crit g ≤ x j
        · -- Both in `I_high`: `c'` commutes with `scalePt hc_max'_isCrit`.
          simp only [y, dif_pos hi, dif_pos hj]
          have hc_gt : c_max' < (Alg').crit (RealizeQiSource.eval Cmp' z' c) :=
            hc_max'_lt_g'.trans_le hcrit_c'
          rw [act_scalePt_of_lt_crit hc_max'_isCrit (RealizeQiSource.eval Cmp' z' c) hc_gt,
              (scalePt_strictMono hc_max'_isCrit).injective.eq_iff]
          exact hy_high_edge c hc_act ⟨i, hi⟩ ⟨j, hj⟩
        · -- `i ∈ I_high`, `j ∈ I_low`: impossible on both sides.
          have h1 : (Alg').act (RealizeQiSource.eval Cmp' z' c) (y i) ≠ y j := by
            have hle : y i ≤ (Alg').act (RealizeQiSource.eval Cmp' z' c) (y i) :=
              ((Alg').act_strictMono _).le_apply
            exact ((hy_low_band j hj).trans_le ((hy_high_band i hi).trans hle)).ne'
          have h2 : ¬ P.move c i j := by
            intro hmv
            have heq := (hedge c (Or.inl hc_act) i j).mpr hmv
            have hle : x i ≤ (Alg).act (RealizeQiSource.eval Cmp z c) (x i) :=
              ((Alg).act_strictMono _).le_apply
            exact (lt_of_not_ge hj).not_ge (hi.trans (hle.trans_eq heq))
          exact iff_of_false h1 h2
      · -- `i ∈ I_low`: `c` and `c'` fix `x i` and `y i`.
        have hfix : (Alg).act (RealizeQiSource.eval Cmp z c) (x i) = x i :=
          (Alg).crit_fix _ (x i) ((lt_of_not_ge hi).trans_le hcrit_c)
        have hfix' : (Alg').act (RealizeQiSource.eval Cmp' z' c) (y i) = y i :=
          (Alg').crit_fix _ (y i) ((hy_low_band i hi).trans_le hcrit_c')
        rw [hfix', ← hxy_eq i j, ← hfix]
        exact hedge c (Or.inl hc_act) i j
    · -- Case 2: `c ∈ W_pass`.
      have hcS : c ∈ S := hW_pass_fin.mem_toFinset.mpr hc_pass
      by_cases hxi_lt : x i < (Alg).crit (RealizeQiSource.eval Cmp z c)
      · -- Subcase 2a: `x i < crit c`, so `c` fixes `x i` and `c'` fixes `y i`.
        have hi_low : ¬ (Alg).crit g ≤ x i :=
          not_le.mpr (hxi_lt.trans (hW_pass_crit c hc_pass))
        have hyi_lt : y i < (Alg').crit (RealizeQiSource.eval Cmp' z' c) := by
          simp only [y, dif_neg hi_low, y_low]
          split_ifs with hni
          · have hui_lt : (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf i hni)) <
                (Alg).crit (RealizeQiSource.eval Cmp z c) :=
              (Finset.mem_filter.mp (huMaxOf_mem i hni)).2.trans_lt hxi_lt
            have hui_lt' : (Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf i hni)) <
                (Alg').crit (RealizeQiSource.eval Cmp' z' c) :=
              crit_lt_transfer z z' _ _ hui_lt
            have hk_lt : ((rank i + 1 : ℕ) : Ordinal.{v}) <
                ((Alg').crit (RealizeQiSource.eval Cmp' z' c)).val :=
              (Ordinal.natCast_lt_omega0 (rank i + 1)).trans
                (omega_lt_of_isCrit (isCrit_crit (RealizeQiSource.eval Cmp' z' c)))
            exact Subtype.coe_lt_coe.mp (add_lt_of_isCrit'
              (isCrit_crit (RealizeQiSource.eval Cmp' z' c)) hui_lt'
              (β := ⟨((rank i + 1 : ℕ) : Ordinal.{v}),
                hk_lt.trans ((Alg').crit (RealizeQiSource.eval Cmp' z' c)).prop⟩)
              (Subtype.coe_lt_coe.mp hk_lt))
          · exact Subtype.coe_lt_coe.mp ((Ordinal.natCast_lt_omega0 (rank i)).trans
              (omega_lt_of_isCrit (isCrit_crit (RealizeQiSource.eval Cmp' z' c))))
        have hfix : (Alg).act (RealizeQiSource.eval Cmp z c) (x i) = x i :=
          (Alg).crit_fix _ (x i) hxi_lt
        have hfix' : (Alg').act (RealizeQiSource.eval Cmp' z' c) (y i) = y i :=
          (Alg').crit_fix _ (y i) hyi_lt
        rw [hfix', ← hxy_eq i j, ← hfix]
        exact hedge c (Or.inr hc_pass) i j
      · -- Subcase 2b: `crit c ≤ x i`, so `P.move c i j` is false by `hpass`.
        have hci_le : (Alg).crit (RealizeQiSource.eval Cmp z c) ≤ x i := le_of_not_gt hxi_lt
        have hnot_P : ¬ P.move c i j := by
          intro hmv
          have heq := (hedge c (Or.inr hc_pass) i j).mpr hmv
          have hlt_act : x i < (Alg).act (RealizeQiSource.eval Cmp z c) (x i) :=
            lt_of_le_of_ne ((Alg).act_strictMono _).le_apply
              (fun hfix => hci_le.not_gt ((RoadRecover.fixed_iff _ (x i)).mp hfix.symm))
          rw [heq] at hlt_act
          exact hpass c hc_pass i j ((hord i j).mp hlt_act) hmv
        refine iff_of_false ?_ hnot_P
        -- Show `(Alg').act (eval z' c) (y i) ≠ y j`.
        by_cases hi : (Alg).crit g ≤ x i
        · -- `i ∈ I_high`:
          by_cases hj : (Alg).crit g ≤ x j
          · -- `j ∈ I_high`: use `act_scalePt_ne_of_crit_le`.
            simp only [y, dif_pos hi, dif_pos hj]
            have hc_le_max' : (Alg').crit (RealizeQiSource.eval Cmp' z' c) ≤ c_max' :=
              crit_le_transfer z z' c u_max (hu_max_ge c hcS)
            exact act_scalePt_ne_of_crit_le hc_max'_isCrit
              (RealizeQiSource.eval Cmp' z' c) hc_le_max' (y_high ⟨i, hi⟩) (y_high ⟨j, hj⟩)
          · -- `j ∈ I_low`: `y j < crit g' ≤ y i ≤ c'(y i)`.
            have hle : y i ≤ (Alg').act (RealizeQiSource.eval Cmp' z' c) (y i) :=
              ((Alg').act_strictMono _).le_apply
            exact ((hy_low_band j hj).trans_le ((hy_high_band i hi).trans hle)).ne'
        · -- `i ∈ I_low` with `c ∈ below i`.
          have hc_below : c ∈ below i := Finset.mem_filter.mpr ⟨hcS, hci_le⟩
          have hni : (below i).Nonempty := ⟨c, hc_below⟩
          let ui := uMaxOf i hni
          have hc_le_ui : (Alg).crit (RealizeQiSource.eval Cmp z c) ≤
              (Alg).crit (RealizeQiSource.eval Cmp z ui) :=
            huMaxOf_ge i hni c hc_below
          have hc_le_ui' : (Alg').crit (RealizeQiSource.eval Cmp' z' c) ≤
              (Alg').crit (RealizeQiSource.eval Cmp' z' ui) :=
            crit_le_transfer z z' c ui hc_le_ui
          have hyi_val : y i = ⟨((Alg').crit (RealizeQiSource.eval Cmp' z' ui)).val +
              ((rank i + 1 : ℕ) : Ordinal.{v}),
              (hlow_add_lt_crit ui (Finset.mem_filter.mp (huMaxOf_mem i hni)).1
                (rank i + 1)).trans ((Alg').crit g').prop⟩ := by
            simp only [y, dif_neg hi, y_low, dif_pos hni]
            rfl
          have hact_yi_val : ((Alg').act (RealizeQiSource.eval Cmp' z' c) (y i)).val =
              ((Alg').act (RealizeQiSource.eval Cmp' z' c)
                ((Alg').crit (RealizeQiSource.eval Cmp' z' ui))).val +
                ((rank i + 1 : ℕ) : Ordinal.{v}) := by
            rw [hyi_val]
            have h1 := GeminiRecoverUnrelatedMovers2.act_add (RealizeQiSource.eval Cmp' z' c)
              ((Alg').crit (RealizeQiSource.eval Cmp' z' ui))
              ⟨((rank i + 1 : ℕ) : Ordinal.{v}), nat_lt_o' g' (rank i + 1)⟩
              ((hlow_add_lt_crit ui (Finset.mem_filter.mp (huMaxOf_mem i hni)).1
                (rank i + 1)).trans ((Alg').crit g').prop)
            rw [act_nat' (RealizeQiSource.eval Cmp' z' c) (rank i + 1) (nat_lt_o' g' (rank i + 1))] at h1
            exact h1
          set L₁ : Ordinal.{v} :=
            ((Alg').act (RealizeQiSource.eval Cmp' z' c)
              ((Alg').crit (RealizeQiSource.eval Cmp' z' ui))).val
          have hL₁_crit : IsCrit ho' ((Alg').act (RealizeQiSource.eval Cmp' z' c)
              ((Alg').crit (RealizeQiSource.eval Cmp' z' ui))) :=
            isCrit_act (RealizeQiSource.eval Cmp' z' c)
              (isCrit_crit (RealizeQiSource.eval Cmp' z' ui))
          have hL₁_pre : IsSuccPrelimit L₁ := prelimit_of_isCrit' hL₁_crit
          have hL₁_gt : ((Alg').crit (RealizeQiSource.eval Cmp' z' ui)).val < L₁ := by
            have hlt : (Alg').crit (RealizeQiSource.eval Cmp' z' ui) <
                (Alg').act (RealizeQiSource.eval Cmp' z' c)
                  ((Alg').crit (RealizeQiSource.eval Cmp' z' ui)) :=
              lt_of_le_of_ne ((Alg').act_strictMono _).le_apply
                (fun hfix => hc_le_ui'.not_gt ((RoadRecover.fixed_iff _ _).mp hfix.symm))
            exact Subtype.coe_lt_coe.mpr hlt
          intro heq
          have hval := congrArg Subtype.val heq
          rw [hact_yi_val] at hval
          by_cases hj : (Alg).crit g ≤ x j
          · -- `j ∈ I_high`: `y j` is a limit ordinal while `L₁ + (rank i + 1)` is a successor.
            have hpre_yj : IsSuccPrelimit (y j).val := by
              simp only [y, dif_pos hj]
              exact scalePt_isSuccPrelimit hc_max'_isCrit (y_high ⟨j, hj⟩)
            rw [← hval] at hpre_yj
            have hsucc : L₁ + ((rank i + 1 : ℕ) : Ordinal.{v}) =
                Order.succ (L₁ + (rank i : Ordinal.{v})) := by
              rw [Order.succ_eq_add_one]
              simp [Nat.cast_succ, add_assoc]
            rw [hsucc] at hpre_yj
            exact Order.not_isSuccPrelimit_succ _ hpre_yj
          · -- `j ∈ I_low`: compare via `prelimit_add_nat_inj`.
            simp only [y, dif_neg hj, y_low] at hval
            split_ifs at hval with hnj
            · have hL₂_pre : IsSuccPrelimit
                  ((Alg').crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj))).val :=
                prelimit_of_isCrit' (isCrit_crit (RealizeQiSource.eval Cmp' z' (uMaxOf j hnj)))
              obtain ⟨hLeq, hreq⟩ := prelimit_add_nat_inj hL₁_pre hL₂_pre hval
              have hrank_ij : rank i = rank j := Nat.succ.inj hreq
              have hx_eq : x i = x j := by
                rcases lt_trichotomy (x i) (x j) with h | h | h
                · exact absurd (hrank_lt h) (by simp [hrank_ij])
                · exact h
                · exact absurd (hrank_lt h) (by simp [hrank_ij])
              have hbeq : below i = below j := hbelow_eq hx_eq
              have hle1 : (Alg).crit (RealizeQiSource.eval Cmp z ui) ≤
                  (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf j hnj)) :=
                huMaxOf_ge j hnj ui (hbeq ▸ huMaxOf_mem i hni)
              have hle2 : (Alg).crit (RealizeQiSource.eval Cmp z (uMaxOf j hnj)) ≤
                  (Alg).crit (RealizeQiSource.eval Cmp z ui) :=
                huMaxOf_ge i hni (uMaxOf j hnj) (hbeq.symm ▸ huMaxOf_mem j hnj)
              have hceq' := crit_eq_transfer z z' _ _ (le_antisymm hle1 hle2)
              have hL₁_eq_ui : L₁ = ((Alg').crit (RealizeQiSource.eval Cmp' z' ui)).val :=
                hLeq.trans (congrArg Subtype.val hceq'.symm)
              exact hL₁_gt.ne' hL₁_eq_ui
            · have h0_pre : IsSuccPrelimit (0 : Ordinal.{v}) := isSuccPrelimit_bot
              have hval' : L₁ + ((rank i + 1 : ℕ) : Ordinal.{v}) =
                  (0 : Ordinal.{v}) + (rank j : Ordinal.{v}) := by
                simpa using hval
              obtain ⟨hLeq, _⟩ := prelimit_add_nat_inj hL₁_pre h0_pre hval'
              exact (pos_of_isCrit' hL₁_crit).ne' hLeq

/-- **Universal Black-Box Passive-Lower-Critical Invariance Theorem**:
    Two-sided version of `fin_transfer_union_passive_lower_crits`. -/
theorem fin_invariant_union_passive_lower_crits
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code)
    {W_act W_pass : Set Code}
    (hw_act : w ∈ W_act)
    (hW_act_crit : ∀ v ∈ W_act,
      (Alg).crit (RealizeQiSource.eval Cmp z w) ≤ (Alg).crit (RealizeQiSource.eval Cmp z v))
    (hW_pass_fin : W_pass.Finite)
    (hW_pass_crit : ∀ u ∈ W_pass,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w))
    (hact : ∀ (J : Type w) [Finite J] (Q : Pattern J),
      Observes Cmp z W_act Q ↔ Observes Cmp' z' W_act Q)
    (P : Pattern I)
    (hpass : ∀ u ∈ W_pass, ∀ i j : I, P.lt i j → ¬ P.move u i j) :
    Observes Cmp z (W_act ∪ W_pass) P ↔ Observes Cmp' z' (W_act ∪ W_pass) P := by
  constructor
  · exact fin_transfer_union_passive_lower_crits z z' w hw_act hW_act_crit
      hW_pass_fin hW_pass_crit (fun J _ Q => (hact J Q).mp) P hpass
  · exact fin_transfer_union_passive_lower_crits z' z w hw_act
      (fun v hv => crit_le_transfer z z' w v (hW_act_crit v hv))
      hW_pass_fin
      (fun u hu => crit_lt_transfer z z' u w (hW_pass_crit u hu))
      (fun J _ Q => (hact J Q).mpr) P hpass

end PassiveLowerLift

/-! ## Section 3. Unconditional All-`n` Corollaries for `IsSelfAppSemigroup w ∪ W_pass` -/

section SelfAppSemigroupCorollaries

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

theorem crit_ge_of_isSelfAppSemigroup (z : Self ho) (w : Code) {u : Code}
    (hu : IsSelfAppSemigroup w u) :
    (Alg).crit (RealizeQiSource.eval Cmp z w) ≤ (Alg).crit (RealizeQiSource.eval Cmp z u) := by
  obtain ⟨a, b, hab⟩ := isSelfAppSemigroup_iff_exists_word.mp hu
  by_contra hlt
  push Not at hlt
  let g := RealizeQiSource.eval Cmp z w
  have hfix_g : (Alg).act g ((Alg).crit (RealizeQiSource.eval Cmp z u)) =
      (Alg).crit (RealizeQiSource.eval Cmp z u) :=
    (Alg).crit_fix g _ hlt
  have hlt_gg : (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit ((Alg).app g g) := by
    rw [(Alg).crit_app]
    exact hlt.trans (lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
      (fun hfix => (lt_irrefl ((Alg).crit g)) ((RoadRecover.fixed_iff g _).mp hfix.symm)))
  have hfix_gg : (Alg).act ((Alg).app g g) ((Alg).crit (RealizeQiSource.eval Cmp z u)) =
      (Alg).crit (RealizeQiSource.eval Cmp z u) :=
    (Alg).crit_fix ((Alg).app g g) _ hlt_gg
  have hfix_u : (Alg).act (RealizeQiSource.eval Cmp z u)
      ((Alg).crit (RealizeQiSource.eval Cmp z u)) =
      (Alg).crit (RealizeQiSource.eval Cmp z u) := by
    rw [act_selfAppWord_eq z hab, Function.iterate_fixed hfix_gg b, Function.iterate_fixed hfix_g a]
  exact lt_irrefl _ ((RoadRecover.fixed_iff (RealizeQiSource.eval Cmp z u) _).mp hfix_u)

/-- **Unconditional All-`n` Multi-Point Invariance for `W_act ∪ W_pass`** where
    `W_act ⊆ IsSelfAppSemigroup w` (`w ∈ W_act`, finite or infinite) and `W_pass` is any finite
    set of lower-critical codes with no strict `W_pass`-move edges in `P`. -/
theorem multi_invariant_selfAppSemigroup_union_passive_lower
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code)
    {W_act W_pass : Set Code}
    (hw_act : w ∈ W_act)
    (hW_act : ∀ v ∈ W_act, IsSelfAppSemigroup w v)
    (hW_pass_fin : W_pass.Finite)
    (hW_pass_crit : ∀ u ∈ W_pass,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w))
    (P : Pattern I)
    (hpass : ∀ u ∈ W_pass, ∀ i j : I, P.lt i j → ¬ P.move u i j) :
    Observes Cmp z (W_act ∪ W_pass) P ↔ Observes Cmp' z' (W_act ∪ W_pass) P :=
  fin_invariant_union_passive_lower_crits z z' w hw_act
    (fun v hv => crit_ge_of_isSelfAppSemigroup z w (hW_act v hv))
    hW_pass_fin hW_pass_crit
    (fun _ _ Q => multi_invariant_selfAppSemigroup z z' w hW_act Q)
    P hpass

/-- **Unconditional All-`n` Multi-Point Invariance for `{u | IsSelfAppSemigroup w u} ∪ W_pass`**. -/
theorem multi_invariant_full_selfAppSemigroup_union_passive_lower
    {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code)
    {W_pass : Set Code}
    (hW_pass_fin : W_pass.Finite)
    (hW_pass_crit : ∀ u ∈ W_pass,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w))
    (P : Pattern I)
    (hpass : ∀ u ∈ W_pass, ∀ i j : I, P.lt i j → ¬ P.move u i j) :
    Observes Cmp z ({ u | IsSelfAppSemigroup w u } ∪ W_pass) P ↔
      Observes Cmp' z' ({ u | IsSelfAppSemigroup w u } ∪ W_pass) P :=
  multi_invariant_selfAppSemigroup_union_passive_lower z z' w
    IsSelfAppSemigroup.baseG (fun _ hu => hu) hW_pass_fin hW_pass_crit P hpass

theorem pullAppListPattern_lt {ι : Type} (l : List Code) (P : Pattern ι) (i j : ι) :
    (pullAppListPattern l P).lt i j ↔ P.lt i j := by
  induction l generalizing P with
  | nil => cases P; rfl
  | cons u l ih =>
    rw [pullAppListPattern_cons, ih]
    rfl

theorem pullAppListPattern_move {ι : Type} (l : List Code) (P : Pattern ι) (c : Code) (i j : ι) :
    (pullAppListPattern l P).move c i j ↔ P.move (appPrefixList l c) i j := by
  induction l generalizing P with
  | nil => cases P; rfl
  | cons u l ih =>
    rw [pullAppListPattern_cons, ih]
    rfl

/-- **Left-Application Prefix Closure**: unconditional all-`n` multi-point invariance for
    `appPrefixList l '' (W_act ∪ W_pass)` with finite `W_act ⊆ IsSelfAppSemigroup w`,
    `w ∈ W_act`, finite lower-critical `W_pass`, and any prefix list `l : List Code`. -/
theorem multi_invariant_appPrefixList_selfAppSemigroup_union_passive_lower
    {I : Type} [Finite I]
    (z : Self ho) (z' : Self ho') (w : Code) (l : List Code)
    {W_act W_pass : Set Code}
    (hw_act : w ∈ W_act)
    (hW_act_fin : W_act.Finite)
    (hW_act : ∀ v ∈ W_act, IsSelfAppSemigroup w v)
    (hW_pass_fin : W_pass.Finite)
    (hW_pass_crit : ∀ u ∈ W_pass,
      (Alg).crit (RealizeQiSource.eval Cmp z u) < (Alg).crit (RealizeQiSource.eval Cmp z w))
    (P : Pattern I)
    (hpass : ∀ u ∈ W_pass, ∀ i j : I, P.lt i j → ¬ P.move (appPrefixList l u) i j) :
    Observes Cmp z (appPrefixList l '' (W_act ∪ W_pass)) P ↔
      Observes Cmp' z' (appPrefixList l '' (W_act ∪ W_pass)) P := by
  have hfin : (W_act ∪ W_pass).Finite := hW_act_fin.union hW_pass_fin
  rw [observes_image_appPrefixList_iff z l hfin P,
      observes_image_appPrefixList_iff z' l hfin P]
  refine multi_invariant_selfAppSemigroup_union_passive_lower z z' w hw_act hW_act
    hW_pass_fin hW_pass_crit (pullAppListPattern l P) ?_
  intro u hu i j hlt hmv
  exact hpass u hu i j ((pullAppListPattern_lt l P i j).mp hlt)
    ((pullAppListPattern_move l P u i j).mp hmv)

end SelfAppSemigroupCorollaries

/-! ## Section 4. Axiom Audit -/

#print axioms mul_omega_dvd_of_isCrit_lt
#print axioms act_scalePt_of_lt_crit
#print axioms act_scalePt_ne_of_crit_le
#print axioms fin_transfer_union_passive_lower_crits
#print axioms fin_invariant_union_passive_lower_crits
#print axioms multi_invariant_selfAppSemigroup_union_passive_lower
#print axioms multi_invariant_full_selfAppSemigroup_union_passive_lower
#print axioms multi_invariant_appPrefixList_selfAppSemigroup_union_passive_lower

end LogicUnity.CrossRepo.GeminiRecoverPassiveLowerLift
