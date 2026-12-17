import LogicUnity.CrossRepo.Gain2Omega2Upper
import LogicUnity.CrossRepo.Gain2SvoCollapse
import R1Calculator.Correctness

/-!
# Tight Sub-BHO-Above-Ω₁ Two-Cardinal Collapsing Upper Bound on `BOCutSeries.gain 2`

Sharpens `Gain2Omega2Upper`'s unconditional ZFC upper bound on `BOCutSeries.gain 2` from
`psi0 (psi1 (band2 (band2 1)) Ω₁) 0` (which lies strictly above the Bachmann–Howard ordinal
above `Ω₁`, `psi0 (psi1 (band2 1) Ω₁) 0`) all the way down to:

  `BOCutSeries.gain 2 ≤ psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0`
    `< psi0 (psi1 (Ω₂ ^ (Ω₂ ^ Ω₂)) Ω₁) 0`
    `< psi0 (psi1 (band2 1) Ω₁) 0`
    `< psi0 (psi1 (band2 (band2 1)) Ω₁) 0`
    `< psi0 Ω₂ 0 < ω₁`.

Key structural insight: in `Gain2Omega2Upper`, `BoundC` wrapped the `BoundU` parameter in
`band2 δ = ε_(Ω₂ + δ)` only to absorb `band2 δ + ω ^ β ≤ band2 (δ + 1)` for `β < Ω₂`.
Because `ω ^ β < Ω₂ = ω ^ Ω₂`, an additive shift `t ↦ t + ω ^ (Ω₂ + s)` on the `BoundU`
exponent already suffices for `mu`, `bark`, `queryB`, and `nu`, without ever invoking `band2`.
This yields sharp per-stage bounds inside `Gain2Omega2Upper`'s exact `(psi0, psi1)` system:
- `mu seed .z`         ≤ `psi1 Ω₂ Ω₁`                (`Γ_{Ω₁}` level)
- `bark mu .z seed .z` ≤ `psi1 (Ω₂ ^ ω) Ω₁`          (`SVO_{Ω₁}` level)
- `nu mu seed .z`      ≤ `psi1 (Ω₂ ^ Ω₂) Ω₁`         (`LVO_{Ω₁}` level)
- `nu^[k] mu seed .z`  ≤ `psi1 (Ω₂ ^ (Ω₂ ^ k)) Ω₁`
- `inner`              ≤ `psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁`

Combining with `Gain2SvoCollapse` (`A-R1178`) gives the tightest unconditional ZFC two-sided
sandwich on `BOCutSeries.gain 2`.
-/

namespace LogicUnity.CrossRepo.Gain2TightOmega2Upper

open Ordinal Order O6Gain2 O10Gain2 O13Gain2 O14Gain2
open O15Gain2 (U C wood bark query queryB seed mu nu inner)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open Gain2VeblenCollapse (psiV gammaΩ)
open FiniteArityVeblen (Sec)
open Gain2SvoCollapse (psiS svoOmega gain2_svo_landmark_chain)
open Gain2Omega2Upper
  (Ω₁ Ω₂ band2 omega1_lt_omega2 omega2_pos omega0_lt_omega2 omega2Pow omega2E
   band2Normal band2E band2High
   Hull1 Reflect1 psi1 psi1Spec psi1_le psi1_mono_left psi1_mono_right psi1_lt_of_hull1
   Hull0 Reflect0 psi0 psi0Spec psi0_le psi0_mono_left psi0_lt_of_hull0
   Paid0 Paid1 BoundD BoundU boundU_seed boundU_query
   boundD_to_all0 runCap0 gain2_le_psi0_explicit psi0_explicit_lt_psi0_omega2
   psi0_omega2_lt_omega_one)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### Section 1: Paid0 / Paid1 Arithmetic Helpers -/

private theorem paid0_add_opow_mul_nat {p α γ : O} (hα : Paid0 p α) (hγ : Paid0 p γ) (n : ℕ) :
    Paid0 p (α + ω ^ γ * (n : O)) := by
  induction n with
  | zero => simpa using hα
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact .add ih (.exp hγ)

private theorem paid1_add_opow_mul_nat {r α γ : O} (hα : Paid1 r α) (hγ : Paid1 r γ) (n : ℕ) :
    Paid1 r (α + ω ^ γ * (n : O)) := by
  induction n with
  | zero => simpa using hα
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact .add ih (.exp hγ)

private theorem paid0_omega2_mul_nat (q : O) (k : ℕ) : Paid0 q (Ω₂ * (k : O)) := by
  induction k with
  | zero => simpa using Hull0.old (zero_le.trans_lt (lt_add_one q))
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact .add ih .om2

private theorem paid1_omega2_mul_nat (r : O) (k : ℕ) : Paid1 r (Ω₂ * (k : O)) := by
  induction k with
  | zero => simpa using Hull1.old (zero_le.trans_lt (lt_add_one r))
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact .add ih .om2

/-! ### Section 2: Exact Ordinal Exponentiation Identities Above `Ω₂` -/

theorem one_lt_omega2 : (1 : O) < Ω₂ :=
  one_lt_omega0.trans omega0_lt_omega2

theorem omega2_opow_eq_omega0 (x : O) : Ω₂ ^ x = ω ^ (Ω₂ * x) := by
  calc Ω₂ ^ x = (ω ^ Ω₂) ^ x := by rw [omega2E]
    _ = ω ^ (Ω₂ * x) := (Ordinal.opow_mul ω Ω₂ x).symm

theorem omega2_mul_omega0_eq : Ω₂ * ω = ω ^ (Ω₂ + 1) := by
  rw [Ordinal.opow_add, omega2E, Ordinal.opow_one]

theorem omega2_pow_omega0_eq : Ω₂ ^ ω = ω ^ (ω ^ (Ω₂ + 1)) := by
  rw [omega2_opow_eq_omega0, omega2_mul_omega0_eq]

theorem omega0_opow_omega2_add_mul_nat (k : ℕ) :
    ω ^ (Ω₂ + Ω₂ * (k : O)) = Ω₂ ^ ((k + 1 : ℕ) : O) := by
  have h1 : Ω₂ + Ω₂ * (k : O) = Ω₂ * ((k + 1 : ℕ) : O) := by
    calc Ω₂ + Ω₂ * (k : O)
        = Ω₂ * 1 + Ω₂ * (k : O) := by rw [mul_one]
      _ = Ω₂ * (1 + (k : O)) := by rw [← mul_add]
      _ = Ω₂ * ((1 + k : ℕ) : O) := by rw [Nat.cast_add, Nat.cast_one]
      _ = Ω₂ * ((k + 1 : ℕ) : O) := by rw [Nat.add_comm]
  rw [h1, ← omega2_opow_eq_omega0]

theorem omega0_opow_omega2_pow_nat_eq (k : ℕ) :
    ω ^ (Ω₂ ^ ((k + 1 : ℕ) : O)) = Ω₂ ^ (Ω₂ ^ (k : O)) := by
  have h1 : Ω₂ * Ω₂ ^ (k : O) = Ω₂ ^ ((k + 1 : ℕ) : O) := by
    calc Ω₂ * Ω₂ ^ (k : O)
        = Ω₂ ^ (1 : O) * Ω₂ ^ (k : O) := by rw [Ordinal.opow_one]
      _ = Ω₂ ^ (1 + (k : O)) := by rw [← Ordinal.opow_add]
      _ = Ω₂ ^ ((1 + k : ℕ) : O) := by rw [Nat.cast_add, Nat.cast_one]
      _ = Ω₂ ^ ((k + 1 : ℕ) : O) := by rw [Nat.add_comm]
  rw [omega2_opow_eq_omega0 (Ω₂ ^ (k : O)), h1]

theorem omega0_opow_omega2_pow_omega_eq :
    ω ^ (Ω₂ ^ ω) = Ω₂ ^ (Ω₂ ^ ω) := by
  rw [omega2_opow_eq_omega0 (Ω₂ ^ ω)]
  congr 1
  calc Ω₂ ^ ω
      = Ω₂ ^ ((1 : O) + ω) := by rw [Ordinal.one_add_omega0]
    _ = Ω₂ ^ (1 : O) * Ω₂ ^ ω := Ordinal.opow_add Ω₂ 1 ω
    _ = Ω₂ * Ω₂ ^ ω := by rw [Ordinal.opow_one]

theorem omega2_tower_omega_eq_omega0 :
    Ω₂ ^ (Ω₂ ^ ω) = ω ^ (ω ^ (ω ^ (Ω₂ + 1))) := by
  rw [← omega0_opow_omega2_pow_omega_eq, omega2_pow_omega0_eq]

theorem omega2_tower3_eq_omega0 :
    Ω₂ ^ (Ω₂ ^ Ω₂) = ω ^ (ω ^ (Ω₂ + ω ^ (Ω₂ + Ω₂))) := by
  have hsq : Ω₂ * Ω₂ = ω ^ (Ω₂ + Ω₂) := by
    rw [Ordinal.opow_add, omega2E]
  have hpow : Ω₂ ^ Ω₂ = ω ^ (ω ^ (Ω₂ + Ω₂)) := by
    rw [omega2_opow_eq_omega0, hsq]
  have hmul : Ω₂ * Ω₂ ^ Ω₂ = ω ^ (Ω₂ + ω ^ (Ω₂ + Ω₂)) := by
    calc Ω₂ * Ω₂ ^ Ω₂
        = ω ^ Ω₂ * ω ^ (ω ^ (Ω₂ + Ω₂)) := by rw [omega2E, hpow]
      _ = ω ^ (Ω₂ + ω ^ (Ω₂ + Ω₂)) := (Ordinal.opow_add ω Ω₂ _).symm
  rw [omega2_opow_eq_omega0 (Ω₂ ^ Ω₂), hmul]

theorem omega2_pow_nat_lt_omega2_pow_omega (k : ℕ) :
    Ω₂ ^ (k : O) < Ω₂ ^ ω :=
  (isNormal_opow one_lt_omega2).strictMono (natCast_lt_omega0 k)

theorem omega2_tower_nat_lt_tower_omega (k : ℕ) :
    Ω₂ ^ (Ω₂ ^ (k : O)) < Ω₂ ^ (Ω₂ ^ ω) :=
  (isNormal_opow one_lt_omega2).strictMono (omega2_pow_nat_lt_omega2_pow_omega k)

theorem omega2_tower_omega_lt_tower3 :
    Ω₂ ^ (Ω₂ ^ ω) < Ω₂ ^ (Ω₂ ^ Ω₂) :=
  (isNormal_opow one_lt_omega2).strictMono
    ((isNormal_opow one_lt_omega2).strictMono omega0_lt_omega2)

theorem omega2_tower3_lt_band2_one :
    Ω₂ ^ (Ω₂ ^ Ω₂) < band2 1 := by
  rw [omega2_tower3_eq_omega0]
  have hΩ2 : Ω₂ < band2 1 := (band2High 0).trans_lt (band2Normal.strictMono one_pos)
  have he := band2E 1
  have h1 : Ω₂ + Ω₂ < band2 1 := plus he hΩ2 hΩ2
  have h2 : ω ^ (Ω₂ + Ω₂) < band2 1 := pow he h1
  have h3 : Ω₂ + ω ^ (Ω₂ + Ω₂) < band2 1 := plus he hΩ2 h2
  exact pow he (pow he h3)

theorem band2_one_lt_band2_band2_one :
    band2 1 < band2 (band2 1) := by
  have h1 : (1 : O) < band2 1 := one_lt_omega2.trans_le (band2High 1)
  exact band2Normal.strictMono h1

/-! ### Section 3: Tight Additive-Exponent `TightBoundC` (Zero `band2` Usage) -/

/-- Tight type-2 bound on `c : C`: shifts the `BoundU` exponent `t` additively by
`ω ^ (Ω₂ + s) = Ω₂ * ω ^ s`, completely eliminating `band2` from `BoundC`. -/
def TightBoundC (p r0 s : O) (c : C) : Prop :=
  ∀ ⦃q r t : O⦄ ⦃u : U⦄,
    p ≤ q → r0 ≤ r → r < Ω₂ →
    Paid0 q r → Paid0 q t → Paid1 r t →
    BoundU q r t u →
    BoundU q r (t + ω ^ (Ω₂ + s)) (c u)

theorem TightBoundC.mono {p₁ p₂ r₁ r₂ s₁ s₂ : O} {c : C}
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) (hc : TightBoundC p₁ r₁ s₁ c) :
    TightBoundC p₂ r₂ s₂ c := by
  intro q r t u hpq hrr hr2 h0r h0t h1t hu
  exact (hc (hp.trans hpq) (hr.trans hrr) hr2 h0r h0t h1t hu).mono le_rfl le_rfl
    (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone (add_le_add le_rfl hs)))

theorem tightBoundC_mu : TightBoundC 0 Ω₁ 0 mu := by
  intro q r t u _ hrΩ _ _ h0t h1t hu q' r' γ v hqq hrr hr2 h0r' h0γ h1γ hv
  rw [add_zero]
  unfold mu
  let β := psi1 γ r'
  have hβ_spec := psi1Spec γ hr2
  have hβ2 : β < Ω₂ := hβ_spec.2.1
  have hr'β : r' < β := hβ_spec.1
  have hq := boundU_query (hrΩ.trans hrr) le_rfl
    (h0t.up (add_le_add hqq le_rfl))
    (h1t.up (add_le_add hrr le_rfl))
    (hu.mono hqq hrr le_rfl) hv
  have hmax : max r' β = β := max_eq_right hr'β.le
  rw [hmax] at hq
  have hstep := hq le_rfl le_rfl hβ2 (.p1 h0γ h0r') h0γ
    (h1γ.up (add_le_add hr'β.le le_rfl))
    (.more (psi1_mono_right hr'β.le hβ2) hv)
  -- Absorb `ω ^ β < Ω₂ = ω ^ Ω₂` and drop `β` back to `r'` via `psi1_le`.
  let target := γ + ω ^ (t + ω ^ Ω₂)
  have htspec := psi1Spec target hr2
  have hγ_lt_target : γ < target := lt_add_of_pos_right γ (opow_pos _ omega0_pos)
  have hβ_lt_b : β < psi1 target r' :=
    psi1_lt_of_hull1 hγ_lt_target hr2 (h1γ.up (Order.add_one_le_of_lt htspec.1))
  have hbd_le : t + ω ^ β ≤ t + ω ^ Ω₂ := by
    rw [omega2E]
    exact add_le_add le_rfl (omega2Pow hβ2).le
  have hprice_le : γ + ω ^ (t + ω ^ β) ≤ target :=
    add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hbd_le)
  have hpsi_le : psi1 (γ + ω ^ (t + ω ^ β)) β ≤ psi1 target r' :=
    psi1_le hβ_lt_b (htspec.2.2.down hprice_le)
  exact .more hpsi_le hstep

theorem tightBoundC_bark {p r0 s : O} {c : C} {y : S}
    (hr : Ω₁ ≤ r0) (hs0 : Paid0 p s) (hs1 : Paid1 r0 s) (hc : TightBoundC p r0 s c)
    (hy : ht y ≤ p) :
    TightBoundC p r0 (s + ω ^ ht y) (bark c y) := by
  induction y generalizing s c with
  | z =>
    intro q r t u hpq hrr hr2 h0r h0t h1t hu
    have hiter : ∀ k : ℕ,
        BoundU q r (t + ω ^ (Ω₂ + s) * (k : O)) (c^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact hc hpq hrr hr2 h0r
          (paid0_add_opow_mul_nat h0t (.add .om2 (hs0.up (add_le_add hpq le_rfl))) k)
          (paid1_add_opow_mul_nat h1t (.add .om2 (hs1.up (add_le_add hrr le_rfl))) k)
          ihk
    intro q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [ht, opow_zero, bark]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ?_))
      hr2') hstep
    rw [← add_assoc, opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | s y ih =>
    have hy' : ht y ≤ p := (lt_add_one _).le.trans hy
    have hy0 : Paid0 p (ht y) := .old (hy'.trans_lt (lt_add_one _))
    have hy1 : Paid1 r0 (ht y) := .old (((htSmall y).le.trans hr).trans_lt (lt_add_one _))
    have hiter : ∀ k : ℕ,
        TightBoundC p r0 (s + ω ^ ht y * (k : O)) ((fun a => bark a y)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (paid0_add_opow_mul_nat hs0 hy0 k) (paid1_add_opow_mul_nat hs1 hy1 k) ihk hy'
    intro q r t u hpq hrr hr2 h0r h0t h1t hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [bark]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hpq hrr hr2 h0r h0t h1t hu hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
        (add_le_add le_rfl ?_))))) hr2') hstep
    rw [ht, opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | lim f ih =>
    intro q r t u hpq hrr hr2 h0r h0t h1t hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [bark]
    apply BoundD.lim; intro n
    have hn : ht (f n) ≤ ht (.lim f) := Ordinal.le_iSup (fun i => ht (f i)) n
    have hstep := ih n hs0 hs1 hc (hn.trans hy) hpq hrr hr2 h0r h0t h1t hu
      hqq hrr' hr2' h0r' h0γ h1γ hv
    exact .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
        (add_le_add le_rfl (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hn)))))))
      hr2') hstep

theorem tightBoundC_queryB {p p' r0 s β : O} {c : C} {d : D}
    (hr : Ω₁ ≤ r0) (hp' : p' ≤ p) (hs0 : Paid0 p s) (hs1 : Paid1 r0 s)
    (hc : TightBoundC p r0 s c) (hd : BoundD p' β d) :
    TightBoundC p (max r0 β) (s + ω ^ β) (queryB c d) := by
  induction hd generalizing p r0 s c with
  | z hβ =>
    intro q r t u hpq hrr hr2 h0r h0t h1t hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.ask; intro x hx
    have hbx := tightBoundC_bark hr
      (hs0.up (add_le_add ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl))
      hs1
      (hc.mono ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl le_rfl)
      (le_max_right q' (ht x))
    have hstep := hbx le_rfl ((le_max_left r0 _).trans hrr) hr2
      (h0r.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      (h0t.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      h1t
      (hu.mono (hqq.trans (le_max_left q' (ht x))) le_rfl le_rfl)
      le_rfl hrr' hr2'
      (h0r'.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      (h0γ.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      h1γ
      (.up (le_max_left q' (ht x)) hv)
    exact .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
        (add_le_add le_rfl (add_le_add le_rfl
          ((isNormal_opow one_lt_omega0).monotone (hx.le.trans hβ)))))))) hr2') hstep
  | @s p₁ β₁ η v₁ hηβ hη0 hv₁ ih =>
    have hηp : Paid0 p η := hη0.up (add_le_add hp' le_rfl)
    have hη1 : Paid1 (max r0 β₁) η :=
      .old (hηβ.trans_le ((le_max_right r0 β₁).trans (lt_add_one _).le))
    have hs1' : Paid1 (max r0 β₁) s := hs1.up (add_le_add (le_max_left r0 β₁) le_rfl)
    have hr' : Ω₁ ≤ max r0 β₁ := hr.trans (le_max_left r0 β₁)
    have hiter : ∀ k : ℕ,
        TightBoundC p (max r0 β₁) (s + ω ^ η * (k : O)) ((fun a => queryB a v₁)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc.mono le_rfl (le_max_left r0 β₁) le_rfl
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        have hstep := ih hr' hp'
          (paid0_add_opow_mul_nat hs0 hηp k)
          (paid1_add_opow_mul_nat hs1' hη1 k) ihk
        have hmax : max (max r0 β₁) η = max r0 β₁ :=
          max_eq_left (hηβ.le.trans (le_max_right r0 β₁))
        rwa [hmax] at hstep
    intro q r t u hpq hrr hr2 h0r h0t h1t hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hpq hrr hr2 h0r h0t h1t hu hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
        (add_le_add le_rfl ?_))))) hr2') hstep
    have hle : ω ^ η * (2 ^ n : ℕ) ≤ ω ^ β₁ :=
      (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _).trans
        ((opow_add_one ω η).symm.trans_le
          ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hηβ)))
    exact add_le_add le_rfl hle
  | lim _ ih =>
    intro q r t u hpq hrr hr2 h0r h0t h1t hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    exact .lim fun n => ih n hr hp' hs0 hs1 hc hpq hrr hr2 h0r h0t h1t hu
      hqq hrr' hr2' h0r' h0γ h1γ hv
  | ask _ ih =>
    intro q r t u hpq hrr hr2 h0r h0t h1t hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.ask; intro x hx
    exact ih x hx hr (max_le_max (hp'.trans (hpq.trans hqq)) le_rfl)
      (hs0.up (add_le_add ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl))
      hs1
      (hc.mono ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl le_rfl)
      le_rfl hrr hr2
      (h0r.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      (h0t.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      h1t
      (hu.mono (hqq.trans (le_max_left q' (ht x))) le_rfl le_rfl)
      le_rfl hrr' hr2'
      (h0r'.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      (h0γ.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      h1γ
      (.up (le_max_left q' (ht x)) hv)
  | up hp _ ih =>
    exact ih hr (hp.trans hp') hs0 hs1 hc
  | more hβ _ ih =>
    exact (ih hr hp' hs0 hs1 hc).mono le_rfl (max_le_max le_rfl hβ)
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hβ))

theorem tightBoundC_nu_step {k : ℕ} {c : C} (hc : TightBoundC 0 Ω₁ (Ω₂ * (k : O)) c) :
    TightBoundC 0 Ω₁ (Ω₂ * ((k + 1 : ℕ) : O)) (nu c) := by
  intro q r t u _ hrΩ _ _ h0t h1t hu q' r' γ v hqq hrr hr2 h0r' h0γ h1γ hv
  unfold nu
  let β := psi1 γ r'
  have hβ_spec := psi1Spec γ hr2
  have hβ2 : β < Ω₂ := hβ_spec.2.1
  have hr'β : r' < β := hβ_spec.1
  have hqb := tightBoundC_queryB le_rfl (le_rfl : q' ≤ q')
    (paid0_omega2_mul_nat q' k) (paid1_omega2_mul_nat Ω₁ k)
    (hc.mono (zero_le : (0 : O) ≤ q') le_rfl le_rfl) hv
  have hmax : max Ω₁ β = β := max_eq_right ((hrΩ.trans hrr).trans hr'β.le)
  rw [hmax] at hqb
  have hle_s : Ω₂ * (k : O) + ω ^ β ≤ Ω₂ * ((k + 1 : ℕ) : O) := by
    rw [Nat.cast_succ, mul_add, mul_one]
    exact add_le_add le_rfl (omega2Pow hβ2).le
  have hqb' := hqb.mono le_rfl le_rfl hle_s
  have hstep := hqb' le_rfl le_rfl hβ2 (.p1 h0γ h0r')
    (h0t.up (add_le_add hqq le_rfl))
    (h1t.up (add_le_add (hrr.trans hr'β.le) le_rfl))
    (hu.mono hqq (hrr.trans hr'β.le) le_rfl)
    le_rfl le_rfl hβ2 (.p1 h0γ h0r') h0γ
    (h1γ.up (add_le_add hr'β.le le_rfl))
    (.more (psi1_mono_right hr'β.le hβ2) hv)
  let target := γ + ω ^ (t + ω ^ (Ω₂ + Ω₂ * ((k + 1 : ℕ) : O)))
  have htspec := psi1Spec target hr2
  have hγ_lt_target : γ < target := lt_add_of_pos_right γ (opow_pos _ omega0_pos)
  have hβ_lt_b : β < psi1 target r' :=
    psi1_lt_of_hull1 hγ_lt_target hr2 (h1γ.up (Order.add_one_le_of_lt htspec.1))
  exact .more (psi1_le hβ_lt_b htspec.2.2) hstep

theorem tightBoundC_nu_iter (k : ℕ) : TightBoundC 0 Ω₁ (Ω₂ * (k : O)) (nu^[k] mu) := by
  induction k with
  | zero => simpa using tightBoundC_mu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact tightBoundC_nu_step ih

/-! ### Section 4: Sharp Per-Stage Bounds (`mu`, `bark mu .z`, `nu^[k] mu`, and `inner`) -/

private theorem boundD_z_psi1_zero : BoundD 0 (psi1 0 Ω₁) D.z :=
  .z (psi1Spec 0 omega1_lt_omega2).1.le

private theorem paid0_zero : Paid0 0 0 := .old (lt_add_one 0)
private theorem paid1_om1_zero : Paid1 Ω₁ 0 := .old (zero_le.trans_lt (lt_add_one Ω₁))

/-- `mu seed .z` stays at the `Γ_{Ω₁}` level `psi1 Ω₂ Ω₁`. -/
theorem boundD_mu_seed_z : BoundD 0 (psi1 Ω₂ Ω₁) (mu seed .z) := by
  have hu := tightBoundC_mu le_rfl le_rfl omega1_lt_omega2 .om1 paid0_zero paid1_om1_zero boundU_seed
  have hstep := hu le_rfl le_rfl omega1_lt_omega2 .om1 paid0_zero paid1_om1_zero boundD_z_psi1_zero
  simpa only [zero_add, add_zero, omega2E] using hstep

/-- `bark mu .z seed .z` stays at the `SVO_{Ω₁}` level `psi1 (Ω₂ ^ ω) Ω₁`. -/
theorem boundD_bark_mu_z_seed_z : BoundD 0 (psi1 (Ω₂ ^ ω) Ω₁) (bark mu .z seed .z) := by
  have hb := tightBoundC_bark (y := S.z) le_rfl paid0_zero paid1_om1_zero tightBoundC_mu
    (by rw [ht])
  have hu := hb le_rfl le_rfl omega1_lt_omega2 .om1 paid0_zero paid1_om1_zero boundU_seed
  have hstep := hu le_rfl le_rfl omega1_lt_omega2 .om1 paid0_zero paid1_om1_zero boundD_z_psi1_zero
  simpa only [ht, opow_zero, zero_add, omega2_pow_omega0_eq] using hstep

/-- Each iterate `nu^[k] mu seed .z` stays at `psi1 (Ω₂ ^ (Ω₂ ^ k)) Ω₁`
(`k = 0`: `Γ_{Ω₁}`, `k = 1`: `LVO_{Ω₁} = psi1 (Ω₂ ^ Ω₂) Ω₁`). -/
theorem boundD_nu_iter_seed_z (k : ℕ) :
    BoundD 0 (psi1 (Ω₂ ^ (Ω₂ ^ (k : O))) Ω₁) (nu^[k] mu seed .z) := by
  have hu := tightBoundC_nu_iter k le_rfl le_rfl omega1_lt_omega2 .om1 paid0_zero paid1_om1_zero
    boundU_seed
  have hstep := hu le_rfl le_rfl omega1_lt_omega2 .om1 paid0_zero paid1_om1_zero boundD_z_psi1_zero
  rw [zero_add, zero_add, omega0_opow_omega2_add_mul_nat, omega0_opow_omega2_pow_nat_eq] at hstep
  exact hstep

/-- `nu mu seed .z` stays at the Large Veblen Ordinal above `Ω₁`, `psi1 (Ω₂ ^ Ω₂) Ω₁`. -/
theorem boundD_nu_mu_seed_z : BoundD 0 (psi1 (Ω₂ ^ Ω₂) Ω₁) (nu mu seed .z) := by
  have h := boundD_nu_iter_seed_z 1
  simpa using h

/-- `O15Gain2.inner` stays below `psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁`. -/
theorem boundD_inner_tight : BoundD 0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) O15Gain2.inner := by
  unfold O15Gain2.inner
  apply BoundD.lim; intro n
  exact .more (psi1_mono_left (omega2_tower_nat_lt_tower_omega (2 ^ n)).le omega1_lt_omega2)
    (boundD_nu_iter_seed_z (2 ^ n))

theorem run_inner_le_psi0_tight :
    ht (O12Gain2.run O15Gain2.inner .z) ≤ psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0 := by
  have hall := boundD_to_all0 boundD_inner_tight
  have hsafe := runCap0 hall
  let t := psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁
  have ht_spec := psi1Spec (Ω₂ ^ (Ω₂ ^ ω)) omega1_lt_omega2
  have hΩ1_lt_t : Ω₁ < t := ht_spec.1
  have ht_e : E t := ht_spec.2.2.e
  have hk_lt_t : kBill < t :=
    plus ht_e hΩ1_lt_t (pow ht_e (plus ht_e hΩ1_lt_t (pow ht_e
      (plus ht_e hΩ1_lt_t (pow ht_e hΩ1_lt_t)))))
  have heq : O13Gain2.bill kBill (O13Gain2.bill Ω₁ t) = t := by
    unfold O13Gain2.bill
    rw [add_omega0_opow (hΩ1_lt_t.trans_eq ht_e.symm), ht_e,
        add_omega0_opow (hk_lt_t.trans_eq ht_e.symm), ht_e]
  rw [heq] at hsafe
  have hs0 := psi0Spec t (omega_pos 1)
  exact hsafe hs0.2.1 hs0.1 hs0.2.2 .z (by rw [ht]; exact hs0.1)

theorem gain2_le_psi0_tight :
    BOCutSeries.gain 2 ≤ psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0 := by
  rw [O15Gain2.blockExact]
  have hs0 := psi0Spec (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) (omega_pos 1)
  have hle := run_inner_le_psi0_tight
  have he := hs0.2.2.e
  change ω ^ (ω ^ ht (O12Gain2.run O15Gain2.inner .z)) ≤ psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0
  calc
    ω ^ (ω ^ ht (O12Gain2.run O15Gain2.inner .z))
        ≤ ω ^ (ω ^ psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0) :=
          (isNormal_opow one_lt_omega0).monotone ((isNormal_opow one_lt_omega0).monotone hle)
    _ = psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0 := by rw [he, he]

/-! ### Section 5: Strict Separations Below `Ω₂ ^ (Ω₂ ^ Ω₂)` and `BHO_{Ω₁} = psi1 (band2 1) Ω₁` -/

private theorem one_lt_psi0 (t : O) : (1 : O) < psi0 t 0 := by
  have hs := psi0Spec t (omega_pos 1)
  have h1 : (1 : O) ≤ psi0 t 0 := by simpa using Order.add_one_le_of_lt hs.1
  have hge : ω ≤ psi0 t 0 := by
    have := (isNormal_opow one_lt_omega0).monotone h1
    rwa [opow_one, hs.2.2.e] at this
  exact one_lt_omega0.trans_le hge

private theorem one_lt_psi1_om1 (t : O) : (1 : O) < psi1 t Ω₁ :=
  (one_lt_omega0.trans omega0_lt_omega_one).trans (psi1Spec t omega1_lt_omega2).1

private theorem hull1_tower_omega {b : O} (h1 : (1 : O) < b) :
    Hull1 b (Ω₂ ^ (Ω₂ ^ ω)) := by
  rw [omega2_tower_omega_eq_omega0]
  exact .exp (.exp (.exp (.add .om2 (.old h1))))

private theorem hull0_tower_omega {a : O} (h1 : (1 : O) < a) :
    Hull0 a (Ω₂ ^ (Ω₂ ^ ω)) := by
  rw [omega2_tower_omega_eq_omega0]
  exact .exp (.exp (.exp (.add .om2 (.old h1))))

private theorem hull1_tower3 {b : O} :
    Hull1 b (Ω₂ ^ (Ω₂ ^ Ω₂)) := by
  rw [omega2_tower3_eq_omega0]
  exact .exp (.exp (.add .om2 (.exp (.add .om2 .om2))))

private theorem hull0_tower3 {a : O} :
    Hull0 a (Ω₂ ^ (Ω₂ ^ Ω₂)) := by
  rw [omega2_tower3_eq_omega0]
  exact .exp (.exp (.add .om2 (.exp (.add .om2 .om2))))

theorem psi1_tower_omega_lt_psi1_tower3 :
    psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁ < psi1 (Ω₂ ^ (Ω₂ ^ Ω₂)) Ω₁ :=
  psi1_lt_of_hull1 omega2_tower_omega_lt_tower3 omega1_lt_omega2
    (hull1_tower_omega (one_lt_psi1_om1 _))

theorem psi1_tower3_lt_psi1_band2_one :
    psi1 (Ω₂ ^ (Ω₂ ^ Ω₂)) Ω₁ < psi1 (band2 1) Ω₁ :=
  psi1_lt_of_hull1 omega2_tower3_lt_band2_one omega1_lt_omega2 hull1_tower3

theorem psi1_band2_one_lt_psi1_band2_band2_one :
    psi1 (band2 1) Ω₁ < psi1 (band2 (band2 1)) Ω₁ :=
  psi1_lt_of_hull1 band2_one_lt_band2_band2_one omega1_lt_omega2
    (.b2 (.old (one_lt_psi1_om1 _)))

theorem psi0_tight_lt_psi0_tower3 :
    psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0 < psi0 (psi1 (Ω₂ ^ (Ω₂ ^ Ω₂)) Ω₁) 0 :=
  psi0_lt_of_hull0 psi1_tower_omega_lt_psi1_tower3 (omega_pos 1)
    (.p1 (hull0_tower_omega (one_lt_psi0 _)) .om1)

theorem psi0_tower3_lt_psi0_bho_omega1 :
    psi0 (psi1 (Ω₂ ^ (Ω₂ ^ Ω₂)) Ω₁) 0 < psi0 (psi1 (band2 1) Ω₁) 0 :=
  psi0_lt_of_hull0 psi1_tower3_lt_psi1_band2_one (omega_pos 1)
    (.p1 hull0_tower3 .om1)

theorem psi0_bho_omega1_lt_prev_upper :
    psi0 (psi1 (band2 1) Ω₁) 0 < psi0 (psi1 (band2 (band2 1)) Ω₁) 0 :=
  psi0_lt_of_hull0 psi1_band2_one_lt_psi1_band2_band2_one (omega_pos 1)
    (.p1 (.b2 (.old (one_lt_psi0 _))) .om1)

/-- `BOCutSeries.gain 2` lies strictly below the 3-tower collapse `psi0 (psi1 (Ω₂^(Ω₂^Ω₂)) Ω₁) 0`. -/
theorem gain2_lt_psi0_tower3 :
    BOCutSeries.gain 2 < psi0 (psi1 (Ω₂ ^ (Ω₂ ^ Ω₂)) Ω₁) 0 :=
  gain2_le_psi0_tight.trans_lt psi0_tight_lt_psi0_tower3

/-- `BOCutSeries.gain 2` lies strictly below the Bachmann–Howard ordinal above `Ω₁`,
`psi0 (psi1 (ε_(Ω₂ + 1)) Ω₁) 0`. -/
theorem gain2_lt_psi0_bho_omega1 :
    BOCutSeries.gain 2 < psi0 (psi1 (band2 1) Ω₁) 0 :=
  gain2_lt_psi0_tower3.trans psi0_tower3_lt_psi0_bho_omega1

/-! ### Section 6: Grand Unconditional Two-Sided ZFC Sandwich on `BOCutSeries.gain 2` -/

/-- Unconditional ZFC two-sided sandwich combining `Gain2SvoCollapse` (`A-R1178`) on the lower
side with our tightened sub-`BHO_{Ω₁}` two-cardinal collapsing bound on the upper side. -/
theorem gain2_two_sided_sandwich :
    howardThreshold < r KPRoot ∧
    r KPRoot ≤ psiV (deriv gammaΩ 0) 0 ∧
    psiV (deriv gammaΩ 0) 0 < psiS (Sec 2 band 1 0) 0 ∧
    psiS svoOmega 0 ≤ BOCutSeries.gain 2 ∧
    BOCutSeries.gain 2 ≤ psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0 ∧
    psi0 (psi1 (Ω₂ ^ (Ω₂ ^ ω)) Ω₁) 0 < psi0 (psi1 (Ω₂ ^ (Ω₂ ^ Ω₂)) Ω₁) 0 ∧
    psi0 (psi1 (Ω₂ ^ (Ω₂ ^ Ω₂)) Ω₁) 0 < psi0 (psi1 (band2 1) Ω₁) 0 ∧
    psi0 (psi1 (band2 1) Ω₁) 0 < psi0 (psi1 (band2 (band2 1)) Ω₁) 0 ∧
    psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 ∧
    psi0 Ω₂ 0 < ω₁ := by
  have hl := gain2_svo_landmark_chain
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.2.2,
    gain2_le_psi0_tight,
    psi0_tight_lt_psi0_tower3,
    psi0_tower3_lt_psi0_bho_omega1,
    psi0_bho_omega1_lt_prev_upper,
    psi0_explicit_lt_psi0_omega2,
    psi0_omega2_lt_omega_one⟩

/-! ### Section 7: `R1Calculator` Sub-`ε₀` Checks (`by decide`) -/

section NumericChecks
open R1Calculator
private def nOmega : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 .zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨.oadd (.oadd .zero 1 .zero) 1 (.oadd .zero 1 .zero), by decide⟩
theorem r1calc_omega_endpoint : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omega_interval : intervalCheck nOmega nOmegaPlus1 = true := by decide
end NumericChecks

end LogicUnity.CrossRepo.Gain2TightOmega2Upper

#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.tightBoundC_mu
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.tightBoundC_bark
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.tightBoundC_queryB
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.tightBoundC_nu_iter
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.boundD_mu_seed_z
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.boundD_bark_mu_z_seed_z
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.boundD_nu_iter_seed_z
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.boundD_inner_tight
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.gain2_le_psi0_tight
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.gain2_lt_psi0_tower3
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.gain2_lt_psi0_bho_omega1
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.gain2_two_sided_sandwich
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.r1calc_omega_endpoint
#print axioms LogicUnity.CrossRepo.Gain2TightOmega2Upper.r1calc_omega_interval
