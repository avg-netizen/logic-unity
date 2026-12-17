import LogicUnity.CrossRepo.Gain2Omega2Upper
import LogicUnity.CrossRepo.Gain2SvoCollapse

/-!
# Sharp Two-Cardinal Upper Bound on `BOCutSeries.gain 2` and Unified SVO–`ψ₁` Calibration

Sharpen A-R1143 (`Gain2Omega2Upper`) unconditionally in ZFC by replacing `band2 δ` with
`Ω₂ * δ` in the higher-order type-2 bound `BoundC`, eliminating both `band2` layers:

1. **Sharp Upper Bound (`gain2_le_psi0_sharp`, `gain2_lt_psi0_bho_omega1`):**
   `BOCutSeries.gain 2 ≤ psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0`
   `< psi0 (psi1 (band2 1) Ω₁) 0`
   `< psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 < ω₁`.
   In particular, `BOCutSeries.gain 2` lies strictly below the collapsed Bachmann–Howard
   ordinal above `Ω₁`, `psi0 (psi1 (band2 1) Ω₁) 0`.

2. **Exact `band2`-Free Coincidence (`psi1_eq_psi1Pure`):**
   For the strictly weaker `band2`-free hull `Hull1Pure` (closed only under `< b`, `Ω₂`,
   `+`, `ω ^ ·`), `Hull1 b u ↔ Hull1Pure b u` for all `u < band2 1`, hence
   `Reflect1 b t ↔ Reflect1Pure b t` and `psi1 t x = psi1Pure t x` for all `t ≤ band2 1`
   and `x < Ω₂`. In particular, `psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ = psi1Pure (ω ^ (Ω₂ ^ ω)) Ω₁`.

3. **Exact Placement of `Gain2SvoCollapse.svoOmega` inside `psi1` (`svoOmega_le_psi1_omega2_pow_omega`):**
   By uniform induction on finite Veblen arity `m : ℕ`, every `Reflect1 b (s + ω ^ (Ω₂ * m + α))`
   fixes `Sec m f α`, yielding `Sec (m + 1) band 1 0 < psi1 (Ω₂ ^ ω) Ω₁` for all `m : ℕ`, hence
   `svoOmega ≤ psi1 (Ω₂ ^ ω) Ω₁ < psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ < psi1 (band2 1) Ω₁`.

4. **Unified Unconditional Sandwich (`gain2_sharp_sandwich`):**
   Combines A-R1178 (`Gain2SvoCollapse`) and the sharp upper bound into a single ZFC chain:
   `howardThreshold < r KPRoot < psiS svoOmega 0 ≤ BOCutSeries.gain 2`
   `≤ psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0 < psi0 (psi1 (band2 1) Ω₁) 0`
   `< psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 < ω₁`.
-/

namespace LogicUnity.CrossRepo.Gain2SharpUpper

open Ordinal Order O6Gain2 O10Gain2 O13Gain2
open O15Gain2 (U C wood bark query queryB seed mu nu inner)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec sec_zero)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (sec_normal sec_pos sec_succ_eq sec_diag_normal
  sec_limit_split sec_le_of_le)
open LogicUnity.CrossRepo.Gain2Omega2Upper
open LogicUnity.CrossRepo.Gain2SvoCollapse (psiS svoOmega band_pos gain2_svo_landmark_chain)
open scoped Ordinal Cardinal

/-! ### Section 1: Ordinal Arithmetic for `Ω₂ * δ`, `Ω₂ ^ ω`, and `ω ^ (Ω₂ ^ ω)` -/

theorem omega2_mul_opow (x : O) : Ω₂ * ω ^ x = ω ^ (Ω₂ + x) := by
  calc Ω₂ * ω ^ x = ω ^ Ω₂ * ω ^ x := by rw [omega2E]
    _ = ω ^ (Ω₂ + x) := (opow_add ω Ω₂ x).symm

theorem omega2_mul_omega0 : Ω₂ * ω = ω ^ (Ω₂ + 1) := by
  simpa [opow_one] using omega2_mul_opow 1

theorem omega2_opow_omega0 : Ω₂ ^ ω = ω ^ (ω ^ (Ω₂ + 1)) := by
  calc Ω₂ ^ ω = (ω ^ Ω₂) ^ ω := by rw [omega2E]
    _ = ω ^ (Ω₂ * ω) := (opow_mul ω Ω₂ ω).symm
    _ = ω ^ (ω ^ (Ω₂ + 1)) := by rw [omega2_mul_omega0]

theorem opow_omega2_opow_omega0 : ω ^ (Ω₂ ^ ω) = ω ^ (ω ^ (ω ^ (Ω₂ + 1))) := by
  rw [omega2_opow_omega0]

theorem omega2_mul_add_opow (δ s : O) : Ω₂ * (δ + ω ^ s) = Ω₂ * δ + ω ^ (Ω₂ + s) := by
  rw [mul_add, omega2_mul_opow]

theorem omega2_mul_nat_lt_omega2_mul_omega0 (k : ℕ) : Ω₂ * (k : O) < Ω₂ * ω :=
  (isNormal_mul_right omega2_pos).strictMono (natCast_lt_omega0 k)

theorem omega2_opow_omega0_lt_opow : Ω₂ ^ ω < ω ^ (Ω₂ ^ ω) := by
  have h1 : (Ω₂ + 1 : O) < ω ^ (Ω₂ + 1) := by
    have hlt : Ω₂ < Ω₂ + 1 := lt_add_one Ω₂
    have hle : Ω₂ + 1 ≤ ω ^ (Ω₂ + 1) := right_le_opow _ one_lt_omega0
    refine lt_of_le_of_ne hle fun heq => ?_
    have hne : ¬ IsSuccLimit (Ω₂ + 1) := Order.not_isSuccLimit_succ Ω₂
    apply hne
    rw [heq]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (by simp)
  rw [omega2_opow_omega0]
  exact (isNormal_opow one_lt_omega0).strictMono
    ((isNormal_opow one_lt_omega0).strictMono h1)

theorem opow_omega2_opow_omega0_lt_band2_one : ω ^ (Ω₂ ^ ω) < band2 1 := by
  have h0 : Ω₂ + 1 < band2 1 := by
    have hle : Ω₂ + 1 ≤ ε_ (Ω₂ + 1) :=
      (show Order.IsNormal epsilon from isNormal_veblen _).strictMono.id_le (Ω₂ + 1)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hne : ¬ IsSuccLimit (Ω₂ + 1) := Order.not_isSuccLimit_succ Ω₂
    apply hne
    rw [heq]
    have h1 : (0 : O) < ε_ (Ω₂ + 1) := omega2_pos.trans_le (band2High 1)
    rw [← band2E 1]
    exact isSuccLimit_opow_left isSuccLimit_omega0 h1.ne'
  rw [opow_omega2_opow_omega0]
  exact pow (band2E 1) (pow (band2E 1) (pow (band2E 1) h0))

private theorem iSup_Iio_eq_of_isSuccLimit {lam : O} (hlim : IsSuccLimit lam) :
    (⨆ x : Set.Iio lam, x.1) = lam := by
  haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hlim.bot_lt⟩⟩
  refine le_antisymm (ciSup_le fun x => x.2.le) ?_
  by_contra! hgt
  have hsucc : Order.succ (⨆ x : Set.Iio lam, x.1) < lam := hlim.succ_lt hgt
  have hle : Order.succ (⨆ x : Set.Iio lam, x.1) ≤ ⨆ x : Set.Iio lam, x.1 :=
    Ordinal.le_iSup (fun x : Set.Iio lam => x.1) ⟨_, hsucc⟩
  exact (Order.lt_succ _).not_ge hle

private theorem normal_le_of_isSuccLimit {f : O → O} (hf : IsNormal f) {lam B : O}
    (hlim : IsSuccLimit lam) (hbound : ∀ x < lam, f x ≤ B) : f lam ≤ B := by
  haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hlim.bot_lt⟩⟩
  conv_lhs => rw [← iSup_Iio_eq_of_isSuccLimit hlim]
  rw [Order.IsNormal.map_iSup hf Ordinal.bddAbove_of_small]
  exact ciSup_le fun x => hbound x.1 x.2

theorem band2_zero_eq_omega2 : band2 0 = Ω₂ := by
  unfold band2
  rw [add_zero]
  have small {x : O} (h : x < Ω₂) : nfp (fun y => ω ^ y) x < Ω₂ := by
    apply lt_of_le_of_lt (nfp_le (fun n => Ordinal.le_iSup (fun j : ℕ =>
      (fun y : O => ω ^ y)^[j] x) n))
    have hcard' : #ℕ < Cardinal.lift.{0, 0} (ℵ_ (2 : Ordinal.{0})) := by
      rw [Cardinal.lift_id, Cardinal.mk_nat]
      exact (Cardinal.aleph0_lt_aleph_one).trans
        (Cardinal.aleph_lt_aleph.mpr (by norm_num : (1 : O) < 2))
    refine iSup_lt_omega2 hcard' fun n => ?_
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact omega2Pow ih
  have hnorm : Order.IsNormal epsilon := isNormal_veblen 1
  have hlt : ∀ α < Ω₂, ε_ α < Ω₂ := by
    intro α hα
    induction α using Ordinal.limitRecOn with
    | zero =>
      rw [epsilon_eq_deriv, deriv_zero_right]
      exact small omega2_pos
    | add_one β ih =>
      rw [epsilon_eq_deriv, deriv_add_one, ← epsilon_eq_deriv]
      exact small (omega2Succ (ih ((lt_add_one β).trans hα)))
    | limit β hlimβ ih =>
      have hcard : #(Set.Iio β) < Cardinal.lift.{1, 0} (ℵ_ (2 : Ordinal.{0})) := by
        rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
        exact lt_omega2_iff_card_lt.mp hα
      haveI : Nonempty (Set.Iio β) := ⟨⟨0, hlimβ.bot_lt⟩⟩
      conv_lhs => rw [← iSup_Iio_eq_of_isSuccLimit hlimβ]
      rw [Order.IsNormal.map_iSup hnorm Ordinal.bddAbove_of_small]
      exact iSup_lt_omega2 hcard fun ⟨γ, hγ⟩ => ih γ hγ (hγ.trans hα)
  have hlim : IsSuccLimit Ω₂ := by
    rw [← omega2E]
    exact isSuccLimit_opow_left isSuccLimit_omega0 omega2_pos.ne'
  exact le_antisymm (normal_le_of_isSuccLimit hnorm hlim fun α hα => (hlt α hα).le)
    (hnorm.strictMono.id_le Ω₂)

/-! ### Section 2: Sharpened Higher-Order Bound `BoundC'` (No `band2`) -/

private theorem paid0_add_opow_mul_nat' {q a b : O} (ha : Paid0 q a) (hb : Paid0 q b) (k : ℕ) :
    Paid0 q (a + ω ^ b * (k : O)) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact .add ih (.exp hb)

private theorem paid1_add_opow_mul_nat' {r a b : O} (ha : Paid1 r a) (hb : Paid1 r b) (k : ℕ) :
    Paid1 r (a + ω ^ b * (k : O)) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact .add ih (.exp hb)

private theorem paid0_omega2_mul_add_opow_mul_nat {q δ s : O}
    (h0 : Paid0 q (Ω₂ * δ)) (hs : Paid0 q s) (k : ℕ) :
    Paid0 q (Ω₂ * (δ + ω ^ s * (k : O))) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [Nat.cast_succ, mul_add (ω ^ s), mul_one, ← add_assoc, omega2_mul_add_opow]
    exact .add ih (.exp (.add .om2 hs))

private theorem paid1_omega2_mul_add_opow_mul_nat {r δ s : O}
    (h1 : Paid1 r (Ω₂ * δ)) (hs : Paid1 r s) (k : ℕ) :
    Paid1 r (Ω₂ * (δ + ω ^ s * (k : O))) := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    rw [Nat.cast_succ, mul_add (ω ^ s), mul_one, ← add_assoc, omega2_mul_add_opow]
    exact .add ih (.exp (.add .om2 hs))

private theorem paid0_omega2_mul_nat' (q : O) (k : ℕ) : Paid0 q (Ω₂ * (k : O)) := by
  induction k with
  | zero => simpa using Hull0.old (zero_le.trans_lt (lt_add_one q))
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact .add ih .om2

private theorem paid1_omega2_mul_nat' (r : O) (k : ℕ) : Paid1 r (Ω₂ * (k : O)) := by
  induction k with
  | zero => simpa using Hull1.old (zero_le.trans_lt (lt_add_one r))
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact .add ih .om2

/-- Sharpened type-2 bound replacing `band2 δ` with `Ω₂ * δ`. -/
def BoundC' (p r0 s : O) (c : C) : Prop :=
  ∀ ⦃q r δ : O⦄ ⦃u : U⦄,
    p ≤ q → r0 ≤ r → r < Ω₂ →
    Paid0 q r → Paid0 q δ → Paid0 q (Ω₂ * δ) → Paid1 r δ → Paid1 r (Ω₂ * δ) →
    BoundU q r (Ω₂ * δ) u →
    BoundU q r (Ω₂ * (δ + ω ^ s)) (c u)

theorem BoundC'.mono {p₁ p₂ r₁ r₂ s₁ s₂ : O} {c : C}
    (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) (hc : BoundC' p₁ r₁ s₁ c) :
    BoundC' p₂ r₂ s₂ c := by
  intro q r δ u hpq hrr hr2 h0r h0δ h0m h1δ h1m hu
  exact (hc (hp.trans hpq) (hr.trans hrr) hr2 h0r h0δ h0m h1δ h1m hu).mono le_rfl le_rfl
    (mul_le_mul_right (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hs)) Ω₂)

theorem boundC'_mu : BoundC' 0 Ω₁ 0 mu := by
  intro q r δ u _ hrΩ _ _ _ h0m _ h1m hu q' r' γ v hqq hrr hr2 h0r' h0γ h1γ hv
  rw [opow_zero]
  unfold mu
  let β := psi1 γ r'
  have hβ_spec := psi1Spec γ hr2
  have hβ2 : β < Ω₂ := hβ_spec.2.1
  have hr'β : r' < β := hβ_spec.1
  have hq := boundU_query (hrΩ.trans hrr) le_rfl
    (h0m.up (add_le_add hqq le_rfl))
    (h1m.up (add_le_add hrr le_rfl))
    (hu.mono hqq hrr le_rfl) hv
  have hmax : max r' β = β := max_eq_right hr'β.le
  rw [hmax] at hq
  have hstep := hq le_rfl le_rfl hβ2 (.p1 h0γ h0r') h0γ
    (h1γ.up (add_le_add hr'β.le le_rfl))
    (.more (psi1_mono_right hr'β.le hβ2) hv)
  let target := γ + ω ^ (Ω₂ * (δ + 1))
  have htspec := psi1Spec target hr2
  have hγ_lt_target : γ < target := lt_add_of_pos_right γ (opow_pos _ omega0_pos)
  have hβ_lt_b : β < psi1 target r' :=
    psi1_lt_of_hull1 hγ_lt_target hr2 (h1γ.up (Order.add_one_le_of_lt htspec.1))
  have hlt_om2 : Ω₂ * δ + ω ^ β < Ω₂ * (δ + 1) := by
    rw [mul_add, mul_one]
    exact (isNormal_add_right (Ω₂ * δ)).strictMono (omega2Pow hβ2)
  have hprice_le : γ + ω ^ (Ω₂ * δ + ω ^ β) ≤ target :=
    add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hlt_om2.le)
  have hpsi_le : psi1 (γ + ω ^ (Ω₂ * δ + ω ^ β)) β ≤ psi1 target r' :=
    psi1_le hβ_lt_b (htspec.2.2.down hprice_le)
  exact .more hpsi_le hstep

theorem boundC'_bark {p r0 s : O} {c : C} {y : S}
    (hr : Ω₁ ≤ r0) (hs0 : Paid0 p s) (hs1 : Paid1 r0 s) (hc : BoundC' p r0 s c) (hy : ht y ≤ p) :
    BoundC' p r0 (s + ω ^ ht y) (bark c y) := by
  induction y generalizing s c with
  | z =>
    intro q r δ u hpq hrr hr2 h0r h0δ h0m h1δ h1m hu
    have hiter : ∀ k : ℕ,
        BoundU q r (Ω₂ * (δ + ω ^ s * (k : O))) (c^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add (ω ^ s), mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact hc hpq hrr hr2 h0r
          (paid0_add_opow_mul_nat' h0δ (hs0.up (add_le_add hpq le_rfl)) k)
          (paid0_omega2_mul_add_opow_mul_nat h0m (hs0.up (add_le_add hpq le_rfl)) k)
          (paid1_add_opow_mul_nat' h1δ (hs1.up (add_le_add hrr le_rfl)) k)
          (paid1_omega2_mul_add_opow_mul_nat h1m (hs1.up (add_le_add hrr le_rfl)) k)
          ihk
    intro q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [ht, opow_zero, bark]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (mul_le_mul_right ?_ Ω₂))) hr2') hstep
    rw [opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | s y ih =>
    have hy' : ht y ≤ p := (lt_add_one _).le.trans hy
    have hy0 : Paid0 p (ht y) := .old (hy'.trans_lt (lt_add_one _))
    have hy1 : Paid1 r0 (ht y) := .old (((htSmall y).le.trans hr).trans_lt (lt_add_one _))
    have hiter : ∀ k : ℕ,
        BoundC' p r0 (s + ω ^ ht y * (k : O)) ((fun a => bark a y)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (paid0_add_opow_mul_nat' hs0 hy0 k) (paid1_add_opow_mul_nat' hs1 hy1 k) ihk hy'
    intro q r δ u hpq hrr hr2 h0r h0δ h0m h1δ h1m hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [bark]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hpq hrr hr2 h0r h0δ h0m h1δ h1m hu hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (mul_le_mul_right (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ?_)) Ω₂))) hr2')
      hstep
    rw [ht, opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | lim f ih =>
    intro q r δ u hpq hrr hr2 h0r h0δ h0m h1δ h1m hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [bark]
    apply BoundD.lim; intro n
    have hn : ht (f n) ≤ ht (.lim f) := Ordinal.le_iSup (fun i => ht (f i)) n
    have hstep := ih n hs0 hs1 hc (hn.trans hy) hpq hrr hr2 h0r h0δ h0m h1δ h1m hu hqq hrr' hr2' h0r' h0γ h1γ hv
    exact .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (mul_le_mul_right (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
        (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hn)))) Ω₂))) hr2') hstep

theorem boundC'_queryB {p p' r0 s β : O} {c : C} {d : D}
    (hr : Ω₁ ≤ r0) (hp' : p' ≤ p) (hs0 : Paid0 p s) (hs1 : Paid1 r0 s)
    (hc : BoundC' p r0 s c) (hd : BoundD p' β d) :
    BoundC' p (max r0 β) (s + ω ^ β) (queryB c d) := by
  induction hd generalizing p r0 s c with
  | z hβ =>
    intro q r δ u hpq hrr hr2 h0r h0δ h0m h1δ h1m hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.ask; intro x hx
    have hbx := boundC'_bark hr
      (hs0.up (add_le_add ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl))
      hs1
      (hc.mono ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl le_rfl)
      (le_max_right q' (ht x))
    have hstep := hbx le_rfl ((le_max_left r0 _).trans hrr) hr2
      (h0r.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      (h0δ.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      (h0m.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      h1δ h1m
      (hu.mono (hqq.trans (le_max_left q' (ht x))) le_rfl le_rfl)
      le_rfl hrr' hr2'
      (h0r'.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      (h0γ.up (add_le_add (le_max_left q' (ht x)) le_rfl))
      h1γ
      (.up (le_max_left q' (ht x)) hv)
    exact .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (mul_le_mul_right (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
        (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone (hx.le.trans hβ))))) Ω₂))) hr2')
      hstep
  | @s p₁ β₁ η v₁ hηβ hη0 hv₁ ih =>
    have hηp : Paid0 p η := hη0.up (add_le_add hp' le_rfl)
    have hη1 : Paid1 (max r0 β₁) η := .old (hηβ.trans_le ((le_max_right r0 β₁).trans (lt_add_one _).le))
    have hs1' : Paid1 (max r0 β₁) s := hs1.up (add_le_add (le_max_left r0 β₁) le_rfl)
    have hr' : Ω₁ ≤ max r0 β₁ := hr.trans (le_max_left r0 β₁)
    have hiter : ∀ k : ℕ,
        BoundC' p (max r0 β₁) (s + ω ^ η * (k : O)) ((fun a => queryB a v₁)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc.mono le_rfl (le_max_left r0 β₁) le_rfl
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        have hstep := ih hr' hp'
          (paid0_add_opow_mul_nat' hs0 hηp k)
          (paid1_add_opow_mul_nat' hs1' hη1 k) ihk
        have hmax : max (max r0 β₁) η = max r0 β₁ :=
          max_eq_left (hηβ.le.trans (le_max_right r0 β₁))
        rwa [hmax] at hstep
    intro q r δ u hpq hrr hr2 h0r h0δ h0m h1δ h1m hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.lim; intro n
    have hstep := hiter (2 ^ n) hpq hrr hr2 h0r h0δ h0m h1δ h1m hu hqq hrr' hr2' h0r' h0γ h1γ hv
    refine .more (psi1_mono_left (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (mul_le_mul_right (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ?_)) Ω₂))) hr2')
      hstep
    have hle : ω ^ η * (2 ^ n : ℕ) ≤ ω ^ β₁ :=
      (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _).trans
        ((opow_add_one ω η).symm.trans_le
          ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hηβ)))
    exact add_le_add le_rfl hle
  | lim _ ih =>
    intro q r δ u hpq hrr hr2 h0r h0δ h0m h1δ h1m hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    exact .lim fun n => ih n hr hp' hs0 hs1 hc hpq hrr hr2 h0r h0δ h0m h1δ h1m hu hqq hrr' hr2' h0r' h0γ h1γ hv
  | ask _ ih =>
    intro q r δ u hpq hrr hr2 h0r h0δ h0m h1δ h1m hu q' r' γ v hqq hrr' hr2' h0r' h0γ h1γ hv
    rw [queryB]
    apply BoundD.ask; intro x hx
    exact ih x hx hr (max_le_max (hp'.trans (hpq.trans hqq)) le_rfl)
      (hs0.up (add_le_add ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl))
      hs1
      (hc.mono ((hpq.trans hqq).trans (le_max_left q' (ht x))) le_rfl le_rfl)
      le_rfl hrr hr2
      (h0r.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      (h0δ.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      (h0m.up (add_le_add (hqq.trans (le_max_left q' (ht x))) le_rfl))
      h1δ h1m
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

theorem boundC'_nu_step {k : ℕ} {c : C} (hc : BoundC' 0 Ω₁ (Ω₂ * (k : O)) c) :
    BoundC' 0 Ω₁ (Ω₂ * ((k + 1 : ℕ) : O)) (nu c) := by
  intro q r δ u _ hrΩ _ _ h0δ h0m h1δ h1m hu q' r' γ v hqq hrr hr2 h0r' h0γ h1γ hv
  unfold nu
  let β := psi1 γ r'
  have hβ_spec := psi1Spec γ hr2
  have hβ2 : β < Ω₂ := hβ_spec.2.1
  have hr'β : r' < β := hβ_spec.1
  have hqb := boundC'_queryB le_rfl (le_rfl : q' ≤ q')
    (paid0_omega2_mul_nat' q' k) (paid1_omega2_mul_nat' Ω₁ k)
    (hc.mono (zero_le : (0 : O) ≤ q') le_rfl le_rfl) hv
  have hmax : max Ω₁ β = β := max_eq_right ((hrΩ.trans hrr).trans hr'β.le)
  rw [hmax] at hqb
  have hle_s : Ω₂ * (k : O) + ω ^ β ≤ Ω₂ * ((k + 1 : ℕ) : O) := by
    rw [Nat.cast_succ, mul_add, mul_one]
    exact add_le_add le_rfl (omega2Pow hβ2).le
  have hqb' := hqb.mono le_rfl le_rfl hle_s
  have hstep := hqb' le_rfl le_rfl hβ2 (.p1 h0γ h0r')
    (h0δ.up (add_le_add hqq le_rfl))
    (h0m.up (add_le_add hqq le_rfl))
    (h1δ.up (add_le_add (hrr.trans hr'β.le) le_rfl))
    (h1m.up (add_le_add (hrr.trans hr'β.le) le_rfl))
    (hu.mono hqq (hrr.trans hr'β.le) le_rfl)
    le_rfl le_rfl hβ2 (.p1 h0γ h0r') h0γ
    (h1γ.up (add_le_add hr'β.le le_rfl))
    (.more (psi1_mono_right hr'β.le hβ2) hv)
  let target := γ + ω ^ (Ω₂ * (δ + ω ^ (Ω₂ * ((k + 1 : ℕ) : O))))
  have htspec := psi1Spec target hr2
  have hγ_lt_target : γ < target := lt_add_of_pos_right γ (opow_pos _ omega0_pos)
  have hβ_lt_b : β < psi1 target r' :=
    psi1_lt_of_hull1 hγ_lt_target hr2 (h1γ.up (Order.add_one_le_of_lt htspec.1))
  exact .more (psi1_le hβ_lt_b htspec.2.2) hstep

theorem boundC'_nu_iter (k : ℕ) : BoundC' 0 Ω₁ (Ω₂ * (k : O)) (nu^[k] mu) := by
  induction k with
  | zero => simpa using boundC'_mu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact boundC'_nu_step ih

theorem boundD_inner_sharp : BoundD 0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) O15Gain2.inner := by
  unfold O15Gain2.inner
  apply BoundD.lim; intro n
  have hc := boundC'_nu_iter (2 ^ n)
  have hseed : BoundU 0 Ω₁ (Ω₂ * 0) seed := by simpa using boundU_seed
  have h0_paid0 : Paid0 0 0 := .old (lt_add_one 0)
  have h0_paid1 : Paid1 Ω₁ 0 := .old (zero_le.trans_lt (lt_add_one Ω₁))
  have h0_mul0 : Paid0 0 (Ω₂ * 0) := by simpa using h0_paid0
  have h0_mul1 : Paid1 Ω₁ (Ω₂ * 0) := by simpa using h0_paid1
  have hu := hc le_rfl le_rfl omega1_lt_omega2 .om1 h0_paid0 h0_mul0 h0_paid1 h0_mul1 hseed
  have hz : BoundD 0 (psi1 0 Ω₁) D.z := .z (psi1Spec 0 omega1_lt_omega2).1.le
  have hstep := hu le_rfl le_rfl omega1_lt_omega2 .om1 h0_paid0 h0_paid1 hz
  refine .more (psi1_mono_left ?_ omega1_lt_omega2) hstep
  rw [zero_add, zero_add, omega2_mul_opow]
  have hlt1 : Ω₂ + Ω₂ * ((2 ^ n : ℕ) : O) < Ω₂ * ω := by
    have heq : Ω₂ + Ω₂ * ((2 ^ n : ℕ) : O) = Ω₂ * ((1 + 2 ^ n : ℕ) : O) := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [heq]
    exact omega2_mul_nat_lt_omega2_mul_omega0 (1 + 2 ^ n)
  have hlt2 : ω ^ (Ω₂ + Ω₂ * ((2 ^ n : ℕ) : O)) < Ω₂ ^ ω := by
    rw [omega2_opow_omega0, ← omega2_mul_omega0]
    exact (isNormal_opow one_lt_omega0).strictMono hlt1
  exact ((isNormal_opow one_lt_omega0).strictMono hlt2).le

theorem run_inner_le_psi0_sharp :
    ht (O12Gain2.run O15Gain2.inner .z) ≤ psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0 := by
  have hall : All0 0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) O15Gain2.inner := boundD_to_all0 boundD_inner_sharp
  have hsafe := runCap0 hall
  let t := psi1 (ω ^ (Ω₂ ^ ω)) Ω₁
  have ht_spec := psi1Spec (ω ^ (Ω₂ ^ ω)) omega1_lt_omega2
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

theorem gain2_le_psi0_sharp :
    BOCutSeries.gain 2 ≤ psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0 := by
  rw [O15Gain2.blockExact]
  have hs0 := psi0Spec (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) (omega_pos 1)
  have hle := run_inner_le_psi0_sharp
  have he := hs0.2.2.e
  change ω ^ (ω ^ ht (O12Gain2.run O15Gain2.inner .z)) ≤ psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0
  calc
    ω ^ (ω ^ ht (O12Gain2.run O15Gain2.inner .z))
        ≤ ω ^ (ω ^ psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0) :=
          (isNormal_opow one_lt_omega0).monotone ((isNormal_opow one_lt_omega0).monotone hle)
    _ = psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0 := by rw [he, he]

theorem psi1_omega2_pow_omega_lt_opow :
    psi1 (Ω₂ ^ ω) Ω₁ < psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ := by
  have h1 : (1 : O) < psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ :=
    (one_lt_omega0.trans omega0_lt_omega_one).trans (psi1Spec _ omega1_lt_omega2).1
  have hhull : Hull1 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) (Ω₂ ^ ω) := by
    have hcore : Hull1 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) (ω ^ (ω ^ (Ω₂ + 1))) :=
      .exp (.exp (.add .om2 (.old h1)))
    rwa [← omega2_opow_omega0] at hcore
  exact psi1_lt_of_hull1 omega2_opow_omega0_lt_opow omega1_lt_omega2 hhull

theorem psi1_opow_lt_band2_one :
    psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ < psi1 (band2 1) Ω₁ := by
  have h1 : (1 : O) < psi1 (band2 1) Ω₁ :=
    (one_lt_omega0.trans omega0_lt_omega_one).trans (psi1Spec _ omega1_lt_omega2).1
  have hhull : Hull1 (psi1 (band2 1) Ω₁) (ω ^ (Ω₂ ^ ω)) := by
    rw [opow_omega2_opow_omega0]
    exact .exp (.exp (.exp (.add .om2 (.old h1))))
  exact psi1_lt_of_hull1 opow_omega2_opow_omega0_lt_band2_one omega1_lt_omega2 hhull

theorem psi1_band2_one_lt_band2_band2_one :
    psi1 (band2 1) Ω₁ < psi1 (band2 (band2 1)) Ω₁ := by
  have h1 : (1 : O) < psi1 (band2 (band2 1)) Ω₁ :=
    (one_lt_omega0.trans omega0_lt_omega_one).trans (psi1Spec _ omega1_lt_omega2).1
  have hlt : band2 1 < band2 (band2 1) :=
    band2Normal.strictMono ((one_lt_omega0.trans omega0_lt_omega2).trans_le (band2High 1))
  exact psi1_lt_of_hull1 hlt omega1_lt_omega2 (.b2 (.old h1))

private theorem one_lt_psi0 (t : O) : (1 : O) < psi0 t 0 := by
  have hs := psi0Spec t (omega_pos 1)
  have h1 : (1 : O) ≤ psi0 t 0 := by simpa using Order.add_one_le_of_lt hs.1
  have hge : ω ≤ psi0 t 0 := by
    have := (isNormal_opow one_lt_omega0).monotone h1
    rwa [opow_one, hs.2.2.e] at this
  exact one_lt_omega0.trans_le hge

theorem psi0_sharp_lt_bho_omega1 :
    psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0 < psi0 (psi1 (band2 1) Ω₁) 0 := by
  have h1 : (1 : O) < psi0 (psi1 (band2 1) Ω₁) 0 := one_lt_psi0 _
  have hhull : Hull0 (psi0 (psi1 (band2 1) Ω₁) 0) (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) := by
    rw [opow_omega2_opow_omega0]
    exact .p1 (.exp (.exp (.exp (.add .om2 (.old h1))))) .om1
  exact psi0_lt_of_hull0 psi1_opow_lt_band2_one (omega_pos 1) hhull

theorem psi0_bho_omega1_lt_old_upper :
    psi0 (psi1 (band2 1) Ω₁) 0 < psi0 (psi1 (band2 (band2 1)) Ω₁) 0 := by
  have h1 : (1 : O) < psi0 (psi1 (band2 (band2 1)) Ω₁) 0 := one_lt_psi0 _
  exact psi0_lt_of_hull0 psi1_band2_one_lt_band2_band2_one (omega_pos 1) (.p1 (.b2 (.old h1)) .om1)

theorem gain2_lt_psi0_bho_omega1 :
    BOCutSeries.gain 2 < psi0 (psi1 (band2 1) Ω₁) 0 :=
  gain2_le_psi0_sharp.trans_lt psi0_sharp_lt_bho_omega1

/-! ### Section 3: Exact `band2`-Free Coincidence (`psi1Pure`) on `[0, band2 1]` -/

/-- Strictly weaker `band2`-free level-1 hull closed only under `< b`, `Ω₂`, `+`, and `ω ^ ·`. -/
inductive Hull1Pure (b : O) : O → Prop
  | old {x : O} : x < b → Hull1Pure b x
  | om2 : Hull1Pure b Ω₂
  | add {x y : O} : Hull1Pure b x → Hull1Pure b y → Hull1Pure b (x + y)
  | exp {x : O} : Hull1Pure b x → Hull1Pure b (ω ^ x)

theorem Hull1Pure.to_hull1 {b u : O} (d : Hull1Pure b u) : Hull1 b u := by
  induction d with
  | old l => exact .old l
  | om2 => exact .om2
  | add _ _ hx hy => exact .add hx hy
  | exp _ hx => exact .exp hx

theorem hull1_to_pure_of_lt_band2_one {b u : O} (hu : u < band2 1) (d : Hull1 b u) :
    Hull1Pure b u := by
  induction d with
  | old l => exact .old l
  | om2 => exact .om2
  | add _ _ hx hy =>
    exact .add (hx (le_self_add.trans_lt hu)) (hy (le_add_self.trans_lt hu))
  | exp _ hx =>
    exact .exp (hx ((right_le_opow _ one_lt_omega0).trans_lt hu))
  | @b2 δ _ _ =>
    have hδ1 : δ < 1 := band2Normal.strictMono.lt_iff_lt.mp hu
    have hδ0 : δ = 0 := Order.lt_one_iff.mp hδ1
    rw [hδ0, band2_zero_eq_omega2]
    exact .om2

theorem hull1_iff_pure_of_lt_band2_one {b u : O} (hu : u < band2 1) :
    Hull1 b u ↔ Hull1Pure b u :=
  ⟨hull1_to_pure_of_lt_band2_one hu, Hull1Pure.to_hull1⟩

def Reflect1Pure (b t : O) : Prop :=
  E b ∧ ∀ u < t, Hull1Pure b u → ∀ x < b, ∃ c, x < c ∧ ∃ _ : c < b, Reflect1Pure c u
termination_by b

theorem reflect1_iff_reflect1Pure {b t : O} (ht : t ≤ band2 1) :
    Reflect1 b t ↔ Reflect1Pure b t := by
  induction b using WellFoundedLT.induction generalizing t with
  | ind b ih =>
    rw [Reflect1, Reflect1Pure]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h u hu hup x hx
      obtain ⟨c, hxc, hcb, hrc⟩ := h u hu hup.to_hull1 x hx
      exact ⟨c, hxc, hcb, (ih c hcb (hu.le.trans ht)).mp hrc⟩
    · intro h u hu hu1 x hx
      have hub : u < band2 1 := hu.trans_le ht
      obtain ⟨c, hxc, hcb, hrc⟩ := h u hu (hull1_to_pure_of_lt_band2_one hub hu1) x hx
      exact ⟨c, hxc, hcb, (ih c hcb (hu.le.trans ht)).mpr hrc⟩

noncomputable def psi1Pure (t x : O) : O := sInf {b | x < b ∧ Reflect1Pure b t}

theorem psi1_eq_psi1Pure {t : O} (ht : t ≤ band2 1) (x : O) :
    psi1 t x = psi1Pure t x := by
  unfold psi1 psi1Pure
  congr 1; ext b
  exact and_congr_right fun _ => reflect1_iff_reflect1Pure ht

theorem psi1_sharp_eq_psi1Pure :
    psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ = psi1Pure (ω ^ (Ω₂ ^ ω)) Ω₁ :=
  psi1_eq_psi1Pure opow_omega2_opow_omega0_lt_band2_one.le Ω₁

/-! ### Section 4: Calibrating `Gain2SvoCollapse.svoOmega` inside `psi1` -/

private theorem isSuccLimit_of_E {b : O} (hb : E b) (hpos : 0 < b) : IsSuccLimit b := by
  rw [← hb]
  exact isSuccLimit_opow_left isSuccLimit_omega0 hpos.ne'

private theorem band_le_of_reflect1 {α b : O} (hΩ : Ω₁ < b) (hαb : α ≤ b) (hr : Reflect1 b α) :
    band α ≤ b := by
  induction α using WellFoundedLT.induction generalizing b with
  | ind α ih =>
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlim
    · rw [O14Gain2.bandZero]; exact hΩ.le
    · have hβb : β < b := (lt_add_one β).trans_le hαb
      obtain ⟨c, hxc, hcb, hrc⟩ := hr.sub (lt_add_one β) (.old hβb) (max_lt hΩ hβb)
      have hΩc : Ω₁ < c := (le_max_left ..).trans_lt hxc
      have hβc : β < c := (le_max_right ..).trans_lt hxc
      have hbandβ : band β ≤ c := ih β (lt_add_one β) hΩc hβc.le hrc
      have hposβ : (0 : O) < Order.succ β := (zero_le (a := β)).trans_lt (Order.lt_succ β)
      obtain ⟨c', hcc', hc'b, hrc'⟩ := hr.sub hposβ (.old ((omega_pos 1).trans hΩ)) hcb
      have hlt : band β < c' := hbandβ.trans_lt hcc'
      have hle : band (Order.succ β) ≤ c' := by
        unfold band
        rw [Order.succ_eq_add_one, ← add_assoc, epsilon_eq_deriv, deriv_add_one, ← epsilon_eq_deriv]
        refine nfp_le fun n => ?_
        induction n with
        | zero => exact Order.add_one_le_of_lt hlt
        | succ n ihn =>
          rw [Function.iterate_succ_apply', ← hrc'.e]
          exact (isNormal_opow one_lt_omega0).monotone ihn
      exact hle.trans hc'b.le
    · refine normal_le_of_isSuccLimit bandNormal hlim fun γ hγ => ?_
      exact ih γ hγ hΩ (hγ.le.trans hαb) (hr.down hγ.le)

theorem band_fix_of_reflect1_omega2 {b : O} (hΩ : Ω₁ < b) (hb2 : b < Ω₂) (hr : Reflect1 b Ω₂) :
    band b = b :=
  le_antisymm (band_le_of_reflect1 hΩ le_rfl (hr.down hb2.le)) (bandNormal.strictMono.id_le b)

private theorem hull1_omega2_mul_nat {b : O} (hb : 0 < b) (m : ℕ) : Hull1 b (Ω₂ * (m : O)) := by
  induction m with
  | zero => simpa using Hull1.old hb
  | succ m ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact .add ih .om2

private theorem deriv_le_of_reflect1 {g : O → O} (hg : IsNormal g) {p u : O}
    (hu : Hull1 (p + 1) u)
    (hfix : ∀ c, Ω₁ < c → p < c → c < Ω₂ → Reflect1 c u → g c = c) :
    ∀ {α b : O}, Ω₁ < b → p < b → b < Ω₂ → α ≤ b → Reflect1 b (u + α) → deriv g α ≤ b := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro b hΩ hpb hb2 hαb hr
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨ξ, rfl⟩ | hlim
    · rw [deriv_zero_right]
      have hgb : g b = b := hfix b hΩ hpb hb2 (by simpa using hr)
      refine nfp_le fun n => ?_
      induction n with
      | zero => exact zero_le (a := b)
      | succ n ihn =>
        rw [Function.iterate_succ_apply', ← hgb]
        exact hg.monotone ihn
    · have hξb : ξ < b := (Order.lt_succ ξ).trans_le hαb
      have hub : Hull1 b u := hu.up (Order.add_one_le_of_lt hpb)
      have hlt1 : u + ξ < u + Order.succ ξ :=
        (isNormal_add_right u).strictMono (Order.lt_succ ξ)
      obtain ⟨c, hxc, hcb, hrc⟩ :=
        hr.sub hlt1 (.add hub (.old hξb)) (max_lt (max_lt hΩ hpb) hξb)
      have hΩc : Ω₁ < c := ((le_max_left ..).trans (le_max_left ..)).trans_lt hxc
      have hpc : p < c := ((le_max_right ..).trans (le_max_left ..)).trans_lt hxc
      have hξc : ξ < c := (le_max_right ..).trans_lt hxc
      have hderivξ : deriv g ξ ≤ c := ih ξ (Order.lt_succ ξ) hΩc hpc (hcb.trans hb2) hξc.le hrc
      have hlt2 : u < u + Order.succ ξ :=
        lt_add_of_pos_right u ((zero_le (a := ξ)).trans_lt (Order.lt_succ ξ))
      obtain ⟨c', hcc', hc'b, hrc'⟩ := hr.sub hlt2 hub (max_lt (max_lt hΩ hpb) hcb)
      have hΩc' : Ω₁ < c' := ((le_max_left ..).trans (le_max_left ..)).trans_lt hcc'
      have hpc' : p < c' := ((le_max_right ..).trans (le_max_left ..)).trans_lt hcc'
      have hcc'' : c < c' := (le_max_right ..).trans_lt hcc'
      have hgc' : g c' = c' := hfix c' hΩc' hpc' (hc'b.trans hb2) hrc'
      have hle : deriv g (Order.succ ξ) ≤ c' := by
        rw [Order.succ_eq_add_one, deriv_add_one]
        refine nfp_le fun n => ?_
        induction n with
        | zero => exact Order.add_one_le_of_lt (hderivξ.trans_lt hcc'')
        | succ n ihn =>
          rw [Function.iterate_succ_apply', ← hgc']
          exact hg.monotone ihn
      exact hle.trans hc'b.le
    · refine normal_le_of_isSuccLimit (isNormal_deriv g) hlim fun ξ hξ => ?_
      exact ih ξ hξ hΩ hpb hb2 (hξ.le.trans hαb) (hr.down (add_le_add le_rfl hξ.le))

private theorem sec_limit_le_of_reflect1 (m : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0)
    {p u α : O} (hlimα : IsSuccLimit α) (hu : Hull1 (p + 1) u)
    (hfix : ∀ c, Ω₁ < c → p < c → c < Ω₂ → Reflect1 c u → ∀ ξ < α, Sec m f ξ c = c) :
    ∀ {ν b : O}, Ω₁ < b → p < b → b < Ω₂ → ν ≤ b → Reflect1 b (u + ν) → Sec m f α ν ≤ b := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    intro b hΩ hpb hb2 hνb hr
    rcases zero_or_succ_or_isSuccLimit ν with rfl | ⟨μ, rfl⟩ | hlimν
    · refine le_of_forall_lt fun γ hγ => ?_
      rcases sec_limit_split m hn hp hlimα 0 γ hγ with ⟨ξ, hξα, hγξ⟩ | ⟨η, hη0, _⟩
      · have hfixb := hfix b hΩ hpb hb2 (by simpa using hr) ξ hξα
        exact hγξ.trans_le (((sec_normal m hn hp ξ).monotone (zero_le (a := b))).trans_eq hfixb)
      · exact (not_lt_zero hη0).elim
    · have hμb : μ < b := (Order.lt_succ μ).trans_le hνb
      have hub : Hull1 b u := hu.up (Order.add_one_le_of_lt hpb)
      have hlt1 : u + μ < u + Order.succ μ :=
        (isNormal_add_right u).strictMono (Order.lt_succ μ)
      obtain ⟨c, hxc, hcb, hrc⟩ :=
        hr.sub hlt1 (.add hub (.old hμb)) (max_lt (max_lt hΩ hpb) hμb)
      have hΩc : Ω₁ < c := ((le_max_left ..).trans (le_max_left ..)).trans_lt hxc
      have hpc : p < c := ((le_max_right ..).trans (le_max_left ..)).trans_lt hxc
      have hμc : μ < c := (le_max_right ..).trans_lt hxc
      have hsecμ : Sec m f α μ ≤ c := ih μ (Order.lt_succ μ) hΩc hpc (hcb.trans hb2) hμc.le hrc
      have hlt2 : u < u + Order.succ μ :=
        lt_add_of_pos_right u ((zero_le (a := μ)).trans_lt (Order.lt_succ μ))
      obtain ⟨c', hcc', hc'b, hrc'⟩ := hr.sub hlt2 hub (max_lt (max_lt hΩ hpb) hcb)
      have hΩc' : Ω₁ < c' := ((le_max_left ..).trans (le_max_left ..)).trans_lt hcc'
      have hpc' : p < c' := ((le_max_right ..).trans (le_max_left ..)).trans_lt hcc'
      have hcc'' : c < c' := (le_max_right ..).trans_lt hcc'
      have hlimc' : IsSuccLimit c' := isSuccLimit_of_E hrc'.e ((omega_pos 1).trans hΩc')
      have hle_c' : Sec m f α (Order.succ μ) ≤ c' := by
        refine le_of_forall_lt fun γ hγ => ?_
        rcases sec_limit_split m hn hp hlimα (Order.succ μ) γ hγ with
          ⟨ξ, hξα, hγξ⟩ | ⟨η, hη, ξ, hξα, hγξ⟩
        · have hfixc' := hfix c' hΩc' hpc' (hc'b.trans hb2) hrc' ξ hξα
          exact hγξ.trans_le (((sec_normal m hn hp ξ).monotone (zero_le (a := c'))).trans_eq hfixc')
        · have hfixc' := hfix c' hΩc' hpc' (hc'b.trans hb2) hrc' ξ hξα
          have hημ : η ≤ μ := Order.le_of_lt_succ hη
          have hsecη : Sec m f α η < c' :=
            ((sec_normal m hn hp α).monotone hημ).trans_lt (hsecμ.trans_lt hcc'')
          have hsucc_lt : Sec m f α η + 1 < c' := by
            rw [← Order.succ_eq_add_one]
            exact hlimc'.succ_lt hsecη
          exact hγξ.trans (((sec_normal m hn hp ξ).strictMono hsucc_lt).trans_eq hfixc')
      exact hle_c'.trans hc'b.le
    · refine normal_le_of_isSuccLimit (sec_normal m hn hp α) hlimν fun η hη => ?_
      exact ih η hη hΩ hpb hb2 (hη.le.trans hνb) (hr.down (add_le_add le_rfl hη.le))

private theorem opow_mul_three_lt_opow_succ (e : O) :
    ω ^ e + ω ^ e + ω ^ e < ω ^ (e + 1) := by
  have h3 : ω ^ e + ω ^ e + ω ^ e = ω ^ e * (3 : ℕ) := by
    rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      mul_add, mul_add, mul_one]
  rw [opow_add_one, h3]
  exact (isNormal_mul_right (opow_pos e omega0_pos)).strictMono (natCast_lt_omega0 3)

private theorem opow_mul_two_lt_opow_succ (e : O) :
    ω ^ e + ω ^ e < ω ^ (e + 1) :=
  le_self_add.trans_lt (opow_mul_three_lt_opow_succ e)

theorem sec_fix_of_reflect1 (m : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) {p s : O}
    (hs : Hull1 (p + 1) s)
    (hf : ∀ c, Ω₁ < c → p < c → c < Ω₂ → Reflect1 c s → f c = c) :
    ∀ {α b : O}, Ω₁ < b → p < b → b < Ω₂ → α < b →
      Reflect1 b (s + ω ^ (Ω₂ * ((m + 1 : ℕ) : O) + α) + b) → Sec m f α b = b := by
  induction m generalizing f p s with
  | zero =>
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro b hΩ hpb hb2 hαb hr
      refine le_antisymm ?_ ((sec_normal 0 hn hp α).strictMono.id_le b)
      rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlimα
      · rw [sec_zero 0 hn hp]
        exact (hf b hΩ hpb hb2 (hr.down (le_self_add.trans le_self_add))).le
      · have hβb : β < b := (Order.lt_succ β).trans hαb
        change veblenWith f (Order.succ β) b ≤ b
        rw [Order.succ_eq_add_one, veblenWith_add_one hn]
        let p' := max p β
        let e := Ω₂ * ((1 : ℕ) : O) + β
        let u := (s + ω ^ e) + ω ^ e
        have hp'b : p' < b := max_lt hpb hβb
        have hhe : Hull1 (p' + 1) e :=
          .add (hull1_omega2_mul_nat (zero_le.trans_lt (lt_add_one p')) 1)
            (.old ((le_max_right p β).trans_lt (lt_add_one p')))
        have hu : Hull1 (p' + 1) u :=
          .add (.add (hs.up (add_le_add (le_max_left p β) le_rfl)) (.exp hhe)) (.exp hhe)
        have hu_le : u ≤ s + ω ^ (Ω₂ * ((1 : ℕ) : O) + (β + 1)) := by
          dsimp [u, e]
          rw [add_assoc, ← add_assoc (Ω₂ * ((1 : ℕ) : O))]
          exact add_le_add le_rfl (opow_mul_two_lt_opow_succ _).le
        have hle_price : u + b ≤ s + ω ^ (Ω₂ * ((1 : ℕ) : O) + Order.succ β) + b := by
          rw [Order.succ_eq_add_one]
          exact add_le_add hu_le le_rfl
        refine deriv_le_of_reflect1 (sec_normal 0 hn hp β) hu ?_ hΩ hp'b hb2 le_rfl (hr.down hle_price)
        intro c hΩc hp'c hc2 hrc
        have hc_lt_pow : c < ω ^ e := by
          have he_ge : Ω₂ ≤ e := by
            dsimp [e]; simp
          exact hc2.trans_le (omega2E ▸ (isNormal_opow one_lt_omega0).monotone he_ge)
        exact ih β (Order.lt_succ β) hΩc ((le_max_left p β).trans_lt hp'c) hc2
          ((le_max_right p β).trans_lt hp'c) (hrc.down (add_le_add le_rfl hc_lt_pow.le))
      · let p' := max p α
        let e := Ω₂ * ((1 : ℕ) : O) + α
        let u := s + ω ^ e
        have hp'b : p' < b := max_lt hpb hαb
        have hhe : Hull1 (p' + 1) e :=
          .add (hull1_omega2_mul_nat (zero_le.trans_lt (lt_add_one p')) 1)
            (.old ((le_max_right p α).trans_lt (lt_add_one p')))
        have hu : Hull1 (p' + 1) u :=
          .add (hs.up (add_le_add (le_max_left p α) le_rfl)) (.exp hhe)
        refine sec_limit_le_of_reflect1 0 hn hp hlimα hu ?_ hΩ hp'b hb2 le_rfl hr
        intro c hΩc hp'c hc2 hrc ξ hξα
        have hξ_lt_e : Ω₂ * ((1 : ℕ) : O) + ξ < e :=
          (isNormal_add_right (Ω₂ * ((1 : ℕ) : O))).strictMono hξα
        have hpow_lt : ω ^ (Ω₂ * ((1 : ℕ) : O) + ξ) < ω ^ e :=
          (isNormal_opow one_lt_omega0).strictMono hξ_lt_e
        have hc_lt_pow : c < ω ^ e := by
          have he_ge : Ω₂ ≤ e := by
            dsimp [e]; simp
          exact hc2.trans_le (omega2E ▸ (isNormal_opow one_lt_omega0).monotone he_ge)
        have hsum_lt : ω ^ (Ω₂ * ((1 : ℕ) : O) + ξ) + c < ω ^ e :=
          isPrincipal_add_omega0_opow e hpow_lt hc_lt_pow
        have hprice : s + ω ^ (Ω₂ * ((1 : ℕ) : O) + ξ) + c ≤ u := by
          dsimp [u]; rw [add_assoc]; exact add_le_add le_rfl hsum_lt.le
        exact ih ξ hξα hΩc ((le_max_left p α).trans_lt hp'c) hc2
          (hξα.trans ((le_max_right p α).trans_lt hp'c)) (hrc.down hprice)
  | succ m ihm =>
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro b hΩ hpb hb2 hαb hr
      refine le_antisymm ?_ ((sec_normal (m + 1) hn hp α).strictMono.id_le b)
      rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, rfl⟩ | hlimα
      · rw [sec_zero (m + 1) hn hp]
        exact (hf b hΩ hpb hb2 (hr.down (le_self_add.trans le_self_add))).le
      · have hβb : β < b := (Order.lt_succ β).trans hαb
        rw [Order.succ_eq_add_one, sec_succ_eq m hn hp β]
        let p' := max p β
        let e := Ω₂ * ((m + 2 : ℕ) : O) + β
        let s' := (s + ω ^ e) + ω ^ e
        let u := s' + ω ^ e
        have hp'b : p' < b := max_lt hpb hβb
        have hhe : Hull1 (p' + 1) e :=
          .add (hull1_omega2_mul_nat (zero_le.trans_lt (lt_add_one p')) (m + 2))
            (.old ((le_max_right p β).trans_lt (lt_add_one p')))
        have hs' : Hull1 (p' + 1) s' :=
          .add (.add (hs.up (add_le_add (le_max_left p β) le_rfl)) (.exp hhe)) (.exp hhe)
        have hu : Hull1 (p' + 1) u := .add hs' (.exp hhe)
        have hu_le : u ≤ s + ω ^ (Ω₂ * ((m + 2 : ℕ) : O) + (β + 1)) := by
          dsimp [u, s', e]
          rw [add_assoc s, add_assoc s, ← add_assoc (Ω₂ * ((m + 2 : ℕ) : O))]
          exact add_le_add le_rfl (opow_mul_three_lt_opow_succ _).le
        have hle_price : u + b ≤ s + ω ^ (Ω₂ * ((m + 2 : ℕ) : O) + (β + 1)) + b :=
          add_le_add hu_le le_rfl
        refine deriv_le_of_reflect1
          (sec_diag_normal m (sec_normal (m + 1) hn hp β) (sec_pos (m + 1) hn hp β))
          hu ?_ hΩ hp'b hb2 le_rfl (hr.down hle_price)
        intro c hΩc hp'c hc2 hrc
        have hlimc : IsSuccLimit c := isSuccLimit_of_E hrc.e ((omega_pos 1).trans hΩc)
        refine le_antisymm ?_ ((sec_diag_normal m (sec_normal (m + 1) hn hp β)
          (sec_pos (m + 1) hn hp β)).strictMono.id_le c)
        refine normal_le_of_isSuccLimit (sec_diag_normal m (sec_normal (m + 1) hn hp β)
          (sec_pos (m + 1) hn hp β)) hlimc fun ξ hξc => ?_
        have hξ_lt_e : Ω₂ * ((m + 1 : ℕ) : O) + ξ < e := by
          dsimp [e]
          calc Ω₂ * ((m + 1 : ℕ) : O) + ξ
              < Ω₂ * ((m + 1 : ℕ) : O) + Ω₂ :=
                (isNormal_add_right _).strictMono (hξc.trans hc2)
            _ = Ω₂ * ((m + 2 : ℕ) : O) := by
                rw [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.cast_succ (m + 1), mul_add, mul_one]
            _ ≤ Ω₂ * ((m + 2 : ℕ) : O) + β := le_self_add
        have hpow_lt : ω ^ (Ω₂ * ((m + 1 : ℕ) : O) + ξ) < ω ^ e :=
          (isNormal_opow one_lt_omega0).strictMono hξ_lt_e
        have hc_lt_pow : c < ω ^ e := by
          have he_ge : Ω₂ ≤ e := by
            dsimp [e]
            calc Ω₂ = Ω₂ * ((1 : ℕ) : O) := by simp
              _ ≤ Ω₂ * ((m + 2 : ℕ) : O) :=
                  mul_le_mul_right (Nat.cast_le.mpr (by omega)) Ω₂
              _ ≤ Ω₂ * ((m + 2 : ℕ) : O) + β := le_self_add
          exact hc2.trans_le (omega2E ▸ (isNormal_opow one_lt_omega0).monotone he_ge)
        have hsum_lt : ω ^ (Ω₂ * ((m + 1 : ℕ) : O) + ξ) + c < ω ^ e :=
          isPrincipal_add_omega0_opow e hpow_lt hc_lt_pow
        have hle_u : s' + ω ^ (Ω₂ * ((m + 1 : ℕ) : O) + ξ) + c ≤ u := by
          dsimp [u]; rw [add_assoc]; exact add_le_add le_rfl hsum_lt.le
        have hfix_ξ : Sec m (Sec (m + 1) f β) ξ c = c :=
          ihm (sec_normal (m + 1) hn hp β) (sec_pos (m + 1) hn hp β) hs'
            (fun d hΩd hp'd hd2 hrd => by
              have hd_lt_pow : d < ω ^ e := by
                have he_ge : Ω₂ ≤ e := by
                  dsimp [e]
                  calc Ω₂ = Ω₂ * ((1 : ℕ) : O) := by simp
                    _ ≤ Ω₂ * ((m + 2 : ℕ) : O) :=
                        mul_le_mul_right (Nat.cast_le.mpr (by omega)) Ω₂
                    _ ≤ Ω₂ * ((m + 2 : ℕ) : O) + β := le_self_add
                exact hd2.trans_le (omega2E ▸ (isNormal_opow one_lt_omega0).monotone he_ge)
              exact ih β (Order.lt_succ β) hΩd ((le_max_left p β).trans_lt hp'd) hd2
                ((le_max_right p β).trans_lt hp'd) (hrd.down (add_le_add le_rfl hd_lt_pow.le)))
            hΩc hp'c hc2 hξc (hrc.down hle_u)
        exact ((sec_normal m (sec_normal (m + 1) hn hp β)
          (sec_pos (m + 1) hn hp β) ξ).monotone (zero_le (a := c))).trans hfix_ξ.le
      · let p' := max p α
        let e := Ω₂ * ((m + 2 : ℕ) : O) + α
        let u := s + ω ^ e
        have hp'b : p' < b := max_lt hpb hαb
        have hhe : Hull1 (p' + 1) e :=
          .add (hull1_omega2_mul_nat (zero_le.trans_lt (lt_add_one p')) (m + 2))
            (.old ((le_max_right p α).trans_lt (lt_add_one p')))
        have hu : Hull1 (p' + 1) u :=
          .add (hs.up (add_le_add (le_max_left p α) le_rfl)) (.exp hhe)
        refine sec_limit_le_of_reflect1 (m + 1) hn hp hlimα hu ?_ hΩ hp'b hb2 le_rfl hr
        intro c hΩc hp'c hc2 hrc ξ hξα
        have hξ_lt_e : Ω₂ * ((m + 2 : ℕ) : O) + ξ < e :=
          (isNormal_add_right (Ω₂ * ((m + 2 : ℕ) : O))).strictMono hξα
        have hpow_lt : ω ^ (Ω₂ * ((m + 2 : ℕ) : O) + ξ) < ω ^ e :=
          (isNormal_opow one_lt_omega0).strictMono hξ_lt_e
        have hc_lt_pow : c < ω ^ e := by
          have he_ge : Ω₂ ≤ e := by
            dsimp [e]
            calc Ω₂ = Ω₂ * ((1 : ℕ) : O) := by simp
              _ ≤ Ω₂ * ((m + 2 : ℕ) : O) :=
                  mul_le_mul_right (Nat.cast_le.mpr (by omega)) Ω₂
              _ ≤ Ω₂ * ((m + 2 : ℕ) : O) + α := le_self_add
          exact hc2.trans_le (omega2E ▸ (isNormal_opow one_lt_omega0).monotone he_ge)
        have hsum_lt : ω ^ (Ω₂ * ((m + 2 : ℕ) : O) + ξ) + c < ω ^ e :=
          isPrincipal_add_omega0_opow e hpow_lt hc_lt_pow
        have hprice : s + ω ^ (Ω₂ * ((m + 2 : ℕ) : O) + ξ) + c ≤ u := by
          dsimp [u]; rw [add_assoc]; exact add_le_add le_rfl hsum_lt.le
        exact ih ξ hξα hΩc ((le_max_left p α).trans_lt hp'c) hc2
          (hξα.trans ((le_max_right p α).trans_lt hp'c)) (hrc.down hprice)

theorem sec_band_one_lt_psi1_omega2_pow_omega (m : ℕ) :
    Sec m band 1 0 < psi1 (Ω₂ ^ ω) Ω₁ := by
  let b := psi1 (Ω₂ ^ ω) Ω₁
  have hb := psi1Spec (Ω₂ ^ ω) omega1_lt_omega2
  have hΩb : Ω₁ < b := hb.1
  have hb2 : b < Ω₂ := hb.2.1
  have h0b : (0 : O) < b := (omega_pos 1).trans hΩb
  have h1b : (1 : O) < b := (one_lt_omega0.trans omega0_lt_omega_one).trans hΩb
  have hle_price : Ω₂ + ω ^ (Ω₂ * ((m + 1 : ℕ) : O) + 1) + b ≤ Ω₂ ^ ω := by
    have he1 : Ω₂ * ((m + 1 : ℕ) : O) + 1 < Ω₂ * ω := by
      calc Ω₂ * ((m + 1 : ℕ) : O) + 1
          < Ω₂ * ((m + 1 : ℕ) : O) + Ω₂ :=
            (isNormal_add_right _).strictMono (one_lt_omega0.trans omega0_lt_omega2)
        _ = Ω₂ * ((m + 2 : ℕ) : O) := by
            rw [show (m + 2 : ℕ) = (m + 1) + 1 from rfl, Nat.cast_succ (m + 1), mul_add, mul_one]
        _ < Ω₂ * ω := omega2_mul_nat_lt_omega2_mul_omega0 (m + 2)
    have hlt1 : ω ^ (Ω₂ * ((m + 1 : ℕ) : O) + 1) < Ω₂ ^ ω := by
      rw [omega2_opow_omega0, ← omega2_mul_omega0]
      exact (isNormal_opow one_lt_omega0).strictMono he1
    have hlt0 : Ω₂ < Ω₂ ^ ω := by
      calc Ω₂ = ω ^ Ω₂ := omega2E.symm
        _ < ω ^ (Ω₂ * ω) := (isNormal_opow one_lt_omega0).strictMono
            (by simpa [mul_one] using omega2_mul_nat_lt_omega2_mul_omega0 1)
        _ = Ω₂ ^ ω := by rw [omega2_opow_omega0, ← omega2_mul_omega0]
    have hprin : IsPrincipal (· + ·) (Ω₂ ^ ω) := by
      rw [omega2_opow_omega0]
      exact isPrincipal_add_omega0_opow _
    exact (hprin (hprin hlt0 hlt1) (hb2.trans hlt0)).le
  have hfix : Sec m band 1 b = b :=
    sec_fix_of_reflect1 m bandNormal band_pos (p := 0) (s := Ω₂) .om2
      (fun c hΩc _ hc2 hrc => band_fix_of_reflect1_omega2 hΩc hc2 hrc)
      hΩb h0b hb2 h1b (hb.2.2.down hle_price)
  calc Sec m band 1 0
      < Sec m band 1 b := (sec_normal m bandNormal band_pos 1).strictMono h0b
    _ = b := hfix

theorem svoOmega_le_psi1_omega2_pow_omega :
    svoOmega ≤ psi1 (Ω₂ ^ ω) Ω₁ :=
  Ordinal.iSup_le fun m => (sec_band_one_lt_psi1_omega2_pow_omega m).le

theorem svoOmega_lt_psi1_sharp :
    svoOmega < psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ :=
  svoOmega_le_psi1_omega2_pow_omega.trans_lt psi1_omega2_pow_omega_lt_opow

/-! ### Section 5: Unified Unconditional ZFC Sandwich on `BOCutSeries.gain 2` -/

theorem gain2_sharp_sandwich :
    howardThreshold < r KPRoot ∧
    r KPRoot < psiS svoOmega 0 ∧
    psiS svoOmega 0 ≤ BOCutSeries.gain 2 ∧
    BOCutSeries.gain 2 ≤ psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0 ∧
    psi0 (psi1 (ω ^ (Ω₂ ^ ω)) Ω₁) 0 < psi0 (psi1 (band2 1) Ω₁) 0 ∧
    psi0 (psi1 (band2 1) Ω₁) 0 < psi0 (psi1 (band2 (band2 1)) Ω₁) 0 ∧
    psi0 (psi1 (band2 (band2 1)) Ω₁) 0 < psi0 Ω₂ 0 ∧
    psi0 Ω₂ 0 < ω₁ ∧
    svoOmega ≤ psi1 (Ω₂ ^ ω) Ω₁ ∧
    psi1 (Ω₂ ^ ω) Ω₁ < psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ ∧
    psi1 (ω ^ (Ω₂ ^ ω)) Ω₁ = psi1Pure (ω ^ (Ω₂ ^ ω)) Ω₁ := by
  have hsvo := gain2_svo_landmark_chain
  have hr_lt : r KPRoot < psiS svoOmega 0 :=
    hsvo.2.1.trans_lt (hsvo.2.2.1.trans (hsvo.2.2.2.2.1 2))
  exact ⟨hsvo.1, hr_lt, hsvo.2.2.2.2.2,
    gain2_le_psi0_sharp,
    psi0_sharp_lt_bho_omega1,
    psi0_bho_omega1_lt_old_upper,
    psi0_explicit_lt_psi0_omega2,
    psi0_omega2_lt_omega_one,
    svoOmega_le_psi1_omega2_pow_omega,
    psi1_omega2_pow_omega_lt_opow,
    psi1_sharp_eq_psi1Pure⟩

#print axioms boundC'_mu
#print axioms boundC'_bark
#print axioms boundC'_queryB
#print axioms boundC'_nu_step
#print axioms boundC'_nu_iter
#print axioms boundD_inner_sharp
#print axioms run_inner_le_psi0_sharp
#print axioms gain2_le_psi0_sharp
#print axioms psi0_sharp_lt_bho_omega1
#print axioms psi0_bho_omega1_lt_old_upper
#print axioms gain2_lt_psi0_bho_omega1
#print axioms psi1_eq_psi1Pure
#print axioms psi1_sharp_eq_psi1Pure
#print axioms sec_fix_of_reflect1
#print axioms sec_band_one_lt_psi1_omega2_pow_omega
#print axioms svoOmega_le_psi1_omega2_pow_omega
#print axioms svoOmega_lt_psi1_sharp
#print axioms gain2_sharp_sandwich

end LogicUnity.CrossRepo.Gain2SharpUpper
