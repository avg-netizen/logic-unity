import LogicUnity.Lanes.AstraA6.NestedGadgetReflection

/-!
# Signed canonical nested gadgets

Under the existing `WilkenReachLaws`, the canonical power partners have exact
reach endpoints. Their endpoint sums, normalized tops and positive high nodes
have no strict outgoing reach. Thus the positive normal form of A-R58 also
realizes the negative ascending edges required in A-R48. The laws remain
explicit hypotheses; this file does not assert them for the original
presentation or assume that the abstract relation contains only ordered pairs.
-/

namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw

noncomputable section

private abbrev O := Ordinal.{0}

variable {R : O → O → Prop}

/-- Nontrivial reach above one forces an additively principal source. -/
theorem principal_of_strict_reach (h : WilkenReachLaws R) {a c : O}
    (ha : 1 < a) (hc : a < c) (hr : R a c) : IsPrincipal (· + ·) a := by
  have hstep : R a (a+1) := h.interval hr le_self_add (add_one_le_of_lt hc)
  obtain ⟨k, _, hk⟩ := (h.short zero_lt_one ha).1 hstep
  rw [hk]
  exact isPrincipal_add_omega0_opow _

/-- A proper sum whose summands are smaller than the sum is not principal. -/
theorem proper_sum_not_principal {a b : O} (ha : 0 < a) (hab : a ≤ b) :
    ¬ IsPrincipal (· + ·) (b+a) := by
  intro hp
  have hbs : b < b+a := lt_add_of_pos_right b ha
  have has : a < b+a := hab.trans_lt hbs
  exact (lt_irrefl (b+a)) (hp hbs has)

/-- A proper sum whose summands are smaller than the sum has no strict reach. -/
theorem sum_has_no_strict_reach (h : WilkenReachLaws R) {a b c : O}
    (hb : 1 < b) (ha : 0 < a) (hab : a ≤ b) (hc : b+a < c) :
    ¬ R (b+a) c := by
  intro hr
  exact proper_sum_not_principal ha hab
    (principal_of_strict_reach h (hb.trans (lt_add_of_pos_right b ha)) hc hr)

/-- A power of omega with successor exponent has no strict outgoing reach. -/
theorem successor_exponent_has_no_strict_reach (h : WilkenReachLaws R)
    (z : O) {c : O} (hc : ω ^ (z+1) < c) : ¬ R (ω ^ (z+1)) c := by
  intro hr
  have hz : 0 < z+1 := zero_le.trans_lt (lt_add_one z)
  have hp : 1 < ω ^ (z+1) := one_lt_opow.2 ⟨one_lt_omega0, hz.ne'⟩
  have hs : R (ω ^ (z+1)) (ω ^ (z+1)+1) :=
    h.interval hr le_self_add (add_one_le_of_lt hc)
  obtain ⟨k, hk, he⟩ := (h.short zero_lt_one hp).1 hs
  have he' : z+1 = ω*k :=
    (opow_right_inj one_lt_omega0).1 (by simpa only [opow_one] using he)
  have hl := isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 hk)
  rw [← he'] at hl
  exact not_isSuccLimit_succ z (by simpa only [succ_eq_add_one] using hl)

private theorem epsilon_of_gamma_base {a : O} (hg : veblen a 0 = a) : ω ^ a = a := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  rw [← veblen_zero_apply]
  simpa only [hg] using veblen_veblen_of_lt hp (0 : O)

private theorem gamma_base_gt_one {a : O} (hg : veblen a 0 = a) : 1 < a := by
  obtain ⟨j, hj⟩ := mem_range_gamma.2 hg
  exact hj ▸ one_lt_omega0.trans (omega0_lt_gamma j)

private theorem gamma_base_gt_omega {a : O} (hg : veblen a 0 = a) : ω < a := by
  obtain ⟨j, hj⟩ := mem_range_gamma.2 hg
  exact hj ▸ omega0_lt_gamma j

private theorem nestedPower_omega_form {a : O} (hg : veblen a 0 = a) (i : ℕ) :
    nestedPower a i = ω ^ (a * ((i+2 : ℕ) : O)) := by
  have he := epsilon_of_gamma_base hg
  calc nestedPower a i = (ω ^ a) ^ ((i+2 : ℕ) : O) := by simp only [nestedPower, he]
       _ = ω ^ (a * ((i+2 : ℕ) : O)) := (opow_mul ..).symm

private theorem base_succ_lt_nestedPower {a : O} (hg : veblen a 0 = a) (i : ℕ) :
    a+1 < nestedPower a i := by
  have h1 := gamma_base_gt_one hg
  have H := opow_mul_add_lt_opow (b := a) (u := (1 : O)) (v := (1 : O))
    (w := (1 : O)) (x := ((i+2 : ℕ) : O)) h1 (by simpa only [opow_one] using h1)
    (by exact_mod_cast (show 1 < i+2 by omega))
  simpa only [opow_one, mul_one, nestedPower] using H

/-- Every canonical partner stops exactly at its own endpoint. -/
theorem nested_partner_no_reach_above (h : WilkenReachLaws R) {a c : O}
    (hg : veblen a 0 = a) (i : ℕ) (hc : nestedPower a i + a < c) :
    ¬ R (nestedPower a i) c := by
  intro hr
  have hp : 0 < a := veblen_pos.trans_eq hg
  have he := epsilon_of_gamma_base hg
  have hd : 0 < a+1 := zero_le.trans_lt (lt_add_one a)
  have hs : R (nestedPower a i) (nestedPower a i + (a+1)) :=
    h.interval hr le_self_add (by simpa only [← add_assoc] using add_one_le_of_lt hc)
  obtain ⟨k, hk, hf⟩ := (h.short hd (base_succ_lt_nestedPower hg i)).1 hs
  have lower : a*ω ≤ ω ^ (a+1)*k := by
    simpa only [opow_add_one, he] using
      (le_mul_left (ω ^ (a+1)) (pos_iff_ne_zero.2 hk))
  have upper : nestedPower a i < ω ^ (a*ω) := by
    rw [nestedPower_omega_form hg i]
    exact (opow_lt_opow_iff_right one_lt_omega0).2
      ((mul_lt_mul_iff_right₀ hp).2 (natCast_lt_omega0 (i+2)))
  have H := opow_le_opow_right omega0_pos lower
  rw [← hf] at H
  exact upper.not_ge H

/-- Exact reach interval of a canonical partner, including its endpoint. -/
theorem nested_partner_reach_iff (h : WilkenReachLaws R) {a c : O}
    (hg : veblen a 0 = a) (i : ℕ) (hc : nestedPower a i ≤ c) :
    R (nestedPower a i) c ↔ c ≤ nestedPower a i + a := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  have hab : a < nestedPower a i := (lt_add_one a).trans (base_succ_lt_nestedPower hg i)
  have hr : R (nestedPower a i) (nestedPower a i+a) := by
    apply (h.short hp hab).2
    refine ⟨((i+2 : ℕ) : O), ?_, ?_⟩
    · exact_mod_cast (show i+2 ≠ 0 by omega)
    · rw [epsilon_of_gamma_base hg]
      exact nestedPower_omega_form hg i
  constructor
  · intro H
    by_contra! ht
    exact nested_partner_no_reach_above h hg i ht H
  · intro H
    exact h.interval hr hc H

/-- Every canonical endpoint is terminal for strict reach. -/
theorem nested_endpoint_no_strict_reach (h : WilkenReachLaws R) {a c : O}
    (hg : veblen a 0 = a) (i : ℕ) (hc : nestedPower a i+a < c) :
    ¬ R (nestedPower a i+a) c := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  have hab : a < nestedPower a i := (lt_add_one a).trans (base_succ_lt_nestedPower hg i)
  exact sum_has_no_strict_reach h ((gamma_base_gt_one hg).trans hab) hp hab.le hc

/-- The positive high nodes used by finite-CNF mixed tops are also terminal. -/
theorem nested_high_no_strict_reach (h : WilkenReachLaws R) {a c : O}
    (hg : veblen a 0 = a) (i j : ℕ)
    (hc : nestedPower a i * ω ^ ((j+1 : ℕ) : O) < c) :
    ¬ R (nestedPower a i * ω ^ ((j+1 : ℕ) : O)) c := by
  have he : nestedPower a i * ω ^ ((j+1 : ℕ) : O) =
      ω ^ ((a * ((i+2 : ℕ) : O) + (j : O))+1) := by
    rw [nestedPower_omega_form hg i, ← opow_add]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  rw [he] at hc ⊢
  exact successor_exponent_has_no_strict_reach h _ hc

private theorem finite_multiple_lt_nestedPower {a : O} (hg : veblen a 0 = a)
    (i n : ℕ) : a * (n : O) < nestedPower a i := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  have hs : a * (n : O) < a*a :=
    (mul_lt_mul_iff_right₀ hp).2 ((natCast_lt_omega0 n).trans (gamma_base_gt_omega hg))
  apply hs.trans_le
  have he : a*a = a ^ ((2 : ℕ) : O) := by simp only [opow_natCast, pow_two]
  rw [he, nestedPower]
  exact opow_le_opow_right hp (by exact_mod_cast (show 2 ≤ i+2 by omega))

/-- Every normalized finite nested top is a proper, nonprincipal sum. -/
theorem nested_top_not_principal {a : O} (hg : veblen a 0 = a) (i m x : ℕ) :
    ¬ IsPrincipal (· + ·) (nestedTop a (nestedPower a i) m x) := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  have hab : a < nestedPower a i := (lt_add_one a).trans (base_succ_lt_nestedPower hg i)
  have hb : 1 < nestedPower a i := (gamma_base_gt_one hg).trans hab
  have hbp : 0 < nestedPower a i := zero_lt_one.trans hb
  cases m with
  | zero =>
    have ht : 0 < a * (1+(x : O)) := mul_pos hp (zero_lt_one.trans_le le_self_add)
    have htb : a * (1+(x : O)) ≤ nestedPower a i := by
      simpa only [Nat.cast_add, Nat.cast_one] using (finite_multiple_lt_nestedPower hg i (1+x)).le
    exact proper_sum_not_principal ht htb
  | succ m =>
    have hmul : nestedPower a i ≤ nestedPower a i * ((m+2 : ℕ) : O) :=
      le_mul_left _ (by exact_mod_cast (show 0 < m+2 by omega))
    cases x with
    | zero =>
      have hmul' : nestedPower a i ≤ nestedPower a i * ((m+1 : ℕ) : O) :=
        le_mul_left _ (by exact_mod_cast Nat.succ_pos m)
      have he : nestedTop a (nestedPower a i) (m+1) 0 =
          nestedPower a i * ((m+1 : ℕ) : O) + nestedPower a i := by
        simp only [nestedTop, Nat.cast_zero, mul_zero, add_zero]
        rw [show m+2 = (m+1)+1 by omega, Nat.cast_add, Nat.cast_one, mul_add_one]
      rw [he]
      exact proper_sum_not_principal hbp hmul'
    | succ x =>
      have ht : 0 < a * ((x+1 : ℕ) : O) :=
        mul_pos hp (by exact_mod_cast Nat.succ_pos x)
      have htb : a * ((x+1 : ℕ) : O) ≤ nestedPower a i * ((m+2 : ℕ) : O) :=
        (finite_multiple_lt_nestedPower hg i (x+1)).le.trans hmul
      exact proper_sum_not_principal ht htb

/-- Every normalized finite nested top has no strict outgoing reach. -/
theorem nested_top_no_strict_reach (h : WilkenReachLaws R) {a c : O}
    (hg : veblen a 0 = a) (i m x : ℕ)
    (hc : nestedTop a (nestedPower a i) m x < c) :
    ¬ R (nestedTop a (nestedPower a i) m x) c := by
  intro hr
  have hab : a < nestedPower a i := (lt_add_one a).trans (base_succ_lt_nestedPower hg i)
  have hb : 1 < nestedPower a i := (gamma_base_gt_one hg).trans hab
  have htop : nestedPower a i ≤ nestedTop a (nestedPower a i) m x := by
    cases m with
    | zero => exact le_self_add
    | succ m =>
      exact (le_mul_left _ (by exact_mod_cast (show 0 < m+2 by omega))).trans le_self_add
  exact nested_top_not_principal hg i m x
    (principal_of_strict_reach h (hb.trans_le htop) hc hr)

/-- The original positive diagram, together with all partner ceilings and
terminal endpoints and top. These are its negative ascending edges. -/
structure SignedNestedGadgetAt (R : O → O → Prop) (d m x : ℕ) (a : O)
    (b : Fin (d+1) → O) : Prop extends NestedGadgetAt R d m x a b where
  partner_ceiling : ∀ i c, b i+a < c → ¬ R (b i) c
  endpoint_terminal : ∀ i c, b i+a < c → ¬ R (b i+a) c
  top_terminal : ∀ c, nestedTop a (b (Fin.last d)) m x < c →
    ¬ R (nestedTop a (b (Fin.last d)) m x) c

/-- The power tuple realizes all ascending signed constraints under the same
single normalized reach used by A-R58. -/
theorem nested_power_signed_realization (h : WilkenReachLaws R) {d m x : ℕ} {a : O}
    (hg : veblen a 0 = a) (hr : R a (nestedTop a (nestedPower a d) m x)) :
    SignedNestedGadgetAt R d m x a (fun i => nestedPower a i) :=
  ⟨nested_power_realization h hg hr,
    fun i _ hc => nested_partner_no_reach_above h hg i hc,
    fun i _ hc => nested_endpoint_no_strict_reach h hg i hc,
    fun _ hc => nested_top_no_strict_reach h hg d m x hc⟩

/-- Every positive realization has the canonical ascending signed realization
at the same base, with each partner coordinate no larger. -/
theorem nested_signed_minimizer (h : WilkenReachLaws R) {d m x : ℕ} {a : O}
    {b : Fin (d+1) → O} (g : NestedGadgetAt R d m x a b) :
    SignedNestedGadgetAt R d m x a (fun i => nestedPower a i) ∧
      ∀ i : Fin (d+1), nestedPower a i ≤ b i :=
  ⟨nested_power_signed_realization h (nested_base_gamma h g) (nested_reach_power_top h g),
    nested_partner_bounds h g⟩

/-- Requiring the negative edges adds no new base condition to the positive
normal form: the canonical partners satisfy them all. -/
theorem signed_nested_realization_iff (h : WilkenReachLaws R) {d m x : ℕ} {a : O} :
    (∃ b, SignedNestedGadgetAt R d m x a b) ↔
      veblen a 0 = a ∧ R a (nestedTop a (nestedPower a d) m x) := by
  constructor
  · rintro ⟨b, hb⟩
    exact (nested_realization_iff h).1 ⟨b, hb.toNestedGadgetAt⟩
  · rintro ⟨hg, hr⟩
    exact ⟨_, nested_power_signed_realization h hg hr⟩

end
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.signed_nested_realization_iff
#print axioms LogicUnity.Lanes.AstraA6.nested_partner_reach_iff
#print axioms LogicUnity.Lanes.AstraA6.nested_high_no_strict_reach
#print axioms LogicUnity.Lanes.AstraA6.nested_top_no_strict_reach
