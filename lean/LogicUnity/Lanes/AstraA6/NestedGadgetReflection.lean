import LogicUnity.Lanes.AstraA6.SingleArcReflection
import LogicUnity.TrackA.GadgetAllLevels

/-! A-R48, Theorem 48.1. The depth is `d+1`, the leading coefficient is
`m+1`, and `x` counts additional bottom nodes. Partner indices start at zero.
The reach laws give the coordinate bounds independently of the collapse. -/

namespace LogicUnity.Lanes.AstraA6

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw

noncomputable section

private abbrev O := Ordinal.{0}

/-- The corrected top includes the final endpoint when the leading coefficient is one. -/
def nestedTop (a b : O) (m x : ℕ) : O :=
  match m with
  | 0 => b + a * (1 + x)
  | n+1 => b * ((n+2 : ℕ) : O) + a * x

/-- The partner at node `i` in the power tuple. -/
def nestedPower (a : O) (i : ℕ) : O := a ^ ((i+2 : ℕ) : O)

private theorem endpoint_le_top {a b : O} (hab : a ≤ b) (m x : ℕ) :
    b+a ≤ nestedTop a b m x := by
  cases m with
  | zero =>
    simp only [nestedTop, mul_add, mul_one, ← add_assoc]
    exact le_self_add
  | succ m =>
    apply le_trans _ le_self_add
    calc b+a ≤ b+b := add_le_add_right hab _
         _ = b*(1+1) := by rw [mul_add_one, mul_one]
         _ ≤ b * ((m+2 : ℕ) : O) := mul_le_mul_right (by exact_mod_cast (show 2 ≤ m+2 by omega)) _

private theorem nestedTop_mono {a a' b b' : O} (ha : a ≤ a') (hb : b ≤ b') (m x : ℕ) :
    nestedTop a b m x ≤ nestedTop a' b' m x := by
  cases m with
  | zero => exact add_le_add hb (mul_le_mul_left ha _)
  | succ n => exact add_le_add (mul_le_mul_left hb _) (mul_le_mul_left ha _)

/-- Ordered partners, their endpoints, and the positive reach relations of the finite diagram. -/
structure NestedGadgetAt (R : O → O → Prop) (d m x : ℕ) (a : O)
    (b : Fin (d+1) → O) : Prop where
  positive : 0 < a
  above : ∀ i, a < b i
  separated : ∀ i j, i < j → b i + a < b j
  partner : ∀ i, R (b i) (b i + a)
  top : R a (nestedTop a (b (Fin.last d)) m x)

variable {R : O → O → Prop} {d m x : ℕ} {a : O} {b : Fin (d+1) → O}

private theorem nested_partner_mono (g : NestedGadgetAt R d m x a b) : StrictMono b :=
  fun i j hij => lt_of_le_of_lt le_self_add (g.separated i j hij)

/-- Every nested gadget already forces a diagonal Veblen fixed point at its base. -/
theorem nested_base_gamma (h : WilkenReachLaws R) (g : NestedGadgetAt R d m x a b) :
    veblen a 0 = a := by
  let i := Fin.last d
  exact (gamma_gadget_iff h g.positive).1 ⟨b i, g.above i, h.interval g.top le_add_self
    (endpoint_le_top (g.above i).le m x), g.partner i⟩

private theorem epsilon_of_gamma {z : O} (hz : veblen z 0 = z) : ω ^ z = z := by
  have hp : 0 < z := veblen_pos.trans_eq hz
  rw [← veblen_zero_apply]
  simpa only [hz] using veblen_veblen_of_lt hp (0 : O)

/-- Theorem 3.5 forces the `i`-th partner to be at least the `(i+2)`-th power. -/
theorem nested_partner_bounds (h : WilkenReachLaws R) (g : NestedGadgetAt R d m x a b) :
    ∀ i : Fin (d+1), nestedPower a i ≤ b i := by
  have eps := epsilon_of_gamma (nested_base_gamma h g)
  have factors (i : Fin (d+1)) : ∃ t, b i = ω ^ (a*t) := by
    obtain ⟨t, _, ht⟩ := (h.short g.positive (g.above i)).1 (g.partner i)
    exact ⟨t, by simpa only [eps] using ht⟩
  choose t ht using factors
  have mono : StrictMono t := by
    intro i j hij
    have hb := nested_partner_mono g hij
    rw [ht i, ht j, opow_lt_opow_iff_right one_lt_omega0, mul_lt_mul_iff_right₀ g.positive] at hb
    exact hb
  have lower (i : Fin (d+1)) : ((i.val+2 : ℕ) : O) ≤ t i := by
    induction i using Fin.induction with
    | zero =>
      have one : (1 : O) < t 0 := by
        by_contra! small
        have H : ω ^ (a*t 0) ≤ a := by
          simpa only [mul_one, eps] using
            opow_le_opow_right omega0_pos (mul_le_mul_right small a)
        exact (g.above 0).not_ge ((ht 0).le.trans H)
      simpa only [Fin.val_zero, Nat.zero_add, Nat.cast_ofNat, one_add_one_eq_two] using add_one_le_of_lt one
    | succ i ih =>
      have step := add_one_le_of_lt (mono (Fin.castSucc_lt_succ (i := i)))
      simpa only [Fin.val_succ, Fin.val_castSucc, Nat.succ_add, Nat.cast_succ] using (add_le_add_left ih 1).trans step
  intro i
  rw [nestedPower, ← eps, ← opow_mul, ht i]
  apply opow_le_opow_right omega0_pos
  exact mul_le_mul_right (lower i) a

/-- Restrict the final edge of any realization to the corrected top of its power tuple. -/
theorem nested_reach_power_top (h : WilkenReachLaws R) (g : NestedGadgetAt R d m x a b) :
    R a (nestedTop a (nestedPower a d) m x) := by
  have ap : a ≤ nestedPower a d := by
    simpa only [nestedPower, opow_one] using opow_le_opow_right g.positive
      (show (1 : O) ≤ ((d+2 : ℕ) : O) by exact_mod_cast (show 1 ≤ d+2 by omega))
  exact h.interval g.top (le_add_self.trans (endpoint_le_top ap m x))
    (nestedTop_mono le_rfl (nested_partner_bounds h g (Fin.last d)) m x)

private theorem base_lt_nestedPower {z : O} (h1 : 1 < z) (i : ℕ) : z < nestedPower z i := by
  simpa only [nestedPower, opow_one] using (opow_lt_opow_iff_right h1).2
    (show (1 : O) < ((i+2 : ℕ) : O) by exact_mod_cast (show 1 < i+2 by omega))

/-- At a gamma base the single normalized reach suffices to realize every positive
edge and strict separation in the finite diagram with the canonical partners. -/
theorem nested_power_realization (h : WilkenReachLaws R) (hg : veblen a 0 = a)
    (hr : R a (nestedTop a (nestedPower a d) m x)) :
    NestedGadgetAt R d m x a (fun i => nestedPower a i) := by
  have eps := epsilon_of_gamma hg
  obtain ⟨z,hz⟩ := mem_range_gamma.2 hg
  have h1 : 1 < a := hz ▸ one_lt_omega0.trans (omega0_lt_gamma z)
  have hp := zero_lt_one.trans h1
  refine ⟨hp, fun i => base_lt_nestedPower h1 i, ?_, ?_, hr⟩
  · intro i j hij
    have H := opow_mul_add_lt_opow h1 (base_lt_nestedPower h1 i)
      (show ((i.val+2 : ℕ) : O) < ((j.val+2 : ℕ) : O) by exact_mod_cast Nat.add_lt_add_right hij 2)
    simpa only [nestedPower, mul_one] using H
  · intro i
    apply (h.short hp (base_lt_nestedPower h1 i)).2
    exact ⟨((i.val+2 : ℕ) : O), by exact_mod_cast (show i.val+2 ≠ 0 by omega),
      by rw [eps, opow_mul, eps, nestedPower]⟩

/-- The positive diagram reduces exactly to a gamma base reaching its normalized top. -/
theorem nested_realization_iff (h : WilkenReachLaws R) :
    (∃ b, NestedGadgetAt R d m x a b) ↔
      veblen a 0 = a ∧ R a (nestedTop a (nestedPower a d) m x) := by
  constructor
  · rintro ⟨b,g⟩
    exact ⟨nested_base_gamma h g, nested_reach_power_top h g⟩
  · rintro ⟨hg,hr⟩
    exact ⟨_,nested_power_realization h hg hr⟩

end
end LogicUnity.Lanes.AstraA6
