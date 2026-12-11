import LogicUnity.Lanes.AstraA6.SignedNestedGadget
import LogicUnity.Lanes.OpusA.ReachGadget

/-!
# Necessary nested-gadget normalization from the original presentation

The hypotheses are `OriginalProblems.Patterns.presents allowed true R` and
`allowed 1`. No `WilkenReachLaws` assumption is used. The existing reflection
closure theorem forces every partner bound and the normalized top reach.
It also determines the terminal rows at canonical endpoints, high nodes and
finite tops, and bounds the reach of each canonical power partner.

The existence of a canonical positive realization is not asserted here.
-/

namespace LogicUnity.Lanes.AstraA6

open Ordinal Order OriginalProblems.Patterns LogicUnity.TrackA LogicUnity.TrackA.Raw

noncomputable section

private abbrev O := Ordinal.{0}

variable {allowed : ℕ → Prop} {R : Rows}

private theorem presented_row_one_refl (hR : presents allowed true R) (h1 : allowed 1)
    (a : O) : R 1 a a := by
  rw [hR.2 1 one_pos h1]
  exact ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

private theorem presented_row_one_le (hR : presents allowed true R) (h1 : allowed 1)
    {a c : O} (hr : R 1 a c) : a ≤ c :=
  ((hR.2 1 one_pos h1 a c).mp hr).1

private theorem presented_terminal_iff (hR : presents allowed true R) (h1 : allowed 1)
    {a : O} (hn : ∀ c, a < c → ¬ R 1 a c) (c : O) : R 1 a c ↔ c = a := by
  constructor
  · intro hr
    have hac := presented_row_one_le hR h1 hr
    apply le_antisymm _ hac
    by_contra! hca
    exact hn c hca hr
  · rintro rfl
    exact presented_row_one_refl hR h1 _

private theorem presented_endpoint_le_top {a b : O} (hab : a ≤ b) (m x : ℕ) :
    b+a ≤ nestedTop a b m x := by
  cases m with
  | zero =>
    simp only [nestedTop, mul_add, mul_one, ← add_assoc]
    exact le_self_add
  | succ m =>
    apply le_trans _ le_self_add
    calc b+a ≤ b+b := add_le_add_right hab _
         _ = b*(1+1) := by rw [mul_add_one, mul_one]
         _ ≤ b * ((m+2 : ℕ) : O) :=
           mul_le_mul_right (by exact_mod_cast (show 2 ≤ m+2 by omega)) _

private theorem presented_gamma_epsilon {a : O} (hg : veblen a 0 = a) : ω ^ a = a := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  rw [← veblen_zero_apply]
  simpa only [hg] using veblen_veblen_of_lt hp (0 : O)

private theorem presented_gamma_gt_one {a : O} (hg : veblen a 0 = a) : 1 < a := by
  obtain ⟨j, hj⟩ := mem_range_gamma.2 hg
  exact hj ▸ one_lt_omega0.trans (omega0_lt_gamma j)

/-- Every nested positive diagram forces a gamma base in the original
additive presentation, without either Wilken reach characterization. -/
theorem presented_nested_gamma (hR : presents allowed true R) (h1 : allowed 1)
    {d m x : ℕ} {a : O} {b : Fin (d+1) → O}
    (g : NestedGadgetAt (R 1) d m x a b) : veblen a 0 = a := by
  let i := Fin.last d
  have ht : R 1 a (b i+a) := LogicUnity.Lanes.OpusA.row1_mono hR h1 g.top
    le_add_self (presented_endpoint_le_top (g.above i).le m x)
  exact (LogicUnity.Lanes.OpusA.gamma_zero_le_of_gadget hR h1
    g.positive (g.above i) ht (g.partner i)).1

/-- Reflection closure below an epsilon offset gives the multiplicative
partner bound for every smaller ordinal. -/
theorem presented_partner_mul_bound (hR : presents allowed true R) (h1 : allowed 1)
    {a b z : O} (ha : 0 < a) (he : ω ^ a = a) (hab : a ≤ b)
    (hr : R 1 b (b+a)) (hz : z < b) : z*a ≤ b := by
  have hc := LogicUnity.Lanes.OpusA.reach_closure hR h1 a b hr hab
  have hb := LogicUnity.Lanes.OpusA.closure_le ha.ne' hc hz
  simpa only [LogicUnity.Lanes.OpusA.B, he] using hb

/-- All canonical power bounds follow from the original presentation. -/
theorem presented_nested_partner_bounds (hR : presents allowed true R) (h1 : allowed 1)
    {d m x : ℕ} {a : O} {b : Fin (d+1) → O}
    (g : NestedGadgetAt (R 1) d m x a b) :
    ∀ i : Fin (d+1), nestedPower a i ≤ b i := by
  have he := presented_gamma_epsilon (presented_nested_gamma hR h1 g)
  intro i
  induction i using Fin.induction with
  | zero =>
    have hb := presented_partner_mul_bound hR h1 g.positive he (g.above 0).le
      (g.partner 0) (g.above 0)
    simpa only [nestedPower, Fin.val_zero, Nat.zero_add, opow_natCast, pow_two] using hb
  | succ i ih =>
    have hij : b i.castSucc < b i.succ :=
      lt_of_le_of_lt le_self_add (g.separated _ _ (Fin.castSucc_lt_succ (i := i)))
    have hb := presented_partner_mul_bound hR h1 g.positive he (g.above i.succ).le
      (g.partner i.succ) hij
    have hp : nestedPower a (i.val+1) = nestedPower a i.val * a := by
      unfold nestedPower
      rw [show i.val+1+2 = (i.val+2)+1 by omega, Nat.cast_add, Nat.cast_one, opow_add_one]
    simpa only [Fin.val_succ, Fin.val_castSucc, hp] using (mul_le_mul_left ih a).trans hb

/-- Every original-presentation realization reaches the canonical normalized
top. This is the necessary half of A-R58 with its reach-law premise removed. -/
theorem presented_nested_reach_power_top (hR : presents allowed true R) (h1 : allowed 1)
    {d m x : ℕ} {a : O} {b : Fin (d+1) → O}
    (g : NestedGadgetAt (R 1) d m x a b) :
    R 1 a (nestedTop a (nestedPower a d) m x) := by
  have hb := presented_nested_partner_bounds hR h1 g (Fin.last d)
  have htop : nestedTop a (nestedPower a d) m x ≤ nestedTop a (b (Fin.last d)) m x := by
    cases m with
    | zero => exact add_le_add hb le_rfl
    | succ m => exact add_le_add (mul_le_mul_left hb _) le_rfl
  have ha : a ≤ nestedPower a d := by
    simpa only [nestedPower, opow_one] using opow_le_opow_right g.positive
      (show (1 : O) ≤ ((d+2 : ℕ) : O) by exact_mod_cast (show 1 ≤ d+2 by omega))
  exact LogicUnity.Lanes.OpusA.row1_mono hR h1 g.top
    (le_add_self.trans (presented_endpoint_le_top ha m x)) htop

/-- Original-presentation necessary normal form, including every coordinate. -/
theorem presented_nested_normalization (hR : presents allowed true R) (h1 : allowed 1)
    {d m x : ℕ} {a : O} {b : Fin (d+1) → O}
    (g : NestedGadgetAt (R 1) d m x a b) :
    veblen a 0 = a ∧ (∀ i : Fin (d+1), nestedPower a i ≤ b i) ∧
      R 1 a (nestedTop a (nestedPower a d) m x) :=
  ⟨presented_nested_gamma hR h1 g, presented_nested_partner_bounds hR h1 g,
    presented_nested_reach_power_top hR h1 g⟩

private theorem presented_base_succ_lt_power {a : O} (hg : veblen a 0 = a) (i : ℕ) :
    a+1 < nestedPower a i := by
  have h1 := presented_gamma_gt_one hg
  have H := opow_mul_add_lt_opow (b := a) (u := (1 : O)) (v := (1 : O))
    (w := (1 : O)) (x := ((i+2 : ℕ) : O)) h1 (by simpa only [opow_one] using h1)
    (by exact_mod_cast (show 1 < i+2 by omega))
  simpa only [opow_one, mul_one, nestedPower] using H

/-- The original presentation forbids a canonical partner from reaching past
its endpoint, independently of the unresolved endpoint-attainment theorem. -/
theorem presented_nested_partner_ceiling (hR : presents allowed true R) (h1 : allowed 1)
    {a c : O} (hg : veblen a 0 = a) (i : ℕ) (hr : R 1 (nestedPower a i) c) :
    nestedPower a i ≤ c ∧ c ≤ nestedPower a i+a := by
  refine ⟨presented_row_one_le hR h1 hr, ?_⟩
  by_contra! hc
  have he := presented_gamma_epsilon hg
  have hs : R 1 (nestedPower a i) (nestedPower a i + (a+1)) :=
    LogicUnity.Lanes.OpusA.row1_mono hR h1 hr le_self_add
      (by simpa only [← add_assoc] using add_one_le_of_lt hc)
  have hu : a ^ ((i+1 : ℕ) : O) < nestedPower a i := by
    apply (opow_lt_opow_iff_right (presented_gamma_gt_one hg)).2
    exact_mod_cast (show i+1 < i+2 by omega)
  have H := LogicUnity.Lanes.OpusA.reach_closure hR h1 (a+1) (nestedPower a i) hs
    (presented_base_succ_lt_power hg i).le a (lt_add_one a)
    (a ^ ((i+1 : ℕ) : O)) hu
  have hp : a ^ ((i+1 : ℕ) : O) * a = nestedPower a i := by
    rw [nestedPower, show i+2 = (i+1)+1 by omega]
    simp only [Nat.cast_add, Nat.cast_one, opow_add_one]
  have hB : LogicUnity.Lanes.OpusA.B a = a := by simp only [LogicUnity.Lanes.OpusA.B, he]
  rw [hB, hp] at H
  exact lt_irrefl _ H

/-- Every proper sum here has only its reflexive outgoing row-one edge. -/
theorem presented_sum_row_iff (hR : presents allowed true R) (h1 : allowed 1)
    {a b : O} (ha : 0 < a) (hab : a ≤ b) (c : O) : R 1 (b+a) c ↔ c = b+a := by
  apply presented_terminal_iff hR h1
  intro c hc hr
  exact proper_sum_not_principal ha hab
    (LogicUnity.Lanes.OpusA.principal_of_reach hR h1 hr hc)

/-- Successor exponents give terminal rows directly by multiplicative closure. -/
theorem presented_successor_exponent_row_iff (hR : presents allowed true R)
    (h1 : allowed 1) (z c : O) : R 1 (ω ^ (z+1)) c ↔ c = ω ^ (z+1) := by
  apply presented_terminal_iff hR h1
  intro c hc hr
  have hp : ω ^ z < ω ^ (z+1) := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one z)
  have H := LogicUnity.Lanes.OpusA.mul_omega0_lt_of_reach hR h1 hr hc hp
  rw [← opow_add_one] at H
  exact lt_irrefl _ H

/-- Canonical endpoints are terminal in the actual presented relation. -/
theorem presented_nested_endpoint_row_iff (hR : presents allowed true R) (h1 : allowed 1)
    {a : O} (hg : veblen a 0 = a) (i : ℕ) (c : O) :
    R 1 (nestedPower a i+a) c ↔ c = nestedPower a i+a := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  have hab : a ≤ nestedPower a i := (lt_add_one a).le.trans (presented_base_succ_lt_power hg i).le
  exact presented_sum_row_iff hR h1 hp hab c

/-- Canonical positive high nodes have only their reflexive outgoing edge. -/
theorem presented_nested_high_row_iff (hR : presents allowed true R) (h1 : allowed 1)
    {a : O} (hg : veblen a 0 = a) (i j : ℕ) (c : O) :
    R 1 (nestedPower a i * ω ^ ((j+1 : ℕ) : O)) c ↔
      c = nestedPower a i * ω ^ ((j+1 : ℕ) : O) := by
  have he := presented_gamma_epsilon hg
  have hp : nestedPower a i = ω ^ (a * ((i+2 : ℕ) : O)) := by
    calc nestedPower a i = (ω ^ a) ^ ((i+2 : ℕ) : O) := by simp only [nestedPower, he]
         _ = ω ^ (a * ((i+2 : ℕ) : O)) := (opow_mul ..).symm
  have ht : nestedPower a i * ω ^ ((j+1 : ℕ) : O) =
      ω ^ ((a * ((i+2 : ℕ) : O) + (j : O))+1) := by
    rw [hp, ← opow_add]
    simp only [Nat.cast_add, Nat.cast_one, add_assoc]
  rw [ht]
  exact presented_successor_exponent_row_iff hR h1 _ c

/-- Every finite normalized nested top is terminal in the actual presentation. -/
theorem presented_nested_top_row_iff (hR : presents allowed true R) (h1 : allowed 1)
    {a : O} (hg : veblen a 0 = a) (i m x : ℕ) (c : O) :
    R 1 (nestedTop a (nestedPower a i) m x) c ↔ c = nestedTop a (nestedPower a i) m x := by
  apply presented_terminal_iff hR h1
  intro c hc hr
  exact nested_top_not_principal hg i m x
    (LogicUnity.Lanes.OpusA.principal_of_reach hR h1 hr hc)

end
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.presented_nested_normalization
#print axioms LogicUnity.Lanes.AstraA6.presented_nested_partner_ceiling
#print axioms LogicUnity.Lanes.AstraA6.presented_nested_endpoint_row_iff
#print axioms LogicUnity.Lanes.AstraA6.presented_nested_high_row_iff
#print axioms LogicUnity.Lanes.AstraA6.presented_nested_top_row_iff
