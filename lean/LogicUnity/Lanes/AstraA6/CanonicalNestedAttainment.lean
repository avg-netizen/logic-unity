import LogicUnity.Lanes.AstraA6.CanonicalNestedEdges
import LogicUnity.Lanes.OpusA3.ProtectedBlock

/-! In the original additive two-row presentation, the one normalized base
edge suffices for all canonical partner reaches. No global characterization
of short or long reach is assumed. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal Order OriginalProblems.Patterns

private abbrev O := Ordinal.{0}
variable {allowed : ℕ → Prop} {R : Rows}

private theorem attained_gamma_epsilon {a : O} (hg : veblen a 0 = a) : ω ^ a = a := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  rw [← veblen_zero_apply]
  simpa only [hg] using veblen_veblen_of_lt hp (0 : O)

private theorem attained_gamma_gt_one {a : O} (hg : veblen a 0 = a) : 1 < a := by
  obtain ⟨j, hj⟩ := mem_range_gamma.2 hg
  exact hj ▸ one_lt_omega0.trans (omega0_lt_gamma j)

private theorem attained_base_lt_power {a : O} (ha : 1 < a) (i : ℕ) :
    a < nestedPower a i := by
  simpa only [nestedPower, opow_one] using (opow_lt_opow_iff_right ha).2
    (show (1 : O) < ((i+2 : ℕ) : O) by exact_mod_cast (show 1 < i+2 by omega))

private theorem attained_power_omega {a : O} (ha : ω ^ a = a) (i : ℕ) :
    nestedPower a i = ω ^ (a * ((i+2 : ℕ) : O)) := by
  rw [opow_mul, ha, nestedPower]

private theorem epsilon_above_power {a e : O} (ha : ω ^ a = a) (he : ω ^ e = e)
    (hlt : a < e) (i : ℕ) : nestedPower a i < e := by
  have hE := isPrincipal_add_omega0_opow e
  rw [he] at hE
  have all (n : ℕ) : a * (n : O) < e := by
    induction n with
    | zero => simpa using zero_le.trans_lt hlt
    | succ n ih => rw [Nat.cast_succ, mul_add_one]; exact hE ih hlt
  rw [attained_power_omega ha, ← he]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 (all (i+2))

private theorem attained_endpoint_le_top {a b : O} (hab : a ≤ b) (m x : ℕ) :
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

/-- The normalized top reach forces, simultaneously, the previously missing
canonical power-to-endpoint reaches in the original two-row presentation. -/
theorem presented_nested_partner_attainment (hR : presents allowed true R)
    (h1 : allowed 1) (hal : ∀ k, allowed k → k ≤ 1)
    {a : O} {d m x : ℕ} (hg : veblen a 0 = a)
    (hr : R 1 a (nestedTop a (nestedPower a d) m x)) (i : Fin (d+1)) :
    R 1 (nestedPower a i) (nestedPower a i + a) := by
  have he := attained_gamma_epsilon hg
  have h1a := attained_gamma_gt_one hg
  have hpos := zero_lt_one.trans h1a
  have hspan : R 1 a (nestedPower a d + a) :=
    LogicUnity.Lanes.OpusA.row1_mono hR h1 hr
    ((attained_base_lt_power h1a d).le.trans le_self_add)
    (attained_endpoint_le_top (attained_base_lt_power h1a d).le m x)
  have hgap (e : O) (hae : a < e) (heB : e < nestedPower a d) : ω ^ e ≠ e :=
    fun hf => (epsilon_above_power he hf hae d).not_gt heB
  have hpowle : nestedPower a i ≤ nestedPower a d :=
    opow_le_opow_right hpos
      (by exact_mod_cast (show i.val+2 ≤ d+2 by omega))
  have hform := attained_power_omega he i
  have hdiv : ω ^ a ∣ a * ((i.val+2 : ℕ) : O) := by rw [he]; exact dvd_mul_right _ _
  have hn : (a * ((i.val+2 : ℕ) : O)) ≠ 0 :=
    (mul_pos hpos (by exact_mod_cast (show 0 < i.val+2 by omega))).ne'
  have hga : a < ω ^ (a * ((i.val+2 : ℕ) : O)) :=
    hform ▸ attained_base_lt_power h1a i
  have hab : ω ^ (a * ((i.val+2 : ℕ) : O)) ≤ nestedPower a d := hform ▸ hpowle
  rw [hform]
  exact LogicUnity.Lanes.OpusA3.protected_reach_block hR h1 hal hpos hspan hgap a _
    le_rfl hdiv hn hga hab

/-- Original-presentation canonical positive realization. -/
theorem presented_nested_power_realization (hR : presents allowed true R)
    (h1 : allowed 1) (hal : ∀ k, allowed k → k ≤ 1)
    {a : O} {d m x : ℕ} (hg : veblen a 0 = a)
    (hr : R 1 a (nestedTop a (nestedPower a d) m x)) :
    NestedGadgetAt (R 1) d m x a (fun i => nestedPower a i) := by
  have h1a := attained_gamma_gt_one hg
  refine ⟨zero_lt_one.trans h1a, fun i => attained_base_lt_power h1a i, ?_,
    presented_nested_partner_attainment hR h1 hal hg hr, hr⟩
  intro i j hij
  have ht := opow_mul_add_lt_opow h1a (attained_base_lt_power h1a i)
    (show ((i.val+2 : ℕ) : O) < ((j.val+2 : ℕ) : O) by exact_mod_cast Nat.add_lt_add_right hij 2)
  simpa only [nestedPower, mul_one] using ht

/-- A canonical partner's complete row in a realized normalized diagram. -/
theorem presented_nested_attained_row_iff (hR : presents allowed true R)
    (h1 : allowed 1) (hal : ∀ k, allowed k → k ≤ 1)
    {a c : O} {d m x : ℕ} (hg : veblen a 0 = a)
    (hr : R 1 a (nestedTop a (nestedPower a d) m x)) (i : Fin (d+1)) :
    R 1 (nestedPower a i) c ↔ nestedPower a i ≤ c ∧ c ≤ nestedPower a i+a :=
  ⟨presented_nested_partner_ceiling hR h1 hg i, fun ⟨lo, hi⟩ =>
    LogicUnity.Lanes.OpusA.row1_mono hR h1
      (presented_nested_partner_attainment hR h1 hal hg hr i) lo hi⟩

/-- Canonical signed realization, including the negative ascending edges. -/
theorem presented_nested_power_signed (hR : presents allowed true R)
    (h1 : allowed 1) (hal : ∀ k, allowed k → k ≤ 1)
    {a : O} {d m x : ℕ} (hg : veblen a 0 = a)
    (hr : R 1 a (nestedTop a (nestedPower a d) m x)) :
    SignedNestedGadgetAt (R 1) d m x a (fun i => nestedPower a i) :=
  ⟨presented_nested_power_realization hR h1 hal hg hr,
    fun i _ hc h => hc.not_ge (presented_nested_partner_ceiling hR h1 hg i h).2,
    fun i _ hc h => hc.ne' ((presented_nested_endpoint_row_iff hR h1 hg i _).1 h),
    fun _ hc h => hc.ne' ((presented_nested_top_row_iff hR h1 hg d m x _).1 h)⟩

/-- The positive and signed diagrams have the same exact reduction in the
original two-row presentation, without assuming WilkenReachLaws. -/
theorem presented_signed_nested_realization_iff (hR : presents allowed true R)
    (h1 : allowed 1) (hal : ∀ k, allowed k → k ≤ 1)
    {a : O} {d m x : ℕ} :
    (∃ b, SignedNestedGadgetAt (R 1) d m x a b) ↔
      veblen a 0 = a ∧ R 1 a (nestedTop a (nestedPower a d) m x) := by
  constructor
  · rintro ⟨b, gb⟩
    have h := presented_nested_normalization hR h1 gb.toNestedGadgetAt
    exact ⟨h.1, h.2.2⟩
  · rintro ⟨hg, hr⟩
    exact ⟨_, presented_nested_power_signed hR h1 hal hg hr⟩

/-- The original signed diagram can be realized coordinatewise below every
positive realization at the same base. -/
theorem presented_nested_signed_minimizer (hR : presents allowed true R)
    (h1 : allowed 1) (hal : ∀ k, allowed k → k ≤ 1)
    {a : O} {d m x : ℕ} {b : Fin (d+1) → O}
    (g : NestedGadgetAt (R 1) d m x a b) :
    SignedNestedGadgetAt (R 1) d m x a (fun i => nestedPower a i) ∧
      ∀ i : Fin (d+1), nestedPower a i ≤ b i := by
  obtain ⟨hg, hb, hr⟩ := presented_nested_normalization hR h1 g
  exact ⟨presented_nested_power_signed hR h1 hal hg hr, hb⟩

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.presented_nested_partner_attainment
#print axioms LogicUnity.Lanes.AstraA6.presented_nested_attained_row_iff
#print axioms LogicUnity.Lanes.AstraA6.presented_signed_nested_realization_iff
#print axioms LogicUnity.Lanes.AstraA6.presented_nested_signed_minimizer
