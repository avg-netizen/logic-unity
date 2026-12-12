import LogicUnity.Lanes.AstraA6.CanonicalNestedAttainment
import Proofs.Dec8.IV6SquareBoundary

/-! Cross-repository target. Build with the sibling Lineages proof package at
the recorded research revision; not part of the vendored verification subset.
Together the two repositories give the original-row Gamma gadget
calibration, with no Wilken reach-law hypotheses. -/

namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA6

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem epsilon_of_fixed_gamma {a : O} (hg : veblen a 0 = a) : ω ^ a = a := by
  have hp : 0 < a := veblen_pos.trans_eq hg
  rw [← veblen_zero_apply]
  simpa only [hg] using veblen_veblen_of_lt hp (0 : O)

private theorem epsilon_excludes_earlier_power {a b : O} (he : ω ^ a = a) (hb : ω ^ b = b)
    (ab : a < b) (i : ℕ) : nestedPower a i < b := by
  have hB := isPrincipal_add_omega0_opow b
  rw [hb] at hB
  have amul (n : ℕ) : a*(n : O) < b := by
    induction n with
    | zero => simpa using zero_le.trans_lt ab
    | succ n ih => rw [Nat.cast_succ,mul_add_one]; exact hB ih ab
  have hform : nestedPower a i = ω ^ (a * ((i+2 : ℕ) : O)) := by
    rw [opow_mul,he,nestedPower]
  exact hform.symm ▸ hb ▸ (opow_lt_opow_iff_right one_lt_omega0).2 (amul (i+2))

/-- The terminal interval of each finite power of an epsilon base is exact.
No reach of the base, or Gamma hypothesis on it, is needed. -/
theorem presented_epsilon_power_row_iff (hR : presents (· ≤ 1) true R)
    {a c : O} (ea : ω ^ a = a) (i : ℕ) :
    R 1 (nestedPower a i) c ↔ nestedPower a i ≤ c ∧ c ≤ nestedPower a i+a := by
  have ap : 0 < a := by
    rw [← ea]
    exact opow_pos _ omega0_pos
  have aOne := one_lt_omega0.trans (omega_lt_of_epsilon ea)
  let b := nestedPower a i
  let n : ℕ := i+2
  have hn : 0 < n := by dsimp [n]; omega
  have ab : a < b := by
    change a < a ^ (n : O)
    simpa only [opow_one] using (opow_lt_opow_iff_right aOne).2
      (show (1 : O) < (n : O) by exact_mod_cast (show 1 < n by dsimp [n]; omega))
  have form : b = ω ^ (a * (n : O)) := by rw [opow_mul,ea]; rfl
  have no : ω ^ b ≠ b := fun eb =>
    (lt_irrefl b) (epsilon_excludes_earlier_power ea eb ab i)
  have tail : trailingPower (a*(n : O)) = a := by
    simpa only [ea] using trailingPower_of_pure_term a hn
  have hn' : (0 : O) < (n : O) := by exact_mod_cast hn
  have cap : nonEpsilonCap b = b+a := by
    rw [form, nonEpsilonCap_of_power (mul_pos ap hn'), tail]
  change R 1 b c ↔ b ≤ c ∧ c ≤ b+a
  rw [rowOne_iff_nonEpsilonCap hR no, cap]

private theorem nestedPower_zero_eq (a : O) : nestedPower a 0 = a*a := by
  change a ^ ((2 : ℕ) : O) = a*a
  simp only [opow_natCast, pow_two]

private theorem nestedTop_zero_eq (a b : O) : nestedTop a b 0 0 = b+a := by
  simp [nestedTop]

/-- The depth-zero, single-offset normalized reach is available at every
Gamma base from the checked Lineages square-boundary theorem. -/
theorem presented_gamma_nested_zero_signed (hR : presents (· ≤ 1) true R)
    {a : O} (hg : veblen a 0 = a) :
    SignedNestedGadgetAt (R 1) 0 0 0 a (fun i => nestedPower a i) := by
  apply presented_nested_power_signed hR (by decide) (fun _ h => h) hg
  have e := epsilon_of_fixed_gamma hg
  have r := (rowOne_square_plus_source_iff_gamma hR e).2 (mem_range_gamma.2 hg)
  simpa [nestedTop_zero_eq,nestedPower_zero_eq] using r

/-- The positive original-row Gamma gadget exists exactly at Gamma bases. -/
theorem presented_gamma_gadget_iff (hR : presents (· ≤ 1) true R) {a : O} :
    (0 < a ∧ ∃ b : O, a < b ∧ R 1 a (b+a) ∧ R 1 b (b+a)) ↔ veblen a 0 = a := by
  constructor
  · rintro ⟨ap,b,ab,ha,hb⟩
    exact (LogicUnity.Lanes.OpusA.gamma_zero_le_of_gadget hR (by decide) ap ab ha hb).1
  · intro fix
    have g := (presented_gamma_nested_zero_signed hR fix).toNestedGadgetAt
    refine ⟨g.positive, a*a, ?_, ?_, ?_⟩
    · simpa [nestedPower_zero_eq] using g.above 0
    · simpa [nestedTop_zero_eq,nestedPower_zero_eq] using g.top
    · simpa [nestedPower_zero_eq] using g.partner 0

/-- The canonical square is the least partner at every Gamma base. -/
theorem presented_gamma_gadget_least_partner (hR : presents (· ≤ 1) true R) {a : O}
    (hg : veblen a 0 = a) :
    IsLeast {b : O | a < b ∧ R 1 a (b+a) ∧ R 1 b (b+a)} (a*a) := by
  have g := (presented_gamma_nested_zero_signed hR hg).toNestedGadgetAt
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [nestedPower_zero_eq] using g.above 0
  · simpa [nestedTop_zero_eq,nestedPower_zero_eq] using g.top
  · simpa [nestedPower_zero_eq] using g.partner 0
  · rintro b ⟨ab,_,atop⟩
    exact presented_partner_mul_bound hR (by decide) g.positive
      (epsilon_of_fixed_gamma hg) ab.le atop ab

/-- Unity's literal raw pattern and the least original Lineages realization
now agree outright on Gamma-zero and on the square partner. -/
theorem original_gamma_gadget_bridge (hR : presents (· ≤ 1) true R) :
    HasRankRaw (pat5 (place5 (gadgetTermSucc 1 []))) (Γ₀ : O) ∧
    IsLeast {a : O | 0 < a ∧ ∃ b : O, a < b ∧ R 1 a (b+a) ∧ R 1 b (b+a)} Γ₀ ∧
    IsLeast {b : O | Γ₀ < b ∧ R 1 Γ₀ (b+Γ₀) ∧ R 1 b (b+Γ₀)} (Γ₀*Γ₀) := by
  have hg : veblen (Γ₀ : O) 0 = Γ₀ := veblen_gamma_zero 0
  refine ⟨bridge_gadget_gamma0, ⟨(presented_gamma_gadget_iff hR).2 hg, ?_⟩,
    presented_gamma_gadget_least_partner hR hg⟩
  intro a ha
  exact gamma_zero_le_of_veblen_le ((presented_gamma_gadget_iff hR).1 ha).le

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.presented_epsilon_power_row_iff
#print axioms LogicUnity.CrossRepo.presented_gamma_gadget_iff
#print axioms LogicUnity.CrossRepo.original_gamma_gadget_bridge
