import LogicUnity.CrossRepo.RnFirstPairWitnessBase

/-!
# Epsilon-block periodicity of semantic pure R₁ up to ε₀·ω

From ε₀-universality and reached-tail locality:

* (A) every `ε₀·k` (`k ≥ 1`) and `ε₀·ω` reach every larger ordinal;
* (B) for `u < ε₀·k ≤ y` (and for `u < ε₀·ω ≤ y`), `R1 u y` holds exactly
  when `u = ε₀·j` for some `j ≥ 1`.

The successor step of (A) is reached-tail locality plus ε₀-universality,
not a new finite-reflection construction. The limit step of (A) is a
direct finite-reflection argument through a large enough finite block.
-/

namespace LogicUnity.CrossRepo.RnFirstPairWitness

open Classical Ordinal R1Calculator R1Calculator.PureR1
open LogicUnity.CrossRepo.RnLowChains LogicUnity.CrossRepo.RnEpsilonLowerBound
open scoped Ordinal

theorem eps_pos : (0 : Ordinal.{0}) < ε₀ := note_repr_lt_epsilon 0

theorem eps_mul_omega_pos : (0 : Ordinal.{0}) < ε₀ * ω := mul_pos eps_pos omega0_pos

/-- Reached-tail locality for the semantic pure-R₁ relation itself. -/
theorem pure_locality {L τ : Ordinal.{0}} (hRoot : R1 L (L + τ)) :
    ∀ c ≤ τ, ∀ a, 0 < a → (R1 (L + a) (L + c) ↔ R1 a c) := by
  intro c hc a ha
  have hS := Proofs.N27.presents_canon (· ≤ 1) false
  have h := RnSharpSourceBound.interior_first_row_agreement_finite hS le_rfl hS
    ((RnSemanticPresentation.canonical_first_iff _ _).2 hRoot)
    (fun _ _ _ _ k hk hk' => False.elim (by omega)) c hc a ha
  simpa only [RnSemanticPresentation.canonical_first_iff] using h

/-- A point of the form `ε₀·j` with `j ≥ 1`. -/
def BlockPt (u : Ordinal.{0}) : Prop := ∃ j : ℕ, 1 ≤ j ∧ u = ε₀ * (j : Ordinal.{0})

theorem eps_mul_succ (k : ℕ) :
    (ε₀ : Ordinal.{0}) * ((k : Ordinal.{0}) + 1 + 1) = ε₀ * ((k : Ordinal.{0}) + 1) + ε₀ :=
  mul_add_one _ _

/-- **(A_k)** Every finite epsilon multiple `ε₀·(k+1)` reaches every larger
ordinal. -/
theorem reach_mul (k : ℕ) : ∀ β : Ordinal.{0},
    ε₀ * ((k : Ordinal.{0}) + 1) ≤ β → R1 (ε₀ * ((k : Ordinal.{0}) + 1)) β := by
  induction k with
  | zero =>
    intro β hβ
    simp only [Nat.cast_zero, zero_add, mul_one] at hβ ⊢
    exact epsilon_reaches hβ
  | succ k ih =>
    intro β hβ
    rw [Nat.cast_succ, eps_mul_succ] at hβ ⊢
    set L := ε₀ * ((k : Ordinal.{0}) + 1)
    have hLβ : L ≤ β := le_self_add.trans hβ
    have hshift : L + (β - L) = β := Ordinal.add_sub_cancel_of_le hLβ
    have hroot : R1 L (L + (β - L)) := by rw [hshift]; exact ih β hLβ
    have hτ : (ε₀ : Ordinal.{0}) ≤ β - L := by
      apply (add_le_add_iff_left L).1
      rw [hshift]
      exact hβ
    have h := (pure_locality hroot (β - L) le_rfl ε₀ eps_pos).2 (epsilon_reaches hτ)
    rwa [hshift] at h

/-- **(B_k)** Crossing edges from below `ε₀·(k+1)` to targets at or above it
start exactly at the earlier epsilon multiples. -/
theorem cross_mul (k : ℕ) : ∀ u < ε₀ * ((k : Ordinal.{0}) + 1), ∀ y : Ordinal.{0},
    ε₀ * ((k : Ordinal.{0}) + 1) ≤ y → (R1 u y ↔ BlockPt u) := by
  induction k with
  | zero =>
    intro u hu y hy
    simp only [Nat.cast_zero, zero_add, mul_one] at hu hy
    refine iff_of_false (fun h => no_pureR1_predecessor_epsilon hu (R1_between h hu.le hy)) ?_
    rintro ⟨j, hj, rfl⟩
    exact hu.not_ge (le_mul_of_one_le_right' (by exact_mod_cast hj))
  | succ k ih =>
    intro u hu y hy
    rw [Nat.cast_succ, eps_mul_succ] at hu hy
    set L := ε₀ * ((k : Ordinal.{0}) + 1)
    have hLy : L ≤ y := le_self_add.trans hy
    rcases lt_trichotomy u L with hlt | rfl | hgt
    · exact ih u hlt y hLy
    · exact iff_of_true (reach_mul k y hLy) ⟨k + 1, by omega, by push_cast; rfl⟩
    · have hδ : 0 < u - L := pos_of_ne_zero (Ordinal.sub_ne_zero_iff_lt.mpr hgt)
      have hushift : L + (u - L) = u := Ordinal.add_sub_cancel_of_le hgt.le
      have hδe : u - L < ε₀ := by
        apply (add_lt_add_iff_left L).1
        rw [hushift]
        exact hu
      refine iff_of_false ?_ ?_
      · intro h
        have h1 : R1 u (L + ε₀) := R1_between h (hu.le) hy
        have hroot : R1 L (L + ε₀) := reach_mul k _ le_self_add
        rw [← hushift] at h1
        exact no_pureR1_predecessor_epsilon hδe
          ((pure_locality hroot ε₀ le_rfl (u - L) hδ).1 h1)
      · rintro ⟨j, _, rfl⟩
        have h1 : (k : Ordinal.{0}) + 1 < j := (mul_lt_mul_iff_of_pos_left eps_pos).1 hgt
        have h2 : (j : Ordinal.{0}) < (k : Ordinal.{0}) + 1 + 1 := by
          apply (mul_lt_mul_iff_of_pos_left eps_pos).1
          rw [eps_mul_succ]
          exact hu
        have h1' : k + 1 < j := by exact_mod_cast h1
        have h2' : j < k + 1 + 1 := by exact_mod_cast h2
        omega

/-- Every ordinal below ε₀·ω lies below some finite epsilon multiple. -/
theorem exists_block_above {s : Ordinal.{0}} (hs : s < ε₀ * ω) :
    ∃ k : ℕ, s < ε₀ * ((k : Ordinal.{0}) + 1) := by
  obtain ⟨q, hq, hsq⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hs
  obtain ⟨n, rfl⟩ := lt_omega0.1 hq
  exact ⟨n, hsq.trans_le (mul_le_mul_right le_self_add _)⟩

theorem eps_mul_nat_lt_omega (k : ℕ) :
    (ε₀ : Ordinal.{0}) * ((k : Ordinal.{0}) + 1) < ε₀ * ω := by
  apply (mul_lt_mul_iff_of_pos_left eps_pos).2
  exact_mod_cast natCast_lt_omega0 (k + 1)

theorem eps_mul_nat_succ_lt_omega (k : ℕ) :
    (ε₀ : Ordinal.{0}) * ((k : Ordinal.{0}) + 1) + ε₀ < ε₀ * ω := by
  rw [← eps_mul_succ]
  apply (mul_lt_mul_iff_of_pos_left eps_pos).2
  exact_mod_cast natCast_lt_omega0 (k + 2)

/-- **(A_ω)** ε₀·ω reaches every larger ordinal. -/
theorem reach_omega {β : Ordinal.{0}} (hβ : ε₀ * ω ≤ β) : R1 (ε₀ * ω) β := by
  rw [R1_iff_finiteReflection]
  refine ⟨hβ, ?_⟩
  intro F hF
  let s := (F.filter (fun x => x < ε₀ * ω)).sup id
  have hs : s < ε₀ * ω := by
    apply (Finset.sup_lt_iff (show (⊥ : Ordinal.{0}) < ε₀ * ω from eps_mul_omega_pos)).2
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  obtain ⟨k, hk⟩ := exists_block_above hs
  have hL := eps_mul_nat_lt_omega k
  obtain ⟨f, hlow, hfix, hpat⟩ := finiteReflection_of_R1 (reach_mul k β (hL.le.trans hβ)) F hF
  refine ⟨f, fun x hx => (hlow x hx).trans hL, ?_, hpat⟩
  intro x hx hxa
  apply hfix x hx
  have : x ≤ s := Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hx, hxa⟩)
  exact this.trans_lt hk

/-- **(B_ω)** Crossing edges into the tail at ε₀·ω start exactly at the
finite epsilon multiples. -/
theorem cross_omega {u y : Ordinal.{0}} (hu : u < ε₀ * ω) (hy : ε₀ * ω ≤ y) :
    R1 u y ↔ BlockPt u := by
  obtain ⟨k, hk⟩ := exists_block_above hu
  exact cross_mul k u hk y ((eps_mul_nat_lt_omega k).le.trans hy)

end LogicUnity.CrossRepo.RnFirstPairWitness

#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.reach_mul
#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.cross_mul
#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.reach_omega
#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.cross_omega
