import LogicUnity.TrackA.UnitBound
import Mathlib.SetTheory.Ordinal.FixedPoint

/-!
# LogicUnity.TrackA.UnitRange

Lower half of the range statement in Theorem J: every ordinal below `φ(2,0)` is the
valuation — hence the rank — of a unit forest (`target_J_surjective`).  With
`rank_lt_phi20` the ranks of unit forests are exactly the ordinals below `veblen 2 0`
(`rank_range`).

Ingredients: `J 1 (ε_ ζ) = ε_ (ζ + 1)` (one unit with one limit row passes to the next
epsilon number); the closed form `J (1 + c) (ε_ ζ) = ε_ (ζ + ω ^ c)`; every positive
ordinal is `ζ + ω ^ c` with `ζ` smaller; an epsilon number below `φ(2,0)` has index below
itself.
-/

namespace LogicUnity.TrackA

open Ordinal Order U

theorem J_one (a : Ordinal.{0}) : J 1 a = ⨆ n : ℕ, (J 0)^[n] a := by
  have := J_add_one 0 a
  rwa [zero_add] at this

theorem g_iter_lt_eps_succ (ζ : Ordinal.{0}) : ∀ n : ℕ, (J 0)^[n] (ε_ ζ) < ε_ (ζ + 1)
  | 0 => veblen_lt_veblen_iff_right.2 (lt_add_one ζ)
  | n + 1 => by
    rw [Function.iterate_succ_apply', J_zero]
    exact add_opow_lt_eps (g_iter_lt_eps_succ ζ n)

/-- One unit with one limit row at a node of value `ε_ ζ` gives the next epsilon number. -/
theorem J_one_eps (ζ : Ordinal.{0}) : J 1 (ε_ ζ) = ε_ (ζ + 1) := by
  rw [J_one]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => (g_iter_lt_eps_succ ζ n).le
  · have hfix : ω ^ (⨆ n : ℕ, (J 0)^[n] (ε_ ζ)) ≤ ⨆ n : ℕ, (J 0)^[n] (ε_ ζ) := by
      rw [(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro n
      have h : ω ^ (J 0)^[n] (ε_ ζ) ≤ (J 0)^[n + 1] (ε_ ζ) := by
        rw [Function.iterate_succ_apply', J_zero]; exact le_add_self
      exact h.trans (Ordinal.le_iSup (fun n : ℕ => (J 0)^[n] (ε_ ζ)) (n + 1))
    have hge : succ (ε_ ζ) ≤ ⨆ n : ℕ, (J 0)^[n] (ε_ ζ) := by
      have h1 : ε_ ζ < (J 0)^[1] (ε_ ζ) := by simpa using lt_J 0 (ε_ ζ)
      exact (Order.succ_le_of_lt h1).trans (Ordinal.le_iSup (fun n : ℕ => (J 0)^[n] (ε_ ζ)) 1)
    rw [← Order.succ_eq_add_one, epsilon_succ_eq_nfp]
    exact nfp_le_fp (fun a b h => opow_le_opow_right omega0_pos h) hge hfix

theorem J_iter_eps (c : Ordinal.{0}) (ih : ∀ ζ, J (1 + c) (ε_ ζ) = ε_ (ζ + ω ^ c))
    (ζ : Ordinal.{0}) : ∀ n : ℕ, (J (1 + c))^[n] (ε_ ζ) = ε_ (ζ + ω ^ c * (n : Ordinal))
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', J_iter_eps c ih ζ n, ih, add_assoc, Nat.cast_succ, mul_add_one]

theorem one_add_lt_of_limit {c μ : Ordinal.{0}} (hl : IsSuccLimit c) (hμ : μ < c) : 1 + μ < c := by
  rcases lt_or_ge μ ω with h | h
  · obtain ⟨n, rfl⟩ := lt_omega0.1 h
    have : (1 : Ordinal.{0}) + (n : Ordinal) = ((1 + n : ℕ) : Ordinal) := by push_cast; rfl
    rw [this]
    exact lt_of_lt_of_le (natCast_lt_omega0 _) (omega0_le_of_isSuccLimit hl)
  · rw [one_add_of_omega0_le h]; exact hμ

/-- Closed form of the iteration hierarchy at epsilon numbers. -/
theorem J_eps (c : Ordinal.{0}) : ∀ ζ : Ordinal.{0}, J (1 + c) (ε_ ζ) = ε_ (ζ + ω ^ c) := by
  induction c using Ordinal.limitRecOn with
  | zero =>
    intro ζ
    simpa using J_one_eps ζ
  | add_one c ih =>
    intro ζ
    rw [← add_assoc, J_add_one]
    simp only [J_iter_eps c ih ζ]
    rw [← Order.succ_eq_add_one c, opow_succ, ← iSup_mul_natCast,
      (isNormal_add_right ζ).map_iSup Ordinal.bddAbove_of_small]
    exact ((isNormal_veblen 1).map_iSup Ordinal.bddAbove_of_small).symm
  | limit c hl ih =>
    intro ζ
    have h1c : 1 + c = c := one_add_of_omega0_le (omega0_le_of_isSuccLimit hl)
    rw [h1c, J_limit hl]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro μ
      calc J μ.1 (ε_ ζ) ≤ J (1 + μ.1) (ε_ ζ) := J_mono _ le_add_self
        _ = ε_ (ζ + ω ^ μ.1) := ih μ.1 μ.2 ζ
        _ ≤ ε_ (ζ + ω ^ c) :=
          eps_mono ((add_le_add_iff_left _).2 (opow_le_opow_right omega0_pos (le_of_lt μ.2)))
    · haveI : Nonempty (Set.Iio c) := ⟨⟨0, pos_iff_ne_zero.2 hl.ne_bot⟩⟩
      rw [opow_limit omega0_ne_zero hl, (isNormal_add_right ζ).map_iSup Ordinal.bddAbove_of_small]
      have hsup : ε_ (⨆ i : Set.Iio c, ζ + ω ^ i.1) = ⨆ i : Set.Iio c, ε_ (ζ + ω ^ i.1) :=
        (isNormal_veblen 1).map_iSup Ordinal.bddAbove_of_small
      rw [hsup]
      apply Ordinal.iSup_le
      intro μ
      rw [← ih μ.1 μ.2 ζ]
      exact Ordinal.le_iSup (fun ν : Set.Iio c => J ν.1 (ε_ ζ)) ⟨1 + μ.1, one_add_lt_of_limit hl μ.2⟩

/-- Every positive ordinal is `ζ + ω ^ c` with `ζ` smaller. -/
theorem right_decomp : ∀ ξ : Ordinal.{0}, 0 < ξ → ∃ ζ c : Ordinal.{0}, ξ = ζ + ω ^ c ∧ ζ < ξ := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hpos
    by_cases hp : IsPrincipal (· + ·) ξ
    · rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hp with h | ⟨c, hc⟩
      · exact absurd h hpos.ne'
      · exact ⟨0, c, by simpa using hc.symm, hpos⟩
    · unfold IsPrincipal at hp
      push Not at hp
      obtain ⟨a, b, ha, hb, hab⟩ := hp
      have hγ : a + (ξ - a) = ξ := Ordinal.add_sub_cancel_of_le ha.le
      have hγlt : ξ - a < ξ := by
        refine lt_of_le_of_lt ?_ hb
        have : a + (ξ - a) ≤ a + b := hγ.le.trans hab
        exact (add_le_add_iff_left a).1 this
      have hγpos : 0 < ξ - a := by
        rw [pos_iff_ne_zero]
        intro h0
        rw [h0, add_zero] at hγ
        exact ha.ne hγ
      obtain ⟨ζ', c, h1, h2⟩ := ih (ξ - a) hγlt hγpos
      refine ⟨a + ζ', c, ?_, ?_⟩
      · rw [add_assoc, ← h1, hγ]
      · calc a + ζ' < a + (ξ - a) := (add_lt_add_iff_left a).2 h2
          _ = ξ := hγ

/-- An epsilon number below `φ(2,0)` has index below itself. -/
theorem eps_index_lt {α : Ordinal.{0}} (hfix : ω ^ α = α) (hα : α < phi20) :
    ∃ ξ, ξ < α ∧ ε_ ξ = α := by
  have hmem : α ∈ Set.range (veblen 1) := (mem_range_veblen one_ne_zero).2 (fun b hb => by
    have hb0 : b = 0 := Order.lt_one_iff.1 hb
    subst hb0
    rw [veblen_zero_apply]; exact hfix)
  obtain ⟨ξ, hξ⟩ := hmem
  refine ⟨ξ, ?_, hξ⟩
  have hle : ξ ≤ α := hξ ▸ right_le_veblen 1 ξ
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h] at hξ hα
    have hmem2 : ξ ∈ Set.range (veblen 2) := (mem_range_veblen two_ne_zero).2 (fun b hb => by
      have h2 : (2 : Ordinal.{0}) = 1 + 1 := by norm_num
      rw [h2] at hb
      exact veblen_eq_self_of_le (Order.lt_add_one_iff.1 hb) hξ)
    obtain ⟨z, hz⟩ := hmem2
    have : phi20 ≤ ξ := hz ▸ veblen_le_veblen_iff_right.2 zero_le
    exact absurd hα (not_lt.2 this)

/-- **Theorem J, lower half**: every ordinal below `φ(2,0)` is the valuation of a unit
forest. -/
theorem target_J_surjective : Target_J_surjective := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with h0 | h0
    · exact ⟨U.nil, by simp [t, h0]⟩
    obtain ⟨β, e, hdec, hβ⟩ := right_decomp α (pos_iff_ne_zero.2 h0)
    have hpow : ω ^ e ≤ α := by rw [hdec]; exact le_add_self
    have he : e ≤ α := (right_le_opow e one_lt_omega0).trans hpow
    rcases he.lt_or_eq with he | he
    · obtain ⟨i, hi⟩ := ih β hβ (hβ.trans hα)
      obtain ⟨k, hk⟩ := ih e he (he.trans hα)
      exact ⟨U.child i k, by simp only [t, hi, hk]; exact hdec.symm⟩
    · rw [he] at hpow
      have hfix : ω ^ α = α := le_antisymm hpow (right_le_opow α one_lt_omega0)
      obtain ⟨ξ, hξlt, hξ⟩ := eps_index_lt hfix hα
      rcases eq_or_ne ξ 0 with hξ0 | hξ0
      · refine ⟨U.unit U.nil (U.child U.nil U.nil), ?_⟩
        have : t (U.unit U.nil (U.child U.nil U.nil)) = J 1 0 := by simp [t]
        rw [this, J_one_zero, ← hξ, hξ0]
      · obtain ⟨ζ, c, hξdec, hζ⟩ := right_decomp ξ (pos_iff_ne_zero.2 hξ0)
        have hεζ : ε_ ζ < α := by rw [← hξ]; exact veblen_lt_veblen_iff_right.2 hζ
        obtain ⟨i, hi⟩ := ih (ε_ ζ) hεζ (hεζ.trans hα)
        have hc : c ≤ ξ := (right_le_opow c one_lt_omega0).trans (by rw [hξdec]; exact le_add_self)
        have hprin : IsPrincipal (· + ·) α := by
          rw [← hfix]; exact isPrincipal_add_omega0_opow α
        have h1 : (1 : Ordinal.{0}) < α := by
          rw [← hξ]
          exact_mod_cast natCast_lt_epsilon 1 ξ
        have h1c : 1 + c < α := hprin h1 (lt_of_le_of_lt hc hξlt)
        obtain ⟨l, hl⟩ := ih (1 + c) h1c (h1c.trans hα)
        refine ⟨U.unit i l, ?_⟩
        show J (t l) (t i) = α
        rw [hl, hi, J_eps, ← hξdec, hξ]

/-- **Theorem J, range**: an ordinal is the rank of a unit forest iff it is below
`φ(2,0)`. -/
theorem rank_range (α : Ordinal.{0}) : (∃ x : U, HasRankU x α) ↔ α < phi20 := by
  constructor
  · rintro ⟨x, hx⟩
    exact rank_lt_phi20 hx
  · intro h
    obtain ⟨x, hx⟩ := target_J_surjective α h
    exact ⟨x, hx ▸ theorem_J x⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.target_J_surjective
#print axioms LogicUnity.TrackA.rank_range
