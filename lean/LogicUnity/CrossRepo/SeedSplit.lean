import Mathlib.Data.Nat.Basic

/-! Moving a witness of relational composition between pairs of natural seed indices. -/

namespace LogicUnity.CrossRepo.Seed

/-- Record orientation, the initial segment below the pair (up to k−1),
and the distance between its entries (up to k). -/
def Same (k a b c d : ℕ) : Prop :=
  (a ≤ b ↔ c ≤ d) ∧ (b ≤ a ↔ d ≤ c) ∧
  min (k-1) (min a b) = min (k-1) (min c d) ∧
  min k (max a b - min a b) = min k (max c d - min c d)

variable {k a b c d : ℕ}

theorem Same.symm (H : Same k a b c d) : Same k c d a b :=
  ⟨H.1.symm, H.2.1.symm, H.2.2.1.symm, H.2.2.2.symm⟩

theorem Same.flip (H : Same k a b c d) : Same k b a d c := by
  unfold Same
  rw [min_comm b a, min_comm d c, max_comm b a, max_comm d c]
  exact ⟨H.2.1, H.1, H.2.2⟩

theorem Same.weaken (hk : 0 < k) (H : Same (2*k) a b c d) : Same k a b c d := by
  have hlo := H.2.2.1
  have hgap := H.2.2.2
  exact ⟨H.1, H.2.1, by omega, by omega⟩

-- Two consecutive pieces with individual bounds p and q can be matched
-- whenever the total length agrees up to p + q.
private theorem split_length {p q x y : ℕ} (H : min (p+q) x = min (p+q) y)
    (u : ℕ) (hu : u ≤ x) :
    ∃ v ≤ y, min p u = min p v ∧ min q (x-u) = min q (y-v) := by
  by_cases h : x = y
  · exact ⟨u, h ▸ hu, rfl, by rw [h]⟩
  have hx : p+q ≤ x := by omega
  have hy : p+q ≤ y := by omega
  by_cases hl : u ≤ p
  · exact ⟨u, by omega, rfl, by omega⟩
  by_cases hr : x-u ≤ q
  · exact ⟨y-(x-u), by omega, by omega, by omega⟩
  exact ⟨p, by omega, by omega, by omega⟩

private theorem ordered (hk : 0 < k) (hab : a ≤ b) (hcd : c ≤ d)
    (lo : min (k-1) a = min (k-1) c) (gap : min k (b-a) = min k (d-c)) :
    Same k a b c d := by
  unfold Same
  rw [min_eq_left hab, min_eq_left hcd, max_eq_right hab, max_eq_right hcd]
  exact ⟨iff_of_true hab hcd, by omega, lo, gap⟩

private theorem split_ordered (hk : 0 < k) (H : Same (2*k) a b c d)
    (ab : a ≤ b) (z : ℕ) : ∃ t, Same k a z c t ∧ Same k z b t d := by
  have cd := H.1.mp ab
  obtain ⟨_, _, lo, gap⟩ := H
  rw [min_eq_left ab, min_eq_left cd] at lo
  rw [min_eq_left ab, min_eq_left cd, max_eq_right ab, max_eq_right cd] at gap
  have low : min (k-1) a = min (k-1) c := by omega
  have dist : min k (b-a) = min k (d-c) := by omega
  by_cases za : z ≤ a
  · rw [show 2*k-1 = k-1+k by omega] at lo
    obtain ⟨t, tc, base, left⟩ := split_length lo z za
    exact ⟨t, (ordered hk za tc base left).flip,
      ordered hk (Nat.le_trans za ab) (Nat.le_trans tc cd) base (by omega)⟩
  by_cases bz : b ≤ z
  · have high : min (k-1) b = min (k-1) d := by omega
    exact ⟨d+(z-b), ordered hk (Nat.le_trans ab bz) (by omega) low (by omega),
      (ordered hk bz (by omega) high (by omega)).flip⟩
  rw [Nat.two_mul] at gap
  obtain ⟨u, hu, left, right⟩ := split_length gap (z-a) (by omega)
  refine ⟨c+u, ordered hk (by omega) (by omega) low (by simpa using left),
    ordered hk (by omega) (by omega) ?_ ?_⟩
  · omega
  · rw [show b-a-(z-a) = b-z by omega, Nat.sub_sub] at right
    exact right

/-- A witness at any position relative to the two entries transfers at half
the distance bound, preserving the two ordered subqueries simultaneously. -/
theorem same_split (hk : 0 < k) (H : Same (2*k) a b c d) (z : ℕ) :
    ∃ t, Same k a z c t ∧ Same k z b t d := by
  rcases le_total a b with ab | ba
  · exact split_ordered hk H ab z
  obtain ⟨t, left, right⟩ := split_ordered hk H.flip ba z
  exact ⟨t, right.flip, left.flip⟩

end LogicUnity.CrossRepo.Seed
