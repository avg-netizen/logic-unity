import LogicUnity.CrossRepo.RoadCrossRootMainStage0
/-! The example for ≤₁ on the Track A page: a < b and a ≤₁ b force ω ≤ a, and ω ≤₁ ω + 1. So the pattern of two points x < y with x ≤₁ y has the least copy ω, ω + 1. -/
open Alexander313.Carlson Ordinal
namespace Two
theorem low {a b : Ordinal.{0}} (l : a < b) (h : R1 a b) : ω ≤ a := by
  by_contra k
  obtain ⟨n, rfl⟩ := lt_omega0.mp (not_le.mp k)
  obtain ⟨f, below, fixed, mono, -, -⟩ := ((R1_iff _ _).mp h).2 ((Finset.range (n+1)).image fun i : ℕ => (i : Ordinal.{0})) (by
    intro z hz; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans_lt l)
  have mem (i : ℕ) (hi : i ≤ n) : (i : Ordinal.{0}) ∈ (Finset.range (n+1)).image fun i : ℕ => (i : Ordinal.{0}) :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have q := below _ (mem n le_rfl)
  obtain ⟨m, e⟩ := lt_omega0.mp (q.trans (natCast_lt_omega0 n))
  rw [e] at q
  have t := mono _ (mem m (Nat.cast_lt.mp q).le) _ (mem n le_rfl) q
  rw [e, fixed _ (mem m (Nat.cast_lt.mp q).le) q] at t
  exact lt_irrefl _ t
theorem two_le {a b : Ordinal.{0}} (h : R2 a b) : R1 a b := R2_R1 h
theorem omega_rel : R1 ω (ω + 1) := by
  refine (R1_iff _ _).mpr ⟨le_self_add, fun F hF => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ z ∈ F, z < ω → z < N := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a F _ ih =>
      obtain ⟨N, h⟩ := ih fun z hz => hF z (Finset.mem_insert_of_mem hz)
      by_cases k : a < ω
      · obtain ⟨m, rfl⟩ := lt_omega0.mp k
        refine ⟨max N (m+1), fun z hz l => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Nat.cast_lt.mpr (lt_max_of_lt_right (Nat.lt_succ_self m))
        · exact (h z hz l).trans_le (Nat.cast_le.mpr (le_max_left _ _))
      · refine ⟨N, fun z hz l => ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact absurd l k
        · exact h z hz l
  have top {z} (hz : z ∈ F) (k : ¬ z < ω) : z = ω := le_antisymm (Order.lt_add_one_iff.mp (hF z hz)) (not_lt.mp k)
  have rel {S : Ordinal.{0} → Ordinal.{0} → Prop} (refl : ∀ x, x < ω → S x x) (le : ∀ z w, S z w → R1 z w) :
      ∀ z ∈ F, ∀ w ∈ F, S z w → S (if z < ω then z else N) (if w < ω then w else N) := by
    intro z hz w hw h
    by_cases a : z < ω
    · have : z = w := by
        by_contra n
        exact absurd (low (lt_of_le_of_ne (R1_le (le _ _ h)) n) (le _ _ h)) (not_le.mpr a)
      subst this; exact if_pos a ▸ refl _ a
    · have : ¬ w < ω := fun k => a ((R1_le (le _ _ h)).trans_lt k)
      rw [if_neg a, if_neg this]; exact refl _ (natCast_lt_omega0 N)
  refine ⟨fun z => if z < ω then z else N, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _; beta_reduce; split_ifs with h
    · exact h
    · exact natCast_lt_omega0 N
  · intro z _ h; exact if_pos h
  · intro z hz w hw l; beta_reduce
    by_cases a : w < ω
    · rw [if_pos a, if_pos (l.trans a)]; exact l
    · have := top hw a; subst this
      rw [if_neg a, if_pos l]; exact hN z hz l
  · exact rel (fun x h => ⟨h.trans (lt_add_one _), R1_refl x⟩) fun _ _ h => h.2
  · exact rel (fun x h => ⟨h.trans (lt_add_one _), R2_refl x⟩) fun _ _ h => R2_R1 h.2
/-- The pair is not in ≤₂: single points are cofinal below ω, not below ω + 1. -/
theorem omega_not : ¬ R2 ω (ω + 1) := fun h => by
  have c := ((R2_iff _ _).mp h).2.2 ∅ (by simp) 1 (fun _ _ => False) (fun _ _ => False) (fun ξ l => ⟨{ξ + 1}, by
    intro y hy; rw [Finset.mem_singleton.mp hy]
    exact ⟨lt_add_one _, (isSuccLimit_omega0).succ_lt l⟩, by simp, by simp⟩)
  obtain ⟨Y, hY, e, -⟩ := c ω (lt_add_one _)
  obtain ⟨y, m⟩ : Y.Nonempty := Finset.card_pos.mp (by rw [Finset.empty_union] at e; omega)
  exact absurd (Order.lt_add_one_iff.mp (hY y m).2) (not_le.mpr (hY y m).1)
#print axioms omega_not
#print axioms low
#print axioms omega_rel
end Two
