import LogicUnity.Lanes.AstraA5.SecondGadget

/-! The intrinsic levels satisfy the finite-arity Veblen range clauses. This
checks the shifts at successors and limits without introducing a collapse function. -/
namespace LogicUnity.Lanes.AstraA5

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open scoped Classical

/-- The Veblen level selected by a high coefficient a and a lower index b. -/
noncomputable def ternary (a b : O) : Op :=
  if a = 0 ∨ IsSuccLimit a then veblenWith (level a) b else veblenWith (level a) (1+b)

theorem ternary_zero (b : O) : ternary 0 b = veblen b := by
  rw [ternary,if_pos (Or.inl rfl),level_zero]; rfl

theorem ternary_limit {a : O} (h : IsSuccLimit a) (b : O) :
    ternary a b = veblenWith (level a) b := if_pos (Or.inr h)

theorem ternary_succ (a b : O) : ternary (a+1) b = veblenWith (level (a+1)) (1+b) :=
  if_neg (fun h => h.elim (add_pos_of_right zero_lt_one _).ne' (not_limit_succ a))

theorem ternary_normal (a b : O) : IsNormal (ternary a b) := by
  unfold ternary; split <;> exact isNormal_veblenWith (level_properties a).1 _

theorem ternary_diag_fixed (a z : O) :
    ternary a z 0 = z ↔ level (a+1) z = z := by
  rw [level_succ]
  change _ ↔ veblenWith (level a) z 0 = z
  unfold ternary
  split
  · rfl
  · constructor
    · intro h
      have hn := (level_properties a).1
      have f := veblenWith_veblenWith_of_lt hn (pos_iff_ne_zero.2 (one_add_ne_zero z)) (0 : O)
      rw [veblenWith_zero,h] at f
      have pos : 0 < z := (veblenWith_pos hn (level_properties a).2).trans_eq h
      have eps := level_epsilon f
      have hw : ω ≤ z := by
        have hle := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 pos)
        rwa [opow_one,eps] at hle
      rwa [one_add_of_omega0_le hw] at h
    · intro h
      have hf : level (a+1) z = z := level_succ a ▸ h
      have eps := level_epsilon hf
      have pos : 0 < z := (veblenWith_pos (level_properties a).1 (level_properties a).2).trans_eq h
      have hle := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 pos)
      rw [opow_one,eps] at hle
      rwa [one_add_of_omega0_le hle]

/-- In the last index a positive b enumerates the common fixed points of all
earlier functions with the same a. -/
theorem ternary_inner_range (a : O) {b z : O} (hb : 0 < b) :
    z ∈ Set.range (ternary a b) ↔ ∀ c < b, ternary a c z = z := by
  have hn := (level_properties a).1
  by_cases ha : a = 0 ∨ IsSuccLimit a
  · simp only [ternary,if_pos ha]
    exact mem_range_veblenWith hn hb.ne'
  · simp only [ternary,if_neg ha]
    rw [mem_range_veblenWith hn (one_add_ne_zero _)]
    constructor
    · intro h c hc; exact h _ ((add_lt_add_iff_left 1).2 hc)
    · intro h j hj
      rcases lt_or_ge j 1 with h0 | h1
      · have f := h 0 hb
        rw [add_zero] at f
        exact veblenWith_eq_self_of_le hn h0.le f
      · have e := Ordinal.add_sub_cancel_of_le h1
        exact e ▸ h (j-1) ((add_lt_add_iff_left 1).1 (e.symm ▸ hj))

/-- With zero remaining index a>0 enumerates the common fixed points of the
earlier diagonals. Together with ternary_zero and ternary_inner_range these
are the three defining clauses for the ternary Veblen function. -/
theorem ternary_outer_range {a z : O} (ha : 0 < a) :
    z ∈ Set.range (ternary a 0) ↔ ∀ j < a, ternary j z 0 = z := by
  simp only [ternary_diag_fixed]
  induction a using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl _ ha).elim
  | add_one a _ =>
    rw [ternary_succ,add_zero,mem_range_veblenWith (level_properties _).1 one_ne_zero]
    constructor
    · intro h j hj
      have h0 := h 0 zero_lt_one
      rw [veblenWith_zero] at h0
      exact fixed_down h0 (j+1) (Order.add_one_le_of_lt hj)
    · intro h j hj
      have e := Order.lt_one_iff.1 hj
      rw [e,veblenWith_zero]
      exact h a (lt_add_one _)
  | limit l hl _ =>
    rw [ternary_limit hl,veblenWith_zero,range_level_limit hl]
    exact ⟨fun h j hj => h _ (hl.add_one_lt hj),
      fun h j hj => fixed_down (h j hj) j (lt_add_one _).le⟩

theorem joint_iff_ternary_fixed (z : O) : Joint z ↔ ternary z 0 0 = z := by
  constructor
  · intro hz
    have eps : ω^z = z := by
      have hp := hz.2 0 hz.1
      rwa [level_zero] at hp
    have hl : IsSuccLimit z := eps ▸ isSuccLimit_opow_left isSuccLimit_omega0 hz.1.ne'
    rw [ternary_limit hl,veblenWith_zero,← stage_limit_zero hl]
    exact le_antisymm ((stage_limit_least hl 0).2 hz) (stage_normal 0).strictMono.le_apply
  · intro h
    have hp : 0 < z := by
      by_contra! he
      have e := le_zero_iff.1 he
      rw [e,ternary_zero] at h
      simp at h
    have range := (ternary_outer_range hp).1 (show z ∈ Set.range (ternary z 0) from ⟨0,h⟩)
    exact ⟨hp,fun j hj => fixed_down ((ternary_diag_fixed j z).1 (range j hj)) j (lt_add_one _).le⟩

/-- Intrinsic fixed-point clause for the standard four-place reading. -/
theorem second_diagonal : IsLeast {z : O | ternary z 0 0 = z} secondOrdinal :=
  ⟨(joint_iff_ternary_fixed _).1 second_least.1,
    fun z hz => second_least.2 ((joint_iff_ternary_fixed z).2 hz)⟩

end LogicUnity.Lanes.AstraA5

#print axioms LogicUnity.Lanes.AstraA5.ternary_zero
#print axioms LogicUnity.Lanes.AstraA5.ternary_inner_range
#print axioms LogicUnity.Lanes.AstraA5.ternary_outer_range
#print axioms LogicUnity.Lanes.AstraA5.second_diagonal
