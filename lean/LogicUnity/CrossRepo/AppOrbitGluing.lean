import LogicUnity.CrossRepo.AppSourceSupply

/-! The exact shifts between finite input fits are coherent, but their orbit
direct limit cannot be used as one well-ordered carrier. -/
namespace LogicUnity.CrossRepo.AppOrbitGluing

open LogicUnity.TrackA LaverFBridge AppSourceSupply Ordinal
open scoped Ordinal

variable (E : EmbeddingAlgebra ℕ) (g : E.A)

/-- Increasing the source input by one conjugates the entire row
realization by one genuine left application. The first two pins stay. -/
theorem chart_step {m j : ℕ} (hm : 0 < m) :
    E.act (uWord E g 2) (chart E g m j) = chart E g (m+1) j := by
  unfold chart
  rw [orbit_shift]
  congr 1
  unfold sourceIndex
  split_ifs with hj h
  · rfl
  · omega
  · omega

/-- It suffices to compare just levels 2 and 3 at every stage. This
is not a failure of the finite chart transport, nor a claim about a
different way of gluing charts without these transition maps. -/
theorem no_wellFounded_orbit_gluing {β : Type*} [Preorder β] [WellFoundedLT β]
    (v : ℕ → ℕ → β) (strict : ∀ stage, StrictMono (v stage))
    (glue : ∀ stage j, v stage j = v (stage+1) (if j<2 then j else j+1)) :
    False := by
  have down : ∀ n, v (n+1) 2 < v n 2 := by
    intro n
    simpa only [show ¬ (2:ℕ)<2 by omega, if_false] using
      ((glue n 2).symm ▸ strict (n+1) (show (2:ℕ)<2+1 by omega) :
        v (n+1) 2 < v n 2)
  exact (not_acc_iff_exists_descending_chain.mpr ⟨fun n => v n 2,rfl,down⟩)
    (wellFounded_lt.apply (v 0 2))

/-- Shift starts at the first moving pin, not at a fixed orbit index. -/
theorem chart_step_moving {m j : ℕ} (hm : 0 < m) :
    E.act (uWord E g (m+1)) (chart E g m j) = chart E g (m+1) j := by
  unfold chart
  rw [orbit_shift]
  congr 1
  unfold sourceIndex
  split_ifs <;> omega

/-- The stabilized orbit rail. The first block consists of orbit names
already fixed at the current stage; the second uses offsets from the
moving first tail pin. This ranks names, not arbitrary application calls. -/
noncomputable def movingRail (m j : ℕ) : Ordinal :=
  if j ≤ m then (j : Ordinal) else ω + (j-m-1 : ℕ)

theorem movingRail_mono (m : ℕ) : StrictMono (movingRail m) := by
  intro i j lt
  unfold movingRail
  split_ifs with hI hJ
  · exact_mod_cast lt
  · exact (natCast_lt_omega0 i).trans_le (le_self_add ..)
  · omega
  · apply add_lt_add_right
    have h : i-m-1 < j-m-1 := by omega
    exact_mod_cast h

theorem movingRail_glues (m j : ℕ) :
    movingRail m j = movingRail (m+1) (if j<m+1 then j else j+1) := by
  by_cases h : j ≤ m
  · rw [if_pos (by omega),movingRail,if_pos h,movingRail,if_pos (by omega)]
  · rw [if_neg (by omega),movingRail,if_neg h,movingRail,if_neg (by omega)]
    congr 2
    omega

theorem movingRail_range {a : Ordinal} :
    (∃ m j : ℕ, 0 < m ∧ movingRail m j = a) ↔ a < ω+ω := by
  constructor
  · rintro ⟨m,j,hm,rfl⟩
    unfold movingRail
    split_ifs
    · exact (natCast_lt_omega0 j).trans_le (le_self_add ..)
    · exact add_lt_add_right (natCast_lt_omega0 _) _
  · intro aTop
    by_cases aFin : a < ω
    · obtain ⟨n,rfl⟩ := lt_omega0.mp aFin
      exact ⟨n+1,n,by omega,if_pos (by omega)⟩
    · have aGe : ω ≤ a := not_lt.mp aFin
      have hd : a-ω < ω := by
        apply (add_lt_add_iff_left ω).1
        rwa [Ordinal.add_sub_cancel_of_le aGe]
      obtain ⟨n,hn⟩ := lt_omega0.mp hd
      refine ⟨1,n+2,by omega,?_⟩
      unfold movingRail
      rw [if_neg (by omega),show n+2-1-1=n by omega,← hn,Ordinal.add_sub_cancel_of_le aGe]

theorem movingRail_sourceIndex {m : ℕ} (hm : 0 < m) (j : ℕ) :
    movingRail m (sourceIndex m j) =
      if j < 2 then (j : Ordinal) else ω + (j-2 : ℕ) := by
  unfold movingRail sourceIndex
  split_ifs <;> first | rfl | omega | rw [show m+j-1-m-1=j-2 by omega]

/-- The second base row would send 1 to ω and ω to ω+1.
The exact rail lift leaves no possible image for the intervening 2.
Thus its exact chart cannot be the realization, even on a larger ordinal carrier. -/
theorem no_second_base_action {m : ℕ} (hm : 0 < m)
    (J : Ordinal → Ordinal) (mono : StrictMono J)
    (h12 : J (movingRail m (sourceIndex m 1)) = movingRail m (sourceIndex m 2))
    (h23 : J (movingRail m (sourceIndex m 2)) = movingRail m (sourceIndex m 3)) :
    False := by
  rw [movingRail_sourceIndex hm 1, movingRail_sourceIndex hm 2] at h12
  rw [movingRail_sourceIndex hm 2, movingRail_sourceIndex hm 3] at h23
  have eq12 : J 1 = ω := by simpa using h12
  have eq23 : J ω = ω+1 := by simpa using h23
  have lo := mono (show (1 : Ordinal)<2 by norm_num)
  have hi := mono (show (2 : Ordinal)<ω by exact_mod_cast natCast_lt_omega0 2)
  rw [eq12] at lo
  rw [eq23] at hi
  exact (not_le_of_gt hi) (Order.add_one_le_of_lt lo)

#print axioms movingRail_sourceIndex
#print axioms no_second_base_action

#print axioms chart_step_moving
#print axioms movingRail_mono
#print axioms movingRail_glues
#print axioms movingRail_range

#print axioms chart_step
#print axioms no_wellFounded_orbit_gluing

end LogicUnity.CrossRepo.AppOrbitGluing
