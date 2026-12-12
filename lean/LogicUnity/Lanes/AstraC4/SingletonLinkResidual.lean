import LogicUnity.Lanes.AstraC4.AdjacentTritGeometry
import LogicUnity.Lanes.AstraC4.SingletonOnePadExclusion

/-! Residual constraints after the checked single-pad certificate. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem strict_singleton_pair_positive_profile (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    {r : Rule} (hs : I.StrictlyOrients r) :
    0 < leading I .d1 (e 1) (e 2) ∧
      0 < leading I .f (e 1) (e 1) ∧ 0 < leading I .t (e 1) (e 1) := by
  have H := strict_singletons_middle_trit_link I e ht hw h00 first last one two hs
  exact ⟨H,adjacent_d1_link_forces_first_binary_positive I e ht hw one two H⟩

/-- Matching the two unequal profiles to one another would force
their binary diagonals to match as well, contradicting the layout. -/
theorem no_strict_of_equal_adjacent_unequal_profiles (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2))
    (fEq : leading I .f (e 2) (e 2)=leading I .f (e 1) (e 1))
    (tEq : leading I .t (e 2) (e 2)=leading I .t (e 1) (e 1)) :
    ∀ r, ¬I.StrictlyOrients r := by
  intro r hs
  obtain ⟨h,f,t⟩ := strict_singleton_pair_positive_profile I e ht hw h00 first last one two hs
  have Q := adjacent_positive_trit_product_bounds I e ht hw one two h (fEq.symm ▸ f) (tEq.symm ▸ t)
  dsimp only at Q
  obtain ⟨_,_,_,sqf,sqt⟩ := Q
  rw [fEq,pow_two] at sqf
  rw [tEq,pow_two] at sqt
  have F : leading I .f (e 1) (e 1)*leading I .f (e 1) (e 1) ≤
      leading I .t (e 1) (e 1)*leading I .f (e 1) (e 1) := sqf.trans_eq (mul_comm _ _)
  exact one (le_antisymm (le_of_mul_le_mul_right sqt t) (le_of_mul_le_mul_right F f))

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_singleton_pair_positive_profile
#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_equal_adjacent_unequal_profiles
