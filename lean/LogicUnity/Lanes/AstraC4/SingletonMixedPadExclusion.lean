import LogicUnity.Lanes.AstraC4.SingletonLinkedPositiveExclusion
import LogicUnity.Lanes.AstraC4.SingletonMixedPadFCertificate
import LogicUnity.Lanes.AstraC4.SingletonMixedPadTCertificate

/-! The original ordered NPPN singleton profile cannot be strict.
The two singular branches use different literal pad alphabets. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

theorem no_strict_of_ordered_nppn_singletons (I : MatrixInterp 4) (e : Fin 4 ≃ Fin 4)
    (ht : DigitUpperIn I e) (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (first : leading I .t (e 0) (e 0)=leading I .f (e 0) (e 0))
    (last : leading I .t (e 3) (e 3)=leading I .f (e 3) (e 3))
    (one : leading I .t (e 1) (e 1)≠leading I .f (e 1) (e 1))
    (two : leading I .t (e 2) (e 2)≠leading I .f (e 2) (e 2)) :
    ∀ r, ¬I.StrictlyOrients r := by
  intro r strict
  obtain ⟨_,f,t⟩ := strict_singleton_pair_positive_profile I e ht hw h00 first last one two strict
  have lower := (ordered_unequal_diagonal_trits ht hw 1 one).2 f.ne' t.ne'
  obtain ⟨d1,⟨fz,_,d0,_⟩|⟨_,tz,_,d2⟩⟩ :=
    strict_singleton_upper_profile_two_alternatives I e ht hw h00 first last one two strict
  · have upper (c : Fin 3) : leading I (mixedPadRight false c) (e 2) (e 2)=0 := by
      fin_cases c <;> first | exact d0 | exact d1 | exact fz
    exact no_strict_of_singleton_mixed_pad_f0_model I hw h00
      (singleton_mixed_pad_model I e ht first last lower false upper) r strict
  · have upper (c : Fin 3) : leading I (mixedPadRight true c) (e 2) (e 2)=0 := by
      fin_cases c <;> first | exact d1 | exact d2 | exact tz
    exact no_strict_of_singleton_mixed_pad_t0_model I hw h00
      (singleton_mixed_pad_model I e ht first last lower true upper) r strict

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_ordered_nppn_singletons
