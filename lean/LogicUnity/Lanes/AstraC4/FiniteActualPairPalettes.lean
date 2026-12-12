import LogicUnity.Lanes.AstraC4.FiniteActualPairReduction
import LogicUnity.Lanes.AstraC4.FiniteQPNFullPalette

/-! Glue the narrow or full pad palettes to the actual regular end
pair, retaining the original matching and singular residuals. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

structure RegularFinitePaletteExclusions (I : MatrixInterp 4) : Prop where
  qpnR : PadModelFor I 5 3 (fun _=>true) (QPNFullPalette.features 2 3)
    (QPNFullPalette.padWord 2 .regular) → ∀ r, ¬ I.StrictlyOrients r
  qpnF : PadModelFor I 5 2 (fun _=>true) (paletteFeatures .qpn (binarySharedPalette 0) 2 3)
    (paletteWord .qpn (binarySharedPalette 0) 2 .fZero) → ∀ r, ¬ I.StrictlyOrients r
  qpnT : PadModelFor I 5 3 (fun _=>true) (QPNFullPalette.features 2 3)
    (QPNFullPalette.padWord 2 .tZero) → ∀ r, ¬ I.StrictlyOrients r
  npqR : PadModelFor I 5 2 (fun _=>true) (paletteFeatures .npq (binarySharedPalette 0) 2 3)
    (paletteWord .npq (binarySharedPalette 0) 2 .regular) → ∀ r, ¬ I.StrictlyOrients r
  npqF : PadModelFor I 5 2 (fun _=>true) (paletteFeatures .npq (binarySharedPalette 1) 3 2)
    (paletteWord .npq (binarySharedPalette 1) 3 .fZero) → ∀ r, ¬ I.StrictlyOrients r
  npqT : PadModelFor I 5 2 (fun _=>true) (paletteFeatures .npq (binarySharedPalette 2) 3 2)
    (paletteWord .npq (binarySharedPalette 2) 3 .tZero) → ∀ r, ¬ I.StrictlyOrients r

theorem no_strict_of_regular_finite_actual_pair_of_palette_exclusions (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) (reg : RegularFinitePaletteExclusions I)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (hf : (localDigit I o .f).det≠0)
    (neq : (componentMinor I pair .t).mulVecLin≠(componentMinor I pair .f).mulVecLin)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    ∀ r, ¬I.StrictlyOrients r := by
  intro r hs
  have share : TritWordSharing I pair :=
    nonpersistent_regular_actual_pair_trit_words I hw h00 hs o pair hc hf neq finite
  have binary (a : Fin 3) := nonpersistent_binarySharedPalette_agrees I o pair a hc finite
  rcases strict_actual_pair_end_patterns I hw h00 hs pair o hc outside with
    ⟨mid,last,⟨order⟩,unequal,matching,_,_⟩|⟨first,mid,⟨order⟩,matching,unequal,_,_⟩
  · obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I pair mid last order hw unequal
    cases p with
    | regular => exact reg.qpnR (QPNFullPalette.model I 2 3 pair mid last order o hc finite matching share _ zp) r hs
    | fZero => exact reg.qpnF (qpn_finite_palette_pad_model I 2 3 _ pair mid last order o hc finite matching (binary 0) _ zp) r hs
    | tZero => exact reg.qpnT (QPNFullPalette.model I 2 3 pair mid last order o hc finite matching share _ zp) r hs
  · obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I first mid pair order hw unequal
    cases p with
    | regular => exact reg.npqR (npq_finite_palette_pad_model I 2 3 _ first mid pair order o hc finite matching (binary 0) _ zp) r hs
    | fZero => exact reg.npqF (npq_finite_palette_pad_model I 3 2 _ first mid pair order o hc finite matching (binary 1) _ zp) r hs
    | tZero => exact reg.npqT (npq_finite_palette_pad_model I 3 2 _ first mid pair order o hc finite matching (binary 2) _ zp) r hs

theorem no_strict_of_finite_actual_pair_of_palette_exclusions (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1≤I.mat a 0 0)
    (matchBalances : MatchingFiniteExclusions I) (singBalances : DirectionalFiniteExclusions I)
    (reg : RegularFinitePaletteExclusions I)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4)
    (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    ∀ r, ¬I.StrictlyOrients r := by
  intro r hs
  by_cases matchPair : (componentMinor I pair .t).mulVecLin=(componentMinor I pair .f).mulVecLin
  · rcases strict_actual_pair_end_patterns I hw h00 hs pair o actual outside with
      ⟨mid,last,⟨order⟩,unequal,matching,_,_⟩|⟨first,mid,⟨order⟩,matching,unequal,_,_⟩
    · obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I pair mid last order hw unequal
      exact matchBalances.qpn p (qpn_matching_pair_pad_model I pair mid last order matching matchPair p zp) r hs
    · obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I first mid pair order hw unequal
      exact matchBalances.npq p (npq_matching_pair_pad_model I first mid pair order matching matchPair p zp) r hs
  · by_cases sing : (localDigit I o .f).det=0 ∨ (localDigit I o .t).det=0
    · exact no_strict_of_finite_singular_actual_pair_of_directional_exclusions I hw h00 singBalances
        o pair actual outside sing finite r hs
    · exact no_strict_of_regular_finite_actual_pair_of_palette_exclusions I hw h00 reg o pair actual outside
        (fun z=>sing (Or.inl z)) matchPair finite r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_actual_pair_of_palette_exclusions
