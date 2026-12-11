import LogicUnity.Lanes.AstraC4.DirectionalFinitePairReduction
import LogicUnity.Lanes.AstraC4.RegularFiniteSharedPadModel

/-! Determinant and support analysis dispatches the entire finite
actual-pair residual to exact adjacent and directional balances.
No certificate-search outcome is assumed in the structure theorems. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

structure MatchingFiniteExclusions (I : MatrixInterp 4) : Prop where
  qpn : ∀ p, PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .npnn) (zeroNeighborWord .npnn p) →
    ∀ r, ¬I.StrictlyOrients r
  npq : ∀ p, PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .nnpn) (zeroNeighborWord .nnpn p) →
    ∀ r, ¬I.StrictlyOrients r

def RegularFiniteExclusions (I : MatrixInterp 4) : Prop :=
  ∀ (side : FinitePairSide) (p : PadZeroProfile), ∃ k j : ℕ, k+j=5 ∧
    (PadModelFor I 5 2 (fun _=>true) (regularFiniteFeatures side k j) (regularFiniteWord side k p) →
      ∀ r, ¬I.StrictlyOrients r)

theorem no_strict_of_finite_actual_pair_of_certificates (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (matchBalances : MatchingFiniteExclusions I) (singBalances : DirectionalFiniteExclusions I)
    (regBalances : RegularFiniteExclusions I)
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
    have f : (localDigit I o .f).det≠0 := fun z=>sing (Or.inl z)
    have share : TritWordSharing I pair :=
      nonpersistent_regular_actual_pair_trit_words I hw h00 hs o pair actual f matchPair finite
    rcases strict_actual_pair_end_patterns I hw h00 hs pair o actual outside with
      ⟨mid,last,⟨order⟩,unequal,matching,_,_⟩|⟨first,mid,⟨order⟩,matching,unequal,_,_⟩
    · obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I pair mid last order hw unequal
      obtain ⟨k,j,sz,B⟩ := regBalances .qpn p
      exact B (qpn_regular_finite_shared_pad_model I k j sz pair mid last order o actual
        finite matching share p zp) r hs
    · obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I first mid pair order hw unequal
      obtain ⟨k,j,sz,B⟩ := regBalances .npq p
      exact B (npq_regular_finite_shared_pad_model I k j sz first mid pair order o actual
        finite matching share p zp) r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_actual_pair_of_certificates
