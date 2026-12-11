import LogicUnity.Lanes.AstraC4.DirectionalFiniteEndPairModel
import LogicUnity.Lanes.AstraC4.NonpersistentSingularForms

/-! The entire singular finite actual-pair exclusion reduces to the
adjacent binary-neighbor balances and four nonadjacent directional
balances, without any new determinant assumptions. -/
namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

structure DirectionalFiniteExclusions (I : MatrixInterp 4) : Prop where
  adjQPN : ∀ a, a≠.fZero →
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .npnn) (zeroNeighborWord .npnn a) →
    ∀ r, ¬I.StrictlyOrients r
  adjNPQ : ∀ a, a≠.fZero →
    PadModelFor I 5 2 (fun _=>true) (zeroNeighborFeatures .nnpn) (zeroNeighborWord .nnpn a) →
    ∀ r, ¬I.StrictlyOrients r
  oppQPNr :
    PadModelFor I 5 2 (fun _=>true) (directionalFeatures 3 2) (DirectionalFiniteSide.qpn.word 3 .regular) →
    ∀ r, ¬I.StrictlyOrients r
  oppQPNt :
    PadModelFor I 5 2 (fun _=>true) (directionalFeatures 2 3) (DirectionalFiniteSide.qpn.word 2 .tZero) →
    ∀ r, ¬I.StrictlyOrients r
  oppNPQ : ∀ a, a≠.fZero →
    PadModelFor I 5 2 (fun _=>true) (directionalFeatures 3 2) (DirectionalFiniteSide.npq.word 3 a) →
    ∀ r, ¬I.StrictlyOrients r

private theorem distinct_singleton_f_regular (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o x : Fin 4) (pair : Fin 2 ↪ Fin 4)
    (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (notPair : x∉Set.range pair) (hf : (localDigit I o .f).det=0) :
    leading I .f x x≠0 :=
  singleton_binary_zero_regular_of_singular_pair I hw h00 hs o x
    (fun H=>notPair ((actual _).mp ⟨H.2,H.1⟩))
    (fun j h=>(outside x notPair j h).symm) hf

theorem no_strict_of_finite_singular_actual_pair_of_directional_exclusions (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0)
    (balances : DirectionalFiniteExclusions I)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4)
    (actual : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (sing : (localDigit I o .f).det=0 ∨ (localDigit I o .t).det=0)
    (finite : ¬(∀ k : ℕ, ∃ w : List Bool, k≤w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t-localDigit I o .f) w≠0)) :
    ∀ r, ¬I.StrictlyOrients r := by
  intro r hs
  have hf : (localDigit I o .f).det=0 := by
    by_contra f0
    exact finite (persistent_of_exactly_one_singular_binary_minor I hw h00 hs o pair actual
      (.inr ⟨f0,sing.resolve_left f0⟩))
  let F := (componentMinor I pair .f).mulVecLin
  let E := (componentMinor I pair .t).mulVecLin-F
  have side : F*E=0 ∨ E*F=0 := nonpersistent_singular_pair_direction I hw h00 hs o pair actual hf finite
  have sq : E*E=0 := nonpersistent_pair_binary_difference_square_zero I o pair actual finite
  rcases strict_actual_pair_end_patterns I hw h00 hs pair o actual outside with
    ⟨mid,last,⟨ord⟩,unequal,matching,_,_⟩|⟨first,mid,⟨ord⟩,matching,unequal,_,_⟩
  · have notPair : mid 0∉Set.range pair := by
      rintro ⟨j,e⟩
      have L := (ord.first_iff (pair j)).mpr ⟨j,rfl⟩
      rw [e,(ord.middle_iff (mid 0)).mpr ⟨0,rfl⟩] at L
      contradiction
    have reg := distinct_singleton_f_regular I hw h00 hs o (mid 0) pair actual outside notPair hf
    obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I pair mid last ord hw unequal
    rcases side with left|right
    · have ok : p≠.fZero := by
        intro e
        subst p
        exact reg (zp 2)
      exact balances.adjQPN p ok
        (qpn_finite_directional_pad_model I pair mid last ord matching p zp ⟨left,sq⟩) r hs
    · cases p
      · exact balances.oppQPNr
          (qpn_directional_right_affine_model I 3 2 (by decide) pair mid last ord matching .regular zp right sq) r hs
      · exact reg (zp 2)
      · exact balances.oppQPNt
          (qpn_directional_right_affine_model I 2 3 (by decide) pair mid last ord matching .tZero zp right sq) r hs
  · have notPair : mid 0∉Set.range pair := by
      rintro ⟨j,e⟩
      have L := (ord.last_iff (pair j)).mpr ⟨j,rfl⟩
      rw [e,(ord.middle_iff (mid 0)).mpr ⟨0,rfl⟩] at L
      contradiction
    have reg := distinct_singleton_f_regular I hw h00 hs o (mid 0) pair actual outside notPair hf
    obtain ⟨p,zp⟩ := PadZeroProfile.of_unequal_middle I first mid pair ord hw unequal
    have ok : p≠.fZero := by
      intro e
      subst p
      exact reg (zp 2)
    rcases side with left|right
    · exact balances.oppNPQ p ok
        (npq_directional_left_affine_model I 3 2 (by decide) first mid pair ord matching p zp left sq) r hs
    · exact balances.adjNPQ p ok
        (npq_finite_directional_pad_model I first mid pair ord matching p zp ⟨right,sq⟩) r hs

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.no_strict_of_finite_singular_actual_pair_of_directional_exclusions
