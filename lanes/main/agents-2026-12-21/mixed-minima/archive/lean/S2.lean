import LogicUnity.CrossRepo.RealizeTapePointwiseFifth
import LogicUnity.CrossRepo.RealizeTapePointwiseSlide
import LogicUnity.CrossRepo.PointerCoverParseTape
import LogicUnity.CrossRepo.BOPathArityDerivative

namespace LogicUnity.CrossRepo.RoadMixedMinima

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise
open AppDyadicCritical (Leveled sig sig_zero dyadic shiftWord)
open BOPath.Above.Product (stem Form Upper Linked factorRows)
open RawFrozenSuffixCopy (High)

variable {a b c d e t N k : ℕ} {xs ys : List ℕ} {P U : Pat}

theorem stem_valid : Valid stem := valid_iff_syntax.mpr (by decide)

/-- The three words read off an admitted chart of the stem, at one level. -/
theorem stem_words (h : Admitted stem [a,b,c,d,e]) (eN : e < N) :
    a < b ∧ b < c ∧ c < d ∧ d < e ∧
    (∃ u, sigN N u = a ∧ actN N u a = b ∧ actN N u b = c ∧ actN N u c = d) ∧
    (∃ w, sigN N w = a ∧ actN N w a = c ∧ actN N w b = d ∧ actN N w c = e) := by
  have o := h.sorted
  simp at o
  have g₁ : ∀ i ∈ [a,b,c,d], i < N := by simp; omega
  have g₂ : ∀ i ∈ [a,b,c,d,e], i < N := by simp; omega
  obtain ⟨u,⟨_,su⟩,ru⟩ := (witness_at g₁ 1).mp (h.rows ([0,1,2,3],1) (by decide))
  obtain ⟨w,⟨_,sw⟩,rw⟩ := (witness_at g₂ 2).mp (h.rows ([0,1,2,3,4],2) (by decide))
  exact ⟨by omega,by omega,by omega,by omega,
    ⟨u,su,ru 0 (by simp),ru 1 (by simp),ru 2 (by simp)⟩,
    ⟨w,sw,rw 0 (by simp),rw 1 (by simp),rw 2 (by simp)⟩⟩

/-- Applying the stride-two word to the orbit word gives a triple on the last three points. -/
theorem stem_derived (h : Admitted stem [a,b,c,d,e]) (eN : e < N) :
    ∃ v, sigN N v = c ∧ actN N v c = d ∧ actN N v d = e := by
  obtain ⟨_,_,_,_,⟨u,su,u₀,u₁,_⟩,⟨w,sw,w₀,w₁,w₂⟩⟩ := stem_words h eN
  refine ⟨.dot w u,by rw [sigN_app,su,w₀],?_,?_⟩
  · have i := actN_app N w u a
    rwa [w₀,u₀,w₁] at i
  · have i := actN_app N w u b
    rwa [w₁,u₁,w₂] at i

theorem stem_triple (h : Admitted stem [a,b,c,d,e]) : Triple c d e := by
  obtain ⟨_,_,cd,de,_,_⟩ := stem_words h (Nat.lt_succ_self e)
  exact (triple_iff (by omega) (by omega) (Nat.lt_succ_self e)).mpr
    (stem_derived h (Nat.lt_succ_self e))

/-- The truncated link row through positions 3 and 4 is realized on every chart of the stem. -/
theorem stem_link (h : Admitted stem [a,b,c,d,e]) (eN : e < N) :
    ∃ v, sigN N v = a ∧ actN N v a = d ∧ actN N v b = e := by
  obtain ⟨ab,bc,_,_,_,⟨w,sw,w₀,w₁,_⟩⟩ := stem_words h eN
  obtain ⟨v,sv,v₀,v₁⟩ := stem_derived h eN
  have fa : actN N v a = a := actN_fix (by rw [sv]; omega)
  have fb : actN N v b = b := actN_fix (by rw [sv]; omega)
  refine ⟨.dot v w,by rw [sigN_app,sw,fa],?_,?_⟩
  · have i := actN_app N v w a
    rwa [fa,w₀,v₀] at i
  · have i := actN_app N v w b
    rwa [fb,w₁,v₁] at i

end LogicUnity.CrossRepo.RoadMixedMinima
