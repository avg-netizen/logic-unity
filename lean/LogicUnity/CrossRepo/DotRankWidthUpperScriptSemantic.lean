import LogicUnity.CrossRepo.DotRankWidthUpperScriptCompare
import LogicUnity.CrossRepo.DotRankWidthUpperFaultExample

namespace LogicUnity.CrossRepo.DotRankWidthUpperScriptSemantic
open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawPointerWords RawNodeProjection RawPointerAccessible
open RawBLPWellFormed RawAffineProjection
open PointerCover.Stack
open DotRankWidthUpperLive DotRankWidthUpperFaultExample DotRankWidthUpperScriptCompare
noncomputable section

theorem semantic_drop {n : ℕ} (N : 0<n) {a b : K}
    (A : HasRankRaw (shadow (input n)) a) (B : HasRankRaw (shadow (child n)) b) : b<a := by
  have E : decode (shadow (input n))=oldWord n := by
    rw [old_word]
    simp [oldWord,oldTail,DotRankWidthUpperLive.b]
  have F : decode (shadow (child n))=newWord n := by
    rw [new_word]
    simp [newWord,newTail,List.append_assoc]
  have V := shadow_valid (valid_input n)
  have U := shadow_valid (M_valid (valid_input n) (move n))
  have P : encode (oldWord n)=shadow (input n) := E ▸ encode_decode V (shadow_pure (valid_input n))
  have Q : encode (newWord n)=shadow (child n) :=
    F ▸ encode_decode U (shadow_pure (M_valid (valid_input n) (move n)))
  have I := exact_size (encode_valid_iff.mp (P.symm ▸ V)) (P.symm ▸ A)
  have J := exact_size (encode_valid_iff.mp (Q.symm ▸ U)) (Q.symm ▸ B)
  exact J ▸ I ▸ rank_script_drop N

/-- Uniform false positives of shadowFits: at every positive rail length
the literal M call fails the pointer test, but its actual shadow ranks
strictly decrease. Both ranks are supplied by the pure rank theorem. -/
theorem semantic_false_positive {n : ℕ} (N : 0<n) :
    shadowFits (input n) (child n)=false ∧
      ∃ a b : K, HasRankRaw (shadow (input n)) a ∧
        HasRankRaw (shadow (child n)) b ∧ b<a := by
  obtain ⟨a,A⟩ := pure_ranked _ (shadow_valid (valid_input n)) (shadow_pure (valid_input n))
  have V := M_valid (valid_input n) (move n)
  obtain ⟨b,B⟩ := pure_ranked _ (shadow_valid V) (shadow_pure V)
  exact ⟨live_fault N,a,b,A,B,semantic_drop N A B⟩

#print axioms semantic_drop
#print axioms semantic_false_positive

end
end LogicUnity.CrossRepo.DotRankWidthUpperScriptSemantic
