import LogicUnity.CrossRepo.RawIsolatedProduct

/-! Two fixed literal patterns delimit the exact BO question.
The first has the supremum of the compact gains; the second
represents that supremum multiplied by ω. The ordinal-series
criterion decides which rank is BO's, without a named-ordinal
assumption. -/
namespace LogicUnity.CrossRepo.BOLiteralRankAlternatives

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawIsolatedProduct
open BOGainLimit BOGainSeriesValue
open scoped Ordinal Classical

def gainBody : Pat :=
  [nodeRow 0 3,nodeRow 3 4,([3,4,5,6],1),rooted 6,([5,6,7,8],1),nodeRow 6 8]

theorem body_eq : base++gainBody=gainLimit := by decide

theorem body_isolated : Isolated gainBody := by
  intro r m
  simp only [gainBody,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .root (z:=[3,4]) rfl (by simp [High])
  · exact .node (z:=[3,4,5]) rfl (by simp [High])
  · exact .high (by simp [High])
  · exact .high (by simp [High,rooted])
  · exact .high (by simp [High])
  · exact .node (z:=[6,8,9]) rfl (by simp [High])

def gainLimitTimesOmega : Pat := omegaPointer gainBody

theorem product_rank : HasRankRaw gainLimitTimesOmega (ν*ω) := by
  have v : Valid (base++gainBody) := valid_iff_syntax.mpr (by decide)
  have s : Stable (base++gainBody) := by
    rw [body_eq,gainLimit]
    exact stable_append_unsuitable (compact_stable 1) (by decide)
  exact omega_pointer_rank (show 0<gainBody.length by decide) v s body_isolated
    (body_eq.symm ▸ compact_rank)

theorem literal_alternatives :
    ∃ P∈[gainLimit,gainLimitTimesOmega],∀ a, HasRankRaw Named.bo a ↔ HasRankRaw P a := by
  by_cases hit : ∃ n,ν ≤ BOCutSeries.gain n+BOCutSeries.gain n
  · refine ⟨gainLimitTimesOmega,by simp,fun a=>?_⟩
    have rank : HasRankRaw Named.bo (ν*ω) := by simpa only [if_pos hit] using exact_bo_rank
    exact ⟨fun h=>hasRankRaw_unique rank h ▸ product_rank,
      fun h=>hasRankRaw_unique product_rank h ▸ rank⟩
  · refine ⟨gainLimit,by simp,fun a=>?_⟩
    have rank : HasRankRaw Named.bo ν := by simpa only [if_neg hit] using exact_bo_rank
    exact ⟨fun h=>hasRankRaw_unique rank h ▸ compact_rank,
      fun h=>hasRankRaw_unique compact_rank h ▸ rank⟩

#print axioms literal_alternatives
end LogicUnity.CrossRepo.BOLiteralRankAlternatives
