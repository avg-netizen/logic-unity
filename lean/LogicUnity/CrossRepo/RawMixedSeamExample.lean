import LogicUnity.CrossRepo.RawDoubleOverlapAttach
import LogicUnity.CrossRepo.BOLiteralRankAlternatives

/-! The broader literal cut-erasure theorem applies to the
nonnative double-overlap tape, not just BO's all-high donor.
Consequently isolated repeats and the dyadic pointer work
on it as well, with the actual mixed row in every copy. -/
namespace LogicUnity.CrossRepo.RawMixedSeamExample

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8.Wide.Excess
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier
open RawFrozenSuffixCopy RawIsolatedProduct RawDoubleOverlapAttach
open scoped Ordinal

private abbrev O := Ordinal.{0}

def mixedBody : Pat := outside805.drop 2

theorem mixedBody_eq : base++mixedBody=outside805 := rfl

theorem mixedBody_isolated : Isolated mixedBody := by
  intro r h
  change r∈[([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,5,6],2),
    ([0,1,2,3,4,5,6,7],3),([3,4,5,7,8],2)] at h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact .root (z:=[3,4]) rfl (by simp [High])
  · exact .node (z:=[3,4,5]) rfl (by simp [High])
  · exact .root (z:=[5,6]) rfl (by simp [High])
  · exact .mixed (z:=[3,4,5,6,7]) (by decide) (by decide) (by simp [High])
  · exact .high (by simp [High])

theorem mixedBody_stable : Stable (base++mixedBody) := by
  have e : base++mixedBody=outsideOver base := rfl
  rw [e]
  exact outsideOver_stable (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))

theorem mixedBody_valid : Valid (base++mixedBody) := valid_iff_syntax.mpr (by decide)

theorem mixedBody_relative {U : Pat} (v : Valid U) (s : Stable U) :
    RawPrefixRelativeRank.Relative U (inflate U mixedBody) (ω*ω) :=
  attach_suffix_rank v s RawOutside805Rank.outside805_exact_rank
    mixedBody_eq.symm (mixedBody_eq ▸ mixedBody_valid) mixedBody_isolated

theorem mixedBody_attach {U : Pat} {a : O} (v : Valid U) (s : Stable U)
    (r : HasRankRaw U a) : HasRankRaw (inflate U mixedBody) (a+ω*ω) :=
  (mixedBody_relative v s).attach r

theorem mixedBody_product :
    HasRankRaw (omegaPointer mixedBody) ((ω*ω)*ω) :=
  omega_pointer_rank (by decide) mixedBody_valid mixedBody_stable mixedBody_isolated
    (mixedBody_eq.symm ▸ RawOutside805Rank.outside805_exact_rank)

#print axioms mixedBody_relative
#print axioms mixedBody_product
end LogicUnity.CrossRepo.RawMixedSeamExample
