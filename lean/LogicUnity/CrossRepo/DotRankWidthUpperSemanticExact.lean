import LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset
import LogicUnity.CrossRepo.BOPathProjectionOverhead

namespace LogicUnity.CrossRepo.DotRankWidthUpperSemanticExact
open Relation Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawCallOrder RawBLPWellFormed RawMacroLeaves
open RawRankCutCertificates RawLiteralReach
open BOPath BOPath.Projection DotRankWidthUpperSemanticReset
noncomputable section
private abbrev O := Ordinal.{0}

theorem height_le_calls {P : Pat} {a : O} (V : Valid P) (R : HasRankRaw P a) :
    height P≤calls P := by
  have H := (ranked_iff_reset V).mp ⟨a,R⟩
  induction H generalizing a with
  | intro P f IH =>
    rw [height_eq (.intro _ f),(Acc.intro P f).rank_eq]
    apply Ordinal.iSup_le
    intro Q
    have T := reset_strict Q.property
    have W := T.to_reflTransGen
    obtain ⟨b,_,B⟩ := rank_below_reaches R W
    have U := valid_path V W
    have L := IH Q Q.property U B
    apply Order.succ_le_of_lt
    exact ((height_eq ((Acc.intro P f).inv Q.property)).symm.trans_le L).trans_lt
      (calls_drop (raw_calls_accessible R) T)

private theorem absorb_eps {a : O} (E : ω^a=a) (G : ε₀<a) : ε₀*a=a := by
  have E' : (ω:O)^(ω^a)=a := by rw [E,E]
  have P : 0<ε₀ := by simpa [BOPath.Above.Words.cap_zero] using BOPath.Above.Words.cap_lt 0
  calc
    ε₀*a = ε₀*ω^(ω^a) := congrArg _ E'.symm
    _ = ω^(ω^a) := mul_omega0_opow_opow P (E'.symm ▸ G)
    _ = a := E'

/-- At a fixed point past epsilon-zero the semantic-reset tree must already
have at least the full raw rank, even though many syntactic faults were
removed. This is a lower constraint on any proposed upper invariant. -/
theorem fixed_point_height_lower {P : Pat} {a : O} (V : Valid P) (R : HasRankRaw P a)
    (E : ω^a=a) (G : ε₀<a) : a≤height P := by
  by_contra! H
  have L := (rank_semantic_bound V R).2
  have U := (mul_le_mul_right (Order.add_one_le_of_lt H) ε₀).trans_eq (absorb_eps E G)
  exact (not_lt_of_ge U) L

/-- Exact semantic reset height at every deletion-free stable limit root
of epsilon rank above epsilon-zero. Not confined to previously named
width-six examples. -/
theorem fixed_point_height_exact {P : Pat} {a : O} (V : Root P) (R : HasRankRaw P a)
    (L : case P=.limit) (E : ω^a=a) (G : ε₀<a) : height P=a :=
  le_antisymm ((height_le_calls V.valid R).trans_eq (calls_exact V R L))
    (fixed_point_height_lower V.valid R E G)

#print axioms height_le_calls
#print axioms fixed_point_height_exact

end
end LogicUnity.CrossRepo.DotRankWidthUpperSemanticExact
