import LogicUnity.CrossRepo.DotRankWidthCompressionBank
import LogicUnity.CrossRepo.RankLinkedStable
import LogicUnity.CrossRepo.RawFrozenSuffixRank

namespace LogicUnity.CrossRepo.DotRankWidthCompressionPlacedBank
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableCopy
open LogicUnity.Lanes.AstraA2 RawFrozenSuffixCopy RawCallOrder
open LogicUnity.Lanes.AstraA6.BlockAmplification
open BOPath.Above BOPath.Above.Product ClaudeRank2Linked
open DotRankWidthCompressionBank
open DotRankWidthCompressionPrune (high_case_M)
open RawIsolatedProduct

def liftedTail (P : Pat) : Pat := BOPath.Above.leaf++P.map la
def placed (U P : Pat) : Pat := inflate U (liftedTail P)

theorem linked_form (P : Pat) : lam P=base++liftedTail P := by
  simp [lam,stem,liftedTail,List.append_assoc]

theorem tail_isolated {P : Pat} (V : Valid P) : Isolated (liftedTail P) :=
  isolated_append leaf_solid.iso (fun t m=>(lam_linked V t m).shell)

theorem placed_valid {U P : Pat} (VU : Valid U) (VP : Valid P) :
    Valid (placed U P) := inflate_valid VU ((linked_form P) ▸ lam_valid VP)

theorem placed_stable {U P : Pat} (VU : Valid U) (SU : Stable U)
    (VP : Valid P) (SP : Stable P) : Stable (placed U P) := by
  have L : Valid (base++liftedTail P) := (linked_form P) ▸ lam_valid VP
  have S : Stable (base++liftedTail P) := (linked_form P) ▸ lam_stable VP SP
  -- stable suffix placement follows from the same exact affine copying
  exact stable_after_copy L S VU.starts SU

theorem lift_linked_step {U P Q : Pat} (VU : Valid U) (SU : Stable U) (VP : Valid P)
    {m : ℕ} (E : rawStep (lam P) m=some (lam Q)) :
    rawStep (placed U P) m=some (placed U Q) := by
  rw [linked_form P,linked_form Q] at E
  obtain ⟨Z,H,F,_⟩ := lift_call VU SU ((linked_form P) ▸ lam_valid VP) (tail_isolated VP) E
  have T : liftedTail Q=Z := List.append_cancel_left H
  simpa only [placed,T] using F

theorem lift_linked_case {U P : Pat} (VU : Valid U) (VP : Valid P) :
    case (placed U P)=case (lam P) := by
  rw [linked_form P]
  apply same_case_above VU ((linked_form P) ▸ lam_valid VP) (tail_isolated VP)
  simp [liftedTail,BOPath.Above.leaf]

theorem bank_linked_M {n : ℕ} {D : Pat} (K : Bank n D) :
    case (lam (input n D))=.M ∧ M (lam (input n D))=some (lam (child n D)) := by
  have V := input_valid K
  have L : 2≤(before n D).length := by rw [before_len];unfold b;omega
  have N : (DotRankWidthUpperLive.drive (b n D)).1.length≠3 := by simp [DotRankWidthUpperLive.drive]
  have H : copied (lam (input n D))=some (lam (before n D++[DotRankWidthUpperLive.wake (b n D)])) := by
    unfold input
    rw [copied_up V L N,←input,copy_input]
    rfl
  constructor
  · rw [input,lam_snoc]
    apply high_case_M (lam_valid (before_valid K)) _ (by simpa only [input,lam_snoc,N,Option.map_some] using H)
    rw [la_long N]
    change 3≤6
    decide
  · rw [input,M_up V L N,←input,move K]
    rfl

/-- The arbitrary donor-bank generator is reusable above ANY stable
valid base prefix. All row placement and the M transition are literal.
This does not require any rank of the new base or generator. -/
theorem placed_bank_M {U D : Pat} {n : ℕ} (VU : Valid U) (SU : Stable U)
    (K : Bank n D) :
    case (placed U (input n D))=.M ∧
      M (placed U (input n D))=some (placed U (child n D)) := by
  obtain ⟨C,M⟩ := bank_linked_M K
  have A : rawStep (lam (input n D)) 0=some (lam (child n D)) := by simp [rawStep,C,M]
  have B := lift_linked_step VU SU (input_valid K) A
  have E := (lift_linked_case VU (input_valid K)).trans C
  exact ⟨E,by simpa [rawStep,E] using B⟩

/-- Replacing the base by a ranked larger prefix changes only the
additive starting rank, for this isolated placed generator. -/
theorem placed_rank {U P : Pat} {a z : Ordinal.{0}} (VU : Valid U) (SU : Stable U)
    (RU : HasRankRaw U z) (VP : Valid P) (RP : HasRankRaw (lam P) a) :
    HasRankRaw (placed U P) (z+a) := by
  exact (attach_suffix_rank VU SU RP (linked_form P) (lam_valid VP) (tail_isolated VP)).attach RU

#print axioms placed_bank_M
#print axioms placed_rank
end LogicUnity.CrossRepo.DotRankWidthCompressionPlacedBank
