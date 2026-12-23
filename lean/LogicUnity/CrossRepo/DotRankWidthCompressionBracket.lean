import LogicUnity.CrossRepo.DotRankWidthCompressionNecessary

namespace LogicUnity.CrossRepo.DotRankWidthCompressionBracket
open LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA2
open DotRankWidthCompressionColumns DotRankWidthCompressionPrune
open DotRankWidthCompressionPruneBound DotRankWidthCompressionLiveBound
open DotRankWidthCompressionNecessary

/-- Optimal same-cut, same-copy terminal width, up to an additive six.
No ranks or bounded number of rows are assumed. -/
theorem terminal_bracket {P Q : Pat} {r : Row×ℕ}
    (VP : Valid P) (V : RowAt (P.length+1) r)
    (ST : Stable (P++[r])) (High : 3≤r.1.headD 0)
    (C : copied (P++[r])=some Q) :
    ∃ s : Row×ℕ, RowAt (P.length+1) s ∧ Stable (P++[s]) ∧
      cutLo s=cutLo r ∧ cutHi s=cutHi r ∧
      2*(liveExternal P r).toFinset.card+2≤s.1.length ∧
      s.1.length≤2*(liveExternal P r).toFinset.card+8 ∧
      copied (P++[s])=some Q ∧ M (P++[s])=M (P++[r]) ∧
      (∀ b : Ordinal.{0}, HasRankRaw (P++[s]) b ↔ HasRankRaw (P++[r]) b) := by
  obtain ⟨A,J,N,T,E⟩ := as_rig V
  subst r
  by_cases H : 2≤A.length
  · let r := rig A J (P.length+1)
    let live := liveNames (P++[r]) r
    let s := rig (selectPairs A live) J (P.length+1)
    have U : RowAt (P.length+1) s := selected_row H T V
    have K : copied (P++[s])=some Q := selected_copy VP H T V C
    have Cuts : cutLo s=cutLo r ∧ cutHi s=cutHi r := selected_cuts H
    have B : s.1.length≤2*(liveExternal P r).toFinset.card+8 := by
      change (rig (selectPairs A live) J (P.length+1)).1.length≤_
      rw [external_selection V]
      exact width_selected H T V _
    have Lower := width_necessary VP.base_len V U Cuts.1 Cuts.2 C K
    have Len := U.nontrivial
    refine ⟨s,U,selected_stable VP H T V ST,Cuts.1,Cuts.2,by omega,B,K,?_,?_⟩
    · unfold M
      rw [K,C]
    · intro b
      exact (selected_rank (b:=b) VP H T V High C).symm
  · have L := width_necessary VP.base_len V V rfl rfl C C
    have R := V.nontrivial
    refine ⟨rig A J (P.length+1),V,ST,rfl,rfl,by omega,?_,C,rfl,fun _=>Iff.rfl⟩
    rw [rig_len]
    omega

#print axioms terminal_bracket
end LogicUnity.CrossRepo.DotRankWidthCompressionBracket
