import LogicUnity.CrossRepo.DotRankWidthUpperUnboundedLevels

namespace LogicUnity.CrossRepo.DotRankWidthUpperSupSeparation
open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw
open RankLinked
open DotRankWidthUpperSelfIndex (O)
open DotRankWidthUpperMetaAlgebra DotRankWidthUpperCatalogObstruction
open DotRankWidthUpperUnboundedLevels
noncomputable section

def generatedSup (L : List Meta) (u : O) : O := sSup {x | PlusGenerated L u x}

/-- The entire expanded grammar is separated from the linked
width-six supremum by a genuine ordinal gap. This is stronger than
an unattained individual rank or failure of a particular candidate
normal form. -/
theorem generated_sup_strict {L : List Meta} (A : CatalogSound L) (B : CatalogSem L)
    (W : CatalogThin 6 L) {u : O} (U : u<linkedSup 6) :
    generatedSup L u<linkedSup 6 := by
  obtain ⟨e,M,_,F⟩ := plus_grammar_obstruction A B W U
  exact (show generatedSup L u≤e from csSup_le' (fun _ X=>(F _ X).le)).trans_lt
    (lt_linkedSup le_rfl M)

/-- A single attained epsilon rank strictly exceeds the supremum of
ALL generated values, including arbitrary suprema of subfamilies
of those values. -/
theorem generated_gap_attained {L : List Meta} (A : CatalogSound L) (B : CatalogSem L)
    (W : CatalogThin 6 L) {u : O} (U : u<linkedSup 6) :
    ∃ e∈ranks 6, generatedSup L u<e ∧ ω^e=e :=
  below_eps le_rfl (generated_sup_strict A B W U)

theorem no_rank_majorant {L : List Meta} (A : CatalogSound L) (B : CatalogSem L)
    (W : CatalogThin 6 L) {u : O} (U : u<linkedSup 6) :
    ¬ ∀ (V : Pat) (a : O), Tape V a→Width 6 V→
      ∃ x,PlusGenerated L u x ∧ a≤x := by
  intro H
  obtain ⟨e,⟨V,T,WV⟩,_,P⟩ := plus_grammar_obstruction A B W U
  obtain ⟨x,X,Q⟩ := H V e T WV
  exact (P x X).not_ge Q

#print axioms generated_sup_strict
#print axioms generated_gap_attained
#print axioms no_rank_majorant

end
end LogicUnity.CrossRepo.DotRankWidthUpperSupSeparation
