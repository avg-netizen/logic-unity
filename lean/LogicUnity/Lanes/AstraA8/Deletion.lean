import LogicUnity.CrossRepo.RawPairEncoding

/-! An unused inserted row can block the thin call. Even an arbitrary
nonempty path of the thick pattern cannot produce enough rows. -/
namespace LogicUnity.Lanes.AstraA8.Deletion
open Relation LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawPairEncoding RawMacroLeaves

def prefixRows := encode [.root,.root,.root,.pair 3 5]
def thick := encode [.root,.root,.root,.pair 3 5,.pair 4 6,.pair 3 5]
def thin := encode [.root,.root,.root,.pair 3 5,.pair 3 5]
def child := encode [.root,.root,.root,.pair 3 5,.root,.pair 5 7]

def path : List Pat :=
  [thick.dropLast,prefixRows,encode [.root,.root,.root,.root],
    encode [.root,.root,.root],encode [.root,.root],encode [.root],base]

theorem next {P Q : Pat} (h : StepR rawStep Q P) (s : P∈thick::path) : Q∈path := by
  have tab : ∀ X∈thick::path, case X≠.limit ∧
      (rawStep X 0=none ∨ ∃ Y∈path,rawStep X 0=some Y) := by decide
  obtain ⟨c,d⟩ := tab _ s
  obtain ⟨i,e⟩ := h
  have iz : i=0 := by
    by_contra ne
    cases k : case P <;> simp [rawStep,k,ne] at e c
  subst i
  rcases d with h|⟨Y,h,a⟩
  · rw [h] at e; contradiction
  · rw [a] at e
    cases e; exact h

theorem deletion_obstruction :
    Valid thick ∧ Valid thin ∧ Ranked thick ∧ Ranked thin ∧
    thick=prefixRows++[([4,6,7,8],1),([3,5,8,9],1)] ∧
    7∉([3,5,8,9] : Row) ∧ thin=prefixRows++[([3,5,7,8],1)] ∧
    rawStep thin 0=some child ∧
    ∀ Q, TransGen (StepR rawStep) Q thick → Q.length<child.length := by
  refine ⟨encode_valid (by decide),encode_valid (by decide),
    pair_patterns_ranked _ (by decide),pair_patterns_ranked _ (by decide),
    by decide,by decide,by decide,by decide,?_⟩
  intro Q h
  have mem : Q∈path := by
    induction h using TransGen.head_induction_on with
    | single a => exact next a (by simp)
    | head a _ ih => exact next a (List.mem_cons_of_mem _ ih)
  exact (show ∀ X∈path,X.length<child.length by decide) _ mem

#print axioms deletion_obstruction
end LogicUnity.Lanes.AstraA8.Deletion
