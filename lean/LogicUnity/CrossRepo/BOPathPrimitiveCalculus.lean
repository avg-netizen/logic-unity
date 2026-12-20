import LogicUnity.CrossRepo.BOPathPrimitiveOrder
import LogicUnity.CrossRepo.BOPathReversal

/-!
# Proofs at natural-number heights with a total cut-free bound

The enumeration gives exactly the derivations on canonical BO paths.
For actual infinitary proofs the existence of the output derivation
is certified. The numeric height transformation is primitive recursive.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open Notation CarlsonRankedBetaCalculus

theorem eliminateAt_pr : Primrec₂ eliminateAt := by
  have f := Primrec.ite (Primrec.eq.comp (valid_pr.comp (fst (β:=ℕ))) (const true))
    (Primrec.ite (Primrec.eq.comp (valid_pr.comp snd) (const true))
      (option_some.comp output_primitive) (const none)) (const none)
  apply f.to₂.of_eq
  intro i j
  by_cases h : valid i = true
  · by_cases g : valid j = true
    · simpa [h,g] using (output_correct ⟨i,h⟩ ⟨j,g⟩).1.symm
    simp [eliminateAt,h,g]
  simp [eliminateAt,h]

def height (i j : ℕ) := index (output (address i) (address j))

theorem height_pr : Primrec₂ height :=
  index_pr.comp (output_primitive.comp (address_pr.comp fst) (address_pr.comp snd))

theorem height_eq (i j : ℕ) : code (height i j) = (code i).ceiling (code j) := by
  change code (index (output (code i).num (code j).num)) = _
  rw [output_eq,code_index]

variable {S : Type*}

def numeric (C : RuleSystem S) := RankedProd C precedes

theorem numeric_iff (C : RuleSystem S) (s : S) (i : ℕ) :
    Derivable (numeric C) (s,i) ↔ Derivable (onCodes C) (s,code i) := by
  induction i using wf.induction generalizing s with
  | h i ih =>
    unfold numeric onCodes
    rw [ranked_step,ranked_step]
    constructor
    · rintro ⟨P,k,t⟩
      refine ⟨P,k,fun p m => ?_⟩
      obtain ⟨j,l,a⟩ := t p m
      exact ⟨code j,l,(ih j l p).mp a⟩
    rintro ⟨P,k,t⟩
    refine ⟨P,k,fun p m => ?_⟩
    obtain ⟨d,l,a⟩ := t p m
    rw [← code_index d] at a l
    exact ⟨index d.num,l,(ih _ l p).mpr a⟩

theorem pseudo_numeric (C : RuleSystem S) (s : S) (i : ℕ) :
    (s,i) ∈ PseudoderivableSet (numeric C) ↔
      (s,code i) ∈ PseudoderivableSet (onCodes C) := by
  unfold numeric
  rw [pseudoderivableSet_rankedProd_eq_derivableSet C wf,pseudo]
  exact numeric_iff C s i

theorem normalize {Γ : Sequent} {i j : ℕ}
    (h : (Γ,i) ∈ PseudoderivableSet (numeric (CInf (SigmaAt (Ordinal.typein precedes j))))) :
    Derivable (numeric (CInf ∅)) (Γ,height i j) := by
  rw [measure,pseudo_numeric] at h
  rw [numeric_iff,height_eq]
  exact effective_cut_free h

theorem consistent (cuts : Set IFormula) (i : ℕ) :
    (∅,i) ∉ PseudoderivableSet (numeric (CInf cuts)) :=
  (Semantics.wf_iff _ cuts).mp wf i


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.eliminateAt_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.height_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.height_eq
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.numeric_iff
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.pseudo_numeric
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.normalize
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.consistent
