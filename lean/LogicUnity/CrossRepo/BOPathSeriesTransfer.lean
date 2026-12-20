import LogicUnity.CrossRepo.BOPathSeriesInput

/-!
# The input height itself suffices

One application of the ordinal cut reduction has a total primitive
recursive bound between the two tape orders. It needs no extra
argument for the root or for a modulus of approximation.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

open CarlsonRankedBetaCalculus
open Above (tape power)
open Alexander313.Carlson (coreBound)

def translate (i : ℕ) := output (stage i)

theorem translate_pr : Primrec translate := output_pr.comp stage_pr

theorem budget (i : ℕ) :
    let k := i*i+i+1
    translate i ≤ k*k+k := by
  dsimp only
  have s : stage i ≤ i*i+i :=
    (Nat.unpair_left_le _).trans ((domain.bounds i).2.trans_eq (baseCode_eq i))
  have l := baseCode_mono.monotone (Nat.succ_le_succ s)
  rw [baseCode_eq,baseCode_eq] at l
  exact (atRoot_bound _).2.trans l

theorem raise_bound (i : ℕ) : (ω : O) ^ startPos i ≤ height (translate i) :=
  ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone (stage_bound i)).trans_eq
    (above_bound _)

theorem transfer {ξ : O} {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked inputs (CInf (SigmaAt (ξ+1))))) :
    Derivable (ranked tape (CInf (SigmaAt ξ))) (Γ,translate i) := by
  have a : Derivable (CInfOrd (SigmaAt (ξ+1))) (Γ,startPos i) := by
    rw [startPos,domain.exact_pos]
    exact (domain.pseudo _ _ _).mp d
  obtain ⟨P,k,t⟩ := Notation.ranked_step.mp (cut_elimination_single ξ _ _ a)
  refine (proof_at _ _ _).mpr (Notation.ranked_step.mpr ⟨P,k,fun s m => ?_⟩)
  obtain ⟨j,l,b⟩ := t s m
  exact ⟨j,l.trans_le (raise_bound i),b⟩

theorem cut_free {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked inputs (CInf (SigmaAt 1)))) :
    Derivable (ranked tape (CInf ∅)) (Γ,translate i) := by
  rw [← sigmaAt_zero_eq_empty]
  exact transfer (ξ:=0) (by simpa using d)


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.translate_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.budget
#print axioms LogicUnity.CrossRepo.BOPath.Series.raise_bound
#print axioms LogicUnity.CrossRepo.BOPath.Series.transfer
#print axioms LogicUnity.CrossRepo.BOPath.Series.cut_free
