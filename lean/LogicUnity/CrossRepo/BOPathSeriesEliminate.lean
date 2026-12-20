import LogicUnity.CrossRepo.BOPathSeriesProofs

/-!
# A quantified cut step beyond C

The height formula fits in the numeric order exactly below C+ε₀.
For an input certified to have height at most C plus tower n,
the next literal root suffices.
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
open Above (tape power top)
open Alexander313.Carlson (coreBound)

noncomputable abbrev height (i : ℕ) := Ordinal.typein below i

theorem covered : (∃ n, height n = a) ↔ a < top := by
  simp only [height,position,← Above.sup_size]
  exact ⟨by rintro ⟨n,rfl⟩; exact system.val_lt n,system.onto⟩

theorem represented : (∃ n, height n = (ω : O) ^ a) ↔ a < cutoff :=
  covered.trans range_iff

theorem proof_at (C : RuleSystem Sequent) (Γ : Sequent) (i : ℕ) :
    Derivable (ranked tape C) (Γ,i) ↔
    Derivable (RankedProd C ((· < ·) : O → O → Prop)) (Γ,height i) := by
  rw [height,position]
  exact system.proof C Γ i

theorem lower_cut {ξ : O} {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked tape (CInf (SigmaAt (ξ+1)))))
    (l : (ω : O) ^ height i ≤ height j) :
    Derivable (ranked tape (CInf (SigmaAt ξ))) (Γ,j) := by
  have a : Derivable (CInfOrd (SigmaAt (ξ+1))) (Γ,height i) := by
    rw [height,position]
    exact (system.pseudo _ _ _).mp d
  have r := cut_elimination_single ξ _ Γ a
  obtain ⟨P,q,t⟩ := Notation.ranked_step.mp r
  refine (proof_at _ _ _).mpr (Notation.ranked_step.mpr ⟨P,q,fun s m => ?_⟩)
  obtain ⟨v,k,b⟩ := t s m
  exact ⟨v,k.trans_le l,b⟩

theorem exact_step {ξ : O} {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked tape (CInf (SigmaAt (ξ+1))))) :
    (∃ j, height j = (ω:O)^height i ∧
      Derivable (ranked tape (CInf (SigmaAt ξ))) (Γ,j)) ↔ height i < cutoff := by
  constructor
  · rintro ⟨j,e,_⟩
    exact represented.mp ⟨_,e⟩
  intro l
  obtain ⟨j,e⟩ := represented.mpr l
  exact ⟨_,e,lower_cut d e.ge⟩

def output (n : ℕ) := atRoot (n+1)

theorem output_pr : Primrec output := atRoot_pr.comp Primrec.succ

theorem uniform {ξ : O} {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked tape (CInf (SigmaAt (ξ+1)))))
    (l : height i ≤ coreBound + power n) :
    Derivable (ranked tape (CInf (SigmaAt ξ))) (Γ,output n) :=
  lower_cut d (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone l).trans_eq (above_bound n))

theorem normalize {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked tape (CInf (SigmaAt 1))))
    (l : height i ≤ coreBound + power n) :
    Derivable (ranked tape (CInf ∅)) (Γ,output n) := by
  rw [← sigmaAt_zero_eq_empty]
  exact uniform (ξ:=0) (by simpa using d) l


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.covered
#print axioms LogicUnity.CrossRepo.BOPath.Series.represented
#print axioms LogicUnity.CrossRepo.BOPath.Series.lower_cut
#print axioms LogicUnity.CrossRepo.BOPath.Series.exact_step
#print axioms LogicUnity.CrossRepo.BOPath.Series.output_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.uniform
#print axioms LogicUnity.CrossRepo.BOPath.Series.normalize
