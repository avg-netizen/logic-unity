import LogicUnity.CrossRepo.BOPathSeriesPowerOrder

/-!
# Two cut reductions at the cost of one change of stage

The intermediate root is already named by its own canonical
code. Recovering its stage and changing the root family introduces
no second stage increase.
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

open CarlsonRankedBetaCalculus Ordinal
open Above (tape)
open Above.Product (tower)

def twice (i : ℕ) := send tape tower (translate i)

theorem twice_pr : Primrec twice := (system.send_pr powers).comp translate_pr

theorem twice_eq (i : ℕ) : twice i = rootNumber tower (stage i+1) := by
  simp [twice,translate,output,send,origin,atRoot_spec,baseCode]

theorem twice_budget (i : ℕ) :
    let k := i*i+i+1
    twice i ≤ k*k+k := by
  dsimp only
  rw [twice_eq]
  have s : stage i ≤ i*i+i :=
    (Nat.unpair_left_le _).trans ((domain.bounds i).2.trans_eq (baseCode_eq i))
  have d := (powers.bounds (rootNumber tower (stage i+1))).1
  rw [powers.root_sel] at d
  exact (d.trans (baseCode_mono.monotone (Nat.succ_le_succ s))).trans_eq (baseCode_eq _)

theorem twice_rank (i : ℕ) :
    (ω:O)^((ω:O)^startPos i) ≤ Ordinal.typein nextOrder (twice i) := by
  have h := raise_bound i
  rw [height,position] at h
  rw [powers.exact_pos]
  exact ((isNormal_opow one_lt_omega0).monotone h).trans (system.send_height powers raises _)

theorem double {ξ : O} {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked inputs (CInf (SigmaAt (ξ+1+1))))) :
    Derivable (ranked tower (CInf (SigmaAt ξ))) (Γ,twice i) := by
  apply system.reduce powers raises
  exact (system.pseudo _ _ _).mpr ((system.proof _ _ _).mp (transfer d))

theorem two_cut_free {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked inputs (CInf (SigmaAt 2)))) :
    Derivable (ranked tower (CInf ∅)) (Γ,twice i) := by
  rw [← sigmaAt_zero_eq_empty]
  exact double (ξ:=0) (by simpa [one_add_one_eq_two] using d)


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.twice_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.twice_eq
#print axioms LogicUnity.CrossRepo.BOPath.Series.twice_budget
#print axioms LogicUnity.CrossRepo.BOPath.Series.twice_rank
#print axioms LogicUnity.CrossRepo.BOPath.Series.double
#print axioms LogicUnity.CrossRepo.BOPath.Series.two_cut_free
