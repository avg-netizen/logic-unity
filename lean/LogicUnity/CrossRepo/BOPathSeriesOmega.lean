import LogicUnity.CrossRepo.BOPathPositionTape
import LogicUnity.CrossRepo.BOPathSeriesTiers

/-!
# Exact comparison and transfinite cut bounds at position ω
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
open Above.Product RawTransientClosure
open Alexander313.Carlson (coreBound)
open Ordinal
variable {U V : Pat} {T : ℕ → Pat} {F : O → O}
open CarlsonRankedBetaCalculus

def tieredTapes := raising factorRows epsStep

noncomputable def tieredHeights := tierRanks (fun x=>ε_ x) coreBound

theorem tiered_chain : Chain tieredTapes tieredHeights :=
  tier_chain epsilon_jump factor_block core_power (by decide)

theorem tiered_stages : ClosedStages tieredHeights :=
  tier_stages base_step.normal eps_range _

abbrev tieredOrder := precedes tieredTapes

instance tiered_well : IsWellOrder ℕ tieredOrder := tiered_chain.well

theorem tiered_pr : PrimrecRel tieredOrder := tiered_chain.precedes_pr

theorem tiered_type : Ordinal.type tieredOrder = omegaHeight :=
  tiered_chain.exact_type.trans omega_height

noncomputable abbrev tieredPos (i : ℕ) := Ordinal.typein tieredOrder i

def tieredCode := reserve tieredTapes

theorem tieredCode_pr : Primrec₂ tieredCode := tiered_chain.reserve_pr

theorem tiered_le (i j : ℕ) :
    let m := max i j
    let k := m*m+m+2
    tieredCode i j ≤ k*k+k := tiered_chain.reserve_le i j

theorem tiered_rank (i j : ℕ) : veblen (tieredPos j) (tieredPos i) ≤ tieredPos (tieredCode i j) := by
  simp only [tieredPos,tiered_chain.exact_pos]
  exact tiered_chain.reserve_room tiered_stages le_rfl (tiered_chain.initial_room i j)

theorem tiered_free {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked tieredTapes (CInf (SigmaAt (tieredPos j))))) :
    Derivable (ranked tieredTapes (CInf ∅)) (Γ,tieredCode i j) := by
  rw [tieredPos,tiered_chain.exact_pos] at d
  exact tiered_chain.free tiered_stages d

theorem tiered_run {ξ : O} {Γ : Sequent} {r : List O} (p : ∀ y∈r, y ≤ tieredPos j)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked tieredTapes (CInf (SigmaAt (bands ξ r))))) :
    Derivable (ranked tieredTapes (CInf (SigmaAt ξ))) (Γ,tieredCode i j) := by
  simp only [tieredPos,tiered_chain.exact_pos] at p
  exact tiered_chain.run tiered_stages p d

end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.tiered_chain
#print axioms LogicUnity.CrossRepo.BOPath.Series.tiered_stages
#print axioms LogicUnity.CrossRepo.BOPath.Series.tiered_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.tiered_type
#print axioms LogicUnity.CrossRepo.BOPath.Series.tieredCode_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.tiered_le
#print axioms LogicUnity.CrossRepo.BOPath.Series.tiered_rank
#print axioms LogicUnity.CrossRepo.BOPath.Series.tiered_free
#print axioms LogicUnity.CrossRepo.BOPath.Series.tiered_run
