import LogicUnity.CrossRepo.BOPathIndexGamma
import LogicUnity.CrossRepo.BOPathSeriesBands

/-!
# A primitive recursive comparison of exact type Γ_(C+1) and a uniform cut bound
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

def gammaTapes := rolling factorRows epsStep
noncomputable def gammaHeights := orbit (fun x=>ε_ x) coreBound

theorem gamma_chain : Chain gammaTapes gammaHeights :=
  orbit_chain base_step eps_range factor_block ⟨_,core_epsilon⟩ (by decide)

theorem gamma_stages : ClosedStages gammaHeights :=
  fun _ _ _ p q=>orbit_room base_step.normal eps_range _ p q

theorem gamma_sup : (⨆ n,gammaHeights n)=Γ_ (coreBound+1) := by
  have w : deriv (line (fun x=>ε_ x))=gamma := by
    rw [show (fun x : O=>ε_ x)=deriv (fun a=>(ω:O)^a) from funext epsilon_eq_deriv]
    exact LogicUnity.Lanes.AstraA6.diagonal_deriv_absorption (isNormal_opow one_lt_omega0)
      (by simp) (fun _ h=>h)
  have u := orbit_sup base_step.normal eps_range coreBound
  rw [w,core_gamma] at u
  exact u

abbrev gammaOrder := precedes gammaTapes

instance gamma_well : IsWellOrder ℕ gammaOrder := gamma_chain.well

theorem gamma_pr : PrimrecRel gammaOrder := gamma_chain.precedes_pr

theorem gamma_type : Ordinal.type gammaOrder = Γ_ (coreBound+1) :=
  gamma_chain.exact_type.trans gamma_sup

noncomputable abbrev gammaPos (i : ℕ) := Ordinal.typein gammaOrder i

def limitCode := reserve gammaTapes

theorem limit_pr : Primrec₂ limitCode := gamma_chain.reserve_pr

theorem limit_le (i j : ℕ) :
    let m := max i j
    let k := m*m+m+2
    limitCode i j ≤ k*k+k := gamma_chain.reserve_le i j

theorem limit_rank (i j : ℕ) : veblen (gammaPos j) (gammaPos i) ≤ gammaPos (limitCode i j) := by
  simp only [gammaPos,gamma_chain.exact_pos]
  exact gamma_chain.reserve_room gamma_stages le_rfl (gamma_chain.initial_room i j)

theorem gamma_free {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked gammaTapes (CInf (SigmaAt (gammaPos j))))) :
    Derivable (ranked gammaTapes (CInf ∅)) (Γ,limitCode i j) := by
  rw [gammaPos,gamma_chain.exact_pos] at d
  exact gamma_chain.free gamma_stages d

theorem gamma_run {ξ : O} {Γ : Sequent} {r : List O} (p : ∀ y∈r, y ≤ gammaPos j)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked gammaTapes (CInf (SigmaAt (bands ξ r))))) :
    Derivable (ranked gammaTapes (CInf (SigmaAt ξ))) (Γ,limitCode i j) := by
  simp only [gammaPos,gamma_chain.exact_pos] at p
  exact gamma_chain.run gamma_stages p d


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.gamma_chain
#print axioms LogicUnity.CrossRepo.BOPath.Series.gamma_stages
#print axioms LogicUnity.CrossRepo.BOPath.Series.gamma_sup
#print axioms LogicUnity.CrossRepo.BOPath.Series.gamma_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.gamma_type
#print axioms LogicUnity.CrossRepo.BOPath.Series.limit_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.limit_le
#print axioms LogicUnity.CrossRepo.BOPath.Series.limit_rank
#print axioms LogicUnity.CrossRepo.BOPath.Series.gamma_free
#print axioms LogicUnity.CrossRepo.BOPath.Series.gamma_run
