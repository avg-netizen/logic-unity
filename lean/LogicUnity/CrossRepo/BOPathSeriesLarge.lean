import LogicUnity.CrossRepo.BOPathSeriesAxis

/-!
# Comparison and transfinite cut elimination above BO at the large Veblen fixed point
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

def lvTapes := alongAxis factorRows epsStep

noncomputable def lvHeights := axisStage (fun x=>ε_ x) coreBound

theorem lv_chain : Chain lvTapes lvHeights :=
  axis_chain epsilon_jump factor_block core_power (by decide)

theorem lv_stages : ClosedStages lvHeights :=
  axis_stages base_step.normal eps_range _

abbrev lvOrder := precedes lvTapes

instance lv_well : IsWellOrder ℕ lvOrder := lv_chain.well

theorem lv_pr : PrimrecRel lvOrder := lv_chain.precedes_pr

theorem lv_type : Ordinal.type lvOrder = largeHeight :=
  lv_chain.exact_type.trans (axis_sup base_step.normal eps_range _)

noncomputable abbrev lvPos (i : ℕ) := Ordinal.typein lvOrder i

def lvCode := reserve lvTapes

theorem lvCode_pr : Primrec₂ lvCode := lv_chain.reserve_pr

theorem lv_le (i j : ℕ) :
    let m := max i j
    let k := m*m+m+2
    lvCode i j ≤ k*k+k := lv_chain.reserve_le i j

theorem lv_rank (i j : ℕ) : veblen (lvPos j) (lvPos i) ≤ lvPos (lvCode i j) := by
  simp only [lvPos,lv_chain.exact_pos]
  exact lv_chain.reserve_room lv_stages le_rfl (lv_chain.initial_room i j)

theorem lv_free {Γ : Sequent}
    (d : (Γ,i) ∈ PseudoderivableSet (ranked lvTapes (CInf (SigmaAt (lvPos j))))) :
    Derivable (ranked lvTapes (CInf ∅)) (Γ,lvCode i j) := by
  rw [lvPos,lv_chain.exact_pos] at d
  exact lv_chain.free lv_stages d

theorem lv_run {ξ : O} {Γ : Sequent} {r : List O} (p : ∀ y∈r, y ≤ lvPos j)
    (d : (Γ,i) ∈ PseudoderivableSet (ranked lvTapes (CInf (SigmaAt (bands ξ r))))) :
    Derivable (ranked lvTapes (CInf (SigmaAt ξ))) (Γ,lvCode i j) := by
  simp only [lvPos,lv_chain.exact_pos] at p
  exact lv_chain.run lv_stages p d

end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_chain
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_stages
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_type
#print axioms LogicUnity.CrossRepo.BOPath.Series.lvCode_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_le
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_rank
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_free
#print axioms LogicUnity.CrossRepo.BOPath.Series.lv_run
