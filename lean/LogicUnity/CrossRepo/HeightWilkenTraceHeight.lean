import LogicUnity.CrossRepo.HeightWilkenTraceSlots
import LogicUnity.CrossRepo.HeightWilkenTracePointed
import LogicUnity.CrossRepo.HeightChainUpperExact

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal
open HeightWilkenPattern (O)
open scoped Ordinal

variable {a b c d x y : O}

open Alexander313.Carlson (coreBound)
open HeightChainReachUpsilon (coreBound_eq_iSup_chainValue)
open RnChainVeblenCube (chainValue)
open Wilken2021 (oneInf stdΩ Ladder)
open DotWilkenHeight (towerID)
open HeightWilkenPattern (towerID_lt_chainValue W_le_C)
open ConeDownJointStack (nestN nestN_lt_of_hull genHull_natMul_baseN nestN_bounds bound_cap)
open ConeBuchholzNCardinal (capN)
open LogicUnity.TrackA.Raw

/-!
# The pointed core and Wilken's tower

Every ordinal below the chain value has a least marked position.
A comparison of the bounded descriptors controls this position,
so the order estimate applies to the whole initial interval.
The same finite stack has room for the ordinal operations used in
the estimate.
-/

theorem chain_le_diagram (n : ℕ) :
    chainValue (n+2) ≤ diagramSize (n+2) (bound (n+2)) := by
  obtain ⟨f,m,h⟩ := interval n
  exact diagram_bound _ _ f m h

theorem chain_lt_ceiling (n : ℕ) :
    chainValue (n+2) < ceiling (n+2) (3*n+8) 0 := by
  have b : bound (n+2) < ceiling (n+2) (n+2+2) 0 := ceiling_step ..
  have g := diagram_ceiling (show 0 < n+2 by omega) b (n+2)
  rw [show n+2+2+(n+2)+(n+2) = 3*n+8 by omega] at g
  exact (chain_le_diagram n).trans_lt g

theorem chain_lt_stack (n : ℕ) :
    chainValue (n+2) < nestN (n+3) 0 (capN (n+3)) :=
  (chain_lt_ceiling n).trans (nestN_lt_of_hull (bound_cap _ _) (fun _ _ h =>
    genHull_natMul_baseN (O6Gain2.ep (nestN_bounds h _).2.2) _))

theorem chain_lt_W (n : ℕ) : chainValue (n+2) < oneInf stdΩ :=
  (chain_lt_ceiling n).trans (ceiling_small ..)

theorem tower_chain (n : ℕ) : towerID n < chainValue (n+2) ∧ chainValue (n+2) < oneInf stdΩ :=
  ⟨towerID_lt_chainValue n,chain_lt_W n⟩

theorem C_le_W : coreBound ≤ oneInf stdΩ := by
  rw [coreBound_eq_iSup_chainValue]
  exact Ordinal.iSup_le fun n => (chain_lt_W n).le

theorem C_eq_W : coreBound = oneInf stdΩ := le_antisymm C_le_W W_le_C

theorem C_eq_O : coreBound = DotBuchholzReference.O := C_eq_W.trans ConeWilkenUpper.W_eq_O

theorem C_eq_oneInf {Ω : ℕ → O} (L : Ladder Ω) (base : Ω 0 = 1) :
    coreBound = oneInf Ω := C_eq_O.trans (ConeWilkenUpper.tower_eq L base).symm

theorem rank_coreBound :
    HasRankRaw LogicUnity.Lanes.AstraA.Named.bo coreBound :=
  C_eq_W.symm ▸ ConeWilkenUpper.rank_BO_W

theorem A_eq_C : DotAnswerCoreWall.A = coreBound :=
  HeightChainUpper.answer.trans C_eq_W.symm

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.chain_le_diagram
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.chain_lt_ceiling
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.chain_lt_stack
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.chain_lt_W
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.C_le_W
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.C_eq_W
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.C_eq_O
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.C_eq_oneInf
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.rank_coreBound
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.A_eq_C

