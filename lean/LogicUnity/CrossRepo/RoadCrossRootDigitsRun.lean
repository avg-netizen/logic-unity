import LogicUnity.CrossRepo.RoadCrossRootDigitsSum
import LogicUnity.CrossRepo.RoadCrossRootWalkRun

/-!
# CROSS-ROOT: digits, sums and products of names, executed by the kernel

`cN` names `C = coreBound`, `vN` the rank of the Mixed tape `first`, `oneN` names 1.
-/

-- one kernel evaluation at a time (memory)
set_option Elab.async false

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open RawFrozenSuffixCopy RawTransientClosure RawReplicaSweep
open LogicUnity.Lanes.AstraA6.BlockAmplification RawIsolatedProduct
open scoped Ordinal
open Alexander313.Carlson (coreBound)
private abbrev O := Ordinal.{0}


def oneN : CutAddr := (0,[.cut 3])
def cN : CutAddr := (0,seedWalk ++ [.call 0])
def vN : CutAddr := (0,moveWalk ++ [.call 0])

theorem one_denotes : denotesE epsStep oneN 1 := ⟨stem,by decide +kernel,stem_rank⟩
theorem c_denotes : denotesE epsStep cN coreBound := denotesE_of seed_denotes

/-- The digits of `C` at root 1: the block of `C`, once. -/
theorem c_digits : (digitsOf epsStep 1 20 cN).map Prod.fst = some [(factorRows,1)] := by
  decide +kernel

def cwN : CutAddr := (0,[.cut 9,.call 0,.cut 9,.call 0,.cut 9])
def c1N : CutAddr := (0,[.cut 9,.call 0,.cut 9,.call 0,.cut 9,.call 0,.cut 9])
def ccN : CutAddr := (0,[.cut 9,.call 0,.cut 9,.call 0,.cut 9,.call 0])

theorem c_omega : timesOmegaR epsStep 20 cN = some cwN := by decide +kernel
theorem c_one : addR epsStep 20 cN oneN = some c1N := by decide +kernel
theorem one_c : addR epsStep 20 oneN cN = some (0,[.cut 8]) := by decide +kernel
theorem c_c : addR epsStep 20 cN cN = some ccN := by decide +kernel

theorem cw_denotes : denotesE epsStep cwN (coreBound*ω) :=
  timesOmegaR_sound epsilon_jump c_denotes c_omega
theorem c1_denotes : denotesE epsStep c1N (coreBound+1) :=
  addR_sound epsilon_jump c_denotes one_denotes c_one
theorem cc_denotes : denotesE epsStep ccN (coreBound+coreBound) :=
  addR_sound epsilon_jump c_denotes c_denotes c_c

/-- Absorption, executed: `1 + C` and `C` have names that compare equal. -/
theorem absorbed : cmpE epsStep (0,[.cut 8]) cN = .eq := by decide +kernel

/-- **A sum of three different digits, computed by nested runs and read back.** -/
theorem three_digits :
    ((addR epsStep 40 cwN c1N).bind (digitsOf epsStep 2 40)).map
      (fun r => r.1.map fun p => (p.1.length,p.2)) = some [(6,1),(5,1),(0,1)] := by
  decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.one_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.c_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.c_digits
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.c_omega
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.c_one
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.one_c
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.c_c
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cw_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.c1_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cc_denotes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.absorbed
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.three_digits
