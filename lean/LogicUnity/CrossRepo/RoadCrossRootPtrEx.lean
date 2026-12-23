import LogicUnity.CrossRepo.RoadCrossRootPtrRead
import LogicUnity.CrossRepo.RoadCrossRootTreeEx

/-!
# CROSS-ROOT: an interior pointer inside a mixed word

The first word is a step at stage 0, the second is the ε-step followed by a step at stage 1. The
pointer goes to the cut between them.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

def ptrA : Wd := .one ins0
def ptrB : Wd := .cat (.one .eps) (.one ins1)
def ptrE : Pat := ptrRows sd.rows ptrA.den ptrB.den
/-- The same rows with the smallest interior pointer. -/
def ptrS : Tr := .row .inn sd ins1 (.cat ptrA ptrB)

theorem ptrE_read : (ptrTree ptrE ptrS).isSome = true := by decide +kernel

/-- The two pointers differ, the ranks do not. -/
theorem ptrE_rank : ptrE ≠ ptrS.rows ∧ ∃ D, Reads ptrE D ∧ Reads ptrS.rows D := by
  refine ⟨by decide +kernel,?_⟩
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp ptrE_read
  exact ⟨D,ptrTree_sound h,ptrS.reads (ptrTree_desc h)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
