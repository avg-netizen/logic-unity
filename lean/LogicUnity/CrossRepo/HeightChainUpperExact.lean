import LogicUnity.CrossRepo.HeightChainUpperEnded
import LogicUnity.CrossRepo.HeightWilkenTraceSharp
import LogicUnity.CrossRepo.HeightChainUpperBHO

/-!
# The exact chain indices at every finite level

The first impossible chain length controls all finite diagrams below
its threshold. On the other side the chain itself supplies plays
cofinal in the matching Wilken system.
-/

namespace LogicUnity.CrossRepo.HeightChainUpper
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open Alexander313.Carlson (coreBound)
open DotWilkenHeight (towerID nativeChainIndex towerID_eq_thetaSup)
open RnChainVeblenCube (chainValue)
open HeightWilkenPattern
private abbrev O := Ordinal.{0}
variable {R : Rows} {a b x y : O} {n m k : ℕ}

open DotWilkenHeight (iSup_nativeChainIndex iSup_towerID iSup_nativeChainRoots)
open DotAnswerCoreWall (A)
open RnKappaRecursion (kappaVal)
open ConeWilkenCompare (Frame)

theorem index_frame (F : Frame) (n : ℕ) :
    nativeChainIndex n = thetaSup F.Ω (n+1) 0 :=
  HeightWilkenTrace.index_eq_thetaSup RnWilken313.presents_rows F
    (small RnWilken313.presents_rows n)

theorem index (n : ℕ) : nativeChainIndex n = towerID n :=
  HeightWilkenTrace.index_eq_towerID RnWilken313.presents_rows
    (small RnWilken313.presents_rows n)

theorem answer : A = oneInf stdΩ := by
  rw [←iSup_nativeChainIndex,←iSup_towerID]
  exact congrArg iSup (funext index)

theorem answer_cut : A = DotBuchholzReference.O :=
  answer.trans ConeWilkenUpper.W_eq_O

theorem answer_rank :
    LogicUnity.TrackA.Raw.HasRankRaw LogicUnity.Lanes.AstraA.Named.bo A :=
  answer.symm ▸ ConeWilkenUpper.rank_BO_W

theorem pointed_sup (hR : presents (· ≤ 2) false R) :
    (⨆ n, kappaVal R (towerID n)) = coreBound := by
  simpa only [index] using iSup_nativeChainRoots hR

theorem pointed_iff_roots (hR : presents (· ≤ 2) false R) :
    coreBound = oneInf stdΩ ↔ ∀ n, kappaVal R (towerID n) ≤ oneInf stdΩ := by
  rw [← pointed_sup hR]
  have l := W_le_C
  rw [←pointed_sup hR] at l
  exact ⟨fun e n => (Ordinal.le_iSup _ n).trans_eq e, fun u => le_antisymm (Ordinal.iSup_le u) l⟩


end LogicUnity.CrossRepo.HeightChainUpper

#print axioms LogicUnity.CrossRepo.HeightChainUpper.index_frame
#print axioms LogicUnity.CrossRepo.HeightChainUpper.index
#print axioms LogicUnity.CrossRepo.HeightChainUpper.answer
#print axioms LogicUnity.CrossRepo.HeightChainUpper.answer_cut
#print axioms LogicUnity.CrossRepo.HeightChainUpper.answer_rank
#print axioms LogicUnity.CrossRepo.HeightChainUpper.pointed_sup
#print axioms LogicUnity.CrossRepo.HeightChainUpper.pointed_iff_roots

