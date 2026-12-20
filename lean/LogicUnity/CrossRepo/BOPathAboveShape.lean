import LogicUnity.CrossRepo.RoadmapCone
import LogicUnity.CrossRepo.BOPathLive
import LogicUnity.CrossRepo.BOGainMultiplication

/-!
# A sequence of iterated pointers above the BO block

The first pointer reads the whole nonempty block from 3. All further
pointers read from the first appended row s. Replicating this suffix
moves s and leaves the first pointer aimed at 3.
-/

namespace LogicUnity.CrossRepo.BOPath.Above
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


def stair (s : ℕ) : ℕ → Pat
  | 0 => [nodeRow 3 s]
  | n+1 => stair s n ++ [nodeRow s (s+n+1)]

@[simp] theorem stair_len (s n : ℕ) : (stair s n).length = n+1 := by
  induction n <;> simp [stair, *]

theorem stair_shift (s n d : ℕ) (l : 3 < s) :
    (stair s n).map (mapRow (sh s d)) = stair (s+d) n := by
  induction n with
  | zero =>
    simp [stair,mapRow,sh,nodeRow,l]
    omega
  | succ n ih =>
    simp only [stair,List.map_append,ih,List.map_singleton]
    simp [mapRow,sh,nodeRow,show s≠0 by omega,show ¬s+n+1<s by omega,show ¬s+n+1+1<s by omega]
    omega

def point (D : Pat) := (base++D).length+1

theorem point_gt (h : 0 < D.length) : 3 < point D := by
  simp [point,base]
  omega

theorem point_add (D F : Pat) : point (D++F) = point D + F.length := by
  simp [point]
  omega

def attach (D : Pat) (n : ℕ) := D ++ stair (point D) n

def run (D : Pat) (n k : ℕ) := D ++ copies (point D) (stair (point D) n) k

theorem run_zero (D : Pat) (n : ℕ) : run D n 0 = D := by simp [run,RawTransientClosure.copies]

theorem run_more (h : 0 < D.length) (n k : ℕ) :
    run D n (k+1) = attach (run D n k) n := by
  simp only [run,attach,RawTransientClosure.copies,List.append_assoc,point_add,copies_len,
    stair_shift _ _ _ (point_gt h)]

theorem attach_succ (D : Pat) (n : ℕ) :
    attach D (n+1) = attach D n ++ [nodeRow (point D) (point (attach D n))] := by
  simp only [attach,stair,List.append_assoc,point_add,stair_len,Nat.add_assoc]


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.stair_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.stair_shift
#print axioms LogicUnity.CrossRepo.BOPath.Above.run_more
#print axioms LogicUnity.CrossRepo.BOPath.Above.attach_succ
