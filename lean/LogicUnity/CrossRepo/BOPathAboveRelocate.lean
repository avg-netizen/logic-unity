import LogicUnity.CrossRepo.BOPathAboveScheme

/-!
# Relocation of a suffix distributes over every later copy

The same entry shift acts both on the two owned addresses and
on the earlier target of a new pointer whenever that target lies
inside the relocated interval.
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


def liftAt (s d : ℕ) (U : Pat) := U.map (mapRow (sh s d))

@[simp] theorem lift_len (s d : ℕ) (U : Pat) : (liftAt s d U).length = U.length := by
  simp [liftAt]

theorem lift_append (s d : ℕ) (U V : Pat) :
    liftAt s d (U++V) = liftAt s d U ++ liftAt s d V := by simp [liftAt]

theorem lift_id (s : ℕ) (U : Pat) : liftAt s 0 U = U :=
  (List.map_congr_left (fun r _ => mapRow_zero s r)).trans (List.map_id U)

theorem lift_twice (s d e : ℕ) (U : Pat) :
    liftAt (s+d) e (liftAt s d U) = liftAt s (d+e) U := by
  simp only [liftAt,List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  dsimp [Function.comp,sh]
  split_ifs <;> omega

theorem lift_row {s d : ℕ} (h : 3 ≤ s) (p : 3 ≤ i) (q : s ≤ j) :
    liftAt s d [nodeRow i j] = [nodeRow (sh s d i) (j+d)] := by
  have z : sh s d i ≠ 0 := by unfold sh; split <;> omega
  have a : sh s d j = j+d := if_neg (not_lt.mpr q)
  have b : sh s d (j+1) = j+d+1 := by unfold sh;split <;> omega
  simp only [liftAt,nodeRow,if_neg (by omega : i ≠ 0),if_neg z,
    mapRow,List.map_cons,List.map_nil,a,b]
  simp [sh,show 0<s by omega,show 1<s by omega,show 2<s by omega]

theorem point_lift {d : ℕ} (e : point P = point D+d) (U : Pat) :
    point (P++liftAt (point D) d U) = point (D++U)+d := by
  rw [point_add,lift_len,e,point_add]; omega

theorem lift_push {d : ℕ} (h : 3 ≤ point D) (p : 3 ≤ i) (e : point P = point D+d)
    (U : Pat) :
    P ++ liftAt (point D) d (U++[nodeRow i (point (D++U))]) =
      push (P++liftAt (point D) d U) (sh (point D) d i) := by
  rw [lift_append,lift_row h p (by rw [point_add]; omega),push,point_lift e,
    List.append_assoc]

theorem lift_repeats {d : ℕ} (e : point P = point D+d) (U V : Pat) (k : ℕ) :
    P ++ liftAt (point D) d
      (U ++ RawTransientClosure.copies (point (D++U)) V k) =
      repeats (P++liftAt (point D) d U) (liftAt (point D) d V) k := by
  have h : point D ≤ point (D++U) := by rw [point_add]; omega
  rw [lift_append,repeats,point_lift e,List.append_assoc]
  exact congrArg (fun t => P ++ (liftAt (point D) d U ++ t)) (copies_map (d:=d) h V k).symm


end LogicUnity.CrossRepo.BOPath.Above

#print axioms LogicUnity.CrossRepo.BOPath.Above.lift_twice
#print axioms LogicUnity.CrossRepo.BOPath.Above.lift_row
#print axioms LogicUnity.CrossRepo.BOPath.Above.lift_push
#print axioms LogicUnity.CrossRepo.BOPath.Above.lift_repeats
