import LogicUnity.CrossRepo.BOPathProductClosure

/-!
# Literal completion at the new cut

The addressed shift and splice proof follows RawFrozenSuffixCompletion
with three protected rows.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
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

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {pivot : ℕ}
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


private theorem range_lift (d a n : ℕ) (hi : 4 ≤ a) :
    (List.range' a n).map (jump pivot d)=List.range' (a+d) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,raised _ _ hi]
    rw [ih _ (by omega),show a+1+d=a+d+1 by omega]

private theorem core_lift (d : ℕ) (r : Row×ℕ) (S : Row) :
    (completedCore r S).map (jump pivot d)=completedCore (mapRow (jump pivot d) r) (S.map (jump pivot d)) := by
  simp [completedCore,mapRow,List.map_take,List.map_drop,List.map_dropLast,List.map_append]

private theorem compBlock_lift (d i : ℕ) (r : Row×ℕ) (S : Row) (hi : 4 ≤ i) :
    relabel pivot d (compBlock r i S)=compBlock (mapRow (jump pivot d) r) (i+d) (S.map (jump pivot d)) := by
  simp only [relabel,compBlock,List.map_append,List.map_cons,List.map_nil,List.length_map,List.map_map]
  congr 1
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply,mapRow,List.map_append]
    rw [range_lift _ _ _ (by omega),show i+1+d=i+d+1 by omega,
      core_lift, List.map_take]
    rfl
  · congr 1
    simp only [mapRow,List.map_append]
    rw [range_lift _ _ _ (by omega),show i+1+d=i+d+1 by omega,core_lift]
    rfl

private theorem bump_lift (d i n : ℕ) (hi : 4 ≤ i) (x : ℕ) :
    jump pivot d (bump i n x)=bump (i+d) n (jump pivot d x) := by
  unfold bump jump sh
  split_ifs <;> omega

private theorem later_lift (d i n : ℕ) (hi : 4 ≤ i) (r : Row×ℕ) :
    mapRow (jump pivot d) (laterRow i n r)=laterRow (i+d) n (mapRow (jump pivot d) r) := by
  simp only [laterRow,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact bump_lift d i n hi x

def suffixSplice (D : Pat) (k : ℕ) (r : Row×ℕ) (S : Row) :=
  D.take k++compBlock r (k+4) S++(D.drop (k+1)).map (laterRow (k+4) S.length)

private def pack (pivot : ℕ) (U D : Pat) := U++relabel pivot (U.length-3) D

private theorem splice_pack {U D : Pat} {k : ℕ} (n : 3 ≤ U.length)
    (r : Row×ℕ) (S : Row) :
    let d := U.length-3
    let f := jump pivot d
    splice (pack pivot U D) (U.length+k) (mapRow f r) (S.map f)=
      pack pivot U (suffixSplice D k r S) := by
  intro d f
  let j := k+4
  have jd : U.length+k+1=j+d := by dsimp [j,d];omega
  have take : (pack pivot U D).take (U.length+k)=U++relabel pivot d (D.take k) := by
    simp only [pack,List.take_append,List.take_of_length_le (Nat.le_add_right ..),
      Nat.add_sub_cancel_left,relabel,List.map_take,d]
  have drop : (pack pivot U D).drop (U.length+k+1)=relabel pivot d (D.drop (k+1)) := by
    simp only [pack,List.drop_append,List.drop_of_length_le (by omega : U.length  ≤  U.length+k+1),
      List.nil_append,show U.length+k+1-U.length=k+1 by omega,relabel,List.map_drop,d]
  have after : (relabel pivot d (D.drop (k+1))).map (laterRow (j+d) S.length)=
      relabel pivot d ((D.drop (k+1)).map (laterRow j S.length)) := by
    simp only [relabel,List.map_map]
    apply List.map_congr_left
    intro t _
    exact (later_lift (pivot:=pivot) d j S.length (by dsimp [j];omega) t).symm
  unfold splice
  rw [take,drop,jd,←compBlock_lift (pivot:=pivot) d j r S (by dsimp [j];omega),
    List.length_map,after]
  simp only [pack,relabel,suffixSplice,List.map_append,List.append_assoc,j,d]

private theorem pack_stem (D : Pat) : pack pivot stem D=stem++D := by
  have zero : jump pivot 0=id := by funext x; by_cases e : x=3 <;> simp [jump,e,sh]
  have idRow : mapRow id=id := by funext x;cases x;simp [mapRow]
  simp [pack,relabel,zero,idRow]

theorem splice_stem (r : Row×ℕ) (S : Row) :
    splice (stem++D) (k+3) r S=stem++suffixSplice D k r S := by
  have e := splice_pack (pivot:=0) (U:=stem) (D:=D) (k:=k) (by simp) r S
  have f : jump 0 0=id := by funext x; by_cases e : x=3 <;> simp [jump,e,sh]
  simpa only [pack_stem,stem_len,show 3-3=0 by decide,Nat.add_comm 3 k,
    f,List.map_id,show mapRow id r=r by cases r; simp [mapRow]] using e

theorem splice_lay (r : Row×ℕ) (S : Row) :
    let f := jump pivot U.length
    splice (lay pivot U D) ((stem++U).length+k) (mapRow f r) (S.map f)=
      lay pivot U (suffixSplice D k r S) := by
  have e := splice_pack (pivot:=pivot) (U:=stem++U) (D:=D) (k:=k) (by simp) r S
  simpa only [pack,lay,List.length_append,stem_len,Nat.add_sub_cancel_left] using e


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.splice_stem
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.splice_lay


