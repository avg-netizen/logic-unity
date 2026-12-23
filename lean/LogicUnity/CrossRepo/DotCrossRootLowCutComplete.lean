import LogicUnity.CrossRepo.DotCrossRootWideSeamRows
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open scoped Ordinal

/- The following affine identities are the physical identities used
by RawFrozenSuffixCompletion, whose helpers were private. They make
the scope of the generalization explicit: only the closure invariant
changes, not the completion or its address map. -/
private theorem range_lift (d a n : ℕ) (hi : 3  ≤  a) :
    (List.range' a n).map (sh 3 d)=List.range' (a+d) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,sh,if_neg (by omega)]
    rw [ih _ (by omega),show a+1+d=a+d+1 by omega]

private theorem core_lift (d : ℕ) (r : Row×ℕ) (S : Row) :
    (completedCore r S).map (sh 3 d)=completedCore (mapRow (sh 3 d) r) (S.map (sh 3 d)) := by
  simp [completedCore,mapRow,List.map_take,List.map_drop,List.map_dropLast,List.map_append]

private theorem compBlock_lift (d i : ℕ) (r : Row×ℕ) (S : Row) (hi : 3  ≤  i) :
    Lift d (compBlock r i S)=compBlock (mapRow (sh 3 d) r) (i+d) (S.map (sh 3 d)) := by
  simp only [Lift,compBlock,List.map_append,List.map_cons,List.map_nil,List.length_map,List.map_map]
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

private theorem bump_lift (d i n : ℕ) (hi : 3  ≤  i) (x : ℕ) :
    sh 3 d (bump i n x)=bump (i+d) n (sh 3 d x) := by
  unfold bump sh
  split_ifs <;> omega

private theorem later_lift (d i n : ℕ) (hi : 3  ≤  i) (r : Row×ℕ) :
    mapRow (sh 3 d) (laterRow i n r)=laterRow (i+d) n (mapRow (sh 3 d) r) := by
  simp only [laterRow,mapRow,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact bump_lift d i n hi x

private def suffixSplice (D : Pat) (k : ℕ) (r : Row×ℕ) (S : Row) :=
  D.take k++compBlock r (k+3) S++(D.drop (k+1)).map (laterRow (k+3) S.length)

private theorem splice_inflate {U D : Pat} {k : ℕ} (u : Valid U)
    (r : Row×ℕ) (S : Row) :
    let d := U.length-2
    let f := sh 3 d
    splice (inflate U D) (U.length+k) (mapRow f r) (S.map f)=
      inflate U (suffixSplice D k r S) := by
  intro d f
  let j := k+3
  have n := u.base_len
  have jd : U.length+k+1=j+d := by dsimp [j,d];omega
  have take : (inflate U D).take (U.length+k)=U++Lift d (D.take k) := by
    simp only [inflate,List.take_append,List.take_of_length_le (Nat.le_add_right ..),
      Nat.add_sub_cancel_left,Lift,List.map_take,d]
  have drop : (inflate U D).drop (U.length+k+1)=Lift d (D.drop (k+1)) := by
    simp only [inflate,List.drop_append,List.drop_of_length_le (by omega : U.length  ≤  U.length+k+1),
      List.nil_append,show U.length+k+1-U.length=k+1 by omega,Lift,List.map_drop,d]
  have after : (Lift d (D.drop (k+1))).map (laterRow (j+d) S.length)=
      Lift d ((D.drop (k+1)).map (laterRow j S.length)) := by
    simp only [Lift,List.map_map]
    apply List.map_congr_left
    intro t _
    exact (later_lift d j S.length (by dsimp [j];omega) t).symm
  unfold splice
  rw [take,drop,jd,←compBlock_lift d j r S (by dsimp [j];omega),
    List.length_map,after]
  simp only [inflate,Lift,suffixSplice,List.map_append,List.append_assoc,j,d]

private theorem splice_at_base {D : Pat} {k : ℕ} (r : Row×ℕ) (S : Row) :
    splice (base++D) (2+k) r S=base++suffixSplice D k r S := by
  have u : Valid base := valid_iff_syntax.mpr (by decide)
  have e := splice_inflate (D:=D) (k:=k) u r S
  have f : sh 3 (base.length-2)=id := by funext x;unfold sh;change (if x<3 then x else x+0)=x;split <;> simp
  simpa only [inflate_base,show base.length=2 from rfl,show 2-2=0 by decide,
    show sh 3 0=id from f,List.map_id,
    show mapRow id r=r by cases r; simp [mapRow]] using e

private theorem fullcomp_at {k : ℕ} {r : Row×ℕ} {P : Pat}
    (e : P[k]?=some r) :
    fullcomp P (k+1)=comp P (k+1) (inserted P (gapLo r) (gapHi r)) := by
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  rfl

theorem completion_any {U D : Pat} {k : ℕ} (u : Valid U) (v : Valid (base++D))
    (hk : k<D.length) (good : suitable D[k].1=true) :
    ∃ Y, fullcomp (base++D) (k+3)=base++Y ∧
      fullcomp (inflate U D) (U.length+k+1)=inflate U Y := by
  let r := D[k]
  let d := U.length-2
  let f := sh 3 d
  have rr : RowAt (k+3) r := by
    have h := v.rows (base.length+k) (by simp only [List.length_append];omega)
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at h
    have hh : base.length+k+1=k+3 := by simp [base];omega
    rw [hh] at h
    exact h
  have rr₁ : (base++D)[k+2]?=some r := by
    rw [List.getElem?_append_right (by change 2 ≤ k+2;omega),show k+2-base.length=k by simp [base]]
    exact List.getElem?_eq_getElem hk
  have rr₂ : (inflate U D)[U.length+k]?=some (mapRow f r) := by
    simp only [inflate,Lift,List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some,f,d,r]
  have vu := inflate_valid u v
  change suitable r.1=true at good
  let T := inserted (base++D) (gapLo r) (gapHi r)
  have bounds := gap_bounds rr good
  have fit : gapHi r ≤ (base++D).length := by simp [base];omega
  have plan := copied_insertions (U:=base) (B:=D) (X:=U) v u.starts
    (l:=gapLo r) (h:=gapHi r) fit
  have lo : gapLo (mapRow f r)=f (gapLo r) := by
    change (r.1.map f).getD (r.2-1) 0=f (r.1.getD (r.2-1) 0)
    exact map_getD _ _ (by have := rr.step_fits;omega)
  have hi : gapHi (mapRow f r)=f (gapHi r) := by
    change (r.1.map f).getD r.2 0=f (r.1.getD r.2 0)
    exact map_getD _ _ (by have := rr.step_fits;omega)
  have te : inserted (inflate U D) (gapLo (mapRow f r)) (gapHi (mapRow f r))=T.map f := by
    rw [lo,hi]
    exact plan.symm
  by_cases emp : T=[]
  · exact ⟨D,insertion_empty rr₁ emp,insertion_empty rr₂ (by simp [te,emp])⟩
  let S := T.insertionSort (· ≤ ·)
  have sort : (T.map f).insertionSort (· ≤ ·)=S.map f := by
    symm
    apply List.map_insertionSort
    exact fun x _ y _=>(shift_mono _ _).le_iff_le.symm
  have live : T.map f ≠ [] := by simpa using emp
  have g1 := splice_relation (k+2) rr₁ emp
  have g2 := splice_relation (U.length+k) rr₂ live
  rw [sort] at g2
  refine ⟨suffixSplice D k r S,?_,?_⟩
  · rw [fullcomp_at rr₁]
    exact g1.trans (by simpa only [Nat.add_comm] using (splice_at_base (D:=D) (k:=k) r S))
  · rw [fullcomp_at rr₂,te]
    exact g2.trans (splice_inflate u r S)

#print axioms completion_any
end LogicUnity.CrossRepo.DotCrossRootWideSeam
