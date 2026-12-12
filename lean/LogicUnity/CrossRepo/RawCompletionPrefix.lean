import LogicUnity.CrossRepo.RawCompletionTransport
import LogicUnity.CrossRepo.RawStablePrefixAccess

/-! Completing any row within a retained prefix commutes
with appending a tail, up to the precise address shift.
The insertion chain depends only on that prefix. -/
namespace LogicUnity.CrossRepo.RawCompletionPrefix

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawCompletionTransport RawCompletionLocality
open LogicUnity.CrossRepo.RawAncestrySignatures

theorem inserted_prefix {P Q : Pat} (v : Valid P) (keep : P<+:Q)
    {l h : ℕ} (fit : h≤P.length) : inserted P l h=inserted Q l h := by
  have same (x : ℕ) (pos : 0<x) (valid : x≤P.length) :
      predecessor Q x=predecessor P x := by
    unfold predecessor
    rw [row_at_prefix keep pos valid]
  simpa only [List.map_id,id_eq] using (inserted_transport v id strictMono_id same fit (l:=l))

theorem later_zero (i : ℕ) : laterRow i 0=id := by
  funext r
  have f : bump i 0=id := by funext x; simp [bump]
  simp [laterRow,f]

theorem fullcomp_append {U D : Pat} (v : Valid U) {i : ℕ} (fit : i<U.length)
    (awake : suitable U[i].1=true) :
    let r := U[i]
    let T := inserted U (gapLo r) (gapHi r)
    fullcomp (U++D) (i+1)=fullcomp U (i+1)++D.map (laterRow (i+1) T.length) := by
  intro r T
  have addr : (U++D)[i]?=some r := by
    rw [List.getElem?_append_left fit,List.getElem?_eq_getElem fit]
  have bound : gapHi r≤U.length := by
    have h := (gap_bounds (v.rows i fit) awake).2.1
    change gapHi r < i+1 at h
    omega
  have e : inserted (U++D) (gapLo r) (gapHi r)=T :=
    (inserted_prefix v (List.prefix_append ..) bound).symm
  have src : fullcomp (U++D) (i+1)=comp (U++D) (i+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,addr]
    exact congrArg (comp (U++D) (i+1)) e
  have left : fullcomp U (i+1)=comp U (i+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
    rfl
  rw [src,left]
  by_cases z : T=[]
  · rw [z,List.length_nil,later_zero,List.map_id]
    simp [comp]
  · let S := T.insertionSort (·≤·)
    have width : S.length=T.length := (List.perm_insertionSort ..).length_eq
    rw [splice_relation i addr z,splice_relation i (List.getElem?_eq_getElem fit) z]
    unfold splice
    rw [List.take_append_of_le_length fit.le,List.drop_append_of_le_length (by omega : i+1≤U.length),
      List.map_append,width]
    simp only [r,List.append_assoc]

end LogicUnity.CrossRepo.RawCompletionPrefix

#print axioms LogicUnity.CrossRepo.RawCompletionPrefix.fullcomp_append
