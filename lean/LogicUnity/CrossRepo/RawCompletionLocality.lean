import LogicUnity.CrossRepo.RawBoundaryCore

/-! Native completion at a row preserves the actual
predecessor of every old point under the address shift.
At the old row itself this uses the first even face,
not the last row of the inserted family. -/
namespace LogicUnity.CrossRepo.RawCompletionLocality

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy RawBoundaryCore RawAncestrySignatures RawOrderedCopy

def splice (P : Pat) (i : ℕ) (r : Row×ℕ) (S : Row) : Pat :=
  P.take i++compBlock r (i+1) S++(P.drop (i+1)).map (laterRow (i+1) S.length)

theorem splice_relation {P : Pat} (i : ℕ) {r : Row×ℕ} (atI : P[i]?=some r)
    {T : Row} (live : T≠[]) :
    comp P (i+1) T=splice P i r (T.insertionSort (·≤·)) := by
  have len : (T.insertionSort (·≤·)).length=T.length := (List.perm_insertionSort ..).length_eq
  have one : 0<T.length := List.length_pos_of_ne_nil live
  unfold comp splice
  rw [if_neg (by omega),Nat.add_sub_cancel,atI]
  simp only [compBlock,completedCore,List.append_assoc]
  rfl

theorem bump_eq (i h : ℕ) : bump (i+1) h=sh (i+2) h := by
  funext x
  unfold bump sh
  split <;> split <;> omega

theorem get_splice_earlier {P : Pat} {i j : ℕ} (h : i<P.length) (lo : j < i)
    (r : Row×ℕ) (S : Row) :
    (splice P i r S).getD j ([],0)=P.getD j ([],0) := by
  have len : (P.take i).length=i := by simp [List.length_take,h.le]
  simp only [splice,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega),List.getElem?_take,if_pos lo]

theorem get_splice_body {P : Pat} {i : ℕ} (h : i<P.length) (r : Row×ℕ) (S : Row)
    {j : ℕ} (inside : j<S.length+1) :
    (splice P i r S).getD (i+j) ([],0)=(compBlock r (i+1) S).getD j ([],0) := by
  have start : (P.take i).length=i := by simp [List.length_take,h.le]
  have size := comp_block_length r (i+1) S
  simp only [splice,List.append_assoc,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega),start,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]

theorem get_splice_later {P : Pat} {i j : ℕ} (h : i < j) (fit : j<P.length)
    (r : Row×ℕ) (S : Row) :
    (splice P i r S).getD (j+S.length) ([],0)=laterRow (i+1) S.length (P.getD j ([],0)) := by
  let X := P.take i++compBlock r (i+1) S
  have mid : X.length=i+S.length+1 := by
    simp only [X,List.length_append,List.length_take,Nat.min_eq_left (by omega : i≤P.length),
      comp_block_length,Nat.add_assoc]
  have loc : j+S.length-X.length=j-(i+1) := by omega
  change (X++(P.drop (i+1)).map (laterRow (i+1) S.length)).getD _ _=_
  rw [List.getD_append_right _ _ _ _ (by omega),loc]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_drop,
    show i+1+(j-(i+1))=j by omega,List.getElem?_eq_getElem fit,Option.map_some,Option.getD_some]

theorem first_face {i : ℕ} {r : Row×ℕ} {z : ℕ} {Z : Row} :
    (compBlock r i (z::Z)).getD 0 ([],0)=(completedCore r [z]++[i+1],r.2+1) := by
  simp only [compBlock,List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp)]
  simp

theorem predecessor_splice {P : Pat} (v : Valid P) {i : ℕ} (h : i<P.length)
    (awake : suitable P[i].1=true) {S : Row} (live : S≠[])
    (ord : Increasing S)
    (fits : ∀ x∈S,gapLo P[i]<x ∧ x<gapHi P[i]) :
    let Q := splice P i P[i] S
    let f := sh (i+2) S.length
    ∀ x,0<x→x≤P.length→predecessor Q (f x)=f (predecessor P x) := by
  intro Q f x pos old
  have dec := predecessor_lt v pos old
  by_cases later : i+1<x
  · have fx : f x=x+S.length := if_neg (by omega)
    have ix : x-1<P.length := by omega
    have slot := get_splice_later (P:=P) (i:=i) (j:=x-1) (by omega) ix P[i] S
    change predecessor Q (f x)=_
    unfold predecessor
    rw [fx,show x+S.length-1=(x-1)+S.length by omega,slot]
    simp only [laterRow,bump_eq]
    have length : 3≤(P.getD (x-1) ([],0)).1.length := by
      rw [List.getD_eq_getElem _ _ ix]
      exact (v.rows _ ix).nontrivial
    exact fromEnd_map f _ (by decide) length
  have fx : f x=x := if_pos (by omega)
  have fp : f (predecessor P x)=predecessor P x := if_pos (by omega)
  rw [fx,fp]
  rcases lt_or_eq_of_le (show x ≤ i+1 by omega) with earlier|rfl
  · unfold predecessor
    rw [get_splice_earlier h (by omega)]
  · obtain ⟨z,Z,rfl⟩ := List.exists_cons_of_ne_nil live
    let r := P[i]
    let t := (completedCore r [z]++[i+2],r.2+1)
    have vr : RowAt (i+1) r := v.rows i h
    have vt := completed_even vr awake ord fits 1 (by simp) (by decide)
    have vt' : RowAt (i+1) t := by simpa [t] using vt
    have cores := completed_core vr awake z
    unfold predecessor
    simp only [Nat.add_sub_cancel]
    have here := get_splice_body h r (z::Z) (j:=0) (by simp)
    rw [Nat.add_zero,first_face] at here
    change (Q.getD i ([],0))=t at here
    rw [here,List.getD_eq_getElem _ _ h]
    exact (core_third vt').symm.trans (congrArg (fun s=>fromEnd s 3) cores)

end LogicUnity.CrossRepo.RawCompletionLocality

#print axioms LogicUnity.CrossRepo.RawCompletionLocality.predecessor_splice
