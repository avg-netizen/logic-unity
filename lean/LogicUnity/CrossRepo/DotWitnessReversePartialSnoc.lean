import LogicUnity.CrossRepo.DotWitnessReversePartialCut

namespace LogicUnity.CrossRepo.DotWitnessReversePartialSnoc

open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open DotWitnessReverseAtomicRaw DotWitnessReversePartialCut

private theorem odd_bounds {i : ℕ} {r : Row×ℕ} (A : RowAt i r)
    (B : suitable r.1 = true) {T : Row} {x : ℕ}
    (X : gapLo r < x ∧ x < gapHi r) (K : ∀ t∈T, t<x) :
    suitable (oddFace r i T).1 = true ∧
      gapLo (oddFace r i T) < x ∧ x < gapHi (oddFace r i T) := by
  obtain ⟨Len,Len2⟩ := suitable_size A B
  let head := r.1.take r.2
  let tail := (r.1.drop r.2).dropLast
  let fresh := List.range' (i+1) (T.length+1)
  have H : head.length = r.2 := by simp [head,List.length_take]; omega
  have TT : tail.length = r.2 := by simp [tail,List.length_dropLast,List.length_drop]; omega
  have FL : fresh.length = T.length+1 := by simp [fresh]
  have Decomp : (oddFace r i T).1 = (head++T)++(tail++fresh) := by
    simp only [oddFace,completedCore,head,tail,fresh,List.append_assoc]
  have LNew : (oddFace r i T).1.length = 2*(r.2+T.length)+1 := by
    rw [Decomp]
    simp only [List.length_append,H,TT,FL]
    omega
  have Suit : suitable (oddFace r i T).1 = true := by
    unfold suitable
    rw [LNew]
    have Long : 3 < 2*(r.2 + T.length)+1 := by omega
    have Odd : (2*(r.2 + T.length)+1)%2=1 := by omega
    rw [decide_eq_true Long,Odd]
    rfl
  have PreLen : (head++T).length = r.2+T.length := by simp [H]
  have Hi : gapHi (oddFace r i T) = gapHi r := by
    unfold gapHi
    rw [Decomp,show (oddFace r i T).2 = (head++T).length by exact PreLen.symm,
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,
      List.getD_append _ _ _ _ (by omega : 0<tail.length)]
    rw [List.getD_eq_getElem _ _ (by omega : 0<tail.length),List.getD_eq_getElem _ _ (by omega : r.2<r.1.length)]
    unfold tail
    simp only [List.getElem_dropLast,List.getElem_drop,Nat.add_zero]
  refine ⟨Suit,?_,Hi.symm ▸ X.2⟩
  unfold gapLo
  rw [Decomp,show (oddFace r i T).2 = (head++T).length by exact PreLen.symm,
    List.getD_append _ _ _ _ (by omega : (head++T).length-1 < (head++T).length)]
  rcases lt_or_ge ((head++T).length-1) head.length with E|E
  · have Z : (head++T).length-1=r.2-1 := by omega
    rw [List.getD_append _ _ _ _ E,Z,List.getD_eq_getElem _ _ (by omega : r.2-1<head.length)]
    unfold head
    rw [List.getElem_take]
    exact (List.getD_eq_getElem _ _ (by omega : r.2-1<r.1.length)) ▸ X.1
  · rw [List.getD_append_right _ _ _ _ E,List.getD_eq_getElem _ _ (by omega)]
    exact K _ (List.getElem_mem _)

variable {P : Pat} {k : ℕ} {T : Row} {x : ℕ}

theorem cut_prefix (C : Cut P k (T++[x])) : Cut P k T := by
  refine ⟨C.valid,C.fit,C.suit,?_,?_⟩
  · exact (List.pairwise_append.mp C.ord).1
  · intro t X
    exact C.window t (List.mem_append_left _ X)

private theorem split_stage (C : Cut P k T) :
    let r := P[k]'C.fit
    let B := P.take k ++ evenFaces r (k+1) T
    let D := (P.drop (k+1)).map (laterRow (k+1) T.length)
    cutTape P k T = B ++ [oddFace r (k+1) T] ++ D ∧ B.length=k+T.length := by
  dsimp
  rw [cut_shape C,block_split]
  simp [List.append_assoc,List.length_take,Nat.min_eq_left (Nat.le_of_lt C.fit)]

theorem next_atomic (C : Cut P k (T++[x])) :
    Cut (cutTape P k T) (k+T.length) [x] ∧
      cutTape (cutTape P k T) (k+T.length) [x] = cutTape P k (T++[x]) := by
  let C0 := cut_prefix C
  let r := P[k]'C.fit
  let B := P.take k ++ evenFaces r (k+1) T
  let D := (P.drop (k+1)).map (laterRow (k+1) T.length)
  obtain ⟨Form,Len⟩ := split_stage C0
  change cutTape P k T = B ++ [oddFace r (k+1) T] ++ D at Form
  change B.length=k+T.length at Len
  have Fit : k+T.length < (cutTape P k T).length := by
    rw [(cut_valid C0).2]
    have := C.fit
    omega
  have Get : (cutTape P k T).getD (k+T.length) ([],0) = oddFace r (k+1) T := by
    rw [Form,←Len,List.append_assoc,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have Take : (cutTape P k T).take (k+T.length) = B := by
    rw [Form,←Len,List.append_assoc,List.take_left]
  have Drop : (cutTape P k T).drop (k+T.length+1) = D := by
    have D' : k+T.length+1 = (B++[oddFace r (k+1) T]).length := by simp [Len]
    rw [Form,D',List.drop_append_length]
  have F (t : ℕ) (Mt : t∈T) : t<x :=
    (List.pairwise_append.mp C.ord).2.2 t Mt x (List.mem_singleton_self _)
  have A := odd_bounds (C.valid.rows k C.fit) C.suit
    (C.window x (List.mem_append_right _ (List.mem_singleton_self _))) F
  have Alt : (cutTape P k T)[k+T.length]'Fit = oddFace r (k+1) T :=
    (List.getD_eq_getElem _ _ Fit).symm.trans Get
  refine ⟨⟨(cut_valid C0).1,Fit,by rw [Alt]; exact A.1,by simp [Increasing],?_⟩,?_⟩
  · intro y Y
    obtain rfl := List.mem_singleton.mp Y
    rw [Alt]
    exact A.2
  · rw [cutTape,Get,Take,Drop,cut_shape C]
    change B ++ compBlock (oddFace r (k+1) T) (k+T.length+1) [x] ++
      D.map (laterRow (k+T.length+1) 1) = _
    have Ln : k+T.length+1 = k+1+T.length := by omega
    rw [Ln]
    exact (splice_snoc (P.take k) (P.drop (k+1)) r (k+1) x T
      (by dsimp [r]; have := (suitable_size (C.valid.rows k C.fit) C.suit).1; omega)).symm

#print axioms cut_prefix
#print axioms next_atomic

end LogicUnity.CrossRepo.DotWitnessReversePartialSnoc

