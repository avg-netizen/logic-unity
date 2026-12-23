import LogicUnity.CrossRepo.DotRankWidthCompressionExternal
import LogicUnity.CrossRepo.RawValidExpansion

namespace LogicUnity.CrossRepo.DotRankWidthCompressionColumns
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open DotRankWidthCompressionExternal

abbrev Pairs := List (ℕ×ℕ)
def lefts (A : Pairs) : Row := A.map Prod.fst
def rights (A : Pairs) : Row := A.map Prod.snd
def rig (A : Pairs) (J : Row) (i : ℕ) : Row×ℕ :=
  (lefts A++(J++(rights A++[i,i+1])),A.length+J.length)

@[simp] theorem lefts_len (A : Pairs) : (lefts A).length=A.length := by simp [lefts]
@[simp] theorem rights_len (A : Pairs) : (rights A).length=A.length := by simp [rights]
@[simp] theorem rig_len (A : Pairs) (J : Row) (i : ℕ) :
    (rig A J i).1.length=2*A.length+J.length+2 := by simp [rig];omega
@[simp] theorem rig_step (A : Pairs) (J : Row) (i : ℕ) :
    (rig A J i).2=A.length+J.length := rfl

theorem rig_row {A : Pairs} {J : Row} {i : ℕ} (N : 2≤A.length) (T : J.length≤2)
    (O : Increasing (rig A J i).1) : RowAt i (rig A J i) := by
  refine ⟨O,by simp;omega,?_,?_,?_⟩
  · unfold fromEnd
    rw [rig_len]
    change (lefts A++(J++(rights A++[i,i+1]))).getD (2*A.length+J.length+2-2) 0=i
    rw [List.getD_append_right _ _ _ _ (by simp;omega),lefts_len,
      List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by simp;omega),rights_len]
    rw [show 2*A.length+J.length+2-2-A.length-J.length-A.length=0 by omega]
    rfl
  · unfold fromEnd
    rw [rig_len]
    change (lefts A++(J++(rights A++[i,i+1]))).getD (2*A.length+J.length+2-1) 0=i+1
    rw [List.getD_append_right _ _ _ _ (by simp;omega),lefts_len,
      List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by simp;omega),rights_len]
    rw [show 2*A.length+J.length+2-1-A.length-J.length-A.length=1 by omega]
    rfl
  · simp only [rig_len,rig_step,StepAllowed]
    omega

theorem cut_lo (A : Pairs) (J : Row) (i : ℕ) :
    cutLo (rig A J i)=(J++(rights A++[i,i+1])).getD 0 0 := by
  unfold cutLo fromEnd
  rw [rig_len,rig_step]
  change (lefts A++(J++(rights A++[i,i+1]))).getD (2*A.length+J.length+2-(A.length+J.length+2)) 0=_
  rw [List.getD_append_right _ _ _ _ (by simp;omega),lefts_len]
  congr 2;omega

theorem cut_hi (A : Pairs) (J : Row) (i : ℕ) :
    cutHi (rig A J i)=(J++(rights A++[i,i+1])).getD 1 0 := by
  unfold cutHi fromEnd
  rw [rig_len,rig_step]
  change (lefts A++(J++(rights A++[i,i+1]))).getD (2*A.length+J.length+2-(A.length+J.length+1)) 0=_
  rw [List.getD_append_right _ _ _ _ (by simp;omega),lefts_len]
  congr 2;omega

theorem rig_left (A : Pairs) (J : Row) (i : ℕ) :
    (rig A J i).1.take ((rig A J i).1.length-((rig A J i).2+2))=lefts A := by
  rw [rig_len,rig_step,show 2*A.length+J.length+2-(A.length+J.length+2)=A.length by omega]
  change (lefts A++(J++(rights A++[i,i+1]))).take A.length=lefts A
  rw [←lefts_len A,List.take_left]

private theorem left_at {A : Pairs} {J : Row} {i j : ℕ} (H : j<A.length) :
    (rig A J i).1[j]'(by simp;omega)=A[j].1 := by
  change (lefts A++(J++(rights A++[i,i+1])))[j]'(by simp;omega)=_
  rw [List.getElem_append_left (by simpa using H)]
  simp [lefts]

private theorem right_at {A : Pairs} {J : Row} {i j : ℕ} (H : j<A.length) :
    (rig A J i).1[(rig A J i).2+j]'(by simp;omega)=A[j].2 := by
  change (lefts A++(J++(rights A++[i,i+1])))[A.length+J.length+j]'(by simp;omega)=_
  rw [List.getElem_append_right (by simp;omega)]
  simp only [lefts_len,show A.length+J.length+j-A.length=J.length+j by omega]
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [
    List.getElem_append_left (by simpa using H)]
  simp [rights]

theorem pair_image {A : Pairs} {J : Row} {i x y : ℕ}
    (V : RowAt i (rig A J i)) (M : (x,y)∈A) :
    apEntry (rig A J i).1 (rig A J i).2 x=some y := by
  obtain ⟨j,Jj,E⟩ := List.getElem_of_mem M
  have X : (rig A J i).1[j]'(by simp;omega)=x := (left_at (J:=J) (i:=i) Jj).trans (congrArg Prod.fst E)
  have Y : (rig A J i).1[(rig A J i).2+j]'(by simp;omega)=y := (right_at (J:=J) (i:=i) Jj).trans (congrArg Prod.snd E)
  have Fit := V.step_fits
  have C : cutLo (rig A J i)=(rig A J i).1[A.length]'(by simp;omega) := by
    unfold cutLo fromEnd
    have Z : (rig A J i).1.length-((rig A J i).2+2)=A.length := by simp;omega
    rw [Z]
    exact List.getD_eq_getElem _ _ (by simp;omega)
  have LX : x<cutLo (rig A J i) := by
    rw [C,←X]
    exact List.pairwise_iff_getElem.mp V.increasing _ _ _ _ Jj
  have H : (rig A J i).1.headD 0≤x := by
    rw [head_getD,List.getD_eq_getElem _ _ (by simp),←X]
    rcases Nat.eq_zero_or_pos j with rfl|Jp
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp V.increasing _ _ _ _ Jp).le
  have B := cuts V
  have N : x ∈ (rig A J i).1 := X ▸ List.getElem_mem _
  have Z : (rig A J i).1.idxOf x = j := by
    have Q := V.increasing.nodup.idxOf_getElem j (by simp;omega)
    rwa [X] at Q
  change x<fromEnd (rig A J i).1 ((rig A J i).2+2) at LX
  have U : x≤fromEnd (rig A J i).1 ((rig A J i).2+1) := LX.le.trans B.1.le
  unfold apEntry
  rw [if_neg (not_lt.mpr U),if_neg (not_lt.mpr H),if_pos LX,if_pos N,Z]
  have ZD : (rig A J i).1.getD (j+(rig A J i).2) 0=y := by
    have Eq : j+(rig A J i).2=(rig A J i).2+j := Nat.add_comm ..
    rw [Eq]
    exact (List.getD_eq_getElem _ _ (by simp;omega)).trans Y
  exact congrArg some ZD

theorem external_pair {A : Pairs} {J : Row} {i x y : ℕ}
    (V : RowAt i (rig A J i))
    (B : (rig A J i).1.headD 0≤x) (L : x<cutLo (rig A J i))
    (M : apEntry (rig A J i).1 (rig A J i).2 x=some y) :
    (x,y)∈A := by
  have X := external_named V B L M
  rw [rig_left] at X
  obtain ⟨q,Q,E⟩ := List.mem_map.mp X
  have P : (x,q.2)∈A := by rw [←E];exact Q
  have R := pair_image V P
  have F := Option.some.inj (R.symm.trans M)
  simpa [F] using P

/-- Ordered deletion of paired columns. The first two pairs are retained,
so the two cut positions cannot change in any separator mode. -/
def selectPairs (A : Pairs) (live : Row) : Pairs :=
  A.take 2 ++ (A.drop 2).filter (fun q=>q.1∈live)

theorem selected_sublist (A : Pairs) (live : Row) : List.Sublist (selectPairs A live) A := by
  have H := List.Sublist.append (List.Sublist.refl (A.take 2)) (List.filter_sublist (p:=fun q : ℕ×ℕ=>q.1∈live) (l:=A.drop 2))
  simpa only [selectPairs,List.take_append_drop] using H

theorem selected_keep {A : Pairs} {live : Row} {x y : ℕ}
    (M : (x,y)∈A) (X : x∈live) : (x,y)∈selectPairs A live := by
  have N : (x,y)∈A.take 2++A.drop 2 := by simpa using M
  rcases List.mem_append.mp N with L|R
  · exact List.mem_append_left _ L
  · apply List.mem_append_right
    exact List.mem_filter.mpr ⟨R,by simpa using X⟩

theorem selected_length {A : Pairs} {live : Row} (H : 2≤A.length) :
    2≤(selectPairs A live).length := by
  simp [selectPairs,List.length_take,Nat.min_eq_left H]

theorem selected_row {A : Pairs} {J : Row} {i : ℕ} {live : Row}
    (N : 2≤A.length) (T : J.length≤2) (V : RowAt i (rig A J i)) :
    RowAt i (rig (selectPairs A live) J i) := by
  apply rig_row (selected_length N) T
  have S := selected_sublist A live
  have S₁ : List.Sublist (lefts (selectPairs A live)) (lefts A) := S.map _
  have S₂ : List.Sublist (rights (selectPairs A live)) (rights A) := S.map _
  exact List.Pairwise.sublist (S₁.append ((List.Sublist.refl J).append (S₂.append (List.Sublist.refl [i,i+1])))) V.increasing

private theorem rightCommon {A : Pairs} {live : Row} :
    rights (selectPairs A live)=rights (A.take 2)++rights ((A.drop 2).filter (fun q=>q.1∈live)) := by
  simp [rights,selectPairs]

private theorem getD_pre (P Q : Row) {k : ℕ} (H : k<P.length) : (P++Q).getD k 0=P.getD k 0 := by
  rw [List.getD_eq_getElem _ _ (by simp;omega),List.getD_eq_getElem _ _ H,List.getElem_append_left H]

theorem selected_cuts {A : Pairs} {J : Row} {i : ℕ} {live : Row} (N : 2≤A.length) :
    cutLo (rig (selectPairs A live) J i)=cutLo (rig A J i) ∧
    cutHi (rig (selectPairs A live) J i)=cutHi (rig A J i) := by
  have L : 2≤(J++rights (A.take 2)).length := by simp [List.length_take,Nat.min_eq_left N]
  have Q : rights A=rights (A.take 2)++rights (A.drop 2) := by
    simp only [rights,←List.map_append,List.take_append_drop]
  have E (R : Row) (k : ℕ) (K : k<2) :
      (J++((rights (A.take 2)++R)++[i,i+1])).getD k 0=
        (J++rights (A.take 2)).getD k 0 := by
    rw [show J++((rights (A.take 2)++R)++[i,i+1]) =
      (J++rights (A.take 2))++(R++[i,i+1]) by simp [List.append_assoc]]
    exact getD_pre _ _ (by omega)
  constructor
  · rw [cut_lo,cut_lo,rightCommon,Q,E _ 0 (by decide),E _ 0 (by decide)]
  · rw [cut_hi,cut_hi,rightCommon,Q,E _ 1 (by decide),E _ 1 (by decide)]

private theorem head_le_mem {r : Row} (O : Increasing r) {x : ℕ} (M : x∈r) :
    r.headD 0≤x := by
  obtain ⟨j,J,E⟩ := List.getElem_of_mem M
  rw [head_getD,List.getD_eq_getElem _ _ (by omega),←E]
  rcases Nat.eq_zero_or_pos j with rfl|P
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp O _ _ _ _ P).le

theorem selected_subrow (A : Pairs) (J : Row) (i : ℕ) (live : Row) :
    List.Sublist (rig (selectPairs A live) J i).1 (rig A J i).1 := by
  have S := selected_sublist A live
  have S₁ : List.Sublist (lefts (selectPairs A live)) (lefts A) := S.map _
  have S₂ : List.Sublist (rights (selectPairs A live)) (rights A) := S.map _
  exact S₁.append ((List.Sublist.refl J).append (S₂.append (List.Sublist.refl [i,i+1])))

theorem selected_head {A : Pairs} {J : Row} {i : ℕ} {live : Row}
    (V : RowAt i (rig A J i)) :
    (rig A J i).1.headD 0≤(rig (selectPairs A live) J i).1.headD 0 := by
  have H : 0<(rig (selectPairs A live) J i).1.length := by simp
  rw [head_getD (rig (selectPairs A live) J i).1,List.getD_eq_getElem _ _ H]
  exact head_le_mem V.increasing ((selected_subrow A J i live).subset (List.getElem_mem H))

/-- Exact retention of every successful partial action on the finite live
register list, while preserving ownership and both active cuts. -/
theorem selected_entry {A : Pairs} {J : Row} {i x y : ℕ} {live : Row}
    (N : 2≤A.length) (T : J.length≤2) (V : RowAt i (rig A J i))
    (X : x∈live)
    (E : apEntry (rig A J i).1 (rig A J i).2 x=some y) :
    apEntry (rig (selectPairs A live) J i).1 (rig (selectPairs A live) J i).2 x=some y := by
  let r := rig A J i
  let s := rig (selectPairs A live) J i
  have U : RowAt i s := selected_row N T V
  have H : r.1.headD 0≤s.1.headD 0 := selected_head V
  have C : cutLo s=cutLo r ∧ cutHi s=cutHi r := selected_cuts N
  have B : x≤cutHi r := by
    by_contra! P
    change fromEnd r.1 (r.2+1)<x at P
    change apEntry r.1 r.2 x=some y at E
    simp only [apEntry,if_pos P] at E
    contradiction
  by_cases Low : x<r.1.headD 0
  · have B' : x≤cutHi s := C.2.symm ▸ B
    have E₁ : apEntry r.1 r.2 x=some x := by
      change x≤fromEnd r.1 (r.2+1) at B
      simp only [apEntry,if_neg (not_lt.mpr B),if_pos Low]
    have E₂ : apEntry s.1 s.2 x=some x := by
      change x≤fromEnd s.1 (s.2+1) at B'
      simp only [apEntry,if_neg (not_lt.mpr B'),if_pos (Low.trans_le H)]
    exact E₂.trans (E₁.symm.trans E)
  by_cases Ext : x<cutLo r
  · have P := external_pair V (not_lt.mp Low) Ext E
    exact pair_image U (selected_keep P X)
  · have Lr : cutLo r≤x := not_lt.mp Ext
    have Ls := C.1.trans_le Lr
    have Bs : x≤cutHi s := C.2.symm ▸ B
    have Er := entry_affine V.increasing V.step_fits Lr B
    have Es := entry_affine U.increasing U.step_fits Ls Bs
    rw [V.own] at Er
    rw [U.own] at Es
    change apEntry s.1 s.2 x=some (i+x-cutLo s) at Es
    rw [C.1] at Es
    exact Es.trans (Er.symm.trans E)

#print axioms pair_image
#print axioms external_pair
#print axioms selected_row
#print axioms selected_cuts
#print axioms selected_entry
end LogicUnity.CrossRepo.DotRankWidthCompressionColumns
