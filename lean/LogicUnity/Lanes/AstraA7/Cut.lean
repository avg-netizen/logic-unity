import LogicUnity.Lanes.AstraA7.Return

namespace LogicUnity.Lanes.AstraA7.Return
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawBLPWellFormed RawAffineTransient
open Stages Band

/-- The next copy window isolates the final even face from stage k.
Its reference to y is in the moved band. -/
theorem single_even (j : ℕ) :
    let k := j+2
    let y := a k (j+1)
    let z := a k k
    let n := z+k
    let s := face (left k k) y z (j+1)
    (∃ t, (after j).getLast?=some t ∧ cutLo t=n-1 ∧ cutHi t=n ∧
      spanRows (after j) t=[s] ∧ y∈s.1 ∧ moved t y) ∧ ¬Affine (after j) := by
  intro k y z n s
  let L := image y z j ++ [z+j+1]
  let c := n+(j+1)
  let t := cap L n c (j+1)
  have last : (after j).getLast?=some t := by
    change (_ ++ block L n c (j+1) 0).getLast?=some t
    have eq : block L n c (j+1) 0=evens L n c (j+1)++[t] := rfl
    rw [eq,←List.append_assoc,List.getLast?_concat]
  have lo : cutLo t=n-1 := by
    have il : (image y z j).length=j+2 := by simp [image]
    have eq : t.1=image y z j ++ [z+j+1,n] ++ List.range' c (j+1+2) := by
      simp [t,cap,L,List.append_assoc]
    rw [cutLo,fromEnd,eq]
    rw [show (image y z j ++ [z+j+1,n] ++ List.range' c (j+1+2)).length-(t.2+2)=
      (image y z j).length by change _-(j+1+2+2)=_; simp [il]]
    rw [List.append_assoc,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    change z+j+1=n-1
    unfold n k;omega
  have hi : cutHi t=n := by
    rw [cutHi,fromEnd,show t.1=L++[n]++List.range' c (j+1+2) from rfl]
    rw [show (L++[n]++List.range' c (j+1+2)).length-(t.2+1)=L.length by
      change _-(j+1+2+1)=_;simp]
    rw [List.append_assoc,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have span : spanRows (after j) t=[s] := by
    let H := history k k ++ evens (left k k) y z (j+1)
    have split : below k=H++[s] := by
      change history k k ++ evens (left k k) y z (j+1+1)=_
      rw [evens,List.range_succ,List.map_append,←List.append_assoc]
      rfl
    have len : H.length=n-1-1 := by
      have e : (history k k).length+1=z := prior_len le_rfl
      simp only [H,evens,List.length_append,List.length_map,List.length_range]
      unfold n; have : k=j+2 := rfl;omega
    rw [spanRows,lo,hi,show n-(n-1)=1 by unfold n k;omega,←len]
    unfold after
    dsimp only
    rw [split,List.append_assoc,List.append_assoc,List.drop_left]
    rfl
  have mem : y∈s.1 := by simp [s,face]
  have mv : moved t y := by
    have e : z=y+k := a_succ k (j+1)
    refine ⟨le_rfl,?_⟩
    rw [lo];unfold n k;omega
  refine ⟨⟨t,last,lo,hi,span,mem,mv⟩,?_⟩
  rintro ⟨u,h,_,af⟩
  obtain rfl := Option.some.inj (h.symm.trans last)
  exact (af s (by simp [span]) y mem).elim (not_lt.mpr mv.1) (not_le.mpr mv.2)

#print axioms single_even
end LogicUnity.Lanes.AstraA7.Return
