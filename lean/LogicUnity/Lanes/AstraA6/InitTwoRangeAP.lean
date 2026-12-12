import LogicUnity.Lanes.AstraA6.InitSixthCompletedFrame
import Mathlib.Data.List.Range
import Mathlib.Data.List.Nodup

/-! On the long, consecutive paired rows of the init chart, the raw
copy can be checked by arithmetic rather than a separate list search
for every entry. This theorem does not change the raw operation. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.TrackA.Raw.Case
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

private theorem range_getD (a n i : ℕ) (h : i<n) :
    (List.range' a n).getD i 0=a+i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using h)]
  simp

private theorem range_idxOf (a n i : ℕ) (h : i<n) :
    (List.range' a n).idxOf (a+i)=i := by
  simpa using List.get_idxOf (l:=List.range' a n) (by simp [List.nodup_range']) ⟨i,by simpa using h⟩

private theorem optMap_some_eq_map {xs : Row} (f : ℕ→Option ℕ) (g : ℕ→ℕ)
    (H : ∀ x∈xs,f x=some (g x)) :
    optMap f xs=some (xs.map g) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [optMap,H x (by simp),ih (fun y hy=>H y (by simp [hy]))]
    rfl

theorem ap_two_consecutive_ranges (s : Row) (a b l d : ℕ) (h : 2≤l) (d1 : d≤1)
    (a0 : 0<a) (ceil : ∀ x∈s, x≤(if d=0 then a+l-1 else b)) :
    ap s (List.range' a l++List.range' b (l+d)) l=
      some (s.map (fun x=>if x<a then x else b+(x-a))) := by
  let T := List.range' a l++List.range' b (l+d)
  have TL : T.length=l+(l+d) := by simp [T]
  have L (i : ℕ) (hi : i<l) : T.getD i 0=a+i := by
    change (List.range' a l++List.range' b (l+d)).getD i 0=_
    rw [List.getD_append _ _ _ _ (by simpa using hi)]
    exact range_getD a l i hi
  have R (i : ℕ) (hi : i<l+d) : T.getD (l+i) 0=b+i := by
    change (List.range' a l++List.range' b (l+d)).getD (l+i) 0=_
    rw [List.getD_append_right _ _ _ _ (by simp),List.length_range',Nat.add_sub_cancel_left]
    exact range_getD b (l+d) i hi
  have head : T.headD 0=a := by
    change (List.range' a l++List.range' b (l+d)).headD 0=a
    obtain ⟨j,rfl⟩ : ∃ j,l=j+1 := ⟨l-1,by omega⟩
    rw [List.range'_succ]
    rfl
  have start : fromEnd T (l+2)=a+(l+d-2) := by
    rw [fromEnd,TL,show l+(l+d)-(l+2)=l+d-2 by omega]
    exact L _ (by omega)
  have dest : fromEnd T 2=b+(l+d-2) := by
    rw [fromEnd,TL,show l+(l+d)-2=l+(l+d-2) by omega]
    exact R _ (by omega)
  have upper : fromEnd T (l+1)=if d=0 then a+l-1 else b := by
    rw [fromEnd,TL]
    by_cases e : d=0
    · subst d
      rw [if_pos rfl,show l+(l+0)-(l+1)=l-1 by omega,L _ (by omega)]
      omega
    · rw [if_neg e,show l+(l+d)-(l+1)=l+0 by omega,R _ (by omega),Nat.add_zero]
  have Ix (x : ℕ) (hx : a≤x) (hi : x<a+l) :
      x∈T ∧ T.idxOf x=x-a := by
    have m : x∈List.range' a l := by
      exact List.mem_range'.mpr ⟨x-a,by omega,by omega⟩
    refine ⟨List.mem_append_left _ m,?_⟩
    change (List.range' a l++List.range' b (l+d)).idxOf x=_
    rw [List.idxOf_append_of_mem m]
    conv_lhs => rw [show x=a+(x-a) by omega]
    exact range_idxOf _ _ _ (by omega)
  change ap s T l=_
  unfold ap
  rw [if_neg (by rw [TL,start]; omega)]
  apply optMap_some_eq_map
  intro x hx
  have hi : x≤fromEnd T (l+1) := upper.symm ▸ ceil x hx
  unfold apEntry
  rw [if_neg (by omega),head]
  split
  · rfl
  · next alb =>
    rw [start,dest]
    by_cases xp : x<a+(l+d-2)
    · have ⟨mem,ind⟩ := Ix x (by omega) (by omega)
      rw [if_pos xp,if_pos mem,ind,show x-a+l=l+(x-a) by omega,R _ (by omega)]
    · rw [if_neg xp,show b+(l+d-2)+x-(a+(l+d-2))=b+(x-a) by omega]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.ap_two_consecutive_ranges
