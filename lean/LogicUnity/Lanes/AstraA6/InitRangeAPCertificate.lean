import LogicUnity.TrackA.RawBLP
import Mathlib.Data.List.Range
import Mathlib.Data.List.Nodup

/-! Certificates for a consecutive run in a raw AP call. The
checker uses exact interval and index arithmetic and leaves the
original raw AP definition unchanged. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw

private theorem rangeGet (a n i : ℕ) (hi : i<n) :
    (List.range' a n).getD i 0=a+i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hi)]
  simp

private theorem rangeIndex (a n i : ℕ) (hi : i<n) :
    (List.range' a n).idxOf (a+i)=i := by
  have nodup : (List.range' a n).Nodup := by simp [List.nodup_range']
  simpa using List.get_idxOf nodup ⟨i,by simpa using hi⟩

private theorem mapped_range {f : ℕ→Option ℕ} {u v n : ℕ}
    (H : ∀ i<n,f (u+i)=some (v+i)) :
    optMap f (List.range' u n)=some (List.range' v n) := by
  induction n generalizing u v with
  | zero=>rfl
  | succ n ih=>
    rw [List.range'_succ,List.range'_succ]
    have origin : f u=some v := by simpa using H 0 (by omega)
    have r := ih (u:=u+1) (v:=v+1) (fun i hi=>by
      simpa only [Nat.add_assoc,show 1+i=i+1 by omega] using H (i+1) (by omega))
    rw [optMap,origin,r]

theorem optMap_append_some {α β : Type} (f : α→Option β) {xs ys : List α} {u v : List β}
    (hx : optMap f xs=some u) (hy : optMap f ys=some v) :
    optMap f (xs++ys)=some (u++v) := by
  induction xs generalizing u with
  | nil=>
    obtain rfl : []=u := Option.some.inj hx
    exact hy
  | cons x xs ih=>
    change (match f x,optMap f xs with
      | some y,some z=>some (y::z)
      | _,_=>none)=some u at hx
    cases e : f x with
    | none=>simp [e] at hx
    | some y=>
      cases ex : optMap f xs with
      | none=>simp [e,ex] at hx
      | some z=>
        have eq : y::z=u := Option.some.inj (by simpa only [e,ex] using hx)
        subst u
        simp only [List.cons_append,optMap,e,ih ex,List.cons_append]

/-- On a complete run below the row head, AP preserves every entry. -/
theorem apEntry_old_run (t : Row) (l u n : ℕ) (head : u+n≤t.headD 0)
    (hi : u+n≤fromEnd t (l+1)+1) :
    optMap (apEntry t l) (List.range' u n)=some (List.range' u n) := by
  apply mapped_range
  intro i il
  simp only [apEntry,if_neg (by omega : ¬fromEnd t (l+1)<u+i),if_pos (by omega : u+i<t.headD 0)]

/-- On the run after the pivot, AP is a translation. -/
theorem apEntry_new_run (t : Row) (l u n : ℕ)
    (head : t.headD 0≤u) (pivot : fromEnd t (l+2)≤u)
    (hi : u+n≤fromEnd t (l+1)+1) :
    optMap (apEntry t l) (List.range' u n)=some
      (List.range' (fromEnd t 2+u-fromEnd t (l+2)) n) := by
  apply mapped_range
  intro i il
  simp only [apEntry,if_neg (by omega : ¬fromEnd t (l+1)<u+i),
    if_neg (by omega : ¬u+i<t.headD 0),if_neg (by omega : ¬u+i<fromEnd t (l+2))]
  congr 1
  omega

/-- In the lookup region, the two matching row runs must sit exactly
l positions apart. The prefix cut ensures the lookup finds this
occurrence, not a preceding one. -/
theorem apEntry_lookup_run (t : Row) (l u v n : ℕ) (P Q R S : Row)
    (left : t=P++List.range' u n++Q) (right : t=R++List.range' v n++S)
    (before : ∀ x∈P,x<u) (offset : P.length+l=R.length)
    (head : t.headD 0≤u) (pivot : u+n≤fromEnd t (l+2))
    (hi : u+n≤fromEnd t (l+1)+1) :
    optMap (apEntry t l) (List.range' u n)=some (List.range' v n) := by
  apply mapped_range
  intro i il
  have hmem : u+i∈List.range' u n := List.mem_range'.mpr ⟨i,il,by simp⟩
  have absent : u+i∉P := fun yes=>by have := before _ yes; omega
  have mem : u+i∈t := by rw [left]; exact List.mem_append_left _ (List.mem_append_right _ hmem)
  have idx : t.idxOf (u+i)=P.length+i := by
    rw [left,List.append_assoc,List.idxOf_append_of_notMem absent,
      List.idxOf_append_of_mem hmem,rangeIndex u n i il]
  have get : t.getD (R.length+i) 0=v+i := by
    rw [right,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa using il),←List.getD_eq_getElem?_getD]
    exact rangeGet v n i il
  simp only [apEntry,if_neg (by omega : ¬fromEnd t (l+1)<u+i),
    if_neg (by omega : ¬u+i<t.headD 0),if_pos (by omega : u+i<fromEnd t (l+2)),
    if_pos mem,idx,show P.length+i+l=R.length+i by omega,get]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.apEntry_lookup_run
