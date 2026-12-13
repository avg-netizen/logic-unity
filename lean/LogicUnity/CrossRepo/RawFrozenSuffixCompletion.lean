import LogicUnity.CrossRepo.RawFrozenSuffixExpand
import Mathlib.Data.List.Sort

/-! Completion over an isolated suffix transports the
whole inserted chain. The old prefix is not inspected
by a new high row, and the only suitable low row is a
native root with the already trivial base gap (1,2). -/
namespace LogicUnity.CrossRepo.RawFrozenSuffixCopy
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawCompletionLocality
open RawCompletionTransport RawAncestrySignatures RawStableFrontier

private theorem high_append {s t : Row} (hs : High s) (ht : High t) : High (s++t) :=
  fun x m=>(List.mem_append.mp m).elim (hs x) (ht x)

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

private theorem compBlock_high {r : Row×ℕ} {S : Row} {i : ℕ}
    (hr : High r.1) (hs : High S) (hi : 3  ≤  i) :
    Isolated (compBlock r i S) := by
  have h (T : Row) (ht : High T) (k : ℕ) :
      High (completedCore r T++List.range' (i+1) k) := by
    apply high_append
    · unfold completedCore
      apply high_append
      · apply high_append
        · exact fun x m=>hr _ (List.mem_of_mem_take m)
        · exact ht
      · exact fun x m=>hr _ (List.mem_of_mem_drop (List.mem_of_mem_dropLast m))
    · intro x hx
      obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hx
      omega
  intro t m
  unfold compBlock at m
  rcases List.mem_append.mp m with drawn|last
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp drawn
    exact .high (h _ (fun x m=>hs _ (List.mem_of_mem_take m)) _)
  · obtain rfl := List.mem_singleton.mp last
    exact .high (h S hs _)

private theorem compBlock_active {r : Row×ℕ} {S : Row} {i : ℕ}
    (hr : Active r) (hs : High S) (hi : 3 ≤ i) : Isolated (compBlock r i S) := by
  rcases hr with h|⟨z,step,fit,h,eq⟩
  · exact compBlock_high h hs hi
  obtain ⟨row,l⟩ := r
  change row=[0,1,2]++z at eq
  subst row
  change 3 ≤ l at step
  change l+2 ≤ z.length at fit
  have shape (T : Row) (ht : High T) (k m : ℕ) (cover : m+1 ≤ T.length+k) :
      Shell (completedCore ([0,1,2]++z,l) T++List.range' (i+1) k,l+m) := by
    let Z := z.take (l-3)++T++(z.drop (l-3)).dropLast++List.range' (i+1) k
    have e : completedCore ([0,1,2]++z,l) T++List.range' (i+1) k=[0,1,2]++Z := by
      have hlen : ([0,1,2] : Row).length ≤ l := step
      simp only [Z,completedCore,List.take_append,List.drop_append,
        List.take_of_length_le hlen,List.drop_of_length_le hlen,List.nil_append,
        show ([0,1,2] : Row).length=3 from rfl]
      simp only [List.append_assoc]
    rw [e]
    apply Shell.mixed (by omega : 3 ≤ l+m)
    · simp only [Z,List.length_append,List.length_take,List.length_dropLast,List.length_drop,List.length_range']
      rw [Nat.min_eq_left (by omega)]
      omega
    · apply high_append
      · apply high_append
        · apply high_append
          · exact fun x m=>h x (List.mem_of_mem_take m)
          · exact ht
        · exact fun x m=>h x (List.mem_of_mem_drop (List.mem_of_mem_dropLast m))
      · intro x hx
        obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hx
        omega
  intro t m
  unfold compBlock at m
  rcases List.mem_append.mp m with drawn|last
  · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp drawn
    have ht : High (S.take (j+1)) := fun x m=>hs x (List.mem_of_mem_take m)
    have jS := List.mem_range.mp mj
    have length : (S.take (j+1)).length=j+1 := by simp [List.length_take,show j+1≤S.length by omega]
    simpa only [Nat.add_assoc] using shape (S.take (j+1)) ht (j+1) (j+1) (by omega)
  · obtain rfl := List.mem_singleton.mp last
    exact shape S hs (S.length+1) S.length (by omega)

private theorem later_shell {r : Row×ℕ} (h : Shell r) (i n : ℕ) (hi : 3  ≤  i) :
    Shell (laterRow i n r) := by
  have b {s : Row} (hs : High s) : High (s.map (bump i n)) := by
    intro x m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have g := hs _ my
    unfold bump
    split <;> omega
  have low : ([0,1,2] : Row).map (bump i n)=[0,1,2] := by simp [bump,
    show ¬i<0 by omega,show ¬i<1 by omega,show ¬i<2 by omega]
  cases h with
  | high ht => exact .high (b ht)
  | @root z len ht =>
    have out : Shell ([0,1,2]++z.map (bump i n),2) :=
      Shell.root (by simpa only [List.length_map] using len) (b ht)
    simpa only [laterRow,List.map_append,low] using out
  | @node z len ht =>
    have out : Shell ([0,1,2]++z.map (bump i n),3) :=
      Shell.node (by simpa only [List.length_map] using len) (b ht)
    simpa only [laterRow,List.map_append,low] using out

  | @mixed z l step fit ht =>
    have out : Shell ([0,1,2]++z.map (bump i n),l) :=
      Shell.mixed step (by simpa only [List.length_map] using fit) (b ht)
    simpa only [laterRow,List.map_append,low] using out

private def suffixSplice (D : Pat) (k : ℕ) (r : Row×ℕ) (S : Row) :=
  D.take k++compBlock r (k+3) S++(D.drop (k+1)).map (laterRow (k+3) S.length)

private theorem suffix_splice_iso {D : Pat} {k : ℕ} {r : Row×ℕ} {S : Row}
    (iso : Isolated D) (hi : Active r) (hs : High S) : Isolated (suffixSplice D k r S) := by
  apply isolated_append
  · apply isolated_append
    · exact fun r h=>iso _ (List.mem_of_mem_take h)
    · exact compBlock_active hi hs (by omega)
  · intro p m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    exact later_shell (iso _ (List.mem_of_mem_drop mq)) _ _ (by omega)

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

theorem inflate_base (D : Pat) : inflate base D=base++D := by
  have zero : sh 3 0=id := by funext x;unfold sh;split <;> simp
  have idRow : mapRow id=id := by funext x;cases x;simp [mapRow]
  simp [inflate,Lift,show base.length=2 from rfl,zero,idRow]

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

theorem insertion_empty {P : Pat} {k : ℕ} {r : Row×ℕ}
    (e : P[k]?=some r) (empty : inserted P (gapLo r) (gapHi r)=[]) :
    fullcomp P (k+1)=P := by
  rw [fullcomp_at e,empty]
  simp [comp]

private theorem root_gap_of_base {P : Pat} (v : Valid P) (z : Row) :
    inserted P (gapLo ([0,1,2]++z,2)) (gapHi ([0,1,2]++z,2))=[] := by
  have e := v.starts.getElem (i:=1) (show 1<base.length by decide)
  have pred : predecessor P 2=1 := by
    unfold predecessor
    rw [show 2-1=1 by decide,List.getD_eq_getElem _ _ (by have := v.base_len;omega)]
    exact congrArg (fun t : Row×ℕ=>fromEnd t.1 3) e.symm
  exact triv_of_predecessor (r:=([0,1,2]++z,2)) (show 1<2 by decide) (show predecessor P 2 ≤ 1 by omega)

theorem completion_at_cut {U D : Pat} {k : ℕ} (u : Valid U) (v : Valid (base++D))
    (iso : Isolated D) (hk : k<D.length) (good : suitable D[k].1=true) :
    ∃ Y, fullcomp (base++D) (k+3)=base++Y ∧
      fullcomp (inflate U D) (U.length+k+1)=inflate U Y ∧ Isolated Y := by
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
  have view {r : Row×ℕ} (h : Shell r) :
      Active r ∨ (∃ z : Row,z.length=2 ∧ r=([0,1,2]++z,2)) ∨
        (∃ z : Row,z.length=3 ∧ r=([0,1,2]++z,3)) := by
    cases h with
    | high hi => exact .inl (.inl hi)
    | mixed step fit hi => exact .inl (.inr ⟨_,step,fit,hi,rfl⟩)
    | root len _ => exact .inr (.inl ⟨_,len,rfl⟩)
    | node len _ => exact .inr (.inr ⟨_,len,rfl⟩)
  change suitable r.1=true at good
  rcases view (iso r (by exact List.getElem_mem ..)) with rh|⟨z,l,eq⟩|⟨z,l,eq⟩
  · let T := inserted (base++D) (gapLo r) (gapHi r)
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
    · exact ⟨D,insertion_empty rr₁ emp,insertion_empty rr₂ (by simp [te,emp]),iso⟩
    let S := T.insertionSort (· ≤ ·)
    have sort : (T.map f).insertionSort (· ≤ ·)=S.map f := by
      symm
      apply List.map_insertionSort
      exact fun x _ y _=>(shift_mono _ _).le_iff_le.symm
    have live : T.map f ≠ [] := by simpa using emp
    have g1 := splice_relation (k+2) rr₁ emp
    have g2 := splice_relation (U.length+k) rr₂ live
    rw [sort] at g2
    have highS : High S := by
      intro x hx
      have g : gapLo r=cutLo r := by
        obtain ⟨len,_⟩ := suitable_size rr good
        unfold gapLo cutLo fromEnd
        rw [len,show 2*r.2+1-(r.2+2)=r.2-1 by omega]
      have lb : 3 ≤ gapLo r := g ▸ active_cut rr rh
      exact lb.trans ((inserted_sort v (lo:=gapLo r) fit).2 x hx).1.le
    refine ⟨suffixSplice D k r S,?_,?_,suffix_splice_iso iso rh highS⟩
    · rw [fullcomp_at rr₁]
      exact g1.trans (by simpa only [Nat.add_comm] using (splice_at_base (D:=D) (k:=k) r S))
    · rw [fullcomp_at rr₂,te]
      exact g2.trans (splice_inflate u r S)
  · have froot : mapRow f ([0,1,2]++z,2)=([0,1,2]++List.map f z,2) := by
      simp [mapRow,f,sh]
    rw [eq] at rr₁ rr₂
    refine ⟨D,?_,?_,iso⟩
    · exact insertion_empty rr₁ (root_gap_of_base v z)
    · rw [froot] at rr₂
      exact insertion_empty rr₂ (root_gap_of_base vu _)
  · rw [eq] at good
    simp [suitable,l] at good

#print axioms completion_at_cut
end LogicUnity.CrossRepo.RawFrozenSuffixCopy
