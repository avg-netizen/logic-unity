import LogicUnity.Lanes.AstraA8.HistoryPaidCanonicalTail

/-! An arbitrary sparse context move may change the old
archive. The padded placement is conjugated on the affine
tail while acting identically on the new old archive. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {g f : ℕ→ℕ} {n m : ℕ} {S : ℕ→Prop}

def rebaseOwners (g : ℕ→ℕ) (n m x : ℕ) : ℕ :=
  if x≤m then x else g (x-(m-n))+(m-n)

theorem rebase_old {x : ℕ} (h : x≤m) : rebaseOwners g n m x=x := if_pos h

theorem rebase_tail {x : ℕ} (le : n≤m) (hi : n<x) :
    rebaseOwners g n m (x+(m-n))=g x+(m-n) := by
  unfold rebaseOwners
  rw [if_neg (by omega),Nat.add_sub_cancel]

theorem rebase_strict (mono : StrictMono g) (le : n≤m) :
    StrictMono (rebaseOwners g n m) := by
  intro x y lt
  have idy : y-(m-n)≤g (y-(m-n)) := mono.id_le _
  unfold rebaseOwners
  split_ifs with a b b
  · exact lt
  · omega
  · omega
  · have e := mono (show x-(m-n)<y-(m-n) by omega)
    omega

private theorem rebase_point (mono : StrictMono g) (fix : ∀ x≤n,g x=x)
    (F : Ren n m S f) {x : ℕ} (xs : S x) :
    f (g x)=rebaseOwners g n m (f x) := by
  by_cases old : x≤n
  · rw [fix _ old,rebase_old (F.low xs old)]
  have h : n<x := by omega
  have big : n<g x := h.trans_le (mono.id_le x)
  rw [F.shift _ big,F.shift _ h,rebase_tail F.le h]

/-- The semantic reference map commutes with a sparse
relocation of the tail; the marker uses the actual new
owner's successor, even across a jump in positions. -/
theorem rebase_role_row {i : ℕ} {r : R} (mono : StrictMono g)
    (fix : ∀ x≤n,g x=x) (F : Ren n m S f) (row : RowAt i r) (hi : n < i)
    (refs : ∀ x∈r.1,S x) :
    mapRow f (roleRow g r)=roleRow (rebaseOwners g n m) (mapRow f r) := by
  have own : fromEnd (mapRow f r).1 2=f i := by
    change fromEnd (r.1.map f) 2=f i
    rw [F.last,row.own]
  have high : n<g i := hi.trans_le (mono.id_le i)
  have ptr : f (g i+1)=rebaseOwners g n m (f i)+1 := by
    rw [F.shift _ (by omega : n<g i+1),F.shift _ hi,rebase_tail F.le hi]
    omega
  have dl : (r.1.map f).dropLast=r.1.dropLast.map f := (List.map_dropLast ..).symm
  apply Prod.ext
  · change (r.1.dropLast.map g++[g (fromEnd r.1 2)+1]).map f =
      (r.1.map f).dropLast.map (rebaseOwners g n m)++[rebaseOwners g n m (fromEnd (mapRow f r).1 2)+1]
    rw [List.map_append,List.map_singleton,dl,own,row.own,ptr,List.map_map,List.map_map]
    apply congrArg (fun D : Row => D++[rebaseOwners g n m (f i)+1])
    apply List.map_congr_left
    intro x hx
    exact rebase_point mono fix F (refs _ ((List.dropLast_sublist _).subset hx))
  rfl

variable {H K D E : Pat}

theorem ren_tape (F : Ren H.length K.length S f) (v : Unbounded.Tape (H++D))
    (w : Unbounded.Tape K) (refs : OnRows S D) : Unbounded.Tape (K++D.map (mapRow f)) := by
  have F' : Loose.Ren H.length K.length S f := ⟨F.le,F.high,F.shift,F.lt⟩
  refine ⟨⟨w.1.starts.trans (List.prefix_append ..),?_⟩,clean_app w.2 ?_⟩
  · intro j hj
    by_cases old : j<K.length
    · rw [List.getElem_append_left old]
      exact w.1.rows _ old
    let k := j-K.length
    have kl : k<D.length := by
      rw [List.length_append,List.length_map] at hj
      unfold k
      omega
    have idx : H.length+k<(H++D).length := by rw [List.length_append];omega
    have nr := v.1.rows _ idx
    simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at nr
    have moved := F'.row nr (refs _ (List.getElem_mem kl)) (by omega)
    rw [List.getElem_append_right (by omega),List.getElem_map]
    exact (show H.length+k+1+(K.length-H.length)=j+1 by
      have le := F.le
      unfold k
      omega) ▸ moved
  intro t mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact F.nice (clean_tail v.1 v.2 F.baseLen _ hr) (refs _ hr)

theorem role_self (v : Valid K) {h : ℕ→ℕ}
    (e : ∀ x≤K.length,h x=x) {j : ℕ} (hj : j<K.length) : roleRow h K[j]=K[j] := by
  have row := v.rows j hj
  have rr : roleRow h K[j]=roleRow id K[j] := role_eq_of_core row (fun x hx=>e _ (by omega))
  rw [rr,role_eq_map row (show id (j+1+1)=id (j+1)+1 from rfl)]
  simp [mapRow]

theorem shadow_rebase
    (h : RoleShadow g (H++D) (H++E)) (same : ∀ x≤H.length,g x=x)
    (v : Unbounded.Tape (H++D)) (w : Unbounded.Tape K)
    (F : Ren H.length K.length S f) (refs : OnRows S D) :
    let B := K++D.map (mapRow f)
    let C := K++E.map (mapRow f)
    let p := rebaseOwners g H.length K.length
    RoleShadow p B C ∧ Unbounded.Tape B := by
  intro B C p
  have len := F.le
  refine ⟨⟨rebase_strict h.mono F.le,fun x le=>rebase_old (le.trans w.1.base_len),?_⟩,
    ren_tape F v w refs⟩
  intro j hj
  have lj : j<K.length+D.length := by simpa only [B,List.length_append,List.length_map] using hj
  by_cases old : j<K.length
  · rw [show p (j+1)=j+1 from rebase_old (by omega),Nat.add_sub_cancel]
    unfold C B
    rw [List.getD_append _ _ _ _ old,List.getD_eq_getElem _ _ old,List.getElem_append_left old]
    exact ⟨by simp;omega,(role_self w.1 (fun _ a=>rebase_old a) old).symm⟩
  let k := j-K.length
  have leK : k<D.length := by unfold k;omega
  have oldJ : H.length+k<(H++D).length := by rw [List.length_append];omega
  let x := H.length+k+1
  have xn : H.length<x := by unfold x;omega
  have oldPos : H.length < g x := xn.trans_le (h.mono.id_le _)
  have jEq : j+1=x+(K.length-H.length) := by unfold x k;omega
  have newPos : p (j+1)=g x+(K.length-H.length) := by rw [jEq];exact rebase_tail len xn
  have bound := (h.atRow (H.length+k) oldJ).1
  change g x≤(H++E).length at bound
  have ek : g x-1-H.length<E.length := by
    rw [List.length_append] at bound
    omega
  have atOld := (h.atRow (H.length+k) oldJ).2
  change (H++E).getD (g x-1) ([],0)=_ at atOld
  rw [List.getD_append_right _ _ _ _ (by omega),List.getD_eq_getElem _ _ ek] at atOld
  simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at atOld
  have coord : g x+(K.length-H.length)-1-K.length=g x-1-H.length := by omega
  refine ⟨by rw [newPos];unfold C;rw [List.length_append,List.length_map];omega,?_⟩
  unfold B C
  rw [newPos,List.getD_append_right _ _ _ _ (by omega),coord,
    List.getD_eq_getElem _ _ (by rw [List.length_map];exact ek),List.getElem_map,atOld,
    List.getElem_append_right (by omega),List.getElem_map]
  have row := v.1.rows (H.length+k) oldJ
  simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at row
  exact rebase_role_row h.mono same F row xn (refs _ (List.getElem_mem leK))

theorem rebase_root_padding
    (_h : RoleShadow g (H++D) (H++E)) (v : Valid K)
    (same : ∀ x≤H.length,g x=x) (F : Ren H.length K.length S f)
    (roots : RootPadding g (H++D) (H++E)) :
    RootPadding (rebaseOwners g H.length K.length)
      (K++D.map (mapRow f)) (K++E.map (mapRow f)) := by
  intro j hj no
  have len := F.le
  have jK : K.length≤j := by
    by_contra! old
    apply no (j+1) (by omega) (by rw [List.length_append];omega)
    exact rebase_old (by omega)
  let k := j-K.length
  have kl : k<E.length := by rw [List.length_append,List.length_map] at hj;unfold k;omega
  have oldK : H.length+k<(H++E).length := by rw [List.length_append];omega
  let x := H.length+k+1
  have before : Unowned g (H++D).length x := by
    intro i i0 il eq
    have str : H.length < i := by
      by_contra! low
      rw [same _ low] at eq
      unfold x at eq
      omega
    let a := i+(K.length-H.length)
    have bound : a≤(K++D.map (mapRow f)).length := by
      rw [List.length_append] at il
      rw [List.length_append,List.length_map]
      unfold a
      omega
    apply no a (by unfold a;omega) bound
    unfold a
    rw [rebase_tail len str,eq]
    unfold x k
    omega
  obtain ⟨a,b,e⟩ := roots (H.length+k) oldK before
  simp only [List.getElem_append_right (show H.length≤H.length+k by omega),Nat.add_sub_cancel_left] at e
  rw [List.getElem_append_right jK,List.getElem_map,e]
  exact ⟨f a,f b,by simp [mapRow,F.fix]⟩

#print axioms rebase_role_row
#print axioms shadow_rebase
#print axioms rebase_root_padding
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
