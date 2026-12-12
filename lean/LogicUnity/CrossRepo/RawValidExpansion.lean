import LogicUnity.CrossRepo.RawValidCopy

/-! Positive E calls on syntactically valid literal limits
always exist and are valid, independently of their ranks. -/
namespace LogicUnity.CrossRepo.RawBLPWellFormed

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy

theorem RowAt.entry_le {i x : ℕ} {r : Row×ℕ} (row : RowAt i r) (mem : x∈r.1) : x ≤ i+1 := by
  obtain ⟨j,jr,e⟩ := List.getElem_of_mem mem
  have pos := row.nontrivial
  have k : r.1.length-1<r.1.length := by omega
  have own := row.next
  unfold fromEnd at own
  rw [List.getD_eq_getElem _ _ k] at own
  rcases eq_or_lt_of_le (show j≤r.1.length-1 by omega) with same|before
  · have eq : r.1[j]=r.1[r.1.length-1] := by congr 1
    omega
  · have hk := List.pairwise_iff_getElem.mp row.increasing _ _ jr k before
    omega

theorem valid_snoc {P : Pat} {r : Row×ℕ} (hp : Valid P) (row : RowAt (P.length+1) r) : Valid (P++[r]) := by
  refine ⟨hp.starts.trans (List.prefix_append ..),?_⟩
  intro i hi
  by_cases old : i<P.length
  · rw [List.getElem_append_left old]; exact hp.rows i old
  · have eq : i=P.length := by simp only [List.length_append,List.length_singleton] at hi; omega
    subst i
    simpa only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] using row

def expansionTag (a n : ℕ) : Row×ℕ := ([a,n+1,n+2],1)

theorem expansionTag_at {a n : ℕ} (le : a≤n) : RowAt (n+1) (expansionTag a n) := by
  refine ⟨?_,by change 3 ≤ 3; decide,rfl,rfl,?_⟩
  · simp [expansionTag,Increasing,List.pairwise_cons]
    omega
  · change StepAllowed 3 1
    exact Or.inl ⟨rfl,rfl⟩

theorem optMap_total {α β : Type} (f : α→Option β) {s : List α}
    (ok : ∀ x∈s,∃ y,f x=some y) : ∃ C,optMap f s=some C := by
  induction s with
  | nil => exact ⟨[],rfl⟩
  | cons x s ih =>
    obtain ⟨y,e⟩ := ok x (List.mem_cons_self ..)
    obtain ⟨C,g⟩ := ih (fun x hx=>ok x (List.mem_cons_of_mem _ hx))
    exact ⟨y::C,by simp [optMap,e,g]⟩

theorem expansionRow_total {a n i : ℕ} {s : Row×ℕ}
    (pos : 0<a) (le : i ≤ n) (row : RowAt i s) :
    ∃ y,remap (expansionTag a n) s=some y := by
  have run : ∀ x∈s.1,∃ y,apEntry [a,n+1,n+2] 1 x=some y := by
    intro x mem
    have up := (row.entry_le mem).trans (Nat.succ_le_succ le)
    unfold apEntry
    change ∃ y,(if n+1<x then none else if x<a then some x else
      if x<a then _ else some (n+1+x-a))=some y
    rw [if_neg (not_lt.mpr up)]
    by_cases b : x<a
    · exact ⟨x,if_pos b⟩
    · exact ⟨_,by rw [if_neg b,if_neg b]⟩
  obtain ⟨Y,e⟩ := optMap_total _ run
  exact ⟨(Y,s.2),by simp [remap,expansionTag,ap,fromEnd,pos.ne',e]⟩

theorem estep_total {P : Pat} {a : ℕ} (hp : Valid P) (pos : 0<a) (le : a≤P.length) :
    ∃ Q,Estep a P=some Q ∧ Valid Q ∧ Q.length=P.length+(P.length+1-a) := by
  let r := expansionTag a P.length
  let U := P++[r]
  have lu : U.length=P.length+1 := by simp [U]
  have len : 2<U.length := by have := hp.base_len; omega
  have t := expansionTag_at le
  have hu := valid_snoc hp t
  have tag : RowAt U.length r := lu.symm ▸ t
  have eLo : cutLo r=a := rfl
  have eHi : cutHi r=P.length+1 := rfl
  have each : ∀ s∈spanRows U r,∃ y,remap r s=some y := by
    intro s hs
    obtain ⟨k,klen,eq⟩ := List.getElem_of_mem hs
    obtain ⟨j,same⟩ := span_get k klen
    rw [same] at eq
    have eK : (spanRows U r).length=P.length+1-a := by
      rw [span_length (by omega) (by omega),eLo,eHi]
    have b : cutLo r-1+k+1≤P.length := by omega
    exact expansionRow_total pos b (eq ▸ hu.rows _ j)
  obtain ⟨D,mapE⟩ := optMap_total _ each
  have safe : ¬(r.1.length<r.2+2 ∨ cutLo r<1) := by
    change ¬(3<3 ∨ a<1)
    omega
  have copyE : copiedWith U r.1 r.2=some (U.dropLast++D) := by
    change (if r.1.length<r.2+2 ∨ cutLo r<1 then none else
      (optMap (remap r) (spanRows U r)).map (U.dropLast++·))=_
    rw [if_neg safe,mapE]
    rfl
  refine ⟨U.dropLast++D,?_,?_⟩
  · change copied U=_
    rw [copied,if_neg (by omega),show U.getLast?=some r from List.getLast?_concat]
    exact copyE
  · obtain ⟨v,e⟩ := copiedWith_valid hu len tag copyE
    exact ⟨v,by rw [e,lu,eLo,eHi,Nat.add_sub_cancel]⟩

theorem eiter_total {a : ℕ} (pos : 0<a) :
    ∀ m (P : Pat),Valid P→a≤P.length→
      ∃ Q,Eiter a m P=some Q ∧ Valid Q ∧ P.length≤Q.length
  | 0,P,v,_ => ⟨P,rfl,v,le_rfl⟩
  | m+1,P,v,le => by
    obtain ⟨U,step,hU,lenU⟩ := estep_total v pos le
    have grow : P.length≤U.length := by omega
    obtain ⟨Q,e,w,b⟩ := eiter_total pos m U hU (le.trans grow)
    exact ⟨Q,by simp [Eiter,step,e],w,grow.trans b⟩

theorem limit_terminal {P : Pat} (v : Valid P) (lim : Raw.case P=.limit) :
    ∃ r : Row×ℕ,P.getLast?=some r ∧ 0<fromEnd r.1 3 ∧ fromEnd r.1 3≤P.dropLast.length := by
  have size : 2<P.length := by
    have b := v.base_len
    by_contra h
    have eq : P.length=2 := by omega
    simp [Raw.case,eq] at lim
  have idx : P.length-1<P.length := by omega
  let r := P[P.length-1]
  have e : P.getLast?=some r := by rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem idx]
  have R : RowAt P.length r := by convert v.rows (P.length-1) idx using 1 <;> omega
  have shape : r.1.take 3=[0,1,2] ∧ r.1.length=6 ∧ r.2=3 := by
    unfold Raw.case at lim
    rw [if_neg (by omega)] at lim
    split at lim
    · contradiction
    unfold kind at lim
    rw [if_neg (by omega),e] at lim
    change (if r.1.take 3=[0,1,2] ∧ r.1.length=6 ∧ r.2=3 then Case.limit
      else if r.1.take 3=[0,1,2] ∧ r.1.length=5 then Case.successor else Case.M)=Case.limit at lim
    split at lim
    · assumption
    · split at lim <;> contradiction
  have cut : fromEnd r.1 3<fromEnd r.1 2 :=
    fromEnd_strict R.increasing (by omega) (by omega) (by omega)
  have before := R.own
  have after : fromEnd r.1 2≤fromEnd r.1 1 :=
    fromEnd_antitone R.increasing (by omega) (by omega) (by omega)
  have z : 2<fromEnd r.1 3 := by
    have i2 : 2<r.1.length := by omega
    have i3 : 3<r.1.length := by omega
    have last : r.1[2]=2 := by
      have h : 2<(r.1.take 3).length := by rw [shape.1]; decide
      have hEq : (r.1.take 3)[2]=r.1[2] := List.getElem_take (h:=h)
      have hVal : (r.1.take 3)[2]=2 := by
        have eq := congrArg (fun x : Row=>x[2]?) shape.1
        change (r.1.take 3)[2]?=some 2 at eq
        exact Option.some.inj ((List.getElem?_eq_getElem h).symm.trans eq)
      exact hEq.symm.trans hVal
    have h := List.pairwise_iff_getElem.mp R.increasing 2 3 i2 i3 (by omega)
    rw [last] at h
    unfold fromEnd
    have i : r.1.length-3<r.1.length := by omega
    rw [List.getD_eq_getElem _ _ i]
    exact h.trans_le (by
      have eq : r.1[3]=r.1[r.1.length-3] := by congr 1; omega
      rw [eq])
  exact ⟨r,e,by omega,by rw [List.length_dropLast]; omega⟩

theorem limit_E_total {P : Pat} (v : Valid P) (lim : Raw.case P=.limit) (m : ℕ) :
    ∃ Q,E P m=some Q ∧ Valid Q := by
  obtain ⟨r,e,ap,le⟩ := limit_terminal v lim
  have size : 2<P.length := by
    have b := v.base_len
    by_contra h
    have eq : P.length=2 := by omega
    simp [Raw.case,eq] at lim
  obtain ⟨Q,run,valid,_⟩ := eiter_total ap m P.dropLast (v.dropLast size) le
  exact ⟨Q,by simpa [E,e] using run,valid⟩

end LogicUnity.CrossRepo.RawBLPWellFormed
