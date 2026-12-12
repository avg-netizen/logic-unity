import LogicUnity.CrossRepo.RawValidCompletionRows

/-! Full completion and the descending M schedule stay inside
the valid literal calculus. Earlier rows retain their actual
addresses, so the schedule does not accidentally complete a
new row inserted by a previous pass. -/
namespace LogicUnity.CrossRepo.RawBLPWellFormed

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawOrderedCopy

def compBlock (r : Row×ℕ) (i : ℕ) (T : Row) : Pat :=
  (List.range T.length).map (fun k =>
    (completedCore r (T.take (k+1))++List.range' (i+1) (k+1),r.2+k+1))++
      [(completedCore r T++List.range' (i+1) (T.length+1),r.2+T.length)]

theorem comp_block_length (r : Row×ℕ) (i : ℕ) (T : Row) :
    (compBlock r i T).length=T.length+1 := by simp [compBlock]

theorem comp_block_at {i : ℕ} {r : Row×ℕ} (row : RowAt i r) (suit : suitable r.1=true)
    {T : Row} (ord : Increasing T) (bin : ∀ x∈T,gapLo r<x ∧ x<gapHi r)
    (k : ℕ) (h : k<(compBlock r i T).length) : RowAt (i+k) (compBlock r i T)[k] := by
  unfold compBlock
  have len : ((List.range T.length).map (fun k =>
    (completedCore r (T.take (k+1))++List.range' (i+1) (k+1),r.2+k+1))).length=T.length := by simp
  by_cases d : k<T.length
  · rw [List.getElem_append_left (by rw [len]; exact d),List.getElem_map,List.getElem_range]
    have t := completed_even row suit ord bin (k+1) (by omega) (by omega)
    rw [show i+(k+1)-1=i+k by omega] at t
    simpa only [Nat.add_assoc] using t
  · have e : k=T.length := by rw [comp_block_length] at h; omega
    subst k
    rw [List.getElem_append_right (by rw [len])]
    have e : ([(completedCore r T++List.range' (i+1) (T.length+1),r.2+T.length)] : Pat)[T.length-((List.range T.length).map (fun k=>(completedCore r (T.take (k+1))++List.range' (i+1) (k+1),r.2+k+1))).length]=(completedCore r T++List.range' (i+1) (T.length+1),r.2+T.length) := by
      calc
        _ = ([(completedCore r T++List.range' (i+1) (T.length+1),r.2+T.length)] : Pat)[0] := by congr 1; omega
        _ = _ := rfl
    rw [e]
    exact completed_odd row suit ord bin

theorem suitable_after_base {P : Pat} (v : Valid P) {k : ℕ} (idx : k<P.length)
    (h : suitable P[k].1=true) : 2 ≤ k := by
  by_contra bad
  have z : k=0 ∨ k=1 := by omega
  rcases z with rfl|rfl
  · have e := v.starts.getElem (i:=0) (show 0<base.length by decide)
    have e' := congrArg (fun r : Row×ℕ=>suitable r.1) e
    exact Bool.false_ne_true (e'.trans h)
  · have e := v.starts.getElem (i:=1) (show 1<base.length by decide)
    have e' := congrArg (fun r : Row×ℕ=>suitable r.1) e
    exact Bool.false_ne_true (e'.trans h)

theorem splice_valid {P : Pat} (v : Valid P) {i : ℕ} (pos : 0 < i) (inP : i≤P.length)
    (r : Row×ℕ) (eq : P[i-1]'(by omega)=r) (suit : suitable r.1=true)
    {T : Row} (ord : Increasing T) (bin : ∀ x∈T,gapLo r<x ∧ x<gapHi r) :
    let U := (P.take (i-1)++compBlock r i T)++(P.drop i).map (laterRow i T.length)
    Valid U ∧ (P.take (i-1))<+:U ∧ U.length=P.length+T.length := by
  let C := compBlock r i T
  let B := P.take (i-1)++C
  let U := B++(P.drop i).map (laterRow i T.length)
  have old := v.rows (i-1) (by omega)
  rw [eq,show i-1+1=i by omega] at old
  have bp : 2 ≤ i-1 := by
    apply suitable_after_base v (by omega)
    simpa [eq] using suit
  have lP : (P.take (i-1)).length=i-1 := by simp [List.length_take]; omega
  have lC := comp_block_length r i T
  have lB : B.length=i+T.length := by
    simp only [B,List.length_append,lP,C,lC]
    omega
  have lU : U.length=P.length+T.length := by
    simp only [U,List.length_append,lB,List.length_map,List.length_drop]
    omega
  have kept : (P.take (i-1))<+:U := (List.prefix_append ..).trans (List.prefix_append ..)
  have baseU : base<+:U := by
    obtain ⟨R,e⟩ := v.starts
    have baseCut : base<+:P.take (i-1) := by
      have len : base.length=2 := by decide
      have keep : base.length ≤ i-1 := by omega
      rw [←e,List.take_append,List.take_of_length_le keep]
      exact List.prefix_append ..
    exact baseCut.trans kept
  refine ⟨⟨baseU,?_⟩,kept,lU⟩
  intro k hk
  change k<U.length at hk
  by_cases hB : k<B.length
  · change RowAt (k+1) U[k]
    rw [List.getElem_append_left hB]
    by_cases low : k<(P.take (i-1)).length
    · change RowAt (k+1) (P.take (i-1)++C)[k]
      rw [List.getElem_append_left low,List.getElem_take]
      exact v.rows _ (by rw [lP] at low; omega)
    · have ge : (P.take (i-1)).length ≤ k := by omega
      change RowAt (k+1) (P.take (i-1)++C)[k]
      rw [List.getElem_append_right ge]
      let j := k-(P.take (i-1)).length
      have jc : j<C.length := by dsimp [j]; simp only [B,List.length_append] at hB; omega
      have row := comp_block_at old suit ord bin j jc
      have adr : i+j=k+1 := by dsimp [j]; omega
      rwa [adr] at row
  · have ge : B.length ≤ k := by omega
    change RowAt (k+1) U[k]
    rw [List.getElem_append_right ge,List.getElem_map,List.getElem_drop]
    let j := i+(k-B.length)
    have inJ : j<P.length := by dsimp [j]; omega
    have row := laterRow_at (v.rows j inJ) (i:=i) (u:=T.length) (by dsimp [j]; omega)
    have adr : j+1+T.length=k+1 := by dsimp [j]; omega
    rwa [adr] at row

theorem comp_post {P : Pat} (v : Valid P) {i : ℕ} (pos : 0 < i) (inP : i≤P.length)
    {r : Row×ℕ} (eq : P[i-1]'(by omega)=r) (suit : suitable r.1=true)
    (T : Row) (ord : Increasing (T.insertionSort (·≤·)))
    (bin : ∀ x∈T.insertionSort (·≤·),gapLo r<x ∧ x<gapHi r) :
    Valid (comp P i T) ∧ (P.take (i-1))<+:comp P i T ∧ (comp P i T).length=P.length+T.length := by
  let S := T.insertionSort (·≤·)
  have len : S.length=T.length := (List.perm_insertionSort ..).length_eq
  have last : P[i-1]?=some r := (List.getElem?_eq_getElem (by omega)).trans (congrArg some eq)
  change Valid (comp P i T) ∧ _
  by_cases z : S.length=0
  · have e : comp P i T=P := by unfold comp; rw [if_pos z]
    exact ⟨e.symm ▸ v,e.symm ▸ List.take_prefix ..,by rw [e,←len,z,Nat.add_zero]⟩
  · have e : comp P i T=(P.take (i-1)++compBlock r i S)++(P.drop i).map (laterRow i S.length) := by
      unfold comp
      rw [if_neg z,last]
      simp only [compBlock,completedCore,List.append_assoc]
      rfl
    rw [e,←len]
    exact splice_valid v pos inP r eq suit ord bin

theorem fullcomp_post {P : Pat} (v : Valid P) {k : ℕ} (idx : k<P.length)
    (suit : suitable P[k].1=true) :
    Valid (fullcomp P (k+1)) ∧ (P.take k)<+:fullcomp P (k+1) ∧ P.length≤(fullcomp P (k+1)).length := by
  let r := P[k]
  let T := inserted P (gapLo r) (gapHi r)
  have row : RowAt (k+1) r := v.rows k idx
  have bound : gapHi r≤P.length := by have := (gap_bounds row suit).2.1; omega
  have defn : fullcomp P (k+1)=comp P (k+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem idx]
    rfl
  have h := inserted_sort v (lo:=gapLo r) bound
  have p := comp_post v (i:=k+1) (by omega) (by omega) (r:=r)
    (by congr 1) suit T h.1 h.2
  rw [Nat.add_sub_cancel] at p
  rw [defn]
  exact ⟨p.1,p.2.1,by have := p.2.2; omega⟩

theorem complete_list {Q P : Pat} (v : Valid P) :
    ∀ is : List ℕ,List.Pairwise (· > ·) is→
      (∀ k∈is,∃ h : k<P.length,∃ g : k<Q.length,P[k]=Q[k] ∧ suitable Q[k].1=true)→
      Valid (is.foldl (fun X k=>fullcomp X (k+1)) P) := by
  intro is
  induction is generalizing P with
  | nil => exact fun _ _=>v
  | cons k K ih =>
    intro order items
    obtain ⟨hk,hq,eq,suit⟩ := items k (List.mem_cons_self ..)
    have good : suitable P[k].1=true := by rwa [eq]
    obtain ⟨new,kept,len⟩ := fullcomp_post v hk good
    apply ih new (List.pairwise_cons.mp order).2
    intro j hj
    obtain ⟨jp,jq,same,fit⟩ := items j (List.mem_cons_of_mem _ hj)
    have earlier := (List.pairwise_cons.mp order).1 j hj
    have jl : j<(P.take k).length := by rw [List.length_take]; omega
    have eq' := kept.getElem jl
    rw [List.getElem_take] at eq'
    exact ⟨jp.trans_le len,jq,eq'.symm.trans same,fit⟩

theorem M_valid {P Q : Pat} (v : Valid P) (run : M P=some Q) : Valid Q := by
  unfold M at run
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp run
  have h := copied_valid v cp
  apply complete_list (Q:=C) h
  · apply List.Pairwise.sublist (List.filter_sublist ..)
    exact List.pairwise_lt_range.reverse
  · intro k hk
    have mem := List.mem_filter.mp hk
    have bound := List.mem_range.mp (List.mem_reverse.mp mem.1)
    exact ⟨bound,bound,rfl,by simpa only [List.getD_eq_getElem _ _ bound] using mem.2⟩

end LogicUnity.CrossRepo.RawBLPWellFormed
