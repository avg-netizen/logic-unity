import LogicUnity.CrossRepo.DotRankWidthUpperFaultSeam
import LogicUnity.CrossRepo.DotRankWidthUpperLive

namespace LogicUnity.CrossRepo.DotRankWidthUpperFaultExample

open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawAffineProjection
open RawPointerWords RawNodeProjection
open DotRankWidthUpperFaultSeam DotRankWidthUpperLive

private theorem address_allowed (t : Row×ℕ) : shadowAddress t=0 ∨ 3≤shadowAddress t := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd t.1 3 ∧ _ at T
    exact .inr T.1
  · split
    · exact .inr (by assumption)
    · exact .inl rfl

theorem decode_shadow_eq {P : Pat} (V : Valid P) :
    decode (shadow P)=(P.drop 2).map shadowAddress := by
  unfold decode shadow
  rw [←List.map_drop,List.map_map]
  apply List.map_congr_left
  intro t T
  obtain ⟨i,I,rfl⟩ := List.mem_iff_getElem.mp T
  have J : 2+i<P.length := by simp only [List.length_drop] at I;omega
  have E : (P.drop 2)[i]=P[2+i] := List.getElem_drop
  rw [E]
  have O := (V.rows (2+i) J).own
  unfold Function.comp shadowRow
  rw [O,if_neg (by omega)]
  exact pointer_node (address_allowed P[2+i])

private theorem address_step {t : Row×ℕ} (H : t.2≠3) :
    shadowAddress t=if 3≤cutLo t then cutLo t else 0 := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd t.1 3 ∧ t=nodeRow (fromEnd t.1 3) (fromEnd t.1 2) at T
    have E := congrArg Prod.snd T.2
    simp [nodeRow,show fromEnd t.1 3≠0 by omega] at E
    contradiction
  · rfl

private theorem rail_address (a j : ℕ) :
    shadowAddress (rail a j)=if 3≤a then a else 0 := by
  rw [address_step (by simp [rail,bridge])]
  rfl

private theorem bridge_address (x : ℕ) : shadowAddress (bridge x)=0 := by
  rw [address_step (by simp [rail,bridge])]
  rfl

private theorem drive_address {x : ℕ} (H : 3≤x) :
    shadowAddress (drive x)=x := by
  rw [address_step (by simp [drive])]
  change (if 3≤x then x else 0)=_
  rw [if_pos H]

theorem pre_word (n : ℕ) :
    ((pre n).drop 2).map shadowAddress = [0,0]++List.range' 4 n := by
  induction n with
  | zero => decide
  | succ n IH =>
    rw [pre,List.drop_append_of_le_length (by rw [pre_len];omega),
      List.map_append,IH,List.map_singleton,rail_address,if_pos (by omega),List.range'_concat]
    simp [List.append_assoc]

theorem old_word (n : ℕ) :
    decode (shadow (input n))=[0,0]++List.range' 4 n++[0,4+n,b n] := by
  rw [decode_shadow_eq (valid_input n)]
  unfold input before
  rw [List.append_assoc,List.append_assoc,List.append_assoc,
    List.drop_append_of_le_length (by rw [pre_len];omega),List.map_append,pre_word]
  simp [bridge_address,rail_address,drive_address (x:=5+n) (by omega),b,List.append_assoc,show ¬4+n<3 by omega]

private def block (n : ℕ) := compBlock (wake (b n)) (b n+2) (List.range' 4 (n+1))

private theorem wide_address {r : Row×ℕ} (W : 6<r.1.length) (H : 3≤cutLo r) :
    shadowAddress r=cutLo r := by
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd r.1 3 ∧ r=nodeRow (fromEnd r.1 3) (fromEnd r.1 2) at T
    have E : (nodeRow (fromEnd r.1 3) (fromEnd r.1 2)).1.length≤6 := by
      unfold nodeRow;split <;> simp
    exact False.elim ((not_le_of_gt W) (T.2.symm ▸ E))
  · rfl

private def face (n k : ℕ) : Row×ℕ :=
   (completedCore (wake (b n)) ((List.range' 4 (n+1)).take (k+1)) ++
      List.range' (b n+3) (k+1),2+k+1)

private theorem first_address (n : ℕ) : shadowAddress (face n 0)=0 := by
  have A : face n 0=([0,1,4,b n+1,b n+2,b n+3],3) := by
    simp [face,completedCore,wake,List.range'_succ]
  rw [A]
  unfold shadowAddress
  split
  · rename_i T
    change 3≤fromEnd ([0,1,4,b n+1,b n+2,b n+3] : Row) 3 ∧
      ([0,1,4,b n+1,b n+2,b n+3],3)=
        nodeRow (fromEnd ([0,1,4,b n+1,b n+2,b n+3] : Row) 3)
          (fromEnd ([0,1,4,b n+1,b n+2,b n+3] : Row) 2) at T
    have E := congrArg (fun x : Row×ℕ => x.1.getD 2 0) T.2
    simp [nodeRow,fromEnd,show b n+1≠0 by omega] at E
  · rfl

private theorem succ_face_address (n k : ℕ) (K : k+1<n+1) :
    shadowAddress (face n (k+1))=4+k := by
  let S := List.range' 4 (n+1)
  let D := S.take (k+2)
  let Z := List.range' (b n+3) (k+2)
  have L : D.length=k+2 := List.length_take_of_le (by simp [S];omega)
  have E : (face n (k+1)).1=([0,1]++D++[b n+1,b n+2])++Z := by
    simp [face,completedCore,wake,S,D,Z,List.append_assoc,Nat.add_assoc]
  have W : (face n (k+1)).1.length=4+2*(k+2) := by rw [E];simp [L,Z];omega
  have B : (face n (k+1)).2=k+4 := by simp [face];omega
  have C : cutLo (face n (k+1))=4+k := by
    unfold cutLo fromEnd
    rw [W,B,show 4+2*(k+2)-(k+4+2)=2+k by omega,E]
    rw [List.getD_append _ _ _ _ (by simp [L];omega),
      List.getD_append _ _ _ _ (by simp [L];omega),
      List.getD_append_right _ _ _ _ (by simp),show 2+k-([0,1] : Row).length=k by simp]
    have I : k<D.length := by omega
    rw [List.getD_eq_getElem _ _ I]
    change D[k]=4+k
    rw [show D[k]=S[k]'(by simp [S];omega) by exact List.getElem_take (h:=I)]
    simp [S,List.getElem_range']
  exact (wide_address (by omega) (C.symm ▸ (by omega : 3≤4+k))).trans C

private theorem last_address (n : ℕ) : shadowAddress (wide n)=4+n := by
  have E : (wide n).1.length=7+2*n := by simp [wide];omega
  have C : cutLo (wide n)=4+n := by
    unfold cutLo fromEnd
    rw [E,show (wide n).2=n+3 by rfl,show 7+2*n-(n+3+2)=2+n by omega]
    unfold wide
    simp only [Prod.fst]
    rw [List.getD_append _ _ _ _ (by simp;omega),List.getD_append _ _ _ _ (by simp;omega),
      List.getD_append_right _ _ _ _ (by simp),show 2+n-([0,1] : Row).length=n by simp,
      List.getD_eq_getElem _ _ (by simp)]
    simp [List.getElem_range']
  exact (wide_address (by omega) (C.symm ▸ (by omega : 3≤4+n))).trans C

private theorem block_word (n : ℕ) :
    (block n).map shadowAddress=[0]++List.range' 4 (n+1) := by
  have E : block n=(List.range (n+1)).map (face n)++[wide n] := by
    simp only [block,compBlock,List.length_range',face,wide,completedCore,wake]
    congr 1
    congr 1
    simp [List.append_assoc,Nat.add_assoc,Nat.add_comm]
    omega
  have F : ((List.range (n+1)).map (fun k=>shadowAddress (face n k))) =
      [0]++List.range' 4 n := by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons,first_address,List.map_map,List.singleton_append]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i I J
      simp only [List.getElem_map,List.getElem_range,Function.comp_apply,List.getElem_range']
      simpa only [Nat.succ_eq_add_one,one_mul] using succ_face_address n i (by simp at I;omega)
  rw [E,List.map_append,List.map_map,List.map_singleton,last_address]
  change (List.range (n+1)).map (fun k=>shadowAddress (face n k))++[4+n]=_
  rw [F,List.append_assoc,List.range'_concat]
  simp

theorem new_word (n : ℕ) :
    decode (shadow (child n))=[0,0]++List.range' 4 n++[0,4+n]++[0]++List.range' 4 (n+1) := by
  rw [decode_shadow_eq (M_valid (valid_input n) (move n))]
  unfold child
  rw [req_sorted]
  change ((before n++block n).drop 2).map shadowAddress=_
  unfold before
  rw [List.append_assoc,List.append_assoc,
    List.drop_append_of_le_length (by rw [pre_len];omega),List.map_append,pre_word]
  simp [bridge_address,rail_address,b,block_word,List.append_assoc,show ¬4+n<3 by omega]

/-- In this family every pointer of the new shadow is already a pointer
of the old shadow, even though the moving call fails the order test. -/
theorem dictionary_preserved (n : ℕ) :
    decode (shadow (child n)) ⊆ decode (shadow (input n)) := by
  rw [new_word,old_word,List.range'_concat]
  intro p P
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,one_mul] at P ⊢
  tauto

private theorem low_range {a s n : ℕ} (L : s+n≤a) :
    low a (List.range' s n)=List.range' s n := by
  unfold low
  apply List.filter_eq_self.mpr
  intro p P
  obtain ⟨j,J,rfl⟩ := List.mem_range'.mp P
  simp
  omega

private theorem repeat_prefix (B : Word) {i j : ℕ} (L : i≤j) :
    repeatWord B i <+: repeatWord B j := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact List.prefix_rfl
  | succ j IH =>
    rcases Nat.eq_or_lt_of_le L with rfl|LE
    · exact List.prefix_rfl
    · exact (IH (by omega)).trans (List.prefix_append ..)

/-- The low name set is insufficient: the full low-word order detects
a failure in every positive rail length, on the actual moving child. -/
theorem live_fault {n : ℕ} (N : 0<n) : shadowFits (input n) (child n)=false := by
  cases A : shadowFits (input n) (child n)
  · rfl
  · exfalso
    let h : Word := [0,0]++List.range' 4 n
    let a := b n
    have Hlen : h.length=n+2 := by simp [h]
    have P : decode (shadow (input n))=h++[0,4+n,a] := old_word n
    have Q : decode (shadow (child n))=(h++[0,4+n,0])++List.range' 4 (n+1) := by
      rw [new_word]
      simp [h,List.append_assoc]
    have E : (decode (shadow (input n))).getLast?=some a := by simp [P]
    have D : (decode (shadow (input n))).dropLast=h++[0,4+n] := by
      rw [P,show ([0,4+n,a] : Word)=[0,4+n]++[a] by rfl,←List.append_assoc,List.dropLast_concat]
    have K : a-3=h.length := by simp [a,b,Hlen];omega
    have Apos : 0<a := by unfold a b;omega
    have Lh : low a h=h := by
      have F : low a (List.range' 4 n)=List.range' 4 n := low_range (by unfold a b;omega)
      unfold low at F
      simp [h,low,List.filter_append,Apos,F]
    have Lrange : low a (List.range' 4 (n+1))=List.range' 4 (n+1) := low_range (by unfold a b;omega)
    have Lpair : low a ([0,4+n] : Word)=[0,4+n] := by
      simp [low,Apos,show 4+n<a by unfold a b;omega]
    have LQ : low a (decode (shadow (child n)))=decode (shadow (child n)) := by
      rw [Q]
      unfold low
      simp only [List.filter_append]
      change low a h ++ low a [0,4+n,0] ++ low a (List.range' 4 (n+1))=_
      rw [Lh,Lrange]
      simp [low,Apos,show 4+n<a by unfold a b;omega]
    obtain ⟨m,H⟩ := shadow_low_periodic (valid_input n) (M_valid (valid_input n) (move n)) Apos E A
    rw [LQ,D,K,List.take_left,List.drop_left,Lh,Lpair] at H
    have Pre : h++[0,4+n,0,4] <+: decode (shadow (child n)) := by
      rw [Q,List.range'_succ]
      refine ⟨List.range' 5 n,?_⟩
      simp [List.append_assoc]
    have H1 := Pre.trans H
    have Two : 2≤2^(m+1) := by
      rw [pow_succ]
      have : 0<2^m := by positivity
      omega
    have H2 : h++[0,4+n,0,4+n] <+: h++repeatWord [0,4+n] (2^(m+1)) := by
      have R := repeat_prefix ([0,4+n] : Word) Two
      obtain ⟨T,E⟩ := R
      exact ⟨T,by rw [List.append_assoc,←E];rfl⟩
    have EQ := (List.prefix_of_prefix_length_le H1 H2 (by simp)).eq_of_length (by simp)
    have F : ([0,4+n,0,4] : Word)=[0,4+n,0,4+n] := List.append_cancel_left EQ
    have Z := congrArg (fun L : Word=>L.getD 3 0) F
    simp at Z
    omega

#print axioms dictionary_preserved
#print axioms live_fault
#print axioms old_word
#print axioms new_word

end LogicUnity.CrossRepo.DotRankWidthUpperFaultExample
