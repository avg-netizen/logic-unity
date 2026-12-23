import LogicUnity.CrossRepo.DotRankWidthUpperSpike

namespace LogicUnity.CrossRepo.DotRankWidthUpperErase

open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy
open DotRankWidthUpperSpike

theorem ones (n : ℕ) : ∀ r ∈ pre n, 1∈r.1 := by
  induction n with
  | zero => decide
  | succ n IH =>
    intro r M
    rcases List.mem_append.mp M with M|M
    · exact IH _ M
    · obtain rfl := List.mem_singleton.mp M
      simp [nodeRow]

private theorem headD_at_zero {α : Type} {L : List α} {a : α}
    (H : 0<L.length) : L.headD a=L[0] := by
  cases L with
  | nil => simp at H
  | cons a t => rfl

theorem no_copy_at_one {P : Pat} {r : Row×ℕ}
    (V : Valid (P++[r])) (A : 1<cutLo r) (Z : r.1.headD 0=0)
    (N : 1∉r.1) (C : ∀ s∈spanRows (P++[r]) r, s=(spanRows (P++[r]) r).headD ([],0) → 1∈s.1) :
    copied (P++[r])=none := by
  have L : P.length≠1 := by
    intro H
    have A := V.base_len
    have F : (P++[r]).length=2 := by simp [H]
    have U := V.starts
    have B := U.length_le
    have R := V.rows P.length (by simp)
    have T : RowAt (P.length+1) r := by simpa using R
    have D := (cuts T).2
    have E := (cuts T).1
    omega
  have R := V.rows P.length (by simp)
  have T : RowAt (P.length+1) r := by simpa using R
  have B := cuts T
  cases E : copied (P++[r]) with
  | none => rfl
  | some Q =>
    exfalso
    obtain ⟨s,l⟩ := r
    rw [copied_concat L] at E
    change (if s.length<l+2 ∨ cutLo (s,l)<1 then none else
      (optMap (remap (s,l)) (spanRows (P++[(s,l)]) (s,l))).map
        ((P++[(s,l)]).dropLast++·))=some Q at E
    rw [if_neg (by have := T.step_fits; simp at this;omega)] at E
    obtain ⟨U,F,_⟩ := Option.map_eq_some_iff.mp E
    have SZ := span_length (P:=P++[(s,l)]) (r:=(s,l)) (by omega) (by simp; omega)
    let S := spanRows (P++[(s,l)]) (s,l)
    have H : 0<S.length := by dsimp [S];rw [SZ];omega
    have K : 1∈S[0].1 := by
      apply C _ (List.getElem_mem H)
      exact (headD_at_zero H).symm
    have Rel := optMap_rel _ F
    have R := Rel.get H (Rel.length_eq ▸ H)
    change (ap S[0].1 s l).map (fun t=>(t,S[0].2))=some _ at R
    obtain ⟨v,F',_⟩ := Option.map_eq_some_iff.mp R
    unfold ap at F'
    split at F'
    · contradiction
    · have OK := optMap_rel _ F'
      obtain ⟨j,J,E⟩ := List.mem_iff_getElem.mp K
      have E' := OK.get J (OK.length_eq ▸ J)
      change apEntry s l (S[0].1[j]) = _ at E'
      rw [E] at E'
      have BA : ¬fromEnd s (l+1)<1 := by change ¬cutHi (s,l)<1;omega
      have AA : 1<fromEnd s (l+2) := A
      simp only [List.headD_eq_head?_getD] at Z
      simp [apEntry,BA,Z,AA,N] at E'

private theorem prev_at_old_top (n : ℕ) :
    predecessor (before n++[wake (b n)]) (b n+1)=4+n := by
  unfold predecessor
  rw [List.getD_append _ _ _ _ (by rw [before_len];omega),
    show b n+1-1=(pre n++[bridge (b n)]).length by simp [b,pre_len];omega]
  simp [before,nodeRow,fromEnd,b]

private theorem req_range (n : ℕ) {x : ℕ} (X : x∈req n) : 2<x ∧ x≤4+n := by
  let P := before n++[wake (b n)]
  have V := copied_valid (valid_input n) (copy_input n)
  have L : b n+1≤P.length := by simp [P,before_len]
  have Low : 2<x := ((inserted_desc V L).2 x X).1
  have J : 2<b n+1 := by unfold b;omega
  change x∈((chainXs P 2 (b n+1) (b n+1)).drop 1).dropLast at X
  rw [chain_head P J,prev_at_old_top] at X
  simp only [List.drop_succ_cons,List.drop_zero] at X
  have M := (List.dropLast_sublist _).subset X
  exact ⟨Low,(chain_desc V 2 (b n+1-1) (4+n) (by simp [P,before_len,b];omega)).2 _ M⟩

def block (n : ℕ) : Pat :=
  compBlock (wake (b n)) (b n+2) ((req n).insertionSort (·≤·))

theorem block_cut (n : ℕ) {r : Row×ℕ} (R : r∈block n) :
    1<cutLo r ∧ cutLo r≤(pre n).length ∧ r.1.headD 0=0 ∧ 1∉r.1 := by
  let S := (req n).insertionSort (·≤·)
  have good {U : Row} (E : U⊆S) : ∀ x∈U,2≤x ∧ x≤4+n := by
    intro x X
    have B := req_range n ((List.perm_insertionSort ..).mem_iff.mp (E X))
    exact ⟨B.1.le,B.2⟩
  have high : 5≤b n := by unfold b;omega
  change r∈compBlock (wake (b n)) (b n+2) S at R
  simp only [compBlock,List.mem_append,List.mem_map,List.mem_range,List.mem_singleton] at R
  have useCut (U Tail : Row) (j : ℕ) (J0 : 0<j) (J : j≤U.length+1) (H : U⊆S) :
      2≤([0,2]++U++Tail : Row).getD j 0 ∧
        ([0,2]++U++Tail : Row).getD j 0≤4+n := by
    have L : j<([0,2]++U : Row).length := by simp;omega
    rw [List.getD_append _ _ _ _ L]
    have Z : ([0,2]++U : Row).getD j 0∈2::U := by
      cases j with
      | zero => omega
      | succ t =>
        have A : t<(2::U).length := by simp at L ⊢;omega
        change (2::U).getD t 0∈2::U
        rw [List.getD_eq_getElem _ _ A]
        exact List.getElem_mem _
    rcases List.mem_cons.mp Z with Z|Z
    · rw [Z]; omega
    · exact good H _ Z
  have noOne (U : Row) (H : U⊆S) (z : ℕ) :
      1∉([0,2]++U++([b n+1,b n+2]++List.range' (b n+3) z) : Row) := by
    simp [List.mem_range',show ¬b n+3≤1 by omega,
      show 1≠b n+1 by omega,show 1≠b n+2 by omega]
    refine ⟨?_,by omega,?_⟩
    · intro M
      have T := good H 1 M
      omega
    · intro k _ E
      omega
  rcases R with ⟨k,K,rfl⟩|rfl
  · let U := S.take (k+1)
    let V := [b n+1,b n+2] ++ List.range' (b n+3) (k+1)
    have L : U.length=k+1 := by simp [U,Nat.min_eq_left (by omega : k+1≤S.length)]
    have H : U⊆S := (List.take_sublist _ _).subset
    have B := useCut U V (k+1) (by omega) (by omega) H
    have E : completedCore (wake (b n)) U++List.range' (b n+3) (k+1)=[0,2]++U++V := by
      simp [completedCore,wake,V,List.append_assoc]
    change 1<cutLo (_,2+k+1) ∧ cutLo (_,2+k+1)≤(pre n).length ∧ _ ∧ _
    have J : cutLo (completedCore (wake (b n)) U++List.range' (b n+3) (k+1),2+k+1)
          = ([0,2]++U++V : Row).getD (k+1) 0 := by
      change fromEnd (completedCore (wake (b n)) U++_) (2+k+1+2)=_
      rw [E]
      unfold fromEnd
      rw [show ([0,2]++U++V : Row).length-(2+k+1+2)=k+1 by
        simp [V,L];omega]
    change 1<cutLo (completedCore (wake (b n)) U++List.range' (b n+3) (k+1),2+k+1) ∧
      cutLo (completedCore (wake (b n)) U++List.range' (b n+3) (k+1),2+k+1)≤(pre n).length ∧
      (completedCore (wake (b n)) U++List.range' (b n+3) (k+1)).headD 0=0 ∧
      1∉(completedCore (wake (b n)) U++List.range' (b n+3) (k+1))
    rw [J,pre_len,E]
    exact ⟨by omega,B.2,rfl,noOne U H _⟩
  · let V := [b n+1,b n+2] ++ List.range' (b n+3) (S.length+1)
    have B := useCut S V (S.length+1) (by omega) le_rfl (fun _ H=>H)
    have E : completedCore (wake (b n)) S++List.range' (b n+3) (S.length+1)=[0,2]++S++V := by
      simp [completedCore,wake,V,List.append_assoc]
    have J : cutLo (completedCore (wake (b n)) S++List.range' (b n+3) (S.length+1),2+S.length)
          = ([0,2]++S++V : Row).getD (S.length+1) 0 := by
      change fromEnd (completedCore (wake (b n)) S++_) (2+S.length+2)=_
      rw [E]
      unfold fromEnd
      rw [show ([0,2]++S++V : Row).length-(2+S.length+2)=S.length+1 by
        simp [V];omega]
    change 1<cutLo (completedCore (wake (b n)) S++List.range' (b n+3) (S.length+1),2+S.length) ∧
      cutLo (completedCore (wake (b n)) S++List.range' (b n+3) (S.length+1),2+S.length)≤(pre n).length ∧
      (completedCore (wake (b n)) S++List.range' (b n+3) (S.length+1)).headD 0=0 ∧
      1∉(completedCore (wake (b n)) S++List.range' (b n+3) (S.length+1))
    rw [J,pre_len,E]
    exact ⟨by omega,B.2,rfl,noOne S (fun _ H=>H) _⟩

theorem stage_del (n : ℕ) {D : Pat} {r : Row×ℕ}
    (K : D++[r]<+:block n) : case ((before n++D)++[r])=.del := by
  let P := before n++D
  let Q := P++[r]
  have KP : Q<+:child n := by
    change (before n++D)++[r] <+: before n++block n
    rw [List.append_assoc]
    obtain ⟨Z,E⟩ := K
    exact ⟨Z,by rw [List.append_assoc,E]⟩
  have Base : base<+:Q :=
    (before_valid n).starts.trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have V : Valid Q := (M_valid (valid_input n) (move n)).prefix Base KP
  have Pre : pre n<+:Q :=
    ((List.prefix_append ..).trans (List.prefix_append ..)).trans
      ((List.prefix_append ..).trans (List.prefix_append ..))
  have R : r∈block n := K.subset (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨L,U,H,N⟩ := block_cut n R
  have C := V.rows P.length (by simp [Q])
  have T : RowAt (P.length+1) r := by simpa [Q] using C
  have Cut := cuts T
  have S : 0<(spanRows Q r).length := by
    rw [span_length (by omega) (by simp [Q];omega)]
    omega
  have HD : (spanRows Q r).headD ([],0)=(spanRows Q r)[0] := headD_at_zero S
  have One : 1∈((spanRows Q r)[0]).1 := by
    obtain ⟨K',E⟩ := span_get 0 S
    have J : cutLo r-1<(pre n).length := by omega
    rw [E]
    have A := Pre.getElem J
    simp only [Nat.add_zero] at *
    exact (congrArg Prod.fst A) ▸ (ones n _ (List.getElem_mem J))
  have No : copied Q=none := no_copy_at_one V L H N (fun s _ E=> by rw [E,HD];exact One)
  have Q2 : Q.length≠2 := by
    have B := before_len n
    have E : Q.length=(before n).length+D.length+1 := by simp [Q,P,Nat.add_assoc]
    rw [E,B]
    unfold b
    omega
  change case Q=.del
  simp [case,Q2,No]

theorem collapse_prefix (n : ℕ) (D : Pat) (K : D<+:block n) (a : Ordinal) :
    HasRankRaw (before n++D) a ↔ HasRankRaw (before n) a := by
  induction D using List.reverseRecOn with
  | nil => simp
  | append_singleton D r IH =>
    have Tag := stage_del n K
    have E : (((before n++D)++[r]).dropLast)=before n++D := List.dropLast_concat ..
    have I := IH ((List.prefix_append ..).trans K)
    rw [← List.append_assoc]
    constructor
    · intro R
      cases R with
      | del _ R => exact I.mp (E ▸ R)
      | zero H => rw [Tag] at H; contradiction
      | succ H _ => rw [Tag] at H; contradiction
      | lim _ _ H _ _ => rw [Tag] at H; contradiction
      | trans H _ _ => rw [Tag] at H; contradiction
    · intro R
      exact .del Tag (E.symm ▸ I.mpr R)

theorem spike_rank_iff (n : ℕ) (a : Ordinal) :
    HasRankRaw (input n) a ↔ HasRankRaw (before n) a := by
  have C := collapse_prefix n (block n) List.prefix_rfl a
  change HasRankRaw (child n) a ↔ _ at C
  constructor
  · intro R
    cases R with
    | trans _ M R => exact C.mp ((Option.some.inj (M.symm.trans (move n))) ▸ R)
    | zero T => rw [input_tag] at T; contradiction
    | del T _ => rw [input_tag] at T; contradiction
    | succ T _ => rw [input_tag] at T; contradiction
    | lim _ _ T _ _ => rw [input_tag] at T; contradiction
  · intro R
    exact .trans (input_tag n) (move n) (C.mpr R)

#print axioms stage_del
#print axioms spike_rank_iff

#print axioms no_copy_at_one

end LogicUnity.CrossRepo.DotRankWidthUpperErase
