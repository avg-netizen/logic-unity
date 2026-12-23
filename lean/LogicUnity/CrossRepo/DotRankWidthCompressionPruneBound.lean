import LogicUnity.CrossRepo.DotRankWidthCompressionPrune
import LogicUnity.CrossRepo.RawColumnModes

namespace LogicUnity.CrossRepo.DotRankWidthCompressionPruneBound
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableFrontier
open LogicUnity.Lanes.AstraA2 RawCompletionPrefix
open DotRankWidthCompressionColumns DotRankWidthCompressionPrune
open RawColumnModes

theorem width_selected {A : Pairs} {J : Row} {i : ℕ} (N : 2≤A.length)
    (T : J.length≤2) (V : RowAt i (rig A J i)) (live : Row) :
    (rig (selectPairs A live) J i).1.length≤2*live.toFinset.card+8 := by
  let B := (A.drop 2).filter (fun q=>q.1∈live)
  have Sub : List.Sublist B A := (List.filter_sublist ..).trans (List.drop_sublist ..)
  have SL : List.Sublist (lefts B) (lefts A) := Sub.map _
  have LP : List.Sublist (lefts A) (rig A J i).1 := by
    have S := (List.prefix_append (lefts A) (J++(rights A++[i,i+1])))
    exact S.sublist
  have O : Increasing (lefts B) := List.Pairwise.sublist (SL.trans LP) V.increasing
  have Nd : (lefts B).Nodup := O.nodup
  have U : (lefts B).toFinset⊆live.toFinset := by
    intro x X
    obtain ⟨q,M,E⟩ := List.mem_map.mp (List.mem_toFinset.mp X)
    have K := (List.mem_filter.mp M).2
    simp only [decide_eq_true_eq] at K
    exact List.mem_toFinset.mpr (E ▸ K)
  have Card := Finset.card_le_card U
  rw [List.toFinset_card_of_nodup Nd,lefts_len] at Card
  rw [rig_len]
  change 2*(A.take 2++B).length+J.length+2≤2*live.toFinset.card+8
  simp only [List.length_append,List.length_take,Nat.min_eq_left N]
  omega

private theorem odd_gaps {r : Row×ℕ} {i : ℕ} (V : RowAt i r) (S : suitable r.1=true) :
    gapLo r=cutLo r ∧ gapHi r=cutHi r := by
  obtain ⟨L,P⟩ := suitable_size V S
  unfold gapLo gapHi cutLo cutHi fromEnd
  rw [L,show 2*r.2+1-(r.2+2)=r.2-1 by omega,show 2*r.2+1-(r.2+1)=r.2 by omega]
  exact ⟨rfl,rfl⟩

/-- A stable old input stays stable under column pruning. Both cuts remain
fixed; the parity is unchanged, so suitable rows keep their gap as well. -/
theorem selected_stable {P : Pat} {A : Pairs} {J : Row} {live : Row}
    (VP : Valid P) (N : 2≤A.length) (T : J.length≤2)
    (V : RowAt (P.length+1) (rig A J (P.length+1)))
    (S : Stable (P++[rig A J (P.length+1)])) :
    Stable (P++[rig (selectPairs A live) J (P.length+1)]) := by
  let r := rig A J (P.length+1)
  let s := rig (selectPairs A live) J (P.length+1)
  have U : RowAt (P.length+1) s := selected_row N T V
  have ST := stable_prefix (valid_snoc VP V) S (List.prefix_append P [r])
  have C : cutLo s=cutLo r ∧ cutHi s=cutHi r := selected_cuts N
  intro D t M A'
  rcases List.mem_append.mp M with old|last
  · simpa only [List.append_assoc,s] using ST ([s]++D) t old A'
  obtain rfl := List.mem_singleton.mp last
  have B : suitable r.1=true := by
    change suitable (rig A J (P.length+1)).1=true
    change suitable (rig (selectPairs A live) J (P.length+1)).1=true at A'
    simp only [suitable,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,rig_len] at A' ⊢
    omega
  have G : gapLo s=gapLo r ∧ gapHi s=gapHi r := by
    obtain ⟨Ls,Hs⟩ := odd_gaps U A'
    obtain ⟨Lr,Hr⟩ := odd_gaps V B
    exact ⟨Ls.trans (C.1.trans Lr.symm),Hs.trans (C.2.trans Hr.symm)⟩
  have Bound : gapHi r < P.length+1 := (gap_bounds V B).2.1
  have Fit : gapHi r≤P.length := by omega
  have Mem : r∈P++[rig A J (P.length+1)] := by exact List.mem_append_right _ (by change r∈[r];simp)
  have Old := S [] r Mem B
  change inserted ((P++[r])++[]) (gapLo r) (gapHi r)=[] at Old
  rw [List.append_nil] at Old
  change inserted ((P++[s])++D) (gapLo s) (gapHi s)=[]
  rw [G.1,G.2]
  have E₁ := inserted_prefix VP (List.prefix_append P [r]) (l:=gapLo r) Fit
  have Keep : P<+:((P++[s])++D) := (List.prefix_append P [s]).trans (List.prefix_append ..)
  have E₂ := inserted_prefix VP Keep (l:=gapLo r) Fit
  exact E₂.symm.trans (E₁.trans Old)

private theorem fst_zip {L R : Row} (E : L.length=R.length) :
    lefts (L.zip R)=L := by
  induction L generalizing R with
  | nil => rfl
  | cons x L IH =>
    cases R with
    | nil => simp at E
    | cons y R =>
      simp only [List.length_cons,Nat.succ.injEq] at E
      change lefts ((x,y)::L.zip R)=x::L
      exact congrArg (x::·) (IH E)

private theorem snd_zip {L R : Row} (E : L.length=R.length) :
    rights (L.zip R)=R := by
  induction L generalizing R with
  | nil => obtain rfl := List.length_eq_zero_iff.mp E.symm;rfl
  | cons x L IH =>
    cases R with
    | nil => simp at E
    | cons y R =>
      simp only [List.length_cons,Nat.succ.injEq] at E
      change rights ((x,y)::L.zip R)=y::R
      exact congrArg (y::·) (IH E)

/-- Every ordered row of at least two source columns has the rig form,
so the selection theorem is not confined to a predeclared syntax. -/
theorem as_rig {r : Row×ℕ} {i : ℕ} (V : RowAt i r) :
    ∃ (A : Pairs) (J : Row), A.length=leftCount r ∧ J.length≤2 ∧ r=rig A J i := by
  obtain ⟨L,R,S⟩ := columns_lengths V
  obtain ⟨E,T⟩ := all_rows_columns V
  let A := (leftCol r).zip (rightCol r)
  have F : (leftCol r).length=(rightCol r).length := L.trans R.symm
  have LA : lefts A=leftCol r := fst_zip F
  have RA : rights A=rightCol r := snd_zip F
  have B : A.length=leftCount r := by simpa only [lefts_len] using congrArg List.length LA |>.trans L
  refine ⟨A,separator r,B,T,?_⟩
  calc
    r = coreColumns (leftCol r) (separator r) (rightCol r) i := E
    _ = rig A (separator r) i := by unfold coreColumns rig;rw [LA,RA,B,←L];simp [List.append_assoc]

#print axioms width_selected
#print axioms selected_stable
#print axioms as_rig
end LogicUnity.CrossRepo.DotRankWidthCompressionPruneBound
