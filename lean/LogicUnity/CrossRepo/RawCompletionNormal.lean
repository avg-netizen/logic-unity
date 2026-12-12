import LogicUnity.CrossRepo.RawCompletionLocality

/-! The final odd face of full completion becomes locally
trivial. The top inserted name is exactly the original first
predecessor of the high cut. All earlier even faces are
unsuitable, so the whole new family is complete. -/
namespace LogicUnity.CrossRepo.RawCompletionNormal

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawStableCopy RawOrderedCopy RawCompletionLocality

def ReadyAt (P : Pat) (j : ℕ) : Prop :=
  let r := P.getD j ([],0)
  suitable r.1=true→Triv P r

def ReadyTail (P : Pat) (k : ℕ) : Prop :=
  ∀ j,k≤j→j<P.length→ReadyAt P j

theorem inserted_starts {P : Pat} (v : Valid P) {l h : ℕ} (lt : l<h) (fit : h≤P.length)
    (nonempty : inserted P l h≠[]) :
    ∃ R,inserted P l h=predecessor P h::R := by
  have down := predecessor_lt v (by omega : 0<h) fit
  have hit : l<predecessor P h := by
    by_contra! stop
    have none : (chainXs P l (h-1) (predecessor P h)).dropLast=[] := by
      cases f : h-1 with
      | zero => rfl
      | succ n => rw [chainXs,if_neg (not_lt.mpr stop)]; rfl
    apply nonempty
    unfold inserted
    rw [chain_head P lt]
    exact none
  have fuel : 0<h-1 := by omega
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero fuel.ne'
  unfold inserted
  rw [chain_head P lt]
  change ∃ R,(chainXs P l (h-1) (predecessor P h)).dropLast=predecessor P h::R
  rw [e,chainXs,if_pos hit]
  let R := chainXs P l j (predecessor P (predecessor P h))
  change ∃ U,(predecessor P h::R).dropLast=predecessor P h::U
  have sz : R≠[] := chain_nonempty P l j (predecessor P (predecessor P h)) 
  cases w : R with
  | nil => contradiction
  | cons y Y => exact ⟨(y::Y).dropLast,rfl⟩

theorem sorted_top {P : Pat} (v : Valid P) {l h : ℕ} (lo : l<h) (fit : h≤P.length)
    (ne : inserted P l h≠[]) :
    ((inserted P l h).insertionSort (·≤·)).getLastD 0=predecessor P h := by
  let A := inserted P l h
  let S := A.insertionSort (·≤·)
  have d : A.Pairwise (· > ·) := (inserted_desc v fit).1
  obtain ⟨R,e⟩ := inserted_starts v lo fit ne
  change A=predecessor P h::R at e
  have hi (x : ℕ) (mem : x∈A) : x≤predecessor P h := by
    rw [e] at mem
    rcases List.mem_cons.mp mem with rfl|t
    · exact le_rfl
    · rw [e,List.pairwise_cons] at d
      exact (d.1 _ t).le
  have perm : S.Perm A := List.perm_insertionSort ..
  have pMem : predecessor P h∈S := perm.mem_iff.mpr (by rw [e]; simp)
  have len : 0<S.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem pMem)
  have tail : S.length-1<S.length := by omega
  have ord : Increasing S := (inserted_sort v fit).1
  have final : S.getLastD 0=S[S.length-1] := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getElem?_eq_getElem tail]
    rfl
  have top : S[S.length-1]≤predecessor P h :=
    hi _ (perm.mem_iff.mp (List.getElem_mem tail))
  obtain ⟨i,small,atI⟩ := List.getElem_of_mem pMem
  have ge : predecessor P h≤S[S.length-1] := by
    rcases eq_or_lt_of_le (show i≤S.length-1 by omega) with eq|lt
    · have same : S[i]=S[S.length-1] := by congr 1
      exact atI.symm.trans same |>.le
    · rw [←atI]
      exact (List.pairwise_iff_getElem.mp ord _ _ small tail lt).le
  exact final.trans (Nat.le_antisymm top ge)

theorem final_gaps {i : ℕ} {r : Row×ℕ} (vr : RowAt i r) (awake : suitable r.1=true)
    {S : Row} (pos : 0<S.length) :
    let q := (completedCore r S++List.range' (i+1) (S.length+1),r.2+S.length)
    gapLo q=S.getLastD 0 ∧ gapHi q=gapHi r := by
  intro q
  let L := r.1.take r.2
  let R := (r.1.drop r.2).dropLast
  let F := List.range' (i+1) (S.length+1)
  have sz := (suitable_size vr awake).1
  have lLen : L.length=r.2 := by simp [L,Nat.min_eq_left (show r.2≤r.1.length by omega)]
  have minStep := (suitable_size vr awake).2
  have rPos : 0<R.length := by simp only [R,List.length_drop,List.length_dropLast]; omega
  have last : S.length-1<S.length := by omega
  refine ⟨?_,?_⟩
  · change (L++S++R++F).getD (r.2+S.length-1) 0=_
    rw [List.append_assoc (L++S),List.getD_append _ _ _ _ (by simp only [List.length_append,lLen]; omega),
      List.getD_append_right _ _ _ _ (by rw [lLen]; omega),lLen,
      show r.2+S.length-1-r.2=S.length-1 by omega]
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getD_eq_getElem?_getD]
  · change (L++S++R++F).getD (r.2+S.length) 0=r.1.getD r.2 0
    have own : (L++S).length=r.2+S.length := by simp [lLen]
    rw [List.append_assoc (L++S),List.getD_append_right _ _ _ _ own.le,own,Nat.sub_self,
      List.getD_append _ _ _ _ rPos]
    have low : (0:ℕ)<(r.1.drop r.2).length := rPos.trans_le (List.dropLast_prefix _).length_le
    have q : R[0]=(r.1.drop r.2)[0] := (List.dropLast_prefix (r.1.drop r.2)).getElem rPos
    rw [List.getD_eq_getElem _ _ rPos,q]
    simp only [List.getElem_drop,Nat.add_zero,List.getD_eq_getElem _ _ (show r.2<r.1.length by omega)]

theorem complete_family {P : Pat} (v : Valid P) {i : ℕ} (fit : i<P.length)
    (awake : suitable P[i].1=true)
    {j : ℕ} (lo : i≤j)
    (hi : j ≤ i+(inserted P (gapLo P[i]) (gapHi P[i])).length) :
    ReadyAt (fullcomp P (i+1)) j := by
  let r := P[i]
  let A := inserted P (gapLo r) (gapHi r)
  let S := A.insertionSort (·≤·)
  have gl := (gap_bounds (v.rows i fit) awake).1
  have gh : gapHi r < i+1 := (gap_bounds (v.rows i fit) awake).2.1
  have par : gapHi r≤P.length := by omega
  have el : S.length=A.length := (List.perm_insertionSort ..).length_eq
  have shape : fullcomp P (i+1)=comp P (i+1) A := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
    rfl
  by_cases z : A=[]
  · have eq : j=i := by change j ≤ i+A.length at hi; rw [z,List.length_nil] at hi; omega
    subst j
    rw [shape,z]
    have e : comp P (i+1) []=P := by simp [comp]
    rw [e]
    intro _
    change Triv P (P.getD i ([],0))
    rw [List.getD_eq_getElem _ _ fit]
    exact z
  · have many : 0<S.length := by rw [el]; exact List.length_pos_of_ne_nil z
    have points := inserted_sort v (lo:=gapLo r) par
    have form : fullcomp P (i+1)=splice P i r S := by
      rw [shape,splice_relation i (List.getElem?_eq_getElem fit) z]
    let t := j-i
    have tj : i+t=j := by dsimp [t]; omega
    have inside : t<S.length+1 := by change j ≤ i+A.length at hi; omega
    have leaf := get_splice_body fit r S inside
    rw [tj,←form] at leaf
    by_cases even : t<S.length
    · have xr : (compBlock r (i+1) S).getD t ([],0)=
          (completedCore r (S.take (t+1))++List.range' (i+2) (t+1),r.2+(t+1)) := by
        simp only [compBlock,List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [even])]
        simp [List.getElem?_range even,Nat.add_assoc]
      have lenOdd : (completedCore r (S.take (t+1))++List.range' (i+2) (t+1)).length%2=0 := by
        have al : (completedCore r (S.take (t+1))).length=2*r.2+(S.take (t+1)).length :=
          (core_order (v.rows i fit) awake (T:=S.take (t+1)) points.1.take
            (fun x hx=>points.2 x ((List.take_sublist _ _).subset hx))).2.2
        rw [List.length_append,List.length_range',al,List.length_take,Nat.min_eq_left (by omega : t+1≤S.length)]
        omega
      unfold ReadyAt
      rw [leaf,xr]
      change suitable (completedCore r (S.take (t+1))++List.range' (i+2) (t+1))=true → _
      have no : suitable (completedCore r (S.take (t+1))++List.range' (i+2) (t+1))=false := by
        unfold suitable
        rw [lenOdd]
        simp
      simp only [no,Bool.false_eq_true,false_implies]
    · have e : t=S.length := by omega
      let q := (completedCore r S++List.range' (i+2) (S.length+1),r.2+S.length)
      have xr : (compBlock r (i+1) S).getD t ([],0)=q := by
        unfold compBlock
        simp only [List.getD_eq_getElem?_getD]
        rw [e,List.getElem?_append_right (by simp),List.length_map,List.length_range,Nat.sub_self]
        rfl
      have gt : 0<gapHi r := by change gapLo r<gapHi r at gl; omega
      have oldPred : predecessor P (gapHi r)<gapHi r := predecessor_lt v gt par
      have trans := predecessor_splice v fit awake (List.length_pos_iff.mp many) points.1 points.2 (gapHi r) gt par
      · have eH : sh (i+2) S.length (gapHi r)=gapHi r := if_pos (by omega)
        have eL : sh (i+2) S.length (predecessor P (gapHi r))=predecessor P (gapHi r) := if_pos (by omega)
        rw [eH,eL,←form] at trans
        have g := final_gaps (v.rows i fit) awake many
        have max := sorted_top v gl par z
        have w := completed_odd (v.rows i fit) awake points.1 points.2
        unfold ReadyAt
        rw [leaf,xr]
        change suitable q.1=true → Triv (fullcomp P (i+1)) q
        intro suit
        apply triv_of_predecessor (gap_bounds w suit).1
        change predecessor (fullcomp P (i+1)) (gapHi q)≤gapLo q
        rw [g.2,g.1,max,trans]

end LogicUnity.CrossRepo.RawCompletionNormal
