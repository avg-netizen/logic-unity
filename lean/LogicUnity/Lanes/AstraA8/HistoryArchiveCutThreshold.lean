import LogicUnity.Lanes.AstraA8.HistoryArchiveMassGuard

/-! Fix the head and upper edge of an archive query.
All admissible lower cuts form an upper interval.
The exact threshold is one past the latest dangerous
owner, not one past the lowest dangerous name. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Δ : List ℕ} {L : Finset ℕ} {K D : Pat} {b head top : ℕ} {r : R}

def dormantBadOwners (Δ : List ℕ) (L : Finset ℕ) (b head top : ℕ) (K : Pat) : List ℕ :=
  K.zipIdx.filterMap fun (s,j)=>
    if head≤j+1 ∧ j+1 < top ∧ (rowDormantMinimum Δ L b s).any (fun x=>decide (x < head)) then
      some (j+1) else none

def leastQuietArchiveCut (Δ : List ℕ) (L : Finset ℕ) (b head top : ℕ) (K : Pat) : ℕ :=
  ((dormantBadOwners Δ L b head top K).max?).getD 0+1

private theorem min_has_below_head {s : R} :
    (rowDormantMinimum Δ L b s).any (fun x=>decide (x < head))=true ↔
      ∃ x∈s.1,dormantBelow Δ L b x ∧ x < head := by
  cases eq : rowDormantMinimum Δ L b s with
  | none =>
    have empty := List.min?_eq_none_iff.mp eq
    simp only [Option.any_none,Bool.false_eq_true,false_iff]
    rintro ⟨x,mx,p,lt⟩
    have m : x∈s.1.filter (fun z=>decide (dormantBelow Δ L b z)) := List.mem_filter.mpr ⟨mx,decide_eq_true_eq.mpr p⟩
    rw [empty] at m
    simp at m
  | some x =>
    obtain ⟨m,p,least⟩ := rowDormantMinimum_spec.mp eq
    simp only [Option.any_some,decide_eq_true_eq]
    exact ⟨fun lt=>⟨x,m,p,lt⟩,fun ⟨y,ym,yp,lt⟩=>(least y ym yp).trans_lt lt⟩

theorem dormantBadOwners_mem {a : ℕ} :
    a∈dormantBadOwners Δ L b head top K ↔
      ∃ (j : ℕ) (hj : j < K.length),a=j+1 ∧ head≤a ∧ a < top ∧
        ∃ x∈K[j].1,dormantBelow Δ L b x ∧ x < head := by
  unfold dormantBadOwners
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨s,j⟩,atRow,h⟩
    obtain ⟨hi,e⟩ := List.mem_zipIdx' atRow
    change (if head≤j+1 ∧ j+1 < top ∧ (rowDormantMinimum Δ L b s).any (fun x=>decide (x < head))=true
      then some (j+1) else none)=some a at h
    by_cases allowed : head≤j+1 ∧ j+1 < top ∧ (rowDormantMinimum Δ L b s).any (fun x=>decide (x < head))=true
    · rw [if_pos allowed] at h
      have id := Option.some.inj h
      exact ⟨j,hi,id.symm,id ▸ allowed.1,id ▸ allowed.2.1,e ▸ min_has_below_head.mp allowed.2.2⟩
    · rw [if_neg allowed] at h
      contradiction
  · rintro ⟨j,hj,rfl,after,before,found⟩
    refine ⟨(K[j],j),List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj),?_⟩
    simp only [after,before,min_has_below_head.mpr found,and_self,if_true]

theorem span_member_iff_index {s : R} (pos : 0 < cutLo r) :
    s∈spanRows K r ↔ ∃ (j : ℕ) (hj : j < K.length),K[j]=s ∧ cutLo r≤j+1 ∧ j+1 < cutHi r := by
  constructor
  · rintro hs
    obtain ⟨i,hi,ei⟩ := List.getElem_of_mem hs
    obtain ⟨j,e⟩ := span_get i hi
    have bound : i < cutHi r-cutLo r := by
      simp only [spanRows,List.length_take] at hi
      omega
    exact ⟨_,j,e.symm.trans ei,by omega,by omega⟩
  rintro ⟨j,hj,e,above,below⟩
  let i := j-(cutLo r-1)
  have idx : cutLo r-1+i=j := by dsimp [i];omega
  have itake : i < cutHi r-cutLo r := by omega
  have iLen : i<(spanRows K r).length := by
    simp only [spanRows,List.length_take,List.length_drop]
    omega
  obtain ⟨b,ek⟩ := span_get i iLen
  have equal : (spanRows K r)[i]=s := by
    rw [ek]
    have z : K[cutLo r-1+i]=K[j] := by
      rw [←List.getD_eq_getElem _ ([],0) b,←List.getD_eq_getElem _ ([],0) hj,idx]
    exact z.trans e
  exact equal ▸ List.getElem_mem iLen

/-- The exact least safe lower cutoff for a fixed
head and upper edge. No monotonicity assumption on
archive row contents is needed. -/
theorem archiveDormantGuard_iff_cut_threshold (pos : 0 < cutLo r) (legal : hd r≤cutLo r) :
    archiveDormantGuard Δ L b K r=true ↔
      leastQuietArchiveCut Δ L b (hd r) (cutHi r) K≤cutLo r := by
  rw [archiveDormantGuard_iff]
  have witness :
      (∃ s∈spanRows K r, ∃ x∈s.1,dormantBelow Δ L b x ∧ x < hd r) ↔
        ∃ j∈dormantBadOwners Δ L b (hd r) (cutHi r) K,cutLo r≤j := by
    constructor
    · rintro ⟨s,ms,y,my,dy,lo⟩
      obtain ⟨j,hj,e,above,below⟩ := (span_member_iff_index pos).mp ms
      exact ⟨j+1,dormantBadOwners_mem.mpr ⟨j,hj,rfl,legal.trans above,below,e.symm ▸ ⟨y,my,dy,lo⟩⟩,above⟩
    · rintro ⟨j,mj,above⟩
      obtain ⟨i,hi,rfl,_,below,y,my,dy,lo⟩ := dormantBadOwners_mem.mp mj
      exact ⟨K[i],(span_member_iff_index pos).mpr ⟨i,hi,rfl,above,below⟩,y,my,dy,lo⟩
  rw [witness]
  let B := dormantBadOwners Δ L b (hd r) (cutHi r) K
  unfold leastQuietArchiveCut
  change (¬∃ j∈B,cutLo r≤j) ↔ B.max?.getD 0+1≤cutLo r
  cases e : B.max? with
  | none =>
    have no := List.max?_eq_none_iff.mp e
    change (¬∃ j∈B,cutLo r≤j) ↔ 0+1≤cutLo r
    simp [no,show 1≤cutLo r by omega]
  | some j =>
    obtain ⟨member,maximum⟩ := List.max?_eq_some_iff.mp e
    change (¬∃ i∈B,cutLo r ≤ i) ↔ j+1≤cutLo r
    constructor
    · intro safe
      exact Nat.succ_le_of_lt (lt_of_not_ge (fun bad=>safe ⟨j,member,bad⟩))
    · intro after
      rintro ⟨i,m,bad⟩
      exact (by have := maximum _ m;omega : False)

theorem archiveMassGuard_iff_cut_threshold (pos : 0 < cutLo r) (legal : hd r≤cutLo r) :
    archiveMassGuard Δ L K D r=true ↔
      leastQuietArchiveCut Δ (L∪tileFields D) (hd r) (hd r) (cutHi r) K≤cutLo r :=
  archiveDormantGuard_iff_cut_threshold pos legal

#print axioms archiveDormantGuard_iff_cut_threshold
#print axioms archiveMassGuard_iff_cut_threshold
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
