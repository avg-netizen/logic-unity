import LogicUnity.Lanes.AstraA6.RawReplayFastPath
import LogicUnity.CrossRepo.WideCompletionWord

/-! A reusable rule for a literal copy with one suitable new row.
A certificate supplies the copied interval, its stable older
prefix, and the predecessor chain at that row. The rule returns
the exact two inserted rows and the bumped remainder. -/
namespace LogicUnity.CrossRepo.RawSingleCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.WideCompletionWord (bump)

def ordinary (D : Pat) : Prop := ∀ r∈D,suitable r.1=false

theorem positions_append (B D : Pat) (even : ordinary D) :
    newPositions (B++D)=newPositions B := by
  unfold newPositions
  rw [List.length_append,List.range_add,List.reverse_append,List.filter_append,
    ←List.map_reverse,List.filter_map]
  have no : ((List.range D.length).reverse.filter
      ((fun k=>suitable ((B++D).getD k ([],0)).1) ∘ (fun x=>B.length+x)))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have lt : k<D.length := List.mem_range.mp (List.mem_reverse.mp hk)
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ lt]
    rw [even _ (List.getElem_mem lt)]
    simp
  rw [no,List.map_nil,List.nil_append]
  apply List.filter_congr
  intro i hi
  have l : i<B.length := List.mem_range.mp (List.mem_reverse.mp hi)
  have lb : i<(B++D).length := l.trans_le (List.prefix_append B D).length_le
  rw [List.getD_eq_getElem _ _ lb,List.getD_eq_getElem _ _ l,List.getElem_append_left l]

theorem positions_one (B D : Pat) (r : Row×ℕ) (left : ordinary B)
    (fit : suitable r.1=true) (right : ordinary D) :
    newPositions ((B++[r])++D)=[B.length] := by
  rw [positions_append _ _ right]
  unfold newPositions
  rw [List.length_append,List.range_add,List.reverse_append,List.filter_append]
  simp only [List.length_singleton,List.range_one,List.map_cons,List.map_nil,List.reverse_cons,
    List.reverse_nil,List.nil_append,Nat.add_zero,List.filter_cons,
    List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self,List.getD_cons_zero,fit,if_true,List.filter_nil]
  have no : (List.range B.length).reverse.filter (fun i=>suitable ((B++[r]).getD i ([],0)).1)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have l : i<B.length := List.mem_range.mp (List.mem_reverse.mp hi)
    have lb : i<(B++[r]).length := l.trans_le (List.prefix_append B [r]).length_le
    rw [List.getD_eq_getElem _ _ lb,List.getElem_append_left l,left _ (List.getElem_mem l)]
    simp
  rw [no,List.append_nil]

def inserted (i x : ℕ) (r : Row×ℕ) : Pat :=
  [(r.1.take r.2++[x]++(r.1.drop r.2).dropLast++List.range' (i+1) 1,r.2+1),
   (r.1.take r.2++[x]++(r.1.drop r.2).dropLast++List.range' (i+1) 2,r.2+1)]

theorem fullcomp_one (P D : Pat) (r : Row×ℕ) (i x : ℕ) (atP : P.length+1=i)
    (chain : ((chainXs ((P++[r])++D) (r.1.getD (r.2-1) 0)
      (r.1.getD r.2 0) (r.1.getD r.2 0)).drop 1).dropLast=[x]) :
    fullcomp ((P++[r])++D) i=(P++inserted i x r)++D.map (mapRow (bump i)) := by
  let A := (P++[r])++D
  have get : A[i-1]?=some r := by
    rw [show i-1=P.length by omega]
    simp [A,List.append_assoc]
  have take : A.take (i-1)=P := by
    rw [←atP,Nat.add_sub_cancel]
    simp [A,List.append_assoc]
  have drop : A.drop i=D := by
    rw [←atP]
    simpa only [A,List.length_append,List.length_singleton] using
      (List.drop_left : ((P++[r])++D).drop (P++[r]).length=D)
  change fullcomp A i=_
  rw [fullcomp,get]
  rcases r with ⟨row,step⟩
  change comp A i ((chainXs A (row.getD (step-1) 0) (row.getD step 0)
    (row.getD step 0)).drop 1).dropLast=_
  rw [chain]
  simp only [comp,get,List.insertionSort]
  rw [take,drop]
  simp [inserted,mapRow,bump,List.append_assoc]

theorem M_one (p Q B D : Pat) (r : Row×ℕ) (i x : ℕ)
    (stable : Stable Q) (copy : copied p=some (Q++((B++[r])++D)))
    (left : ordinary B) (fit : suitable r.1=true) (right : ordinary D)
    (atP : (Q++B).length+1=i)
    (chain : ((chainXs (((Q++B)++[r])++D) (r.1.getD (r.2-1) 0)
      (r.1.getD r.2 0) (r.1.getD r.2 0)).drop 1).dropLast=[x]) :
    M p=some (((Q++B)++inserted i x r)++D.map (mapRow (bump i))) := by
  unfold M
  rw [copy,Option.map_some,replay_complete_suffix_agrees _ _ stable,replayCompleteSuffix,
    positions_one _ _ _ left fit right,List.foldl_cons,List.foldl_nil]
  have at' : Q.length+B.length+1=i := by simpa only [List.length_append] using atP
  rw [at']
  simpa only [List.append_assoc] using congrArg some (fullcomp_one (Q++B) D r i x atP chain)

end LogicUnity.CrossRepo.RawSingleCompletion

#print axioms LogicUnity.CrossRepo.RawSingleCompletion.M_one
