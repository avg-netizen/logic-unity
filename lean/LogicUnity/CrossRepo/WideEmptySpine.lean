import LogicUnity.CrossRepo.WideHeadEven

/-! The warm launch may have an empty moving spine.
Its completion uses the last address of the fixed head
instead of the last entry of a nonempty spine. -/
namespace LogicUnity.CrossRepo.WideEmptySpine

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideWarmRibbon
open LogicUnity.CrossRepo.WideHeadCompletion WideAlternatingSeam WideHeadEven

theorem empty_fullcomp (P D : Pat) (u v q p c : ℕ)
    (begin : P.length+1=c) (lt : v+1<q) (qp : q<p) (pc : p<c)
    (pr : completionPredecessor P p=q) (qr : completionPredecessor P q=v+1) :
    fullcomp (P++ribbonHead [u,v,v+1] [] p c++D) (c+1) =
      P++ribbonHead [u,v,v+1] [q] p c++D.map (mapRow (bump (c+1))) := by
  let H := [u,v,v+1]
  let A := P++evens H [] p c
  let Q := A++[oddHead H [] p c]++D
  have ix : A.length=c := by simp [A,evens_length]; omega
  have get : Q[c]?=some (oddHead H [] p c) := by
    conv_lhs => rw [←ix]
    simp [Q,List.append_assoc]
  have old (x : ℕ) (xc : x<c) : completionPredecessor Q x=completionPredecessor P x := by
    unfold Q A
    simp only [List.append_assoc]
    apply predecessor_append
    omega
  have chain : chainXs Q (v+1) p p=[p,q,v+1] := by
    conv_lhs => arg 3; rw [show p=p-1+1 by omega]
    rw [chainXs_follow_gap _ (by omega : v+1<p) ((old p pc).trans pr)]
    have sec : chainXs Q (v+1) (p-1) q=[q,v+1] := by
      conv_lhs => arg 3; rw [show p-1=(p-2)+1 by omega]
      rw [chainXs_follow_gap _ lt ((old q (by omega)).trans qr),chainXs_stop _ (by omega)]
    rw [sec]
  have compEq := comp_head_odd P D H [] q p c rfl begin
  have hQ : P++ribbonHead H [] p c++D=Q := by simp [Q,A,ribbonHead,List.append_assoc]
  dsimp only [List.length_nil,Nat.add_zero,List.nil_append] at compEq
  rw [hQ] at compEq
  change fullcomp (P++ribbonHead H [] p c++D) (c+1)=_
  rw [hQ]
  rw [fullcomp,Nat.add_sub_cancel,get]
  change comp Q (c+1) (((chainXs Q (v+1) p p).drop 1).dropLast)=_
  rw [chain]
  exact compEq

theorem empty_M_finish (Q D : Pat) (t : Row×ℕ) (u v q p c : ℕ)
    (st : Stable Q) (copied_eq : copied (Q++[t])=some (Q++(ribbonHead [u,v,v+1] [] p c++D)))
    (even : ∀ r∈D,suitable r.1=false)
    (begin : Q.length+1=c) (lt : v+1<q) (qp : q<p) (pc : p<c)
    (pr : completionPredecessor Q p=q) (qr : completionPredecessor Q q=v+1) :
    M (Q++[t])=some (Q++ribbonHead [u,v,v+1] [q] p c++D.map (mapRow (bump (c+1)))) := by
  rw [M,copied_eq,Option.map_some,replay_complete_suffix_agrees _ _ st,replayCompleteSuffix,
    positions_append,positions_none even,head_positions _ _ _ _ rfl]
  simp only [List.map_nil,List.nil_append,List.length_nil,Nat.zero_add,List.foldl_cons,List.foldl_nil]
  rw [begin,←List.append_assoc]
  exact congrArg some (empty_fullcomp Q D u v q p c begin lt qp pc pr qr)

theorem empty_Y (P : Pat) (u v p b c k : ℕ)
    (pre : P.length+1=c) (uv : u<v) (vp : v+1<p) (pb : p<b) (bc : b<c)
    (stable : Stable (cutY P u v [] p b c k))
    (pred_p : completionPredecessor (cutY P u v [] p b c k) p=v+1)
    (pred_c : completionPredecessor (cutY P u v [] p b c k) c=p) :
    let L := endY [] c k
    let Q := cutY P u v [] p b c k
    M (Q++[Y p b c L]) = some (Q++ribbonHead [u,v,v+1] [p] c L++
      tape_head u v c (L-1) L (L+3) k) := by
  let L := endY [] c k
  let Q := cutY P u v [] p b c k
  let D := tape_head u v c (L-1) L (L+2) k
  have cL : c<L := by simp [L,endY]; omega
  have LL := cut_length P u v [] p b c k pre
  have cp := copy_head_Y P u v [] p b c k pre uv vp pb bc (by simp)
  have mv := empty_M_finish Q D (Y p b c L) u v p c L stable cp
    (tape_head_unsuitable _ _ _ _ _ _ _) LL vp (by omega) cL pred_c pred_p
  have fixed (x : ℕ) (h : x≤L) : bump (L+1) x=x := if_neg (by omega)
  have T : D.map (mapRow (bump (L+1)))=tape_head u v c (L-1) L (L+3) k := by
    unfold D
    rw [tape_head_map (j':=L+3) (fun i _=>by unfold bump; rw [if_pos (by omega)]; omega),
      fixed u (by omega),fixed v (by omega),fixed c (by omega),fixed (L-1) (by omega),fixed L le_rfl]
  rw [T] at mv
  exact mv

end LogicUnity.CrossRepo.WideEmptySpine

#print axioms LogicUnity.CrossRepo.WideEmptySpine.empty_Y
