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

/-- The low endpoint belongs to the fixed head if the moving spine is empty. -/
def lowAt (v : ℕ) (w : List ℕ) : ℕ := w.getLastD (v+1)

theorem lowAt_snoc (v : ℕ) (w : List ℕ) (p : ℕ) : lowAt v (w++[p])=p := by simp [lowAt]

theorem lowAt_nonempty (v : ℕ) {w : List ℕ} (h : w≠[]) : lowAt v w=w.getLastD 0 := by
  cases w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w x => simp [lowAt]

theorem empty_ribbon_stable (P : Pat) (u v p c : ℕ)
    (st : Stable P) (pre : P.length+1=c) (bound : p<c)
    (pred : completionPredecessor P p=v+1) :
    Stable (P++ribbonHead [u,v,v+1] [] p c) := by
  intro D r hr fit
  rcases List.mem_append.mp hr with old|new
  · simpa only [List.append_assoc] using st (ribbonHead [u,v,v+1] [] p c++D) r old fit
  rcases List.mem_append.mp new with h|h
  · rw [evens_unsuitable _ _ _ _ rfl r h] at fit
    cases fit
  · obtain rfl := List.mem_singleton.mp h
    let Q := P++ribbonHead [u,v,v+1] [] p c++D
    change (((chainXs Q (v+1) p p).drop 1).dropLast)=[]
    by_cases h : v+1<p
    · have qp : completionPredecessor Q p=v+1 := by
        unfold Q
        rw [List.append_assoc P,predecessor_append _ _ (by omega)]
        exact pred
      have chain : chainXs Q (v+1) p p=[p,v+1] := by
        conv_lhs => arg 3; rw [show p=p-1+1 by omega]
        rw [chainXs_follow_gap _ h qp,chainXs_stop _ (by omega)]
      rw [chain]
      rfl
    · rw [chainXs_stop _ h]
      rfl

theorem ribbon_stable_any (P : Pat) (u v : ℕ) (w : List ℕ) (p c : ℕ)
    (st : Stable P) (pre : P.length+1=c) (bound : p<c)
    (pred : completionPredecessor P p=lowAt v w) :
    Stable (P++ribbonHead [u,v,v+1] w p c) := by
  by_cases eq : w=[]
  · subst w
    exact empty_ribbon_stable P u v p c st pre bound pred
  · rw [lowAt_nonempty v eq] at pred
    exact stable_head_ribbon P _ w p c rfl eq st pre bound pred

theorem any_Y (P : Pat) (u v : ℕ) (w : List ℕ) (p b c k : ℕ)
    (pre : P.length+1=c) (uv : u<v) (vp : v+1<p)
    (pb : p<b) (bc : b<c) (older : ∀ x∈w,x<p)
    (stable : Stable (cutY P u v w p b c k))
    (low : lowAt v w<p)
    (pred_p : completionPredecessor (cutY P u v w p b c k) p=lowAt v w)
    (pred_c : completionPredecessor (cutY P u v w p b c k) c=p) :
    let L := endY w c k
    let Q := cutY P u v w p b c k
    M (Q++[Y p b c L]) =
      some (Q++ribbonHead [u,v,v+1] (w++[p]) c L++
        tape_head u v c (L-1) L (L+w.length+3) k) := by
  by_cases eq : w=[]
  · subst w
    exact empty_Y P u v p b c k pre uv vp pb bc stable pred_p pred_c
  · rw [lowAt_nonempty v eq] at low pred_p
    exact raw_head_Y P u v w p b c k pre uv vp pb bc older eq stable low pred_p pred_c

end LogicUnity.CrossRepo.WideEmptySpine

#print axioms LogicUnity.CrossRepo.WideEmptySpine.empty_Y
