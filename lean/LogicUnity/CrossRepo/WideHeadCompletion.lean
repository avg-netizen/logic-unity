import LogicUnity.CrossRepo.WideWarmRibbon

/-! Completion of a ribbon whose first three entries have
been translated into an older window. The payload is still
selected by actual predecessor links, not by the shape alone. -/
namespace LogicUnity.CrossRepo.WideHeadCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideWarmRibbon WideAlternatingSeam

theorem evens_length (H w : List ℕ) (p c : ℕ) :
    (evens H w p c).length=w.length+1 := by simp [evens]

private theorem evens_extend (H w : List ℕ) (q p c : ℕ) :
    evens H (w++[q]) p c=evens H w p c++[evenHead H (w++[q]) p c (w.length+1)] := by
  unfold evens
  rw [List.length_append,List.length_singleton,List.range_succ,List.map_append,List.map_cons,List.map_nil]
  congr 1
  apply List.map_congr_left
  intro i hi
  have up := List.mem_range.mp hi
  simp [evenHead,List.take_append_of_le_length (by omega : i≤w.length)]

theorem oddHead_hi (H w : List ℕ) (p c : ℕ) (len : H.length=3) :
    (oddHead H w p c).1.getD (w.length+3) 0=p := by
  have size : (H++w).length=w.length+3 := by simp [len,Nat.add_comm]
  change ((H++w)++[p]++List.range' c (w.length+3)).getD (w.length+3) 0=p
  rw [←size,List.append_assoc (H++w),List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
  rfl

theorem oddHead_low (H w : List ℕ) (p c : ℕ) (len : H.length=3) (nonempty : w≠[]) :
    (oddHead H w p c).1.getD (w.length+3-1) 0=w.getLastD 0 := by
  cases w using List.reverseRecOn with
  | nil => exact (nonempty rfl).elim
  | append_singleton w b =>
    have size : (H++w).length=(w++[b]).length+3-1 := by simp [len]; omega
    change ((H++(w++[b]))++[p]++List.range' c ((w++[b]).length+3)).getD
      ((w++[b]).length+3-1) 0=_
    rw [←size,←List.append_assoc H w,List.append_assoc (H++w),List.append_assoc (H++w),
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    simp

theorem comp_head_odd (P D : Pat) (H w : List ℕ) (q p c : ℕ)
    (len : H.length=3) (begin : P.length+1=c) :
    let Q := P++ribbonHead H w p c++D
    let i := c+w.length+1
    comp Q i [q] = P++ribbonHead H (w++[q]) p c++D.map (mapRow (bump i)) := by
  let i := c+w.length+1
  let A := P++evens H w p c
  let Q := A++[oddHead H w p c]++D
  let B := H++w
  have ix : A.length+1=i := by simp [A,evens_length,i]; omega
  have hget : Q[i-1]?=some (oddHead H w p c) := by
    rw [show i-1=A.length by omega]
    simp [Q,List.append_assoc]
  have take : Q.take (i-1)=A := by
    rw [show i-1=A.length by omega]
    simp [Q,List.append_assoc]
  have drop : Q.drop i=D := by
    rw [←ix]
    simpa only [Q,List.length_append,List.length_singleton] using
      (List.drop_left : ((A++[oddHead H w p c])++D).drop (A++[oddHead H w p c]).length=D)
  have lt : B.length=w.length+3 := by simp [B,len,Nat.add_comm]
  have span : (List.range' c (w.length+3)).dropLast=List.range' c (w.length+2) := by
    rw [show w.length+3=(w.length+2)+1 by omega,List.range'_concat]
    simp
  dsimp only
  rw [ribbonHead,←List.append_assoc P]
  change comp Q i [q] = _
  simp only [comp,hget,List.insertionSort]
  rw [take,drop]
  change A ++ [( (oddHead H w p c).1.take (w.length+3) ++ [q] ++
      ((oddHead H w p c).1.drop (w.length+3)).dropLast ++ List.range' (i+1) 1,
      w.length+3+1)] ++
    [((oddHead H w p c).1.take (w.length+3) ++ [q] ++
      ((oddHead H w p c).1.drop (w.length+3)).dropLast ++ List.range' (i+1) 2,
      w.length+3+1)] ++ D.map (mapRow (bump i)) = _
  have t : (oddHead H w p c).1.take (w.length+3)=B := by
    change (B++[p]++List.range' c (w.length+3)).take (w.length+3)=B
    rw [List.append_assoc B,←lt,List.take_left]
  have d : ((oddHead H w p c).1.drop (w.length+3)).dropLast =
      [p]++List.range' c (w.length+2) := by
    change ((B++[p]++List.range' c (w.length+3)).drop (w.length+3)).dropLast=_
    conv_lhs => enter [1,1]; rw [←lt]
    rw [List.append_assoc B,List.drop_left]
    change (p::List.range' c (w.length+3)).dropLast=p::List.range' c (w.length+2)
    rw [List.dropLast_cons_of_ne_nil (by simp),span]
  rw [t,d]
  have startEq : i+1=c+1*(w.length+2) := by dsimp [i]; omega
  have span1 : List.range' c (w.length+2) ++ List.range' (i+1) 1 =
      List.range' c (w.length+3) := by rw [startEq,List.range'_append]
  have span2 : List.range' c (w.length+2) ++ List.range' (i+1) 2 =
      List.range' c (w.length+4) := by rw [startEq,List.range'_append]
  simp only [ribbonHead,evens_extend,A,B,evenHead,oddHead,List.length_append,List.length_singleton,
    List.take_of_length_le (show (w++[q]).length≤w.length+1 by simp)]
  simp only [List.append_assoc,span1,span2,Nat.add_assoc]
  rfl

theorem fullcomp_head_odd (P D : Pat) (H w : List ℕ) (q p c : ℕ)
    (len : H.length=3) (nonempty : w≠[]) (begin : P.length+1=c)
    (lt : w.getLastD 0<q) (lt' : q<p)
    (pr : completionPredecessor P p=q)
    (qr : completionPredecessor P q=w.getLastD 0)
    (bound : p<c) :
    let Q := P++ribbonHead H w p c++D
    let i := c+w.length+1
    fullcomp Q i = P++ribbonHead H (w++[q]) p c++D.map (mapRow (bump i)) := by
  let i := c+w.length+1
  let A := P++evens H w p c
  let Q := A++[oddHead H w p c]++D
  let low := w.getLastD 0
  have ix : A.length+1=i := by simp [A,evens_length,i]; omega
  have hget : Q[i-1]?=some (oddHead H w p c) := by
    rw [show i-1=A.length by omega]
    simp [Q,List.append_assoc]
  have pQ : completionPredecessor Q p=q := by
    unfold completionPredecessor at *
    simp only [Q,A,List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
    exact pr
  have qQ : completionPredecessor Q q=low := by
    unfold completionPredecessor at *
    simp only [Q,A,List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
    exact qr
  have ch : chainXs Q low p p=[p,q,low] := by
    conv_lhs => arg 3; rw [show p=p-1+1 by omega]
    rw [chainXs_follow_gap Q (by omega : low<p) pQ]
    have next : chainXs Q low (p-1) q=[q,low] := by
      conv_lhs => arg 3; rw [show p-1=p-2+1 by omega]
      rw [chainXs_follow_gap Q lt qQ,chainXs_stop _ (by omega)]
    rw [next]
  have co := comp_head_odd P D H w q p c len begin
  dsimp only at co ⊢
  rw [ribbonHead,←List.append_assoc P] at co ⊢
  change fullcomp Q i = _
  rw [fullcomp,hget]
  change comp Q i (((chainXs Q ((oddHead H w p c).1.getD (w.length+3-1) 0)
    ((oddHead H w p c).1.getD (w.length+3) 0)
    ((oddHead H w p c).1.getD (w.length+3) 0)).drop 1).dropLast)=_
  rw [oddHead_hi _ _ _ _ len,oddHead_low _ _ _ _ len nonempty,ch]
  exact co

theorem evens_unsuitable (H w : List ℕ) (p c : ℕ) (len : H.length=3) :
    ∀ r∈evens H w p c,suitable r.1=false := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have up : i≤w.length := by have := List.mem_range.mp hi; omega
  simp [evenHead,len,suitable,List.length_take,Nat.min_eq_left up]
  omega

theorem oddHead_suitable (H w : List ℕ) (p c : ℕ) (len : H.length=3) :
    suitable (oddHead H w p c).1=true := by
  simp [oddHead,len,suitable]
  omega

theorem head_positions (H w : List ℕ) (p c : ℕ) (len : H.length=3) :
    newPositions (ribbonHead H w p c)=[w.length+1] := by
  have one : newPositions [oddHead H w p c]=[0] := by
    simp [newPositions,List.range_succ,oddHead_suitable H w p c len]
  rw [ribbonHead,positions_append,one,positions_none (evens_unsuitable _ _ _ _ len),evens_length]
  simp

theorem finish_head_suffix (Q A D : Pat) (H w : List ℕ) (q p c : ℕ)
    (evenA : ∀ r∈A,suitable r.1=false) (evenD : ∀ r∈D,suitable r.1=false)
    (len : H.length=3) (nonempty : w≠[])
    (begin : (Q++A).length+1=c) (lt : w.getLastD 0<q) (lt' : q<p)
    (pr : completionPredecessor (Q++A) p=q)
    (qr : completionPredecessor (Q++A) q=w.getLastD 0)
    (bound : p<c) :
    replayCompleteSuffix Q (A++ribbonHead H w p c++D) =
      (Q++A)++ribbonHead H (w++[q]) p c++D.map (mapRow (bump (c+w.length+1))) := by
  unfold replayCompleteSuffix
  rw [positions_append,positions_append,positions_none evenD,positions_none evenA,
    head_positions _ _ _ _ len]
  simp only [List.map_nil,List.nil_append,List.map_cons,List.append_nil,List.foldl_cons,List.foldl_nil]
  have i : Q.length+(A.length+(w.length+1))+1=c+w.length+1 := by
    rw [List.length_append] at begin
    omega
  rw [i,←List.append_assoc Q,←List.append_assoc Q]
  exact fullcomp_head_odd (Q++A) D H w q p c len nonempty begin lt lt' pr qr bound

theorem M_finish_head (Q A D : Pat) (t : Row×ℕ) (H w : List ℕ) (q p c : ℕ)
    (stable : Stable Q)
    (copy : copied (Q++[t])=some (Q++(A++ribbonHead H w p c++D)))
    (evenA : ∀ r∈A,suitable r.1=false) (evenD : ∀ r∈D,suitable r.1=false)
    (len : H.length=3) (nonempty : w≠[])
    (begin : (Q++A).length+1=c) (lt : w.getLastD 0<q) (lt' : q<p)
    (pr : completionPredecessor (Q++A) p=q)
    (qr : completionPredecessor (Q++A) q=w.getLastD 0)
    (bound : p<c) :
    M (Q++[t])=
      some ((Q++A)++ribbonHead H (w++[q]) p c++D.map (mapRow (bump (c+w.length+1)))) := by
  rw [M,copy,Option.map_some,replay_complete_suffix_agrees _ _ stable,
    finish_head_suffix Q A D H w q p c evenA evenD len nonempty begin lt lt' pr qr bound]

theorem stable_head_ribbon (P : Pat) (H w : List ℕ) (p c : ℕ)
    (len : H.length=3) (nonempty : w≠[])
    (stable : Stable P) (begin : P.length+1=c) (bound : p<c)
    (pr : completionPredecessor P p=w.getLastD 0) :
    Stable (P++ribbonHead H w p c) := by
  intro tail r hr fit
  rcases List.mem_append.mp hr with old|h
  · simpa only [List.append_assoc] using stable (ribbonHead H w p c++tail) r old fit
  rcases List.mem_append.mp h with even|odd
  · rw [evens_unsuitable _ _ _ _ len r even] at fit
    cases fit
  · obtain rfl := List.mem_singleton.mp odd
    let Q := P++ribbonHead H w p c++tail
    let low := w.getLastD 0
    change ((chainXs Q ((oddHead H w p c).1.getD (w.length+3-1) 0)
      ((oddHead H w p c).1.getD (w.length+3) 0)
      ((oddHead H w p c).1.getD (w.length+3) 0)).drop 1).dropLast=[]
    rw [oddHead_hi _ _ _ _ len,oddHead_low _ _ _ _ len nonempty]
    by_cases h : low<p
    · have pred : completionPredecessor Q p=low := by
        unfold Q
        rw [List.append_assoc P,predecessor_append _ _ (by omega)]
        exact pr
      have ch : chainXs Q low p p=[p,low] := by
        conv_lhs => arg 3; rw [show p=p-1+1 by omega]
        rw [chainXs_follow_gap _ h pred,chainXs_stop _ (by omega)]
      exact congrArg (fun l=>l.drop 1 |>.dropLast) ch
    · rw [chainXs_stop _ h]
      rfl

end LogicUnity.CrossRepo.WideHeadCompletion

#print axioms LogicUnity.CrossRepo.WideHeadCompletion.M_finish_head

#print axioms LogicUnity.CrossRepo.WideHeadCompletion.fullcomp_head_odd
