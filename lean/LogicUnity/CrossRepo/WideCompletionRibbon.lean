import LogicUnity.CrossRepo.WideCompletionSecond

/-! An arbitrary alternating completion spine. Its even rows
are prefix truncations of the same list; the single odd row
is extended by one old address at each completion. -/
namespace LogicUnity.CrossRepo.WideCompletionRibbon

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord

def head (w : List ℕ) : List ℕ := [0,1,2]++w

def evenRow (w : List ℕ) (p c i : ℕ) : Row × ℕ :=
  (head (w.take i) ++ [p] ++ List.range' c (i+2),i+3)

def oddRow (w : List ℕ) (p c : ℕ) : Row × ℕ :=
  (head w ++ [p] ++ List.range' c (w.length+3),w.length+3)

def evenRows (w : List ℕ) (p c : ℕ) : Pat :=
  (List.range (w.length+1)).map (evenRow w p c)

def ribbon (w : List ℕ) (p c : ℕ) : Pat :=
  evenRows w p c ++ [oddRow w p c]

theorem evenRows_length (w : List ℕ) (p c : ℕ) :
    (evenRows w p c).length=w.length+1 := by simp [evenRows]

theorem ribbon_length (w : List ℕ) (p c : ℕ) :
    (ribbon w p c).length=w.length+2 := by
  simp [ribbon,evenRows_length,Nat.add_assoc]

private theorem ranges_map (f : ℕ → ℕ) (c d n : ℕ)
    (ok : ∀ i<n, f (c+i)=d+i) :
    (List.range' c n).map f=List.range' d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat,List.range'_concat,List.map_append,ih (fun i hi=>ok i (by omega)),
      List.map_cons,List.map_nil,show c+1*n=c+n by omega,
      ok n (Nat.lt_succ_self _),show d+1*n=d+n by omega]

private theorem head_map (f : ℕ → ℕ) (w : List ℕ)
    (zero : f 0=0) (one : f 1=1) (two : f 2=2)
    (keep : ∀ a∈w,f a=a) : (head w).map f=head w := by
  have tail : w.map f=w := (List.map_congr_left keep).trans (List.map_id w)
  simp [head,zero,one,two,tail]

theorem ribbon_copy {f : ℕ → ℕ} {w : List ℕ} {p p' c c' : ℕ}
    (zero : f 0=0) (one : f 1=1) (two : f 2=2)
    (keep : ∀ a∈w,f a=a) (parent : f p=p')
    (affine : ∀ i < w.length+3, f (c+i)=c'+i) :
    (ribbon w p c).map (mapRow f)=ribbon w p' c' := by
  unfold ribbon evenRows
  simp only [List.map_append,List.map_map,List.map_cons,List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have il := List.mem_range.mp hi
    have h := head_map f (w.take i) zero one two
      (fun a ha=>keep a (List.mem_of_mem_take ha))
    simp only [Function.comp_apply,evenRow,mapRow,List.map_append,List.map_cons,List.map_nil,h,parent]
    rw [ranges_map _ _ _ _ (fun k hm=>affine k (by omega))]
  · have h:=head_map f w zero one two keep
    simp only [oddRow,mapRow,List.map_append,List.map_cons,List.map_nil,h,parent,ranges_map _ _ _ _ affine]

private theorem getD_odd_hi (w : List ℕ) (p c : ℕ) :
    (oddRow w p c).1.getD (oddRow w p c).2 0 = p := by
  unfold oddRow
  have lh : (head w).length=w.length+3 := by simp [head]
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by omega),show w.length+3-(head w).length=0 by omega]
  rfl

def low (w : List ℕ) : ℕ := w.getLastD 2

private theorem getD_odd_lo (w : List ℕ) (p c : ℕ) :
    (oddRow w p c).1.getD ((oddRow w p c).2-1) 0 = low w := by
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w z =>
    let H := [0,1,2]++w
    have length : (w++[z]).length+3-1=H.length := by simp [H]
    change ((([0,1,2]++(w++[z]))++[p])++List.range' c ((w++[z]).length+3)).getD
      ((w++[z]).length+3-1) 0=(w++[z]).getLastD 2
    rw [length,←List.append_assoc [0,1,2] w,List.append_assoc H,List.append_assoc H]
    simp [H]

private theorem evenRows_extend (w : List ℕ) (q p c : ℕ) :
    evenRows (w++[q]) p c = evenRows w p c ++ [evenRow (w++[q]) p c (w.length+1)] := by
  unfold evenRows
  rw [List.length_append,List.length_singleton,show w.length+1+1=(w.length+1)+1 by rfl,
    List.range_succ,List.map_append,List.map_cons,List.map_nil]
  congr 1
  apply List.map_congr_left
  intro i hi
  have il : i≤w.length := by have := List.mem_range.mp hi; omega
  simp [evenRow,List.take_append_of_le_length il]

/-- A nonempty completion at the odd ribbon endpoint retains
every old even row and adds exactly one new address to the spine. -/
theorem comp_odd_ribbon (P D : Pat) (w : List ℕ) (q p c : ℕ)
    (begin : P.length+1=c) :
    let Q := P++ribbon w p c++D
    let i := c+w.length+1
    comp Q i [q] = P++ribbon (w++[q]) p c++D.map (mapRow (bump i)) := by
  let i := c+w.length+1
  let A := P++evenRows w p c
  let Q := A++[oddRow w p c]++D
  have ix : A.length+1=i := by simp [A,evenRows_length,i]; omega
  have hget : Q[i-1]?=some (oddRow w p c) := by
    rw [show i-1=A.length by omega]
    simp [Q,List.append_assoc]
  have take : Q.take (i-1)=A := by
    rw [show i-1=A.length by omega]
    simp [Q,List.append_assoc]
  have drop : Q.drop i=D := by
    rw [←ix]
    simpa only [Q,List.length_append,List.length_singleton] using
      (List.drop_left : ((A++[oddRow w p c])++D).drop (A++[oddRow w p c]).length=D)
  have lt : (head w).length=w.length+3 := by simp [head]
  have span : (List.range' c (w.length+3)).dropLast=List.range' c (w.length+2) := by
    rw [show w.length+3=(w.length+2)+1 by omega,List.range'_concat]
    simp
  dsimp only
  rw [ribbon,←List.append_assoc P]
  change comp Q i [q] = _
  simp only [comp,hget,List.insertionSort]
  rw [take,drop]
  change A ++ [( (oddRow w p c).1.take (oddRow w p c).2 ++ [q] ++
      ((oddRow w p c).1.drop (oddRow w p c).2).dropLast ++ List.range' (i+1) 1,
      w.length+3+1)] ++
    [((oddRow w p c).1.take (oddRow w p c).2 ++ [q] ++
      ((oddRow w p c).1.drop (oddRow w p c).2).dropLast ++ List.range' (i+1) 2,
      w.length+3+1)] ++ D.map (mapRow (bump i)) = _
  have t : (oddRow w p c).1.take (oddRow w p c).2=head w := by
    simp only [oddRow,←lt,List.append_assoc,List.take_left]
  have d : ((oddRow w p c).1.drop (oddRow w p c).2).dropLast =
      [p]++List.range' c (w.length+2) := by
    simp only [oddRow,←lt,List.append_assoc,List.drop_left]
    rw [lt]
    change (p::List.range' c (w.length+3)).dropLast = p::List.range' c (w.length+2)
    rw [List.dropLast_cons_of_ne_nil (by simp),span]
  rw [t,d]
  have startEq : i+1=c+1*(w.length+2) := by dsimp [i]; omega
  have span1 : List.range' c (w.length+2) ++ List.range' (i+1) 1 =
      List.range' c (w.length+3) := by
    rw [startEq,List.range'_append]
  have span2 : List.range' c (w.length+2) ++ List.range' (i+1) 2 =
      List.range' c (w.length+4) := by
    rw [startEq,List.range'_append]
  simp only [ribbon,evenRows_extend,A,evenRow,oddRow,head,List.length_append,List.length_singleton,
    List.take_of_length_le (show (w++[q]).length≤w.length+1 by simp)]
  simp only [List.append_assoc,span1,span2,Nat.add_assoc]
  rfl

theorem fullcomp_odd_ribbon (P D : Pat) (w : List ℕ) (q p c : ℕ)
    (begin : P.length+1=c) (lt : low w<q) (lt' : q<p)
    (pr : completionPredecessor P p=q)
    (qr : completionPredecessor P q=low w)
    (bound : p<c) :
    let Q := P++ribbon w p c++D
    let i := c+w.length+1
    fullcomp Q i = P++ribbon (w++[q]) p c++D.map (mapRow (bump i)) := by
  let i := c+w.length+1
  let A := P++evenRows w p c
  let Q := A++[oddRow w p c]++D
  have ix : A.length+1=i := by simp [A,evenRows_length,i]; omega
  have hget : Q[i-1]?=some (oddRow w p c) := by
    rw [show i-1=A.length by omega]
    simp [Q,List.append_assoc]
  have pQ : completionPredecessor Q p=q := by
    unfold completionPredecessor at *
    simp only [Q,A,List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
    exact pr
  have qQ : completionPredecessor Q q=low w := by
    unfold completionPredecessor at *
    simp only [Q,A,List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
    exact qr
  have chainQ : chainXs Q (low w) p p=[p,q,low w] := by
    conv_lhs => arg 3; rw [show p=p-1+1 by omega]
    rw [chainXs_follow_gap Q (by omega : low w<p) pQ]
    have next : chainXs Q (low w) (p-1) q=[q,low w] := by
      conv_lhs => arg 3; rw [show p-1=p-2+1 by omega]
      rw [chainXs_follow_gap Q lt qQ,chainXs_stop _ (by omega)]
    rw [next]
  have co := comp_odd_ribbon P D w q p c begin
  dsimp only at co ⊢
  rw [ribbon,←List.append_assoc P] at co ⊢
  change fullcomp Q i = _
  rw [fullcomp,hget]
  change comp Q i ((chainXs Q ((oddRow w p c).1.getD ((oddRow w p c).2-1) 0)
    ((oddRow w p c).1.getD (oddRow w p c).2 0)
    ((oddRow w p c).1.getD (oddRow w p c).2 0)).drop 1 |>.dropLast) = _
  rw [getD_odd_hi,getD_odd_lo,chainQ]
  exact co

theorem evenRows_unsuitable (w : List ℕ) (p c : ℕ) :
    ∀ r∈evenRows w p c,suitable r.1=false := by
  intro r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have up : i≤w.length := by have := List.mem_range.mp hi; omega
  simp [evenRow,head,suitable,List.length_take,Nat.min_eq_left up]
  omega

theorem oddRow_suitable (w : List ℕ) (p c : ℕ) :
    suitable (oddRow w p c).1=true := by
  simp [oddRow,head,suitable]
  omega

theorem positions_append (A B : Pat) :
    newPositions (A++B) =
      (newPositions B).map (fun i=>A.length+i) ++ newPositions A := by
  unfold newPositions
  rw [List.length_append,List.range_add,List.reverse_append,List.filter_append,
    ←List.map_reverse,List.filter_map]
  congr 1
  · congr 1
    apply List.filter_congr
    intro i _
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  · apply List.filter_congr
    intro i hi
    have il := List.mem_range.mp (List.mem_reverse.mp hi)
    rw [List.getD_append _ _ _ _ il]

theorem positions_none {A : Pat} (even : ∀ r∈A,suitable r.1=false) :
    newPositions A=[] := by
  unfold newPositions
  apply List.filter_eq_nil_iff.mpr
  intro i hi
  have il := List.mem_range.mp (List.mem_reverse.mp hi)
  rw [List.getD_eq_getElem _ _ il,even _ (List.getElem_mem il)]
  decide

theorem ribbon_positions (w : List ℕ) (p c : ℕ) :
    newPositions (ribbon w p c)=[w.length+1] := by
  have one : newPositions [oddRow w p c]=[0] := by
    simp [newPositions,List.range_succ,oddRow_suitable]
  rw [ribbon,positions_append,one,positions_none (evenRows_unsuitable _ _ _),evenRows_length]
  simp

/-- Replay exactly one new completion over an arbitrary stable old cut.
The addresses outside the new ribbon are not silently deleted. -/
theorem finish_copied_ribbon (Q A D : Pat) (w : List ℕ) (q p c : ℕ)
    (evenA : ∀ r∈A,suitable r.1=false)
    (evenD : ∀ r∈D,suitable r.1=false)
    (begin : (Q++A).length+1=c) (lt : low w<q) (lt' : q<p)
    (pr : completionPredecessor (Q++A) p=q)
    (qr : completionPredecessor (Q++A) q=low w)
    (bound : p<c) :
    replayCompleteSuffix Q (A++ribbon w p c++D) =
      (Q++A)++ribbon (w++[q]) p c++D.map (mapRow (bump (c+w.length+1))) := by
  unfold replayCompleteSuffix
  rw [positions_append,positions_append,positions_none evenD,positions_none evenA,
    ribbon_positions]
  simp only [List.map_nil,List.nil_append,List.map_cons,List.append_nil,List.foldl_cons,List.foldl_nil]
  have i : Q.length+(A.length+(w.length+1))+1=c+w.length+1 := by
    rw [List.length_append] at begin
    omega
  rw [i,←List.append_assoc Q,←List.append_assoc Q]
  exact fullcomp_odd_ribbon (Q++A) D w q p c begin lt lt' pr qr bound

theorem M_finish_ribbon (Q A D : Pat) (t : Row × ℕ) (w : List ℕ) (q p c : ℕ)
    (stable : Stable Q)
    (copy : copied (Q++[t])=some (Q++(A++ribbon w p c++D)))
    (evenA : ∀ r∈A,suitable r.1=false) (evenD : ∀ r∈D,suitable r.1=false)
    (begin : (Q++A).length+1=c) (lt : low w<q) (lt' : q<p)
    (pr : completionPredecessor (Q++A) p=q) (qr : completionPredecessor (Q++A) q=low w)
    (bound : p<c) :
    M (Q++[t]) =
      some ((Q++A)++ribbon (w++[q]) p c++D.map (mapRow (bump (c+w.length+1)))) := by
  rw [M,copy,Option.map_some,replay_complete_suffix_agrees _ _ stable]
  rw [finish_copied_ribbon Q A D w q p c evenA evenD begin lt lt' pr qr bound]

end LogicUnity.CrossRepo.WideCompletionRibbon

#print axioms LogicUnity.CrossRepo.WideCompletionRibbon.ribbon_copy
#print axioms LogicUnity.CrossRepo.WideCompletionRibbon.comp_odd_ribbon
