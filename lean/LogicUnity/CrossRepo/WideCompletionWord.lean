import LogicUnity.CrossRepo.CopyLinkWords

/-!
# First phase of the wider literal three-row candidate

This step reads all previous copies and makes two nonempty completions.
The result below computes every row, not only the size or final tag.
-/
namespace LogicUnity.CrossRepo.WideCompletionWord

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification

def root3 : Pat := base ++ [nodeRow 0 3]
def header : Pat := root3 ++ [nodeRow 0 4]

def wideRequest (j : ℕ) : Row × ℕ := ([2,3,j,j+1],1)

def liftFirst (j x : ℕ) : ℕ := if x<2 then x else if x=2 then 3 else j+x-3

def bump (i x : ℕ) : ℕ := if i<x then x+1 else x

def copiedRoot (j : ℕ) : Row × ℕ := ([0,1,3,j,j+1],2)

def promoted (j : ℕ) : Pat :=
  [([0,1,2,3,j,j+1],3),([0,1,2,3,j,j+1,j+2],3)]

def liftAfter (j : ℕ) : ℕ → ℕ := bump j ∘ bump (j+1) ∘ liftFirst j

private theorem lift_entry {j x : ℕ} (_hj : 5 ≤ j) (hx : x≤j) :
    apEntry [2,3,j,j+1] 1 x = some (liftFirst j x) := by
  unfold apEntry liftFirst
  change (if j<x then none else if x<2 then some x else if x<3 then
    (if x∈([2,3,j,j+1] : Row) then some ([2,3,j,j+1].getD
      (([2,3,j,j+1] : Row).idxOf x+1) 0) else none)
    else some (j+x-3)) = _
  rw [if_neg (not_lt.mpr hx)]
  by_cases lo : x<2
  · simp [lo]
  · by_cases e : x=2
    · subst x
      simp
    · simp [lo,e,show ¬x<3 by omega]

theorem lift_ap {j : ℕ} (hj : 5≤j) (s : Row) (bd : ∀ x∈s,x≤j) :
    ap s [2,3,j,j+1] 1 = some (s.map (liftFirst j)) := by
  unfold ap
  change (if False then none else optMap (apEntry [2,3,j,j+1] 1) s) = _
  rw [if_false]
  exact optMap_eq_map fun x hx => lift_entry hj (bd x hx)

private theorem lift_root (j i : ℕ) (hi : 3 ≤ i) :
    mapRow (liftFirst j) (nodeRow 0 i) = copiedRoot (j+i-3) := by
  simp [nodeRow,mapRow,liftFirst,copiedRoot,show ¬i<2 by omega,
    show i≠2 by omega,show ¬i+1<2 by omega,show i+1≠2 by omega]
  omega

theorem wide_copy (D : Pat)
    (bd : ∀ r ∈ D, ∀ x ∈ r.1, x≤(header++D).length+1) :
    let Q := header++D
    let j := Q.length+1
    copied (Q++[wideRequest j]) =
      some (Q++[copiedRoot j,copiedRoot (j+1)]++D.map (mapRow (liftFirst j))) := by
  let Q := header++D
  let j := Q.length+1
  let src := [nodeRow 0 3,nodeRow 0 4]++D
  have qsrc : Q = base++src := by simp [Q,header,root3,src,List.append_assoc]
  have hj : 5≤j := by simp [j,Q,header,root3,base]
  have hlen : src.length=j-3 := by simp [src,j,Q,header,root3,base]
  have map : optMap (fun r : Row × ℕ =>
      (ap r.1 [2,3,j,j+1] 1).map (fun s => (s,r.2))) src =
      some (src.map (mapRow (liftFirst j))) := by
    apply optMap_eq_map
    intro r hr
    have B : ∀ x∈r.1,x≤j := by
      intro x hx
      simp only [src,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with (rfl|rfl)|mem
      · simp [nodeRow] at hx; omega
      · simp [nodeRow] at hx; omega
      · exact bd _ mem _ hx
    rw [lift_ap hj _ B]
    rfl
  have c := copied_block (pre:=base) (blk:=src) (mid:=[]) (t:=[2,3,j,j+1]) (l:=1)
    (by simp) rfl (by exact hlen) (by simp [base]; omega) map
  rw [List.append_nil,←qsrc] at c
  change copied (Q++[wideRequest j]) = _
  rw [wideRequest,c]
  simp only [src,List.map_append,List.map_cons,List.map_nil]
  rw [lift_root j 3 (by decide),lift_root j 4 (by decide)]
  rw [show j+3-3=j by omega,show j+4-3=j+1 by omega]
  simp [Q,j,List.append_assoc]

private theorem header_stable : Stable header := by
  have st : Stable base := stable_of_local (by simp [base,suitable])
  have a : Stable root3 := CopyLinkWords.packet_stable List.prefix_rfl st 3 (by decide) []
  exact CopyLinkWords.packet_stable (List.prefix_append _ _) a 4 (by decide) []

private theorem stable_even_suffix {P D : Pat} (s : Stable P)
    (even : ∀ r∈D,suitable r.1=false) : Stable (P++D) := by
  intro t r hr k
  rcases List.mem_append.mp hr with a | b
  · simpa only [List.append_assoc] using s (D++t) r a k
  · exact (Bool.false_ne_true (by simpa only [even r b] using k)).elim

/-- Each first-stage copied root has the same nonempty completion
payload [2], regardless of the rest of the copied word. -/
theorem complete_root {P D : Pat} (h : root3 <+: P) (i : ℕ) (ei : P.length+1=i) :
    fullcomp ((P++[copiedRoot i])++D) i =
      (P++promoted i)++D.map (mapRow (bump i)) := by
  let Q := (P++[copiedRoot i])++D
  have get : Q[i-1]? = some (copiedRoot i) := by
    rw [show i-1=P.length by omega]
    simp [Q,List.append_assoc]
  have rp : root3 <+: Q := h.trans ((List.prefix_append ..).trans (List.prefix_append ..))
  have v3 : fromEnd (Q.getD 2 ([],0)).1 3 = 2 := by
    obtain ⟨E,e⟩ := rp
    rw [←e,List.getD_append _ _ _ _ (by decide : 2<root3.length)]
    rfl
  have v2 : fromEnd (Q.getD 1 ([],0)).1 3 = 1 := by
    obtain ⟨E,e⟩ := rp
    rw [←e,List.getD_append _ _ _ _ (by decide : 1<root3.length)]
    rfl
  have chain : chainXs Q 1 3 3 = [3,2,1] := by
    rw [chainXs,if_pos (by decide : 1<3),v3]
    rw [chainXs,if_pos (by decide : 1<2),v2]
    rfl
  change fullcomp Q i = _
  rw [fullcomp,get]
  change comp Q i ((chainXs Q 1 3 3).drop 1).dropLast = _
  rw [chain]
  change comp Q i [2] = _
  simp only [comp,get,List.insertionSort]
  have take : Q.take (i-1)=P := by
    rw [←ei,Nat.add_sub_cancel]
    simp [Q,List.append_assoc]
  have drop : Q.drop i = D := by
    rw [←ei]
    simpa only [Q,List.length_append,List.length_singleton] using
      (List.drop_left : ((P++[copiedRoot i])++D).drop (P++[copiedRoot i]).length = D)
  rw [take,drop]
  simp [promoted,copiedRoot,List.range',mapRow,bump,List.append_assoc]

private theorem newPositions_two {a b : Row × ℕ} {D : Pat}
    (ha : suitable a.1=true) (hb : suitable b.1=true)
    (hD : ∀ r∈D,suitable r.1=false) :
    newPositions ([a,b]++D) = [1,0] := by
  unfold newPositions
  rw [List.length_append,List.range_add,List.reverse_append,List.filter_append,
    ←List.map_reverse,List.filter_map]
  have aux : ((List.range D.length).reverse.filter
      ((fun k => suitable (([a,b]++D).getD k ([],0)).1) ∘
        (fun x => [a,b].length+x))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have lt : k<D.length := List.mem_range.mp (List.mem_reverse.mp hk)
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ lt]
    rw [hD _ (List.getElem_mem lt)]
    decide
  rw [aux]
  simp [ha,hb,List.range_succ]

private theorem promoted_map_bump {j i : ℕ} (lo : 3 ≤ i) (hi : i < j) :
    (promoted j).map (mapRow (bump i)) = promoted (j+1) := by
  have hsmall : ∀ x ≤ 3, bump i x=x := by
    intro x hx
    unfold bump
    exact if_neg (by omega)
  simp only [promoted,List.map_cons,List.map_nil,mapRow,
    hsmall 0 (by decide),hsmall 1 (by decide),hsmall 2 (by decide),hsmall 3 (by decide)]
  simp [bump,hi,show i<j+1 by omega,show i<j+2 by omega,Nat.add_assoc]

/-- Exact first M normalization on the unbounded three-row family.
Every copied row is computed, including the two genuinely
nonempty completions. No rank hypothesis is used. -/
theorem first_M (D : Pat)
    (bd : ∀ r ∈ D, ∀ x ∈ r.1, x≤(header++D).length+1)
    (even : ∀ r∈D, suitable r.1=false) :
    let Q := header++D
    let j := Q.length+1
    M (Q++[wideRequest j]) =
      some (Q++promoted j++promoted (j+2)++D.map (mapRow (liftAfter j))) := by
  let Q := header++D
  let j := Q.length+1
  let T := D.map (mapRow (liftFirst j))
  let B := [copiedRoot j,copiedRoot (j+1)]++T
  have hQ : Stable Q := stable_even_suffix header_stable even
  have newEven : ∀ r∈T,suitable r.1=false := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simpa [mapRow,suitable] using even s hs
  have shape : newPositions B = [1,0] := newPositions_two (by simp [suitable,copiedRoot]) (by simp [suitable,copiedRoot]) newEven
  have rp : root3 <+: Q := (List.prefix_append ..).trans (List.prefix_append ..)
  have hi : 3≤j := by simp [j,Q,header,root3,base]
  have first : fullcomp (Q++B) (Q.length+1+1) =
      ((Q++[copiedRoot j])++promoted (j+1)) ++ T.map (mapRow (bump (j+1))) := by
    change fullcomp (Q++([copiedRoot j]++([copiedRoot (j+1)]++T))) (j+1) = _
    simpa only [List.append_assoc] using complete_root (P:=Q++[copiedRoot j]) (D:=T) (rp.trans (List.prefix_append ..)) (j+1)
      (by simp [j])
  have second : fullcomp (((Q++[copiedRoot j])++promoted (j+1)) ++
        T.map (mapRow (bump (j+1)))) j =
      (Q++promoted j) ++
        ((promoted (j+1)) ++ T.map (mapRow (bump (j+1)))).map (mapRow (bump j)) := by
    rw [List.append_assoc (Q++[copiedRoot j])]
    exact complete_root rp j rfl
  have maps : (T.map (mapRow (bump (j+1)))).map (mapRow (bump j)) =
      D.map (mapRow (liftAfter j)) := by
    simp only [T,List.map_map]
    apply congrArg (fun f => List.map f D)
    funext r
    simp [mapRow,List.map_map,liftAfter]
  change M (Q++[wideRequest j]) =
    some (Q++promoted j++promoted (j+2)++D.map (mapRow (liftAfter j)))
  have qcopy : copied (Q++[wideRequest j])=some (Q++B) := by
    change copied (Q++[wideRequest j])=some (Q++([copiedRoot j,copiedRoot (j+1)]++T))
    rw [←List.append_assoc Q]
    exact wide_copy D bd
  rw [M,qcopy,Option.map_some,replay_complete_suffix_agrees Q B hQ,
    replayCompleteSuffix,shape,List.foldl_cons,List.foldl_cons,List.foldl_nil,first]
  change some (fullcomp _ j)=_
  rw [second,List.map_append,promoted_map_bump hi (by omega),maps]
  simp only [List.append_assoc]

/-- The three-row candidate found by the wide seam census. -/
def word : Pat := [nodeRow 4 5,([2,3,4,5,6,7],2),wideRequest 7]

theorem word_bound : ∀ r∈word, ∀ x∈r.1, x≤5+word.length := by
  intro r hr
  simp only [word,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp [word,nodeRow,wideRequest]

def layout : Layout := suffixLayout 5 word (by decide) word_bound

def repeatWord (k : ℕ) : Pat := layout.blocks 5 k

def seed : Pat := (header++word)++[nodeRow 5 8]

def body (k : ℕ) : Pat :=
  repeatWord k ++ [nodeRow 4 (5+3*k),([2,3,4,5+3*k,6+3*k,7+3*k],2)]

theorem repeatWord_length (k : ℕ) : (repeatWord k).length=3*k :=
  layout.blocks_len le_rfl k

theorem repeatWord_succ (k : ℕ) :
    repeatWord (k+1)=body k ++ [wideRequest (7+3*k)] := by
  rw [repeatWord,Layout.blocks]
  have stage : layout.atRow (5+layout.width*k) =
      [nodeRow 4 (5+3*k),([2,3,4,5+3*k,6+3*k,7+3*k],2),wideRequest (7+3*k)] := by
    simp [layout,suffixLayout,word,mapRow,nodeRow,wideRequest,sh]
    omega
  rw [stage]
  simp [repeatWord,body,List.append_assoc]

private theorem repeatWord_even (k : ℕ) :
    ∀ r∈repeatWord k, suitable r.1=false := by
  induction k with
  | zero => simp [repeatWord,Layout.blocks]
  | succ k ih =>
    rw [repeatWord_succ]
    intro r hr
    simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (old|rfl|rfl)|rfl
    · exact ih _ old
    all_goals simp [nodeRow,wideRequest,suitable]

private theorem repeatWord_bound (k : ℕ) :
    ∀ r∈repeatWord k, ∀ x∈r.1, x≤5+3*k := by
  induction k with
  | zero => simp [repeatWord,Layout.blocks]
  | succ k ih =>
    rw [repeatWord_succ]
    intro r hr x hx
    simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (old|rfl|rfl)|rfl
    · exact (ih _ old _ hx).trans (by omega)
    all_goals (simp [nodeRow,wideRequest] at hx; omega)

theorem candidate_E (m : ℕ) : E seed m = some (header++repeatWord (2^m)) :=
  E_suffix (h:=5) (by decide) (by decide) (by decide) word_bound 8 m

theorem candidate_is_limit : case seed = .limit := by decide

def phaseOne (k : ℕ) : Pat :=
  (header++body k)++promoted (7+3*k)++promoted (9+3*k)++
    (body k).map (mapRow (liftAfter (7+3*k)))

theorem candidate_first_step (k : ℕ) :
    M (header++repeatWord (k+1)) =
      some (phaseOne k) := by
  have j : (header++body k).length+1=7+3*k := by
    simp [header,root3,base,body,repeatWord_length]
    omega
  have even : ∀ r∈body k, suitable r.1=false := by
    intro r hr
    simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with old|rfl|rfl
    · exact repeatWord_even k _ old
    all_goals simp [nodeRow,suitable]
  have bd : ∀ r∈body k, ∀ x∈r.1, x≤(header++body k).length+1 := by
    rw [j]
    intro r hr x hx
    simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with old|rfl|rfl
    · exact (repeatWord_bound k _ old _ hx).trans (by omega)
    all_goals (simp [nodeRow] at hx; omega)
  rw [repeatWord_succ,←List.append_assoc]
  have H := first_M (body k) bd even
  dsimp only at H
  rw [j,show 7+3*k+2=9+3*k by omega] at H
  exact H

theorem phaseOne_length (k : ℕ) : (phaseOne k).length=12+6*k := by
  simp [phaseOne,body,repeatWord_length,promoted,header,root3,base]
  omega

theorem first_branch_case (k : ℕ) : case (header++repeatWord (k+1)) = .M := by
  have ne : copied (header++repeatWord (k+1)) ≠ none := by
    intro h
    have H := candidate_first_step k
    rw [M,h] at H
    cases H
  have len : (header++body k++[wideRequest (7+3*k)]).length ≠ 2 := by
    simp [header,root3,base,body,repeatWord_length]
  unfold case
  rw [if_neg (by simpa only [repeatWord_succ,←List.append_assoc] using len),if_neg ne]
  rw [repeatWord_succ,←List.append_assoc]
  rw [kind,if_neg len,List.getLast?_append,List.getLast?_singleton]
  rfl

end LogicUnity.CrossRepo.WideCompletionWord

#print axioms LogicUnity.CrossRepo.WideCompletionWord.wide_copy
#print axioms LogicUnity.CrossRepo.WideCompletionWord.complete_root
#print axioms LogicUnity.CrossRepo.WideCompletionWord.first_M

#print axioms LogicUnity.CrossRepo.WideCompletionWord.candidate_first_step
