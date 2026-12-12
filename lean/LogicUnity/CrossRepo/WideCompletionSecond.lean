import LogicUnity.CrossRepo.WideCompletionWord
import LogicUnity.Lanes.AstraA6.OwnerWindowRank

/-!
# Relocated second seam of the three-row candidate

These identities isolate the single nonempty completion made when
the second request scans through the promoted root. The beginning
of the copied block contains one ordinary child and one odd row.
-/
namespace LogicUnity.CrossRepo.WideCompletionSecond

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord

def secondRequest (j : ℕ) : Row × ℕ := ([3,j,j+2,2*j-3,2*j-2,2*j-1],2)

def liftSecond (j x : ℕ) : ℕ :=
  if x<3 then x else if x=3 then j+2 else if x=j then 2*j-3
  else (2*j-2)+x-(j+2)

theorem liftSecond_entry {j x : ℕ} (hj : 7 ≤ j) (bd : x ≤ 2*j-3)
    (ok : x ≤ 3 ∨ x=j ∨ j+2≤x) :
    apEntry (secondRequest j).1 2 x = some (liftSecond j x) := by
  unfold apEntry liftSecond secondRequest
  change (if 2*j-3 < x then none else if x < 3 then some x
    else if x < j+2 then
      (if x ∈ ([3,j,j+2,2*j-3,2*j-2,2*j-1] : Row) then
        some ([3,j,j+2,2*j-3,2*j-2,2*j-1].getD
          (([3,j,j+2,2*j-3,2*j-2,2*j-1] : Row).idxOf x+2) 0)
      else none)
    else some (2*j-2+x-(j+2))) = _
  rw [if_neg (not_lt.mpr bd)]
  by_cases small : x<3
  · simp [small]
  · rw [if_neg small,if_neg small]
    rcases ok with le|eq|hi
    · have e : x=3 := by omega
      subst x
      simp [show 3<j+2 by omega]
    · subst x
      simp [show j≠3 by omega,show 3≠j by omega]
    · simp [not_lt.mpr hi,show x≠3 by omega,show x≠j by omega]

theorem liftSecond_ap {j : ℕ} (hj : 7 ≤ j) (s : Row)
    (ok : ∀ x∈s, x≤2*j-3 ∧ (x≤3 ∨ x=j ∨ j+2≤x)) :
    ap s (secondRequest j).1 2 = some (s.map (liftSecond j)) := by
  apply ap_of_entries (by simp [secondRequest,fromEnd])
  intro x hx
  exact liftSecond_entry hj (ok x hx).1 (ok x hx).2

private theorem lift_promoted {j : ℕ} (hj : 7 ≤ j) :
    (promoted (j+2)).map (mapRow (liftSecond j)) =
      [nodeRow (j+2) (2*j-2),([0,1,2,j+2,2*j-2,2*j-1,2*j],3)] := by
  have hi (n : ℕ) : liftSecond j (j+2+n)=2*j-2+n := by
    simp [liftSecond,show ¬j+2+n<3 by omega,show j+2+n≠3 by omega,show j+2+n≠j by omega]
    omega
  change [mapRow (liftSecond j) ([0,1,2,3,j+2,j+2+1],3),
    mapRow (liftSecond j) ([0,1,2,3,j+2,j+2+1,j+2+2],3)] = _
  rw [show j+2=j+2+0 by omega]
  simp only [mapRow,List.map_cons,List.map_nil]
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  rw [Nat.add_zero] at h0
  simp only [Nat.add_zero,h0,h1,h2]
  simp [nodeRow,liftSecond]
  omega

private theorem second_interval {j x : ℕ} (hj : 7 ≤ j) (hx : x≤j-2) :
    liftAfter j x≤2*j-3 ∧
      (liftAfter j x≤3 ∨ liftAfter j x=j ∨ j+2≤liftAfter j x) := by
  simp only [liftAfter,Function.comp_apply,liftFirst,bump]
  split_ifs <;> omega

private theorem second_block_copied
    {P D mid : Pat} {j : ℕ} (hj : 7 ≤ j) (p : P.length+1=j+2)
    (d : D.length=j-7)
    (bd : ∀ r∈D, ∀ x∈r.1, x≤j-2) :
    let B := promoted (j+2) ++ D.map (mapRow (liftAfter j))
    copied (P++B++mid++[secondRequest j]) =
      some (P++B++mid++B.map (mapRow (liftSecond j))) := by
  let B := promoted (j+2) ++ D.map (mapRow (liftAfter j))
  have map : optMap (fun r : Row × ℕ =>
      (ap r.1 (secondRequest j).1 2).map (fun s => (s,r.2))) B =
      some (B.map (mapRow (liftSecond j))) := by
    apply optMap_eq_map
    intro r hr
    have ok : ∀ x∈r.1,x≤2*j-3 ∧ (x≤3 ∨ x=j ∨ j+2≤x) := by
      intro x hx
      rcases List.mem_append.mp hr with a|b
      · simp only [promoted,List.mem_cons,List.not_mem_nil,or_false] at a
        rcases a with rfl|rfl <;> (simp at hx; omega)
      · obtain ⟨r0,h0,rfl⟩ := List.mem_map.mp b
        obtain ⟨x0,hx0,rfl⟩ := List.mem_map.mp hx
        exact second_interval hj (bd _ h0 _ hx0)
    rw [liftSecond_ap hj _ ok]
    rfl
  change copied (P++B++mid++[secondRequest j]) =
      some (P++B++mid++B.map (mapRow (liftSecond j)))
  exact copied_block (pre:=P) (blk:=B) (mid:=mid)
    (by simp) p
    (by simp [B,promoted,fromEnd,d]; omega)
    (by omega) map

def copiedOdd (j : ℕ) : Row × ℕ :=
  ([0,1,2,j+2,2*j-2,2*j-1,2*j],3)

def enlarged (j : ℕ) : Pat :=
  [([0,1,2,3,j+2,2*j-2,2*j-1,2*j],4),
   ([0,1,2,3,j+2,2*j-2,2*j-1,2*j,2*j+1],4)]

private theorem complete_odd {P D : Pat} {j : ℕ} (hj : 7 ≤ j)
    (ip : P.length+1=2*j-1)
    (h3 : root3<+:P)
    (pred : completionPredecessor P (j+2)=3) :
    fullcomp (P++[copiedOdd j]++D) (2*j-1) =
      P++enlarged j++D.map (mapRow (bump (2*j-1))) := by
  let i := 2*j-1
  let C := P++[copiedOdd j]++D
  have get : C[i-1]?=some (copiedOdd j) := by
    rw [show i-1=P.length by omega]
    simp [C,List.append_assoc]
  have cp : completionPredecessor C (j+2)=3 := by
    unfold completionPredecessor at *
    dsimp only [C]
    rw [List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
    exact pred
  have r3 : completionPredecessor C 3=2 := by
    obtain ⟨S,eq⟩ := h3.trans ((List.prefix_append ..).trans (List.prefix_append ..) : P<+:C)
    unfold completionPredecessor
    rw [←eq,List.getD_append _ _ _ _ (by decide : 3-1<root3.length)]
    rfl
  have chain : chainXs C 2 (j+2) (j+2)=[j+2,3,2] := by
    rw [show j+2=(j+1)+1 by omega,chainXs_follow_gap C (by omega) (by simpa using cp)]
    rw [chainXs_follow_gap C (by decide : 2<3) r3]
    rw [chainXs_stop _ (by decide : ¬2<2)]
  change fullcomp C i=_
  rw [fullcomp,get]
  change comp C i ((chainXs C 2 (j+2) (j+2)).drop 1).dropLast=_
  rw [chain]
  change comp C i [3]=_
  simp only [comp,get,List.insertionSort]
  have take : C.take (i-1)=P := by
    rw [show i-1=P.length by omega]
    simp [C,List.append_assoc]
  have drop : C.drop i = D := by
    change C.drop (2*j-1)=D
    rw [←ip]
    simpa only [C,List.length_append,List.length_singleton] using
      (List.drop_left : ((P++[copiedOdd j])++D).drop (P++[copiedOdd j]).length=D)
  rw [take,drop]
  simp [copiedOdd,enlarged,List.range',mapRow,bump,i,List.append_assoc]
  omega

private theorem second_positions {a b : Row × ℕ} {D : Pat}
    (ha : suitable a.1=false) (hb : suitable b.1=true)
    (hD : ∀ r∈D,suitable r.1=false) :
    newPositions ([a,b]++D) = [1] := by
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
      Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ lt,hD _ (List.getElem_mem lt)]
    decide
  rw [aux]
  simp [ha,hb,List.range_succ]

private theorem pred_prefix {P Q : Pat} (h : P<+:Q) {x : ℕ}
    (lt : x-1<P.length) :
    completionPredecessor Q x=completionPredecessor P x := by
  obtain ⟨T,e⟩ := h
  rw [←e,completionPredecessor,List.getD_append _ _ _ _ lt]
  rfl

private theorem stable_promoted {P : Pat} (stable : Stable P) (pre : root3<+:P)
    (i : ℕ) : Stable (P++promoted i) := by
  intro t r hr ok
  rcases List.mem_append.mp hr with old|new
  · simpa only [List.append_assoc] using stable (promoted i++t) _ old ok
  simp only [promoted,List.mem_cons,List.not_mem_nil,or_false] at new
  rcases new with rfl|rfl
  · simp [suitable] at ok
  · have h := pred_prefix (pre.trans
      ((List.prefix_append ..).trans (List.prefix_append ..)) :
      root3<+:P++promoted i++t) (by decide : 3-1<root3.length)
    change completionPredecessor (P++promoted i++t) 3=2 at h
    change ((chainXs (P++promoted i++t) 2 3 3).drop 1).dropLast=[]
    rw [show (3:ℕ)=2+1 by decide, chainXs_follow_gap _ (by decide : 2<2+1) h,
      chainXs_stop _ (by decide : ¬2<2)]
    rfl

private theorem liftAfter_last {j l : ℕ} (hj : 7 ≤ j)
    (h₁ : l=j-2) (h₂ : 5≤l) :
    mapRow (liftAfter j) ([2,3,4,l,l+1,l+2],2)=secondRequest j := by
  have narrow (x : ℕ) (hx : 5≤x) : liftAfter j x=j+x-1 := by
    simp only [liftAfter,Function.comp_apply,liftFirst,bump]
    split_ifs <;> omega
  simp only [mapRow,List.map_cons,List.map_nil,narrow _ h₂,
    narrow _ (by omega : 5≤l+1),narrow _ (by omega : 5≤l+2)]
  simp only [liftAfter,Function.comp_apply,liftFirst,bump,secondRequest,if_false,if_true,
    Nat.reduceLT,Nat.reduceEqDiff,show ¬j<3 by omega,show ¬j+1<3 by omega,
    show ¬j+1<j+3-3 by omega,show ¬j<j+3-3 by omega,
    show ¬j+1<j+4-3 by omega,show j<j+4-3 by omega]
  rw [show j+3-3=j by omega,show j+4-3+1=j+2 by omega,
    show j+l-1=2*j-3 by omega,show j+(l+1)-1=2*j-2 by omega,
    show j+(l+2)-1=2*j-1 by omega]

def oldPrefix (k : ℕ) : Pat :=
  header++body k++promoted (7+3*k)

def readBlock (k : ℕ) : Pat :=
  promoted (9+3*k) ++ (repeatWord k).map (mapRow (liftAfter (7+3*k)))

def middle (k : ℕ) : Pat :=
  [mapRow (liftAfter (7+3*k)) (nodeRow 4 (5+3*k))]

def cut (k : ℕ) : Pat := oldPrefix k ++ readBlock k ++ middle k

theorem phaseOne_split (k : ℕ) :
    phaseOne k=cut k++[secondRequest (7+3*k)] := by
  simp only [phaseOne,cut,oldPrefix,readBlock,middle,show 9+3*k=7+3*k+2 by omega]
  rw [show (body k).map (mapRow (liftAfter (7+3*k))) =
      (repeatWord k).map (mapRow (liftAfter (7+3*k))) ++
        [nodeRow 4 (5+3*k),([2,3,4,5+3*k,6+3*k,7+3*k],2)].map
          (mapRow (liftAfter (7+3*k))) by rw [body,List.map_append]]
  have endRow := liftAfter_last (j:=7+3*k) (l:=5+3*k) (by omega) (by omega) (by omega)
  rw [show (5+3*k)+1=6+3*k by omega,show (5+3*k)+2=7+3*k by omega] at endRow
  rw [List.map_cons,List.map_cons,List.map_nil,endRow]
  simp only [List.append_assoc]
  rfl

theorem cut_length (k : ℕ) : (cut k).length=2*(7+3*k)-3 := by
  simp [cut,oldPrefix,readBlock,middle,promoted,body,repeatWord_length,header,base,root3]
  omega

private theorem repeated_even_map {D : Pat} (f : ℕ → ℕ)
    (even : ∀ r∈D,suitable r.1=false) :
    ∀ r∈D.map (mapRow f),suitable r.1=false := by
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  simpa [mapRow,suitable] using even _ hs

theorem oldPrefix_stable (k : ℕ) : Stable (oldPrefix k) := by
  have h₀ : root3<+:header++body k := (List.prefix_append ..).trans (List.prefix_append ..)
  have s₀ : Stable (header++body k) := by
    apply stable_even_suffix header_stable
    intro r hr
    simp only [body,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with h|rfl|rfl
    · exact repeatWord_even k _ h
    · simp [nodeRow,suitable]
    · simp [suitable]
  exact stable_promoted s₀ h₀ (7+3*k)

private theorem cut_stable (k : ℕ) : Stable (cut k) := by
  have h₀ : root3<+:header++body k := (List.prefix_append ..).trans (List.prefix_append ..)
  have h₁ : root3<+:oldPrefix k := h₀.trans (List.prefix_append ..)
  have s₂ := stable_promoted (oldPrefix_stable k) h₁ (9+3*k)
  unfold cut readBlock
  rw [←List.append_assoc]
  apply stable_even_suffix
  · exact stable_even_suffix s₂ (repeated_even_map _ (repeatWord_even k))
  · intro r hr
    simp only [middle,List.mem_singleton] at hr
    rw [hr]
    simp [nodeRow,mapRow,suitable]

theorem second_copied (k : ℕ) :
    copied (phaseOne k)=some (cut k++(readBlock k).map (mapRow (liftSecond (7+3*k)))) := by
  rw [phaseOne_split]
  have hk : (oldPrefix k).length+1=7+3*k+2 := by
    simp [oldPrefix,header,base,root3,body,repeatWord_length,promoted]
    omega
  have h := second_block_copied (P:=oldPrefix k) (D:=repeatWord k) (mid:=middle k)
    (by omega : 7≤7+3*k) hk (by rw [repeatWord_length]; omega)
    (fun r hr x hx => (repeatWord_bound k r hr x hx).trans (by omega))
  simpa only [cut,readBlock,show 7+3*k+2=9+3*k by omega] using h

def stageTwoTail (k : ℕ) : Pat :=
  ((repeatWord k).map (mapRow (liftAfter (7+3*k)))).map (mapRow (liftSecond (7+3*k)))

def phaseTwo (k : ℕ) : Pat :=
  cut k ++ [nodeRow (9+3*k) (2*(7+3*k)-2)] ++ enlarged (7+3*k) ++
    (stageTwoTail k).map (mapRow (bump (2*(7+3*k)-1)))

/-- For every number of old words, the second move has exactly
one nonempty completion, at the second newly copied row. -/
theorem candidate_second_step (k : ℕ) : M (phaseOne k) = some (phaseTwo k) := by
  let j := 7+3*k
  let Q := cut k
  let a := nodeRow (j+2) (2*j-2)
  let B := [a,copiedOdd j]++stageTwoTail k
  have hj : 7≤j := by omega
  have jlen : Q.length=2*j-3 := cut_length k
  have q3 : root3<+:Q := by
    have h₀ : root3<+:header := List.prefix_append _ _
    have h₁ : root3<+:header++body k := h₀.trans (List.prefix_append ..)
    have h₂ : root3<+:oldPrefix k := h₁.trans (List.prefix_append ..)
    exact (h₂.trans (List.prefix_append ..)).trans (List.prefix_append ..)
  have step : completionPredecessor (Q++[a]) (j+2)=3 := by
    have H : (oldPrefix k++promoted (j+2)) <+: (Q++[a]) := by
      dsimp only [Q,cut,readBlock]
      rw [show 9+3*k=j+2 by omega,←List.append_assoc (oldPrefix k)]
      exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans
        (List.prefix_append ..)
    have pos : (oldPrefix k).length=j+1 := by
      simp [oldPrefix,header,root3,base,promoted,body,repeatWord_length,j]
      omega
    rw [pred_prefix H (by simp [promoted,pos])]
    unfold completionPredecessor
    rw [List.getD_append_right _ _ _ _ (by omega),show j+2-1-(oldPrefix k).length=0 by omega]
    rfl
  have copy : copied (phaseOne k)=some (Q++B) := by
    rw [second_copied]
    change some (Q++(readBlock k).map (mapRow (liftSecond j))) = _
    unfold readBlock
    rw [List.map_append,show 9+3*k=j+2 by omega,lift_promoted hj]
    rfl
  have newP : newPositions B=[1] := by
    apply second_positions
    · simp [a,suitable,nodeRow]
    · simp [copiedOdd,suitable]
    · exact repeated_even_map _ (repeated_even_map _ (repeatWord_even k))
  rw [M,copy,Option.map_some,replay_complete_suffix_agrees Q B (cut_stable k),
    replayCompleteSuffix,newP,List.foldl_cons,List.foldl_nil]
  have aIdx : Q.length+1+1=2*j-1 := by omega
  rw [aIdx]
  have out := complete_odd (P:=Q++[a]) (D:=stageTwoTail k) hj
    (by simp; omega) (q3.trans (List.prefix_append ..)) step
  change some (fullcomp (Q++([a]++([copiedOdd j]++stageTwoTail k))) (2*j-1))=_
  rw [←List.append_assoc Q,←List.append_assoc (Q++[a]),out]
  change some (Q++[a]++enlarged j++_)=some (Q++[nodeRow (9+3*k) (2*j-2)]++enlarged j++_)
  rw [show 9+3*k=j+2 by omega]

theorem phaseTwo_length (k : ℕ) : (phaseTwo k).length=14+9*k := by
  simp [phaseTwo,stageTwoTail,cut_length,enlarged,repeatWord_length]
  omega

theorem phaseOne_case (k : ℕ) : case (phaseOne k)=.M := by
  have len : (phaseOne k).length≠2 := by rw [phaseOne_length]; omega
  have cp : copied (phaseOne k)≠none := by rw [second_copied]; exact Option.some_ne_none _
  rw [case,if_neg len,if_neg cp,kind,if_neg len,phaseOne_split,
    List.getLast?_append,List.getLast?_singleton]
  rfl

theorem first_two_moves (k : ℕ) :
    moves 2 (header++repeatWord (k+1)) = some (phaseTwo k) := by
  rw [show (2:ℕ)=1+1 by decide,moves,if_pos (first_branch_case k),candidate_first_step]
  rw [Option.bind_some,show (1:ℕ)=0+1 by decide,moves,if_pos (phaseOne_case k),
    candidate_second_step,Option.bind_some,moves]

def childIndex (m : ℕ) : ℕ := 2^(m+1)-1

theorem E_after_index (m : ℕ) :
    E seed (m+1) = some (header++repeatWord (childIndex m+1)) := by
  rw [candidate_E,childIndex,Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))]

/-- Once the remaining branch ranks exist, no extra ordinal contribution
comes from either of the first two nonempty completion moves. -/
theorem candidate_rank_iff_after_two {α : Ordinal.{0}} :
    HasRankRaw seed α ↔
      ∃ f : ℕ → Ordinal.{0}, (∀ m, HasRankRaw (phaseTwo (childIndex m)) (f m)) ∧ α=⨆ m, f m := by
  constructor
  · intro h
    cases h with
    | zero h | del h _ | succ h _ | trans h _ _ => rw [candidate_is_limit] at h; cases h
    | lim f q _ eq ranks =>
      refine ⟨f,fun m=>?_,rfl⟩
      have eq' := Option.some.inj ((eq m).symm.trans (E_after_index m))
      exact (moves_rank_iff (first_two_moves (childIndex m))).mp (eq' ▸ ranks m)
  · rintro ⟨f,hr,rfl⟩
    exact .lim f _ candidate_is_limit E_after_index
      (fun m=>(moves_rank_iff (first_two_moves (childIndex m))).mpr (hr m))

end LogicUnity.CrossRepo.WideCompletionSecond

#print axioms LogicUnity.CrossRepo.WideCompletionSecond.liftSecond_entry
#print axioms LogicUnity.CrossRepo.WideCompletionSecond.second_block_copied

#print axioms LogicUnity.CrossRepo.WideCompletionSecond.candidate_second_step
