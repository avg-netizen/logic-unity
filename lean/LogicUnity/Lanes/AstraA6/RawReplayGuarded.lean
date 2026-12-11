import LogicUnity.Lanes.AstraA6.RawReplayArray

/-! Incremental certified replay: the stable old segment is preserved,
and every newly retained row is checked against its own earlier
addresses. An unsupported step is rejected, not presumed safe. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

def replayLocalAtArray (P : RawArray) (i : ℕ) : Bool :=
  let r := P.getD i ([],0)
  let hi := r.1.getD r.2 0
  let lo := r.1.getD (r.2-1) 0
  !suitable r.1 || decide (hi≤lo ∨ (hi ≤ i+1 ∧ fromEnd (P.getD (hi-1) ([],0)).1 3≤lo))

theorem replayLocalAt_array_agrees (P : RawArray) (i : ℕ) :
    replayLocalAtArray P i=replayLocalAt P.toList i := by
  simp only [replayLocalAtArray,replayLocalAt,getD_array_agrees]

theorem replay_local_prefix {P Q : Pat} (pref : P<+:Q) (i : ℕ) (hi : i < P.length) :
    replayLocalAt Q i=replayLocalAt P i := by
  obtain ⟨Z,rfl⟩ := pref
  have row : (P++Z).getD i ([],0)=P.getD i ([],0) := by
    rw [List.getD_append _ _ _ _ hi]
  let v := (P.getD i ([],0)).1.getD (P.getD i ([],0)).2 0
  unfold replayLocalAt
  simp only [row]
  by_cases hb : v ≤ i+1
  · have j : v-1<P.length := by omega
    simp only [v] at hb j
    rw [List.getD_append _ _ _ _ j]
  · simp only [v] at hb
    simp only [hb,false_and,or_false]

def ReplayChecked (P : RawArray) : Prop :=
  ∀ i<P.size,replayLocalAtArray P i=true

theorem ReplayChecked.stable {P : RawArray} (ok : ReplayChecked P) : Stable P.toList := by
  apply replay_local_checks_stable
  intro i hi
  rw [←replayLocalAt_array_agrees]
  exact ok i (by simpa using hi)

def replayCheckNew (P : RawArray) (old : ℕ) : Bool :=
  (List.range' old (P.size-old)).all (replayLocalAtArray P)

theorem replay_all_initial_checks (P : RawArray) (ok : replayCheckNew P 0=true) :
    ReplayChecked P := by
  intro i ip
  exact List.all_eq_true.mp ok i (List.mem_range'.mpr ⟨i,by simpa using ip,by simp⟩)

theorem replay_extend_checks {P Q : RawArray} (before : ReplayChecked P)
    (preserve : P.toList<+:Q.toList) (after : replayCheckNew Q P.size=true) : ReplayChecked Q := by
  intro i iq
  by_cases ip : i < P.size
  · rw [replayLocalAt_array_agrees,replay_local_prefix preserve i (by simpa using ip),
      ←replayLocalAt_array_agrees]
    exact before i ip
  · exact List.all_eq_true.mp after i (List.mem_range'.mpr
      ⟨i-P.size,by omega,by simp; omega⟩)

private def terminalKind (t : Row × ℕ) : Case :=
  if t.1.take 3=[0,1,2] ∧ t.1.length=6 ∧ t.2=3 then .limit
  else if t.1.take 3=[0,1,2] ∧ t.1.length=5 then .successor else .M

theorem replay_kind_terminal (P : RawArray) (t : Row × ℕ) (h : P.size+1≠2) :
    Raw.kind (P.toList++[t])=terminalKind t := by
  rcases t with ⟨t,l⟩
  have h1 : P.toList.length≠1 := by
    intro e
    have q : P.size=1 := Array.length_toList ▸ e
    omega
  simpa only [terminalKind] using kind_concat (q:=P.toList) (s:=t) (l:=l) h1

def replayClassArray (P : RawArray) (t : Row × ℕ) : Case :=
  if P.size+1=2 then .zero else
  if (copiedArraySuffix P t).isNone then .del else terminalKind t

theorem replay_class_array_agrees (P : RawArray) (t : Row × ℕ) :
    replayClassArray P t=Raw.case (P.toList++[t]) := by
  unfold replayClassArray Raw.case
  simp only [List.length_append,List.length_singleton,Array.length_toList]
  split
  · rfl
  · rename_i h
    rw [replay_kind_terminal P t h,replay_copied_suffix_agrees,←copied_array_suffix_agrees]
    cases E : copiedArraySuffix P t <;> rfl

private def replayGuardedSpec (P : RawArray) (t : Row × ℕ) : Option (RawArray × (Row × ℕ)) :=
  if replayClassArray P t≠.M then none else
  (replayStableMoveArray P t).bind fun S=>
    if P.size<S.size then
      let Q := S.pop
      if replayCheckNew Q P.size then (S[S.size-1]?).map (fun last=>(Q,last)) else none
    else none

/-- The executable version shares the copied suffix between the case
test and the completion and releases the old array before updating. -/
def replayGuardedAdvance (P : RawArray) (t : Row × ℕ) : Option (RawArray × (Row × ℕ)) :=
  let old := P.size
  if old+1=2 then none else
  match copiedArraySuffix P t with
  | none=>none
  | some B=>
    if terminalKind t≠.M then none else
    let S := completeSuffixArray P B
    if old<S.size then
      let last := S[S.size-1]?
      let Q := S.pop
      if replayCheckNew Q old then last.map (fun row=>(Q,row)) else none
    else none

private theorem replay_advance_agrees_spec (P : RawArray) (t : Row × ℕ) :
    replayGuardedAdvance P t=replayGuardedSpec P t := by
  unfold replayGuardedAdvance replayGuardedSpec replayClassArray replayStableMoveArray
  simp only
  split
  · rfl
  · rename_i h
    rcases C : copiedArraySuffix P t with _|B
    · simp [h,C]
    · simp only [h,if_false,C,Option.isNone_some,Bool.false_eq_true,Option.map_some,Option.bind_some]

private theorem pop_split {S : RawArray} {t : Row × ℕ}
    (nz : 0<S.size) (last : S[S.size-1]?=some t) :
    S.toList=S.pop.toList++[t] := by
  have L : S.toList.length-1<S.toList.length := by simpa using (show S.size-1<S.size by omega)
  have G : S.toList[S.toList.length-1]?=some t := by simpa using last
  have E := List.drop_eq_getElem_cons L
  rw [List.getElem?_eq_getElem L] at G
  rw [Option.some.inj G] at E
  rw [Array.toList_pop,List.dropLast_eq_take]
  have cut := List.take_append_drop (S.toList.length-1) S.toList
  rw [E] at cut
  have empty : S.toList.drop (S.toList.length-1+1)=[] := by
    rw [show S.toList.length-1+1=S.toList.length by omega]; simp
  rw [empty] at cut
  exact cut.symm

theorem replay_guarded_advance_sound {P Q : RawArray} {t s : Row × ℕ}
    (ok : ReplayChecked P) (h : replayGuardedAdvance P t=some (Q,s)) :
    ReplayChecked Q ∧ Raw.case (P.toList++[t])=.M ∧ M (P.toList++[t])=some (Q.toList++[s]) := by
  rw [replay_advance_agrees_spec] at h
  unfold replayGuardedSpec at h
  split at h
  · simp at h
  · rename_i allowed
    obtain ⟨S,hs,act⟩ := Option.bind_eq_some_iff.mp h
    split at act
    · rename_i longer
      dsimp only at act
      split at act
      · rename_i checked
        obtain ⟨last,hl,eq⟩ := Option.map_eq_some_iff.mp act
        simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        have split := pop_split (by omega : 0<S.size) hl
        have hp : P.toList<+:S.toList := by
          unfold replayStableMoveArray at hs
          obtain ⟨B,_,rfl⟩ := Option.map_eq_some_iff.mp hs
          rw [complete_suffix_array_agrees]
          exact replay_complete_suffix_prefix _ _
        have hb : P.toList<+:S.pop.toList := by
          rw [Array.toList_pop,List.dropLast_eq_take]
          exact List.prefix_take_iff.mpr ⟨hp,by simp; omega⟩
        have M := replay_stable_move_array_agrees P t ok.stable
        rw [hs,Option.map_some,split] at M
        exact ⟨replay_extend_checks ok hb checked,(replay_class_array_agrees P t) ▸ of_not_not allowed,
          M.symm⟩
      · simp at act
    · simp at act

/-- A guarded evaluation of exactly n transient moves. Its successful
result proves the original n-step equation and retains the invariant. -/
def replayArrayMoves : ℕ → RawArray × (Row × ℕ) → Option (RawArray × (Row × ℕ))
  | 0,s=>some s
  | m+1,(P,t)=>match replayGuardedAdvance P t with
    | none=>none
    | some U=>replayArrayMoves m U

theorem replay_array_moves_sound (m : ℕ) {P Q : RawArray} {t s : Row × ℕ}
    (ok : ReplayChecked P) (h : replayArrayMoves m (P,t)=some (Q,s)) :
    ReplayChecked Q ∧ moves m (P.toList++[t])=some (Q.toList++[s]) := by
  induction m generalizing P Q t s with
  | zero=>
    have E : (P,t)=(Q,s) := Option.some.inj h
    cases E
    exact ⟨ok,rfl⟩
  | succ m ih=>
    unfold replayArrayMoves at h
    split at h
    · simp at h
    · rename_i next H
      rcases next with ⟨U,u⟩
      obtain ⟨safe,kase,move⟩ := replay_guarded_advance_sound ok H
      obtain ⟨done,eq⟩ := ih safe h
      refine ⟨done,?_⟩
      simp only [moves,kase,if_true,move,Option.bind_some,eq]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.replay_guarded_advance_sound
#print axioms LogicUnity.Lanes.AstraA6.replay_array_moves_sound
