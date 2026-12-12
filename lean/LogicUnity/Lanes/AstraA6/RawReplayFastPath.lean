import LogicUnity.Lanes.AstraA6.GapSingletonChart

/-! A kernel-checked copy/completion split for long raw replays. Only
the newly copied suffix is completed if the old prefix is certified
stable. The executable suffix algorithm does not scan old positions. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

def replayCopiedSuffix (P : Pat) (t : Row × ℕ) : Option Pat :=
  if P.length+1=2 then none else
  if t.1.length<t.2+2 ∨ fromEnd t.1 (t.2+2)<1 then none else
    optMap (fun r : Row × ℕ=>(ap r.1 t.1 t.2).map (fun s=>(s,r.2)))
      (((P++[t]).drop (fromEnd t.1 (t.2+2)-1)).take
        (fromEnd t.1 (t.2+1)-fromEnd t.1 (t.2+2)))

theorem replay_copied_suffix_agrees (P : Pat) (t : Row × ℕ) :
    copied (P++[t])=(replayCopiedSuffix P t).map (P++·) := by
  rcases t with ⟨t,l⟩
  simp only [copied,replayCopiedSuffix,List.length_append,List.length_singleton,
    List.getLast?_append,List.getLast?_singleton,Option.some_or,copiedWith,List.dropLast_append_cons,
    List.dropLast_singleton,List.append_nil]
  split
  · rfl
  · split <;> rfl

private theorem fullcomp_keeps_old {P C : Pat} (hp : P<+:C) {k : ℕ}
    (kP : P.length≤k) : P<+:fullcomp C (k+1) := by
  unfold fullcomp
  simp only [Nat.add_sub_cancel]
  split
  · exact hp
  · unfold comp
    simp only [Nat.add_sub_cancel]
    split
    · exact hp
    split
    · exact hp
    · exact (List.prefix_take_iff.mpr ⟨hp,kP⟩).trans
        (((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..))

def newPositions (B : Pat) : List ℕ :=
  (List.range B.length).reverse.filter (fun i=>suitable (B.getD i ([],0)).1)

def replayCompleteSuffix (P B : Pat) : Pat :=
  (newPositions B).foldl (fun q k=>fullcomp q (P.length+k+1)) (P++B)

theorem replay_complete_suffix_prefix (P B : Pat) : P<+:replayCompleteSuffix P B := by
  unfold replayCompleteSuffix
  have go (q : Pat) (hp : P<+:q) (positions : List ℕ) :
      P<+:positions.foldl (fun q k=>fullcomp q (P.length+k+1)) q := by
    induction positions generalizing q with
    | nil=>exact hp
    | cons i xs ih=>
      exact ih _ (fullcomp_keeps_old hp (by omega))
  exact go _ (List.prefix_append ..) _

private theorem stable_old_fold {P C : Pat} (hP : Stable P) (hp : P<+:C) (positions : List ℕ)
    (indices : ∀ k∈positions, k<P.length ∧ suitable (P.getD k ([],0)).1=true) :
    positions.foldl (fun q k=>fullcomp q (k+1)) C=C := by
  induction positions with
  | nil=>rfl
  | cons k ks ih=>
    have ⟨kp,fit⟩ := indices k (by simp)
    obtain ⟨Q,rfl⟩ := hp
    have get : (P++Q)[k]?=some P[k] := by
      simp only [List.getElem?_append_left kp,List.getElem?_eq_getElem kp]
    rw [List.getD_eq_getElem _ _ kp] at fit
    have H := hP Q P[k] (List.getElem_mem kp) fit
    rw [List.foldl_cons,fullcomp_triv get H]
    exact ih (fun j hj=>indices j (List.mem_cons_of_mem _ hj))

theorem replay_complete_suffix_agrees (P B : Pat) (hP : Stable P) :
    ((List.range (P++B).length).reverse.filter (fun k=>suitable ((P++B).getD k ([],0)).1)).foldl
      (fun q k=>fullcomp q (k+1)) (P++B) = replayCompleteSuffix P B := by
  rw [List.length_append,List.range_add,List.reverse_append,List.filter_append,List.foldl_append,
    ←List.map_reverse,List.filter_map,List.foldl_map]
  have K :
      ((List.range B.length).reverse.filter
        ((fun k=>suitable ((P++B).getD k ([],0)).1) ∘ (fun x=>P.length+x)))=newPositions B := by
    unfold newPositions
    apply List.filter_congr
    intro i _
    simp only [Function.comp_apply,List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [K]
  change (List.filter (fun k=>suitable ((P++B).getD k ([],0)).1) (List.range P.length).reverse).foldl
    (fun q k=>fullcomp q (k+1)) (replayCompleteSuffix P B)=_
  apply stable_old_fold hP (replay_complete_suffix_prefix P B)
  intro k hk
  obtain ⟨mem,ok⟩ := List.mem_filter.mp hk
  have kp := List.mem_range.mp (by simpa only [List.mem_reverse] using mem)
  exact ⟨kp,by rwa [List.getD_append _ _ _ _ kp] at ok⟩

def replayStableMove (P : Pat) (t : Row × ℕ) : Option Pat :=
  (replayCopiedSuffix P t).map (replayCompleteSuffix P)

theorem replay_stable_move_agrees (P : Pat) (t : Row × ℕ) (hP : Stable P) :
    replayStableMove P t=M (P++[t]) := by
  rw [replayStableMove,M,replay_copied_suffix_agrees]
  cases H : replayCopiedSuffix P t with
  | none=>rfl
  | some B=>
    simp only [Option.map_some]
    exact congrArg some (replay_complete_suffix_agrees P B hP).symm

/-- A stable row's one predecessor witness is already present at
its own position. This is the incremental check used by the long replay. -/
def replayLocalAt (P : Pat) (i : ℕ) : Bool :=
  let r := P.getD i ([],0)
  let hi := r.1.getD r.2 0
  let lo := r.1.getD (r.2-1) 0
  !suitable r.1 || decide (hi≤lo ∨ (hi ≤ i+1 ∧ fromEnd (P.getD (hi-1) ([],0)).1 3≤lo))

theorem replayLocalAt_sound {P : Pat} {i : ℕ} (hi : i < P.length)
    (ok : replayLocalAt P i=true) : suitable P[i].1=true → Local P P[i] := by
  intro suit
  simp only [replayLocalAt,List.getD_eq_getElem _ _ hi,suit,Bool.not_true,Bool.false_or,decide_eq_true_eq] at ok
  rcases ok with le|⟨bound,prev⟩
  · exact Or.inl le
  · exact Or.inr ⟨by omega,prev⟩

theorem replay_local_checks_stable (P : Pat)
    (ok : ∀ i < P.length, replayLocalAt P i=true) : Stable P := by
  apply stable_of_local
  intro r hr suitable
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  exact replayLocalAt_sound hi (ok i hi) suitable

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.replay_stable_move_agrees
#print axioms LogicUnity.Lanes.AstraA6.replay_local_checks_stable
