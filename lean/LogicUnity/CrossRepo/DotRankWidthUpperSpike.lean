import LogicUnity.CrossRepo.RankWidthSweep

namespace LogicUnity.CrossRepo.DotRankWidthUpperSpike

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy
open LogicUnity.CrossRepo.RankWidth (schedule_last)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

def headTape : Pat := base ++ [nodeRow 0 3,nodeRow 0 4]

def pre : ℕ → Pat
  | 0 => headTape
  | n+1 => pre n ++ [nodeRow (4+n) (5+n)]

def b (n : ℕ) : ℕ := 5+n

def bridge (x : ℕ) : Row×ℕ := ([0,2,4,x,x+1],2)
def before (n : ℕ) : Pat := (pre n ++ [bridge (b n)]) ++ [nodeRow (b n-1) (b n+1)]
def drive (x : ℕ) : Row×ℕ := ([3,4,x,x+1,x+2,x+3],2)
def input (n : ℕ) : Pat := before n ++ [drive (b n)]
def wake (x : ℕ) : Row×ℕ := ([0,2,x+1,x+2,x+3],2)

theorem pre_len (n : ℕ) : (pre n).length=4+n := by
  induction n with
  | zero => decide
  | succ n IH => simp [pre,IH,Nat.add_assoc]

theorem pre_prefix {n m : ℕ} (h : n≤m) : pre n <+: pre m := by
  induction m with
  | zero =>
    obtain rfl : n=0 := by omega
    exact List.prefix_rfl
  | succ m IH =>
    rcases Nat.eq_or_lt_of_le h with rfl|L
    · exact List.prefix_rfl
    · exact (IH (by omega)).trans (List.prefix_append ..)

theorem pre_valid (n : ℕ) : Valid (pre n) := by
  induction n with
  | zero => exact valid_iff_syntax.mpr (by decide)
  | succ n IH =>
    apply valid_snoc IH
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp [nodeRow,fromEnd,StepAllowed,Increasing,List.pairwise_cons,pre_len] <;> omega

theorem before_len (n : ℕ) : (before n).length=b n+1 := by
  simp [before,pre_len,b]; omega

theorem before_valid (n : ℕ) : Valid (before n) := by
  have G : 5≤b n := by unfold b;omega
  apply valid_snoc
  · apply valid_snoc (pre_valid n)
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp [bridge,fromEnd,StepAllowed,Increasing,List.pairwise_cons,pre_len,b] <;> omega
  · refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp [nodeRow,show b n-1≠0 by omega,fromEnd,StepAllowed,Increasing,List.pairwise_cons,pre_len,b] <;> omega

theorem valid_input (n : ℕ) : Valid (input n) := by
  have G : 5≤b n := by unfold b;omega
  apply valid_snoc (before_valid n)
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    simp [drive,fromEnd,StepAllowed,Increasing,List.pairwise_cons,before_len] <;> omega

def Bounded (n : ℕ) (P : Pat) : Prop := ∀ r∈P, r.1.length≤n

private theorem bounded_append {n : ℕ} {P Q : Pat}
    (A : Bounded n P) (B : Bounded n Q) : Bounded n (P++Q) := by
  intro r M
  rcases List.mem_append.mp M with M|M
  · exact A _ M
  · exact B _ M

private theorem bounded_one {n : ℕ} {r : Row×ℕ} (L : r.1.length≤n) :
    Bounded n [r] := by
  intro s M
  obtain rfl := List.mem_singleton.mp M
  exact L

private theorem bounded_node (a j : ℕ) : Bounded 6 [nodeRow a j] := by
  apply bounded_one
  unfold nodeRow
  split <;> simp

theorem pre_width (n : ℕ) : Bounded 6 (pre n) := by
  induction n with
  | zero => unfold Bounded; decide
  | succ n IH => exact bounded_append IH (bounded_node _ _)

theorem input_width (n : ℕ) : Bounded 6 (input n) :=
  bounded_append (bounded_append (bounded_append (pre_width n) (bounded_one (r:=bridge (b n)) (by simp [bridge])))
    (bounded_node _ _)) (bounded_one le_rfl)

theorem copy_input (n : ℕ) :
    copied (input n) = some (before n ++ [wake (b n)]) := by
  have G : 5≤b n := by unfold b;omega
  have L := before_len n
  rw [input,copied_concat (by omega)]
  have E : ((drive (b n)).1,(drive (b n)).2)=drive (b n) := rfl
  rw [E]
  unfold copiedWith
  have N : ¬ ((drive (b n)).1.length < (drive (b n)).2 + 2 ∨
      fromEnd (drive (b n)).1 ((drive (b n)).2 + 2) < 1) := by
    simp [drive,fromEnd];omega
  rw [if_neg N]
  have X : fromEnd (drive (b n)).1 ((drive (b n)).2+2)=b n := rfl
  have Y : fromEnd (drive (b n)).1 ((drive (b n)).2+1)=b n+1 := rfl
  rw [X,Y,show b n+1-b n=1 by omega]
  change (optMap (fun r : Row×ℕ => (ap r.1 (drive (b n)).1 2).map (fun z=>(z,r.2)))
    (((before n++[drive (b n)]).drop (b n-1)).take 1)).map (fun z=>(before n++[drive (b n)]).dropLast++z)=_
  have K : ((before n++[drive (b n)]).drop (b n-1)).take 1 = [bridge (b n)] := by
    rw [show b n-1=(pre n).length by simp [b,pre_len]]
    simp [before,List.append_assoc]
  rw [K,List.dropLast_concat]
  simp (disch:=omega) [drive,ap,fromEnd,optMap,apEntry,bridge,wake,
    List.getElem?_cons_zero,List.getElem?_cons_succ,show b n≠0 by omega,
    show ¬b n+1<4 by omega, show 4<b n by omega, show ¬b n<3 by omega,
    show ¬b n+1<3 by omega, show ¬b n+1<b n by omega]
  omega

theorem input_tag (n : ℕ) : case (input n)=.M := by
  have L := before_len n
  unfold case
  have A : (input n).length≠2 := by simp [input,before_len,b]
  rw [if_neg A,copy_input n,if_neg (by simp),input,kind_concat (by rw [before_len];unfold b;omega)]
  simp [drive]

private theorem head_stable : Stable headTape := stable_of_local (by decide)

theorem pre_stable (n : ℕ) : Stable (pre n) := by
  induction n with
  | zero => exact head_stable
  | succ n IH =>
    intro D r m a
    rcases List.mem_append.mp m with old|new
    · simpa only [pre,List.append_assoc] using IH ([nodeRow (4+n) (5+n)]++D) r old a
    · obtain rfl := List.mem_singleton.mp new
      simp [nodeRow,suitable] at a

private theorem pre_head (n : ℕ) : headTape <+: pre n := pre_prefix (Nat.zero_le n)

theorem before_stable (n : ℕ) : Stable (before n) := by
  intro D r M A
  rcases List.mem_append.mp M with old|new
  · rcases List.mem_append.mp old with early|port
    · simpa only [before,List.append_assoc] using
        pre_stable n ([bridge (b n)]++[nodeRow (b n-1) (b n+1)]++D) r early A
    · obtain rfl := List.mem_singleton.mp port
      have K : headTape <+: before n++D :=
        ((pre_head n).trans ((List.prefix_append ..).trans (List.prefix_append ..))).trans
          (List.prefix_append ..)
      change inserted (before n++D) 2 4=[]
      rw [←inserted_prefix (pre_valid 0) K (by decide : 4≤headTape.length)]
      decide
  · obtain rfl := List.mem_singleton.mp new
    have G : b n-1≠0 := by unfold b;omega
    simp [nodeRow,G,suitable] at A

private theorem pre_pred {n : ℕ} {Q : Pat} (K : pre (n+1)<+:Q) :
    predecessor Q (5+n)=4+n := by
  have F : 5+n-1<(pre (n+1)).length := by rw [pre_len];omega
  obtain ⟨D,E⟩ := K
  unfold predecessor
  rw [←E,List.getD_append _ _ _ _ F,show 5+n-1=(pre n).length by rw [pre_len];omega]
  simp [pre,List.getD_append_right,nodeRow,fromEnd]

private theorem chain_length {n : ℕ} {Q : Pat} (K : pre n<+:Q)
    {fuel : ℕ} (F : n+2≤fuel) : (chainXs Q 2 fuel (4+n)).length=n+2 := by
  induction n generalizing fuel with
  | zero =>
    obtain ⟨D,E⟩ := K
    rw [←E]
    cases fuel with
    | zero => omega
    | succ f =>
      cases f with
      | zero => omega
      | succ f => simp [chainXs,pre,headTape,base,nodeRow,fromEnd,List.getD_append]
  | succ n IH =>
    cases fuel with
    | zero => omega
    | succ f =>
      have E : 4+(n+1)=5+n := by omega
      rw [E]
      change (if 2<5+n then (5+n)::chainXs Q 2 f (predecessor Q (5+n)) else [5+n]).length=n+1+2
      rw [if_pos (by omega),pre_pred K,List.length_cons,
        IH ((pre_prefix (Nat.le_succ n)).trans K) (by omega)]

private theorem before_pred {n : ℕ} {Q : Pat} (K : before n<+:Q) :
    predecessor Q (b n+1)=4+n := by
  have F : b n+1-1<(before n).length := by rw [before_len];omega
  obtain ⟨D,E⟩ := K
  unfold predecessor
  rw [←E,List.getD_append _ _ _ _ F,show b n+1-1=(pre n++[bridge (b n)]).length by simp [b,pre_len];omega]
  simp [before,List.getD_append_right,nodeRow,fromEnd,b]

theorem inserted_length {n : ℕ} {Q : Pat} (K : before n<+:Q) :
    (inserted Q 2 (b n+1)).length=n+1 := by
  have K' : pre n<+:Q := ((List.prefix_append ..).trans (List.prefix_append ..)).trans K
  have B : b n+1≠0 := by unfold b;omega
  have E : (chainXs Q 2 (b n+1) (b n+1)).length=n+3 := by
    change (if 2<b n+1 then (b n+1)::chainXs Q 2 (b n) (predecessor Q (b n+1)) else [b n+1]).length=n+3
    rw [if_pos (by unfold b;omega),before_pred K,List.length_cons,
      chain_length K' (by unfold b;omega)]
  simp [inserted,List.length_dropLast,E]

def req (n : ℕ) : Row := inserted (before n++[wake (b n)]) 2 (b n+1)

def child (n : ℕ) : Pat :=
  before n ++ compBlock (wake (b n)) (b n+2) ((req n).insertionSort (·≤·))

theorem req_length (n : ℕ) : (req n).length=n+1 :=
  inserted_length (List.prefix_append ..)

theorem full_wake (n : ℕ) :
    fullcomp (before n++[wake (b n)]) ((before n).length+1)=child n := by
  let r := wake (b n)
  let i := (before n).length
  have A : (before n++[r])[i]?=some r := by simp [i]
  have B : req n ≠ [] := by
    intro E
    have L := req_length n
    simp [E] at L
  unfold fullcomp
  rw [Nat.add_sub_cancel,A]
  change comp (before n++[r]) (i+1) (req n)=_
  rw [splice_relation i A B]
  have E : (before n++[r]).drop (i+1)=[] := by
    rw [show i+1=(before n++[r]).length by simp [i],List.drop_length]
  unfold splice child
  rw [E,List.map_nil,List.append_nil]
  dsimp [i,r]
  rw [List.take_left,before_len]

theorem move (n : ℕ) : M (input n)=some (child n) := by
  rw [M,copy_input,Option.map_some]
  change some (finish (before n++[wake (b n)]) (schedule (before n++[wake (b n)])))=_
  rw [schedule_last _ _ (by simp [wake,suitable])]
  unfold finish
  rw [List.foldl_cons,full_wake]
  exact congrArg some (finish_before_cut (before_stable n) (fun _=>schedule_hit))

theorem child_width_spike (n : ℕ) : ∃ r ∈ child n, r.1.length=7+2*n := by
  let S := (req n).insertionSort (·≤·)
  have L : S.length=n+1 := (List.perm_insertionSort ..).length_eq.trans (req_length n)
  let R : Row×ℕ :=
    (completedCore (wake (b n)) S ++ List.range' (b n+3) (S.length+1),2+S.length)
  refine ⟨R,?_,?_⟩
  · exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_singleton_self _))
  · simp [R,completedCore,wake,L]
    omega

/-- No finite row-width bound is inherited by the actual raw M child even
on stable, valid starting tapes of width at most six. -/
theorem unbounded_one_move (w : ℕ) :
    ∃ P Q, Valid P ∧ Stable P ∧ Bounded 6 P ∧ case P=.M ∧
      M P=some Q ∧ ∃ r∈Q,w<r.1.length := by
  refine ⟨input w,child w,valid_input w,?_,input_width w,input_tag w,move w,?_⟩
  · intro D r Z A
    rcases List.mem_append.mp Z with old|last
    · simpa only [input,List.append_assoc] using
        before_stable w ([drive (b w)]++D) r old A
    · obtain rfl := List.mem_singleton.mp last
      simp [drive,suitable] at A
  · obtain ⟨r,R,H⟩ := child_width_spike w
    exact ⟨r,R,by omega⟩

#print axioms pre_valid
#print axioms input_width
#print axioms copy_input
#print axioms unbounded_one_move

end LogicUnity.CrossRepo.DotRankWidthUpperSpike
