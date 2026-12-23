import LogicUnity.CrossRepo.RankWidthSweep

namespace LogicUnity.CrossRepo.DotRankWidthUpperLive

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy
open LogicUnity.CrossRepo.RankWidth (schedule_last)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

def rail (a j : ℕ) : Row×ℕ := ([0,a,j,j+1],1)
def headTape : Pat := base ++ [nodeRow 0 3,rail 1 4]

def pre : ℕ → Pat
  | 0 => headTape
  | n+1 => pre n ++ [rail (4+n) (5+n)]

def b (n : ℕ) : ℕ := 5+n

def bridge (x : ℕ) : Row×ℕ := ([0,1,4,x,x+1],2)
def before (n : ℕ) : Pat := (pre n ++ [bridge (b n)]) ++ [rail (b n-1) (b n+1)]
def drive (x : ℕ) : Row×ℕ := ([3,4,x,x+1,x+2,x+3],2)
def input (n : ℕ) : Pat := before n ++ [drive (b n)]
def wake (x : ℕ) : Row×ℕ := ([0,1,x+1,x+2,x+3],2)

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
      simp [rail,nodeRow,fromEnd,StepAllowed,Increasing,List.pairwise_cons,pre_len] <;> omega

theorem before_len (n : ℕ) : (before n).length=b n+1 := by
  simp [before,pre_len,b]; omega

theorem before_valid (n : ℕ) : Valid (before n) := by
  have G : 5≤b n := by unfold b;omega
  apply valid_snoc
  · apply valid_snoc (pre_valid n)
    refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp [bridge,fromEnd,StepAllowed,Increasing,List.pairwise_cons,pre_len,b] <;> omega
  · refine ⟨?_,?_,?_,?_,?_⟩ <;>
      simp [rail,nodeRow,show b n-1≠0 by omega,fromEnd,StepAllowed,Increasing,List.pairwise_cons,pre_len,b] <;> omega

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

private theorem bounded_rail (a j : ℕ) : Bounded 6 [rail a j] := bounded_one (by simp [rail])

theorem pre_width (n : ℕ) : Bounded 6 (pre n) := by
  induction n with
  | zero => unfold Bounded; decide
  | succ n IH => exact bounded_append IH (bounded_rail _ _)

theorem input_width (n : ℕ) : Bounded 6 (input n) :=
  bounded_append (bounded_append (bounded_append (pre_width n) (bounded_one (r:=bridge (b n)) (by simp [bridge])))
    (bounded_rail _ _)) (bounded_one le_rfl)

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
    · simpa only [pre,List.append_assoc] using IH ([rail (4+n) (5+n)]++D) r old a
    · obtain rfl := List.mem_singleton.mp new
      simp [rail,suitable] at a

private theorem pre_head (n : ℕ) : headTape <+: pre n := pre_prefix (Nat.zero_le n)

theorem before_stable (n : ℕ) : Stable (before n) := by
  intro D r M A
  rcases List.mem_append.mp M with old|new
  · rcases List.mem_append.mp old with early|port
    · simpa only [before,List.append_assoc] using
        pre_stable n ([bridge (b n)]++[rail (b n-1) (b n+1)]++D) r early A
    · obtain rfl := List.mem_singleton.mp port
      have K : headTape <+: before n++D :=
        ((pre_head n).trans ((List.prefix_append ..).trans (List.prefix_append ..))).trans
          (List.prefix_append ..)
      change inserted (before n++D) 1 4=[]
      rw [←inserted_prefix (pre_valid 0) K (by decide : 4≤headTape.length)]
      decide
  · obtain rfl := List.mem_singleton.mp new
    have G : b n-1≠0 := by unfold b;omega
    simp [rail,suitable] at A

private theorem pre_pred {n : ℕ} {Q : Pat} (K : pre (n+1)<+:Q) :
    predecessor Q (5+n)=4+n := by
  have F : 5+n-1<(pre (n+1)).length := by rw [pre_len];omega
  obtain ⟨D,E⟩ := K
  unfold predecessor
  rw [←E,List.getD_append _ _ _ _ F,show 5+n-1=(pre n).length by rw [pre_len];omega]
  simp [pre,rail,nodeRow,fromEnd]

private theorem chain_length {n : ℕ} {Q : Pat} (K : pre n<+:Q)
    {fuel : ℕ} (F : n+2≤fuel) : (chainXs Q 1 fuel (4+n)).length=n+2 := by
  induction n generalizing fuel with
  | zero =>
    obtain ⟨D,E⟩ := K
    rw [←E]
    cases fuel with
    | zero => omega
    | succ f =>
      cases f with
      | zero => omega
      | succ f => simp [chainXs,pre,headTape,base,rail,nodeRow,fromEnd]
  | succ n IH =>
    cases fuel with
    | zero => omega
    | succ f =>
      have E : 4+(n+1)=5+n := by omega
      rw [E]
      change (if 1<5+n then (5+n)::chainXs Q 1 f (predecessor Q (5+n)) else [5+n]).length=n+1+2
      rw [if_pos (by omega),pre_pred K,List.length_cons,
        IH ((pre_prefix (Nat.le_succ n)).trans K) (by omega)]

private theorem before_pred {n : ℕ} {Q : Pat} (K : before n<+:Q) :
    predecessor Q (b n+1)=4+n := by
  have F : b n+1-1<(before n).length := by rw [before_len];omega
  obtain ⟨D,E⟩ := K
  unfold predecessor
  rw [←E,List.getD_append _ _ _ _ F,show b n+1-1=(pre n++[bridge (b n)]).length by simp [b,pre_len];omega]
  simp [before,rail,nodeRow,fromEnd,b]

theorem inserted_length {n : ℕ} {Q : Pat} (K : before n<+:Q) :
    (inserted Q 1 (b n+1)).length=n+1 := by
  have K' : pre n<+:Q := ((List.prefix_append ..).trans (List.prefix_append ..)).trans K
  have B : b n+1≠0 := by unfold b;omega
  have E : (chainXs Q 1 (b n+1) (b n+1)).length=n+3 := by
    change (if 1<b n+1 then (b n+1)::chainXs Q 1 (b n) (predecessor Q (b n+1)) else [b n+1]).length=n+3
    rw [if_pos (by unfold b;omega),before_pred K,List.length_cons,
      chain_length K' (by unfold b;omega)]
  simp [inserted,List.length_dropLast,E]

def req (n : ℕ) : Row := inserted (before n++[wake (b n)]) 1 (b n+1)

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

private theorem chain_exact {n : ℕ} {Q : Pat} (K : pre n<+:Q)
    {fuel : ℕ} (F : n+2≤fuel) :
    chainXs Q 1 fuel (4+n)=(List.range' 4 (n+1)).reverse++[1] := by
  induction n generalizing fuel with
  | zero =>
    obtain ⟨D,E⟩ := K
    rw [←E]
    cases fuel with
    | zero => omega
    | succ f =>
      cases f with
      | zero => omega
      | succ f => simp [chainXs,pre,headTape,base,rail,nodeRow,fromEnd]
  | succ n IH =>
    cases fuel with
    | zero => omega
    | succ f =>
      rw [show 4+(n+1)=5+n by omega]
      change (if 1<5+n then (5+n)::chainXs Q 1 f (predecessor Q (5+n)) else [5+n])=_
      rw [if_pos (by omega),pre_pred K,IH ((pre_prefix (Nat.le_succ n)).trans K) (by omega)]
      conv_rhs => rw [List.range'_concat, List.reverse_append]
      simp [show 5+n=4+(n+1) by omega]

theorem req_exact (n : ℕ) : req n=(List.range' 4 (n+1)).reverse := by
  let Q := before n++[wake (b n)]
  have K : before n<+:Q := List.prefix_append ..
  have K' : pre n<+:Q := ((List.prefix_append ..).trans (List.prefix_append ..)).trans K
  have E : chainXs Q 1 (b n+1) (b n+1)=(b n+1)::((List.range' 4 (n+1)).reverse++[1]) := by
    change (if 1<b n+1 then (b n+1)::chainXs Q 1 (b n) (predecessor Q (b n+1)) else [b n+1])=_
    rw [if_pos (by unfold b;omega),before_pred K,chain_exact K' (by unfold b;omega)]
  change ((chainXs Q 1 (b n+1) (b n+1)).drop 1).dropLast=_
  rw [E]
  simp

theorem req_sorted (n : ℕ) :
    (req n).insertionSort (·≤·)=List.range' 4 (n+1) := by
  apply List.Perm.eq_of_pairwise (le:= (·≤·)) (fun a b _ _ A B=>Nat.le_antisymm A B)
  · exact List.pairwise_insertionSort ..
  · apply List.pairwise_iff_getElem.mpr
    intro i j I J H
    simp [List.getElem_range']
    omega
  · rw [req_exact]
    exact (List.perm_insertionSort ..).trans (List.reverse_perm _)

def wide (n : ℕ) : Row×ℕ :=
  ([0,1]++List.range' 4 (n+1)++[b n+1,b n+2]++List.range' (b n+3) (n+2), n+3)

theorem child_last (n : ℕ) : ∃ D, child n=D++[wide n] := by
  rw [child,req_sorted]
  refine ⟨before n++(List.range (n+1)).map (fun k=>
    (completedCore (wake (b n)) ((List.range' 4 (n+1)).take (k+1))++
      List.range' (b n+3) (k+1),2+k+1)),?_⟩
  simp only [compBlock,List.length_range',List.append_assoc]
  simp [wide,completedCore,wake,List.append_assoc,show 1+(2+b n)=3+b n by omega,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

private theorem wide_cut (n : ℕ) :
    cutLo (wide n)=4+n ∧ cutHi (wide n)=b n+1 := by
  have E : (wide n).1.length=7+2*n := by simp [wide];omega
  have L : (wide n).2=n+3 := rfl
  have Shape : (wide n).1 = ([0,1]++List.range' 4 (n+1))++([b n+1,b n+2]++List.range' (b n+3) (n+2)) := by simp [wide,List.append_assoc]
  unfold cutLo cutHi fromEnd
  rw [E,L,show 7+2*n-(n+3+2)=2+n by omega,show 7+2*n-(n+3+1)=2+(n+1) by omega,Shape]
  constructor
  · change (([0,1]++List.range' 4 (n+1))++([b n+1,b n+2]++List.range' (b n+3) (n+2))).getD (2+n) 0=_
    rw [List.getD_append _ _ _ _ (by simp;omega)]
    rw [List.getD_append_right _ _ _ _ (by simp),show 2+n-([0,1] : Row).length=n by simp]
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_range']
    simp
  · change (([0,1]++List.range' 4 (n+1))++([b n+1,b n+2]++List.range' (b n+3) (n+2))).getD (2+(n+1)) 0=_
    rw [show 2+(n+1)=([0,1]++List.range' 4 (n+1) : Row).length by simp;omega,
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl

private theorem opt_exists {α β : Type} (f : α→Option β) (xs : List α)
    (H : ∀ x∈xs, ∃ y, f x=some y) : ∃ ys,optMap f xs=some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs IH =>
    obtain ⟨y,B⟩ := H x (by simp)
    obtain ⟨ys,C⟩ := IH (fun x h=>H x (List.mem_cons_of_mem _ h))
    exact ⟨y::ys,by simp [optMap,B,C]⟩

private theorem wide_admits {n t : ℕ} (A : t≤b n+1)
    (B : t<4+n → t∈(wide n).1) : ∃ v, apEntry (wide n).1 (wide n).2 t=some v := by
  have ⟨X,Y⟩ := wide_cut n
  change fromEnd (wide n).1 ((wide n).2+2)=_ at X
  change fromEnd (wide n).1 ((wide n).2+1)=_ at Y
  unfold apEntry
  rw [X,Y,if_neg (by omega)]
  split
  · exact ⟨_,rfl⟩
  · split
    · rename_i G
      rw [if_pos (B G)]
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

private theorem exists_copy {D : Pat} {r : Row×ℕ}
    (L : D.length≠1) (R : r.2+2≤r.1.length) (N : 1≤cutLo r)
    (S : ∀ s∈spanRows (D++[r]) r, ∀ t∈s.1, ∃ v, apEntry r.1 r.2 t=some v) :
    ∃ Q, copied (D++[r])=some Q := by
  obtain ⟨s,l⟩ := r
  rw [copied_concat L]
  have U : ∀ p∈spanRows (D++[(s,l)]) (s,l), ∃ q, remap (s,l) p=some q := by
    intro p P
    obtain ⟨v,V⟩ := opt_exists (apEntry s l) p.1 (S p P)
    refine ⟨(v,p.2),?_⟩
    unfold remap ap
    have N0 : fromEnd s (l+2)≠0 := by change cutLo (s,l)≠0;omega
    simp [if_neg (not_lt.mpr R),N0,V]
  obtain ⟨W,W0⟩ := opt_exists (remap (s,l)) (spanRows (D++[(s,l)]) (s,l)) U
  refine ⟨(D++[(s,l)]).dropLast++W,?_⟩
  change (if s.length<l+2 ∨ cutLo (s,l)<1 then none else
     (optMap (remap (s,l)) (spanRows (D++[(s,l)]) (s,l))).map
       ((D++[(s,l)]).dropLast++·))=some _
  change l+2≤s.length at R
  rw [if_neg (by simp only [not_or];exact ⟨by omega,by omega⟩),W0]
  rfl

theorem span_succ (n : ℕ) :
    spanRows (child (n+1)) (wide (n+1))=[rail (4+n) (5+n),bridge (b (n+1))] := by
  let j := n+1
  change spanRows (child j) (wide j)=_
  have Lo := (wide_cut j).1
  have Hi := (wide_cut j).2
  unfold spanRows
  rw [Lo,Hi,show 4+j-1=(pre n).length by simp [j,pre_len],
    show b j+1-(4+j)=2 by unfold b;omega]
  unfold child before
  change List.take 2 (List.drop (pre n).length
    ((((pre n++[rail (4+n) (5+n)])++[bridge (b j)])++[rail (b j-1) (b j+1)])++_))=_
  simp [List.append_assoc,j]

theorem wide_copyable_succ (n : ℕ) : ∃ Q, copied (child (n+1))=some Q := by
  let j := n+1
  obtain ⟨D,E⟩ := child_last j
  have Lo := (wide_cut j).1
  have Hi := (wide_cut j).2
  have B : D.length≠1 := by
    have K : before j <+: child j := List.prefix_append ..
    have T := K.length_le
    rw [E,before_len] at T
    simp only [List.length_append,List.length_singleton] at T
    unfold b at T
    omega
  rw [E]
  apply exists_copy B (by simp [wide];omega) (by rw [Lo];omega)
  have Sp := span_succ n
  rw [←E,Sp]
  intro p P t T
  simp only [List.mem_cons,List.not_mem_nil,or_false] at P
  have inside (k : ℕ) (K : k<j+1) : 4+k∈(wide j).1 := by
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_range'.2 ⟨k,K,by simp⟩)))
  have G : 4+n∈(wide j).1 := inside n (by unfold j;omega)
  have F : 4∈(wide j).1 := inside 0 (by omega)
  rcases P with rfl|rfl
  · simp only [rail,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl|rfl|rfl <;> apply wide_admits <;>
      try (unfold b j;omega) <;> try (intro G;unfold j at G;omega)
    · simp [wide]
    · exact fun _=>G
    · intro H; exfalso; dsimp [j] at H; omega
    · intro H; exfalso; dsimp [j] at H; omega
  · simp only [bridge,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl|rfl|rfl|rfl <;> apply wide_admits <;>
      try (unfold b j;omega) <;> try (intro G;unfold j at G;omega)
    · simp [wide]
    · simp [wide]
    · exact fun _=>F

/-- At the very wide, copyable child the next transient operation is not
an affine copy. The source address 4+n is moved inside the named portion. -/
theorem child_nonaffine (n : ℕ) : ¬ RawAffineTransient.Affine (child (n+1)) := by
  intro Aff
  obtain ⟨D,E⟩ := child_last (n+1)
  have V := M_valid (valid_input (n+1)) (move (n+1))
  rw [E] at Aff V
  obtain ⟨_,F⟩ := (RawAffineTransient.affine_snoc V).mp Aff
  have SP : spanRows D (wide (n+1)) = spanRows (child (n+1)) (wide (n+1)) := by
    have Hi := (wide_cut (n+1)).2
    unfold spanRows
    rw [E]
    have P : before (n+1)<+:child (n+1) := List.prefix_append ..
    have L := P.length_le
    rw [E,before_len] at L
    simp only [List.length_append,List.length_singleton] at L
    rw [List.drop_append_of_le_length (by have A := (wide_cut (n+1)).1; unfold b at L; omega),
      List.take_append_of_le_length]
    simp only [List.length_drop]
    have A := (wide_cut (n+1)).1
    unfold b at L Hi
    omega
  rw [SP,span_succ] at F
  have Bad := F (rail (4+n) (5+n)) (by simp) (4+n) (by simp [rail])
  rw [(wide_cut (n+1)).1] at Bad
  simp [wide] at Bad

/-- Even allowing the immediate deletion of a wide face does not repair
a numerical width invariant: this family has a copyable wide last row. -/
theorem copyable_spike (w : ℕ) :
    ∃ P Q r, Valid P ∧ Stable P ∧ Bounded 6 P ∧ case P=.M ∧ M P=some Q ∧
      Q.getLast?=some r ∧ w<r.1.length ∧ (∃ U,copied Q=some U) ∧ ¬RawAffineTransient.Affine Q := by
  let k := w+1
  refine ⟨input k,child k,wide k,valid_input k,?_,input_width k,input_tag k,move k,?_,?_,wide_copyable_succ w,child_nonaffine w⟩
  · intro D r Z A
    rcases List.mem_append.mp Z with old|last
    · simpa only [input,List.append_assoc] using
        before_stable k ([drive (b k)]++D) r old A
    · obtain rfl := List.mem_singleton.mp last
      simp [drive,suitable] at A
  · obtain ⟨D,E⟩ := child_last k
    simp [E]
  · simp [wide,k];omega

#print axioms copyable_spike
#print axioms pre_valid
#print axioms input_width
#print axioms copy_input
#print axioms unbounded_one_move

end LogicUnity.CrossRepo.DotRankWidthUpperLive
