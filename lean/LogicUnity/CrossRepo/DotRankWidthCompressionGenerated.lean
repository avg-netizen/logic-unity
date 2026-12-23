import LogicUnity.CrossRepo.DotRankWidthUpperLive
import LogicUnity.CrossRepo.DotRankWidthCompressionNecessary
import LogicUnity.CrossRepo.RawValidExpansion

namespace LogicUnity.CrossRepo.DotRankWidthCompressionGenerated
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy
open LogicUnity.CrossRepo.RankWidth (schedule_last)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open DotRankWidthUpperLive (rail headTape pre pre_len pre_valid pre_stable pre_prefix pre_width Bounded bridge drive wake)
open DotRankWidthCompressionLiveBound DotRankWidthCompressionNecessary DotRankWidthCompressionPrune

def bankRow (a j : ℕ) : Row×ℕ := ([a,j,j+1],1)
def bank (n : ℕ) : Pat := (List.range (n+1)).map (fun j=>bankRow (4+j) (5+n+j))
def ready (n : ℕ) : Pat := pre n++bank n
def b (n : ℕ) : ℕ := 6+2*n
def before (n : ℕ) : Pat := (ready n++[bridge (b n)])++[rail (4+n) (b n+1)]
def input (n : ℕ) : Pat := before n++[drive (b n)]

@[simp] theorem bank_len (n : ℕ) : (bank n).length=n+1 := by simp [bank]
theorem ready_len (n : ℕ) : (ready n).length=b n-1 := by
  simp [ready,pre_len,b];omega
theorem before_len (n : ℕ) : (before n).length=b n+1 := by
  simp [before,ready_len,b];omega

private theorem rail_at {a j : ℕ} (H : 0<a) (L : a<j) : RowAt j (rail a j) := by
  refine ⟨?_,by simp [rail],by simp [rail,fromEnd],by simp [rail,fromEnd],by simp [rail,StepAllowed]⟩
  simp [rail,Increasing,List.pairwise_cons];omega

private theorem bankRow_at {a j : ℕ} (H : a<j) : RowAt j (bankRow a j) := by
  refine ⟨?_,by simp [bankRow],by simp [bankRow,fromEnd],by simp [bankRow,fromEnd],by simp [bankRow,StepAllowed]⟩
  simp [bankRow,Increasing,List.pairwise_cons];omega

private theorem bank_valid_aux (n m : ℕ) :
    Valid (pre n++(List.range m).map (fun j=>bankRow (4+j) (5+n+j))) := by
  induction m with
  | zero => simpa using pre_valid n
  | succ m IH =>
    rw [List.range_succ,List.map_append,List.map_singleton,←List.append_assoc]
    apply valid_snoc IH
    simp only [List.length_append,List.length_map,List.length_range,pre_len]
    convert bankRow_at (show 4+m<5+n+m by omega) using 1 <;> omega

theorem ready_valid (n : ℕ) : Valid (ready n) := bank_valid_aux n (n+1)
theorem before_valid (n : ℕ) : Valid (before n) := by
  apply valid_snoc
  · apply valid_snoc (ready_valid n)
    refine ⟨?_,by simp [bridge],?_,?_,by simp [bridge,StepAllowed]⟩
    · simp [bridge,Increasing,List.pairwise_cons,b];omega
    · simp [bridge,fromEnd,ready_len,b];omega
    · simp [bridge,fromEnd,ready_len,b];omega
  · have X : (ready n++[bridge (b n)]).length+1=b n+1 := by simp [ready_len,b] <;> omega
    rw [X]
    exact rail_at (by omega) (by unfold b;omega)
theorem input_valid (n : ℕ) : Valid (input n) := by
  apply valid_snoc (before_valid n)
  refine ⟨?_,by simp [drive],?_,?_,by simp [drive,StepAllowed]⟩
  · simp [drive,Increasing,List.pairwise_cons,b];omega
  · simp [drive,fromEnd,before_len]
  · simp [drive,fromEnd,before_len]

theorem ready_stable (n : ℕ) : Stable (ready n) := by
  intro D r M S
  rcases List.mem_append.mp M with old|new
  · simpa only [ready,List.append_assoc] using pre_stable n (bank n++D) r old S
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp new
    simp [bankRow,suitable] at S

theorem before_stable (n : ℕ) : Stable (before n) := by
  intro D r M S
  rcases List.mem_append.mp M with old|last
  · rcases List.mem_append.mp old with old|bridgeM
    · simpa only [before,List.append_assoc] using
        ready_stable n ([bridge (b n)]++[rail (4+n) (b n+1)]++D) r old S
    · obtain rfl := List.mem_singleton.mp bridgeM
      have K : pre 0<+:before n++D :=
        (pre_prefix (Nat.zero_le n)).trans
          ((List.prefix_append ..).trans ((List.prefix_append ..).trans
            ((List.prefix_append ..).trans (List.prefix_append ..))))
      change inserted (before n++D) 1 4=[]
      rw [←inserted_prefix (pre_valid 0) K (by decide : 4≤(pre 0).length)]
      decide
  · obtain rfl := List.mem_singleton.mp last
    simp [rail,suitable] at S

theorem input_stable (n : ℕ) : Stable (input n) :=
  stable_append_unsuitable (before_stable n) (by simp [drive,suitable])

theorem input_width (n : ℕ) : Bounded 6 (input n) := by
  intro t M
  simp only [input,before,ready,List.mem_append,List.mem_singleton] at M
  rcases M with (((M|M)|rfl)|rfl)|rfl
  · exact pre_width n _ M
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp M
    simp [bankRow]
  · simp [bridge]
  · simp [rail]
  · simp [drive]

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
    rw [show b n-1=(ready n).length by simp [ready_len,b] <;> omega]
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
  rw [←E,List.getD_append _ _ _ _ F,show b n+1-1=(ready n++[bridge (b n)]).length by simp [b,ready_len] <;> omega]
  simp [before,rail,nodeRow,fromEnd,b]

theorem inserted_length {n : ℕ} {Q : Pat} (K : before n<+:Q) :
    (inserted Q 1 (b n+1)).length=n+1 := by
  have K' : pre n<+:Q := ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))).trans K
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
  have K' : pre n<+:Q := ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))).trans K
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
    spanRows (child (n+1)) (wide (n+1))=
      [rail (4+n) (5+n)]++bank (n+1)++[bridge (b (n+1))] := by
  let j := n+1
  change spanRows (child j) (wide j)=_
  have Lo := (wide_cut j).1
  have Hi := (wide_cut j).2
  unfold spanRows
  rw [Lo,Hi,show 4+j-1=(pre n).length by simp [j,pre_len],
    show b j+1-(4+j)=j+3 by unfold b;omega]
  have E : pre j=pre n++[rail (4+n) (5+n)] := rfl
  unfold child before ready
  rw [E]
  let U := [rail (4+n) (5+n)]++bank j++[bridge (b j)]
  have L : U.length=j+3 := by simp [U]
  have A : ((((pre n++[rail (4+n) (5+n)])++bank j)++[bridge (b j)])++[rail (4+j) (b j+1)]) ++
      compBlock (wake (b j)) (b j+2) ((req j).insertionSort (·≤·)) =
      pre n++U++([rail (4+j) (b j+1)]++compBlock (wake (b j)) (b j+2) ((req j).insertionSort (·≤·))) := by
    simp [U,List.append_assoc]
  rw [A,List.append_assoc,List.drop_left,←L,List.take_left]

private theorem alias_mem {n j : ℕ} (H : j<n+1) : 4+j∈(wide n).1 := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_range'.2 ⟨j,H,by simp⟩)))

theorem wide_copyable_succ (n : ℕ) : ∃ Q, copied (child (n+1))=some Q := by
  let j := n+1
  obtain ⟨D,E⟩ := child_last j
  have Lo := (wide_cut j).1
  have Hi := (wide_cut j).2
  have B : D.length≠1 := by
    have K : before j<+:child j := List.prefix_append ..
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
  simp only [List.mem_append,List.mem_singleton] at P
  rcases P with (rfl|M)|rfl
  · simp only [rail,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl|rfl|rfl
    · exact wide_admits (by unfold b j;omega) (fun _=>by simp [wide])
    · exact wide_admits (by unfold b j;omega) (fun _=>alias_mem (n:=j) (j:=n) (by unfold j;omega))
    · exact wide_admits (by unfold b j;omega) (fun E=>by unfold j at E;omega)
    · exact wide_admits (by unfold b j;omega) (fun E=>by unfold j at E;omega)
  · obtain ⟨k,K,rfl⟩ := List.mem_map.mp M
    have Hk := List.mem_range.mp K
    simp only [bankRow,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl|rfl
    · exact wide_admits (by unfold b;omega) (fun _=>alias_mem Hk)
    · exact wide_admits (by unfold b;omega) (fun E=>by omega)
    · exact wide_admits (by unfold b;omega) (fun E=>by omega)
  · simp only [bridge,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl|rfl|rfl|rfl
    · exact wide_admits (by unfold b;omega) (fun _=>by simp [wide])
    · exact wide_admits (by unfold b;omega) (fun _=>by simp [wide])
    · exact wide_admits (by unfold b;omega) (fun _=>alias_mem (n:=j) (j:=0) (by omega))
    · exact wide_admits (n:=j) (by dsimp [j];omega) (fun E=>by unfold b at E;omega)
    · exact wide_admits (n:=j) (by dsimp [j];omega) (fun E=>by unfold b at E;omega)

/-- Each earlier alias occurs as a real predecessor in the bank and
is still external to the wide terminal row after the completion. -/
theorem live_spike {n : ℕ} {D : Pat} (E : child (n+1)=D++[wide (n+1)]) :
    n+1≤(liveExternal D (wide (n+1))).toFinset.card := by
  let j := n+1
  have S := span_succ n
  rw [E] at S
  have Sub : (List.range' 4 (n+1)).toFinset ⊆ (liveExternal D (wide j)).toFinset := by
    intro x X
    obtain ⟨k,K,rfl⟩ := List.mem_range'.mp (List.mem_toFinset.mp X)
    apply List.mem_toFinset.mpr
    unfold liveExternal liveNames
    rw [S]
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      let t := bankRow (4+k) (5+j+k)
      have M : t∈bank j := List.mem_map.mpr ⟨k,List.mem_range.mpr (by unfold j;omega),rfl⟩
      exact ⟨t,List.mem_append_left _ (List.mem_append_right _ M),by simp [t,bankRow]⟩
    · have H : (wide j).1.headD 0=0 := rfl
      rw [decide_eq_true_eq,H,(wide_cut j).1]
      unfold j
      constructor <;> omega
  have Card := Finset.card_le_card Sub
  have Nd : (List.range' 4 (n+1)).Nodup := (show Increasing (List.range' 4 (n+1)) from List.pairwise_lt_range').nodup
  simpa only [List.toFinset_card_of_nodup Nd,List.length_range'] using Card

/-- The number of live external registers needed by the next literal
copy can grow without bound in one M from a valid stable initially
width-six tape. Physical width alone is not the phenomenon. -/
theorem unbounded_live (w : ℕ) :
    ∃ P Q D r, Valid P ∧ Stable P ∧ Bounded 6 P ∧ case P=.M ∧ M P=some Q ∧
      Q=D++[r] ∧ w<(liveExternal D r).toFinset.card ∧
      (∃ T,copied Q=some T) := by
  obtain ⟨D,E⟩ := child_last (w+1)
  exact ⟨input (w+1),child (w+1),D,wide (w+1),input_valid _,input_stable _,input_width _,
    input_tag _,move _,E,lt_of_lt_of_le (Nat.lt_succ_self _) (live_spike E),wide_copyable_succ w⟩

/-- Given any width threshold, an initially width-six actual M
descendant has a next copied call for which *every* same-cut same-copy
replacement exceeds that threshold. No rank premise is used. -/
theorem necessary_spike (w : ℕ) :
    ∃ P D r T, Valid P ∧ Stable P ∧ Bounded 6 P ∧ case P=.M ∧
      M P=some (D++[r]) ∧ copied (D++[r])=some T ∧
      ∀ s,RowAt (D.length+1) s → cutLo s=cutLo r → cutHi s=cutHi r →
        copied (D++[s])=some T → w<s.1.length := by
  obtain ⟨P,Q,D,r,VP,SP,W,K,M,E,L,⟨T,C⟩⟩ := unbounded_live w
  subst Q
  have V := M_valid VP M
  have A : RowAt (D.length+1) r := by simpa using V.rows D.length (by simp)
  have B : 2≤D.length := by
    have H := V.base_len
    simp only [List.length_append,List.length_singleton] at H
    by_contra! H'
    have Z : (D++[r]).length=2 := by simp;omega
    simp only [copied,Z,if_pos rfl] at C
    contradiction
  refine ⟨P,D,r,T,VP,SP,W,K,M,C,?_⟩
  intro s S X Y C'
  have U := width_necessary B A S X Y C C'
  omega

#print axioms necessary_spike
#print axioms input_valid
#print axioms input_stable
#print axioms input_width
#print axioms move
#print axioms req_sorted
#print axioms child_last
#print axioms span_succ
#print axioms wide_copyable_succ
#print axioms live_spike
#print axioms unbounded_live
end LogicUnity.CrossRepo.DotRankWidthCompressionGenerated
