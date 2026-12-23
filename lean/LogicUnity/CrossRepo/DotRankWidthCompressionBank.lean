import LogicUnity.CrossRepo.DotRankWidthCompressionGenerated
import LogicUnity.CrossRepo.DotRankWidthCompressionInternal

namespace LogicUnity.CrossRepo.DotRankWidthCompressionBank
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy
open LogicUnity.CrossRepo.RankWidth (schedule_last)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open DotRankWidthUpperLive (rail pre pre_len pre_valid pre_stable pre_prefix pre_width Bounded bridge drive wake headTape)
open DotRankWidthCompressionNecessary DotRankWidthCompressionInternal DotRankWidthCompressionColumns

/-- Arbitrary stable donor bank, not a fixed row sequence. The only gate is
that every used address before the final alias is one of the declared
registers 0,1,4,...,4+n. No bound on bank length. -/
structure Bank (n : ℕ) (D : Pat) : Prop where
  valid : Valid (pre n++D)
  stable : Stable (pre n++D)
  support : ∀ s∈D,∀ x∈s.1,x<4+n → x=0 ∨ x=1 ∨ 4≤x

def ready (n : ℕ) (D : Pat) := pre n++D
def b (n : ℕ) (D : Pat) : ℕ := 5+n+D.length
def before (n : ℕ) (D : Pat) : Pat :=
  (ready n D++[bridge (b n D)])++[rail (4+n) (b n D+1)]
def input (n : ℕ) (D : Pat) : Pat := before n D++[drive (b n D)]

theorem ready_len (n : ℕ) (D : Pat) : (ready n D).length=b n D-1 := by
  simp [ready,pre_len,b];omega
theorem before_len (n : ℕ) (D : Pat) : (before n D).length=b n D+1 := by
  simp [before,ready_len,b];omega

theorem before_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (before n D) := by
  apply valid_snoc
  · apply valid_snoc K.valid
    refine ⟨?_,by simp [bridge],?_,?_,by simp [bridge,StepAllowed]⟩
    · simp [bridge,Increasing,List.pairwise_cons,b];omega
    · simp [bridge,fromEnd,ready_len,pre_len,b];omega
    · simp [bridge,fromEnd,ready_len,pre_len,b];omega
  · refine ⟨?_,by simp [rail],?_,?_,by simp [rail,StepAllowed]⟩
    · simp [rail,Increasing,List.pairwise_cons,b];omega
    · simp [rail,fromEnd,ready_len,b];omega
    · simp [rail,fromEnd,ready_len,b];omega

theorem input_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (input n D) := by
  apply valid_snoc (before_valid K)
  refine ⟨?_,by simp [drive],?_,?_,by simp [drive,StepAllowed]⟩
  · simp [drive,Increasing,List.pairwise_cons,b];omega
  · simp [drive,fromEnd,before_len]
  · simp [drive,fromEnd,before_len]

theorem before_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (before n D) := by
  intro T r M S
  rcases List.mem_append.mp M with old|last
  · rcases List.mem_append.mp old with old|bridgeM
    · simpa only [before,ready,List.append_assoc] using
        K.stable ([bridge (b n D)]++[rail (4+n) (b n D+1)]++T) r old S
    · obtain rfl := List.mem_singleton.mp bridgeM
      have P : pre 0<+:before n D++T :=
        (pre_prefix (Nat.zero_le n)).trans
          ((List.prefix_append ..).trans ((List.prefix_append ..).trans
            ((List.prefix_append ..).trans (List.prefix_append ..))))
      change inserted (before n D++T) 1 4=[]
      rw [←inserted_prefix (pre_valid 0) P (by decide : 4≤(pre 0).length)]
      decide
  · obtain rfl := List.mem_singleton.mp last
    simp [rail,suitable] at S

theorem input_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (input n D) :=
  stable_append_unsuitable (before_stable K) (by simp [drive,suitable])

theorem input_width {n : ℕ} {D : Pat} (K : Bank n D) (N : Bounded 6 D) : Bounded 6 (input n D) := by
  intro t M
  simp only [input,before,ready,List.mem_append,List.mem_singleton] at M
  rcases M with (((M|M)|rfl)|rfl)|rfl
  · exact pre_width n _ M
  · exact N _ M
  · simp [bridge]
  · simp [rail]
  · simp [drive]

theorem copy_input (n : ℕ) (D : Pat) :
    copied (input n D) = some (before n D ++ [wake (b n D)]) := by
  have G : 5≤b n D := by unfold b;omega
  have L := before_len n D
  rw [input,copied_concat (by omega)]
  have E : ((drive (b n D)).1,(drive (b n D)).2)=drive (b n D) := rfl
  rw [E]
  unfold copiedWith
  have N : ¬ ((drive (b n D)).1.length < (drive (b n D)).2 + 2 ∨
      fromEnd (drive (b n D)).1 ((drive (b n D)).2 + 2) < 1) := by
    simp [drive,fromEnd];omega
  rw [if_neg N]
  have X : fromEnd (drive (b n D)).1 ((drive (b n D)).2+2)=b n D := rfl
  have Y : fromEnd (drive (b n D)).1 ((drive (b n D)).2+1)=b n D+1 := rfl
  rw [X,Y,show b n D+1-b n D=1 by omega]
  change (optMap (fun r : Row×ℕ => (ap r.1 (drive (b n D)).1 2).map (fun z=>(z,r.2)))
    (((before n D++[drive (b n D)]).drop (b n D-1)).take 1)).map (fun z=>(before n D++[drive (b n D)]).dropLast++z)=_
  have K : ((before n D++[drive (b n D)]).drop (b n D-1)).take 1 = [bridge (b n D)] := by
    rw [show b n D-1=(ready n D).length by simp [ready_len,b] <;> omega]
    simp [before,List.append_assoc]
  rw [K,List.dropLast_concat]
  simp (disch:=omega) [drive,ap,fromEnd,optMap,apEntry,bridge,wake,
    List.getElem?_cons_zero,List.getElem?_cons_succ,show b n D≠0 by omega,
    show ¬b n D+1<4 by omega, show 4<b n D by omega, show ¬b n D<3 by omega,
    show ¬b n D+1<3 by omega, show ¬b n D+1<b n D by omega]
  omega

theorem input_tag (n : ℕ) (D : Pat) : case (input n D)=.M := by
  have L := before_len n D
  unfold case
  have A : (input n D).length≠2 := by simp [input,before_len,b]
  rw [if_neg A,copy_input n D,if_neg (by simp),input,kind_concat (by rw [before_len];unfold b;omega)]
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

private theorem before_pred {n : ℕ} {D : Pat} {Q : Pat} (K : before n D<+:Q) :
    predecessor Q (b n D+1)=4+n := by
  have F : b n D+1-1<(before n D).length := by rw [before_len];omega
  obtain ⟨Z,E⟩ := K
  unfold predecessor
  rw [←E,List.getD_append _ _ _ _ F,show b n D+1-1=(ready n D++[bridge (b n D)]).length by simp [b,ready_len] <;> omega]
  simp [before,rail,nodeRow,fromEnd,b]

theorem inserted_length {n : ℕ} {D : Pat} {Q : Pat} (K : before n D<+:Q) :
    (inserted Q 1 (b n D+1)).length=n+1 := by
  have K' : pre n<+:Q := ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))).trans K
  have B : b n D+1≠0 := by unfold b;omega
  have E : (chainXs Q 1 (b n D+1) (b n D+1)).length=n+3 := by
    change (if 1<b n D+1 then (b n D+1)::chainXs Q 1 (b n D) (predecessor Q (b n D+1)) else [b n D+1]).length=n+3
    rw [if_pos (by unfold b;omega),before_pred K,List.length_cons,
      chain_length K' (by unfold b;omega)]
  simp [inserted,List.length_dropLast,E]

def req (n : ℕ) (D : Pat) : Row := inserted (before n D++[wake (b n D)]) 1 (b n D+1)

def child (n : ℕ) (D : Pat) : Pat :=
  before n D ++ compBlock (wake (b n D)) (b n D+2) ((req n D).insertionSort (·≤·))

theorem req_length (n : ℕ) (D : Pat) : (req n D).length=n+1 :=
  inserted_length (List.prefix_append ..)

theorem full_wake (n : ℕ) (D : Pat) :
    fullcomp (before n D++[wake (b n D)]) ((before n D).length+1)=child n D := by
  let r := wake (b n D)
  let i := (before n D).length
  have A : (before n D++[r])[i]?=some r := by simp [i]
  have B : req n D ≠ [] := by
    intro E
    have L := req_length n D
    simp [E] at L
  unfold fullcomp
  rw [Nat.add_sub_cancel,A]
  change comp (before n D++[r]) (i+1) (req n D)=_
  rw [splice_relation i A B]
  have E : (before n D++[r]).drop (i+1)=[] := by
    rw [show i+1=(before n D++[r]).length by simp [i],List.drop_length]
  unfold splice child
  rw [E,List.map_nil,List.append_nil]
  dsimp [i,r]
  rw [List.take_left,before_len]

theorem move {n : ℕ} {D : Pat} (K : Bank n D) : M (input n D)=some (child n D) := by
  rw [M,copy_input,Option.map_some]
  change some (finish (before n D++[wake (b n D)]) (schedule (before n D++[wake (b n D)])))=_
  rw [schedule_last _ _ (by simp [wake,suitable])]
  unfold finish
  rw [List.foldl_cons,full_wake]
  exact congrArg some (finish_before_cut (before_stable K) (fun _=>schedule_hit))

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

theorem req_exact (n : ℕ) (D : Pat) : req n D=(List.range' 4 (n+1)).reverse := by
  let Q := before n D++[wake (b n D)]
  have K : before n D<+:Q := List.prefix_append ..
  have K' : pre n<+:Q := ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..))).trans K
  have E : chainXs Q 1 (b n D+1) (b n D+1)=(b n D+1)::((List.range' 4 (n+1)).reverse++[1]) := by
    change (if 1<b n D+1 then (b n D+1)::chainXs Q 1 (b n D) (predecessor Q (b n D+1)) else [b n D+1])=_
    rw [if_pos (by unfold b;omega),before_pred K,chain_exact K' (by unfold b;omega)]
  change ((chainXs Q 1 (b n D+1) (b n D+1)).drop 1).dropLast=_
  rw [E]
  simp

theorem req_sorted (n : ℕ) (D : Pat) :
    (req n D).insertionSort (·≤·)=List.range' 4 (n+1) := by
  apply List.Perm.eq_of_pairwise (le:= (·≤·)) (fun a b _ _ A B=>Nat.le_antisymm A B)
  · exact List.pairwise_insertionSort ..
  · apply List.pairwise_iff_getElem.mpr
    intro i j I J H
    simp [List.getElem_range']
    omega
  · rw [req_exact]
    exact (List.perm_insertionSort ..).trans (List.reverse_perm _)

def wide (n : ℕ) (D : Pat) : Row×ℕ :=
  ([0,1]++List.range' 4 (n+1)++[b n D+1,b n D+2]++List.range' (b n D+3) (n+2), n+3)

theorem child_last (n : ℕ) (D : Pat) : ∃ Z, child n D=Z++[wide n D] := by
  rw [child,req_sorted]
  refine ⟨before n D++(List.range (n+1)).map (fun k=>
    (completedCore (wake (b n D)) ((List.range' 4 (n+1)).take (k+1))++
      List.range' (b n D+3) (k+1),2+k+1)),?_⟩
  simp only [compBlock,List.length_range',List.append_assoc]
  simp [wide,completedCore,wake,List.append_assoc,show 1+(2+b n D)=3+b n D by omega,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

private theorem wide_cut (n : ℕ) (D : Pat) :
    cutLo (wide n D)=4+n ∧ cutHi (wide n D)=b n D+1 := by
  have E : (wide n D).1.length=7+2*n := by simp [wide];omega
  have L : (wide n D).2=n+3 := rfl
  have Shape : (wide n D).1 = ([0,1]++List.range' 4 (n+1))++([b n D+1,b n D+2]++List.range' (b n D+3) (n+2)) := by simp [wide,List.append_assoc]
  unfold cutLo cutHi fromEnd
  rw [E,L,show 7+2*n-(n+3+2)=2+n by omega,show 7+2*n-(n+3+1)=2+(n+1) by omega,Shape]
  constructor
  · change (([0,1]++List.range' 4 (n+1))++([b n D+1,b n D+2]++List.range' (b n D+3) (n+2))).getD (2+n) 0=_
    rw [List.getD_append _ _ _ _ (by simp;omega)]
    rw [List.getD_append_right _ _ _ _ (by simp),show 2+n-([0,1] : Row).length=n by simp]
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_range']
    simp
  · change (([0,1]++List.range' 4 (n+1))++([b n D+1,b n D+2]++List.range' (b n D+3) (n+2))).getD (2+(n+1)) 0=_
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

private theorem wide_admits {n t : ℕ} {D : Pat} (A : t≤b n D+1)
    (B : t<4+n → t∈(wide n D).1) : ∃ v, apEntry (wide n D).1 (wide n D).2 t=some v := by
  have ⟨X,Y⟩ := wide_cut n D
  change fromEnd (wide n D).1 ((wide n D).2+2)=_ at X
  change fromEnd (wide n D).1 ((wide n D).2+1)=_ at Y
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



theorem span_succ (n : ℕ) (D : Pat) :
    spanRows (child (n+1) D) (wide (n+1) D)=
      [rail (4+n) (5+n)]++D++[bridge (b (n+1) D)] := by
  let j := n+1
  change spanRows (child j D) (wide j D)=_
  have Lo := (wide_cut j D).1
  have Hi := (wide_cut j D).2
  unfold spanRows
  rw [Lo,Hi,show 4+j-1=(pre n).length by simp [j,pre_len],
    show b j D+1-(4+j)=D.length+2 by unfold b;omega]
  have E : pre j=pre n++[rail (4+n) (5+n)] := rfl
  unfold child before ready
  rw [E]
  let U := [rail (4+n) (5+n)]++D++[bridge (b j D)]
  have L : U.length=D.length+2 := by simp [U]
  have A : ((((pre n++[rail (4+n) (5+n)])++D)++[bridge (b j D)])++[rail (4+j) (b j D+1)]) ++
      compBlock (wake (b j D)) (b j D+2) ((req j D).insertionSort (·≤·)) =
      pre n++U++([rail (4+j) (b j D+1)]++compBlock (wake (b j D)) (b j D+2) ((req j D).insertionSort (·≤·))) := by
    simp [U,List.append_assoc]
  rw [A,List.append_assoc,List.drop_left,←L,List.take_left]

private theorem alias_mem {n j : ℕ} {D : Pat} (H : j<n+1) : 4+j∈(wide n D).1 := by
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_range'.2 ⟨j,H,by simp⟩)))

/-- Every address in the declared bank has a total partial application
under the actual generated wide caller. No other names are silently
assumed available. -/
theorem bank_admits {n : ℕ} {D : Pat} (K : Bank (n+1) D)
    {p : Row×ℕ} (M : p∈D) {x : ℕ} (X : x∈p.1) :
    ∃ y,apEntry (wide (n+1) D).1 (wide (n+1) D).2 x=some y := by
  obtain ⟨j,J,E⟩ := List.getElem_of_mem (List.mem_append_right (pre (n+1)) M)
  have T := K.valid.rows j J
  rw [E] at T
  have L := T.entry_le X
  have B : x≤b (n+1) D+1 := by simp [pre_len,b,List.length_append] at J;unfold b;omega
  apply wide_admits B
  intro H
  rcases K.support p M x X H with rfl|rfl|F
  · simp [wide]
  · simp [wide]
  · have G : x=4+(x-4) := by omega
    rw [G]
    exact alias_mem (by omega)

theorem wide_copyable {n : ℕ} {D : Pat} (K : Bank (n+1) D) :
    ∃ Q,copied (child (n+1) D)=some Q := by
  let j := n+1
  obtain ⟨Z,E⟩ := child_last j D
  have Lo := (wide_cut j D).1
  have Hi := (wide_cut j D).2
  have B : Z.length≠1 := by
    have K' : before j D<+:child j D := List.prefix_append ..
    have T := K'.length_le
    rw [E,before_len] at T
    simp only [List.length_append,List.length_singleton] at T
    unfold b at T
    omega
  rw [E]
  apply exists_copy B (by simp [wide];omega) (by rw [Lo];omega)
  have Sp := span_succ n D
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
  · exact bank_admits K M T
  · simp only [bridge,List.mem_cons,List.not_mem_nil,or_false] at T
    rcases T with rfl|rfl|rfl|rfl|rfl
    · exact wide_admits (by unfold b;omega) (fun _=>by simp [wide])
    · exact wide_admits (by unfold b;omega) (fun _=>by simp [wide])
    · exact wide_admits (by unfold b;omega) (fun _=>alias_mem (n:=j) (j:=0) (by omega))
    · exact wide_admits (n:=j) (by dsimp [j];omega) (fun E=>by unfold b at E;omega)
    · exact wide_admits (n:=j) (by dsimp [j];omega) (fun E=>by unfold b at E;omega)


def dataPairs (n : ℕ) (D : Pat) : Pairs :=
  [(0,b n D+1),(1,b n D+2)]++(List.range n).map (fun j=>(4+j,b n D+3+j))

theorem wide_rig (n : ℕ) (D : Pat) :
    wide n D=rig (dataPairs n D) [4+n] (b n D+3+n) := by
  have X : lefts (dataPairs n D)=[0,1]++List.range' 4 n := by
    simp only [lefts,dataPairs,List.map_append,List.map_cons,List.map_nil,List.map_map,List.range'_eq_map_range,Nat.add_comm]
    rfl
  have Y : rights (dataPairs n D)=[b n D+1,b n D+2]++List.range' (b n D+3) n := by
    simp only [rights,dataPairs,List.map_append,List.map_cons,List.map_nil,List.map_map,List.range'_eq_map_range,Nat.add_comm]
    rfl
  have Z : (dataPairs n D).length=n+2 := by simp [dataPairs]
  unfold wide rig
  rw [X,Y,Z]
  refine Prod.ext ?_ (by simp)
  rw [List.range'_concat,show n+2=(n+1)+1 by omega,List.range'_concat,List.range'_concat]
  simp [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem wide_at {n : ℕ} {D : Pat} (K : Bank n D) :
    RowAt (b n D+3+n) (wide n D) := by
  have V := M_valid (input_valid K) (move K)
  obtain ⟨Z,E⟩ := child_last n D
  have L : (child n D).length=b n D+3+n := by
    unfold child
    rw [List.length_append,before_len,comp_block_length,(List.perm_insertionSort ..).length_eq,req_length]
    omega
  have W : RowAt (Z.length+1) (wide n D) := by
    rw [E] at V
    simpa using V.rows Z.length (by simp)
  rw [E,List.length_append,List.length_singleton] at L
  exact L ▸ W

theorem register_zero {n : ℕ} {D : Pat} (K : Bank n D) :
    apEntry (wide n D).1 (wide n D).2 0=some (b n D+1) := by
  have V := wide_at K
  rw [wide_rig] at V ⊢
  apply pair_image V
  simp [dataPairs]

theorem register_one {n : ℕ} {D : Pat} (K : Bank n D) :
    apEntry (wide n D).1 (wide n D).2 1=some (b n D+2) := by
  have V := wide_at K
  rw [wide_rig] at V ⊢
  apply pair_image V
  simp [dataPairs]

/-- All declared alias registers, not merely a chosen finite subset,
are written into the consecutive fresh receiver slots by one real
generated wide caller. -/
theorem register_alias {n : ℕ} {D : Pat} (K : Bank n D) {j : ℕ} (J : j≤n) :
    apEntry (wide n D).1 (wide n D).2 (4+j)=some (b n D+3+j) := by
  have V := wide_at K
  rcases J.eq_or_lt with E|L
  · subst j
    have C := wide_cut n D
    have A := entry_affine V.increasing V.step_fits
      (show cutLo (wide n D)≤4+n by rw [C.1]) (show 4+n≤cutHi (wide n D) by rw [C.2];unfold b;omega)
    rw [V.own] at A
    change apEntry (wide n D).1 (wide n D).2 (4+n)=some ((b n D+3+n)+(4+n)-cutLo (wide n D)) at A
    rw [C.1] at A
    convert A using 2 <;> omega
  · rw [wide_rig] at V ⊢
    apply pair_image V
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr L,rfl⟩)


def registerMove (n : ℕ) (D : Pat) (x : ℕ) : ℕ :=
  if x=0 then b n D+1 else if x=1 then b n D+2 else b n D-1+x

theorem bank_action {n : ℕ} {D : Pat} (K : Bank (n+1) D)
    {s : Row×ℕ} (S : s∈D) {x : ℕ} (X : x∈s.1) :
    apEntry (wide (n+1) D).1 (wide (n+1) D).2 x=some (registerMove (n+1) D x) := by
  by_cases A : x=0
  · subst x
    simpa [registerMove] using register_zero K
  by_cases B : x=1
  · subst x
    simpa [registerMove] using register_one K
  by_cases L : x<4+(n+1)
  · have E := K.support s S x X L
    have F : 4≤x := E.resolve_left A |>.resolve_left B
    have J : x-4≤n+1 := by omega
    have T := register_alias K J
    have Eq : 4+(x-4)=x := by omega
    rw [Eq] at T
    simp only [registerMove,if_neg A,if_neg B]
    convert T using 2
    have X := (show 0 < b (n+1) D by unfold b;omega)
    omega
  · have V := wide_at K
    obtain ⟨j,J,E⟩ := List.getElem_of_mem (List.mem_append_right (pre (n+1)) S)
    have R := K.valid.rows j J
    rw [E] at R
    have L' := R.entry_le X
    have H : x≤b (n+1) D+1 := by simp [pre_len,List.length_append] at J;unfold b;omega
    have C := wide_cut (n+1) D
    have T := entry_affine V.increasing V.step_fits
      (show cutLo (wide (n+1) D)≤x by rw [C.1];omega)
      (show x≤cutHi (wide (n+1) D) by rw [C.2];exact H)
    rw [V.own] at T
    change apEntry (wide (n+1) D).1 (wide (n+1) D).2 x=
      some ((b (n+1) D+3+(n+1))+x-cutLo (wide (n+1) D)) at T
    rw [C.1] at T
    simp only [registerMove,if_neg A,if_neg B]
    convert T using 2
    have X := (show 0 < b (n+1) D by unfold b;omega)
    omega

theorem image_bank {n : ℕ} {D : Pat} (K : Bank (n+1) D) :
    D.map (imageRow (wide (n+1) D))=D.map (fun s=>(s.1.map (registerMove (n+1) D),s.2)) := by
  apply List.map_congr_left
  intro s S
  apply Prod.ext
  · change s.1.map (imageEntry (wide (n+1) D))=s.1.map (registerMove (n+1) D)
    apply List.map_congr_left
    intro x X
    simp [imageEntry,bank_action K S X]
  · rfl

/-- The generator copies an arbitrary bank, with the exact fresh
register action. The new bank occurs literally in the copied tape,
not in an ordinal quotient. -/
theorem actual_bank_replay {n : ℕ} {D : Pat} (K : Bank (n+1) D) :
    ∃ Z Q, child (n+1) D=Z++[wide (n+1) D] ∧ copied (child (n+1) D)=some Q ∧
      Q=Z++[imageRow (wide (n+1) D) (rail (4+n) (5+n))]++
        D.map (fun s=>(s.1.map (registerMove (n+1) D),s.2))++
        [imageRow (wide (n+1) D) (bridge (b (n+1) D))] := by
  obtain ⟨Z,E⟩ := child_last (n+1) D
  obtain ⟨Q,C⟩ := wide_copyable K
  have B : 2≤Z.length := by
    have P : before (n+1) D<+:child (n+1) D := List.prefix_append ..
    have L := P.length_le
    rw [E,before_len,List.length_append,List.length_singleton] at L
    unfold b at L
    omega
  have C' : copied (Z++[wide (n+1) D])=some Q := E ▸ C
  obtain ⟨T,M,F⟩ := copy_data B C'
  let S := spanRows (Z++[wide (n+1) D]) (wide (n+1) D)
  have R := optMap_rel _ M
  have Eq : T=S.map (imageRow (wide (n+1) D)) := by
    apply List.ext_getElem (by simp [S,R.length_eq])
    intro j J J'
    have J'' : j<S.length := by simpa using J'
    have X := R.get J'' J
    change remap (wide (n+1) D) S[j]=some T[j] at X
    rw [List.getElem_map]
    exact (remap_image X).1.symm
  refine ⟨Z,Q,E,C,?_⟩
  rw [F,Eq]
  change Z++(spanRows (Z++[wide (n+1) D]) (wide (n+1) D)).map _=_
  rw [←E,span_succ,List.map_append,List.map_append,List.map_singleton,List.map_singleton,image_bank K,List.append_assoc,List.append_assoc]
  simp only [List.append_assoc]

#print axioms input_valid
#print axioms input_width
#print axioms move
#print axioms req_sorted
#print axioms child_last
#print axioms span_succ
#print axioms bank_admits
#print axioms wide_copyable
#print axioms register_zero
#print axioms register_one
#print axioms register_alias
#print axioms bank_action
#print axioms actual_bank_replay
end LogicUnity.CrossRepo.DotRankWidthCompressionBank
