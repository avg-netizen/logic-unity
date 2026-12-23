import LogicUnity.CrossRepo.DotRankWidthCompressionBank
import LogicUnity.CrossRepo.RawFrozenSuffixMoves
import LogicUnity.CrossRepo.RankWidthSweep

namespace LogicUnity.CrossRepo.DotRankWidthCompressionContinuation
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy RawStableFrontier RawTransientClosure
open LogicUnity.CrossRepo.RankWidth (schedule_last)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.Lanes.AstraA6.BlockAmplification
open DotRankWidthUpperLive (rail pre pre_len pre_valid pre_stable pre_prefix pre_width Bounded bridge headTape)
open DotRankWidthCompressionBank (Bank ready b ready_len)

def mid (n : ℕ) (D : Pat) := ready n D++[bridge (b n D)]
def before (n : ℕ) (D : Pat) :=
  (mid n D++[nodeRow (b n D) (b n D+1)])++[rail (4+n) (b n D+2)]
def drive (x : ℕ) : Row×ℕ := ([3,4,x,x+2,x+3,x+4],2)
def wake (x : ℕ) : Row×ℕ := ([0,1,x+2,x+3,x+4],2)
def input (n : ℕ) (D : Pat) := before n D++[drive (b n D)]
def copiedBank (n : ℕ) (D : Pat) :=
  (before n D++[wake (b n D)])++[nodeRow (b n D+3) (b n D+4)]

theorem mid_len (n : ℕ) (D : Pat) : (mid n D).length=b n D := by
  simp [mid,ready_len,b];omega
theorem before_len (n : ℕ) (D : Pat) : (before n D).length=b n D+2 := by
  simp [before,mid_len]

private theorem mid_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (mid n D) := by
  have V := DotRankWidthCompressionBank.before_valid K
  have E := V.dropLast (by rw [DotRankWidthCompressionBank.before_len];unfold b;omega)
  simpa only [DotRankWidthCompressionBank.before,List.dropLast_concat,mid] using E

private theorem mid_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (mid n D) :=
  stable_prefix (DotRankWidthCompressionBank.before_valid K)
    (DotRankWidthCompressionBank.before_stable K) (List.prefix_append ..)

private theorem node_at {x i : ℕ} (H : 3≤x) (L : x < i) : RowAt i (nodeRow x i) := by
  have N : x≠0 := by omega
  refine ⟨?_,by simp [nodeRow,N],by simp [nodeRow,N,fromEnd],by simp [nodeRow,N,fromEnd],by simp [nodeRow,N,StepAllowed]⟩
  simp [nodeRow,N,Increasing,List.pairwise_cons];omega

theorem before_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (before n D) := by
  apply valid_snoc
  · apply valid_snoc (mid_valid K)
    rw [mid_len]
    exact node_at (by unfold b;omega) (by omega)
  · refine ⟨?_,by simp [rail],?_,?_,by simp [rail,StepAllowed]⟩
    · simp [rail,Increasing,List.pairwise_cons,b];omega
    · simp [rail,fromEnd,mid_len]
    · simp [rail,fromEnd,mid_len]

theorem input_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (input n D) := by
  apply valid_snoc (before_valid K)
  refine ⟨?_,by simp [drive],?_,?_,by simp [drive,StepAllowed]⟩
  · simp [drive,Increasing,List.pairwise_cons,b];omega
  · simp [drive,fromEnd,before_len]
  · simp [drive,fromEnd,before_len]

theorem before_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (before n D) := by
  apply stable_append_unsuitable _ (by simp [rail,suitable])
  exact stable_append_unsuitable (mid_stable K) (by simp [nodeRow,suitable,show b n D≠0 by unfold b;omega])

theorem input_stable {n : ℕ} {D : Pat} (K : Bank n D) : Stable (input n D) :=
  stable_append_unsuitable (before_stable K) (by simp [drive,suitable])

theorem input_width {n : ℕ} {D : Pat} (N : Bounded 6 D) : Bounded 6 (input n D) := by
  intro t M
  simp only [input,before,mid,ready,List.mem_append,List.mem_singleton] at M
  rcases M with ((((M|M)|rfl)|rfl)|rfl)|rfl
  · exact pre_width n _ M
  · exact N _ M
  · simp [bridge]
  · simp [nodeRow,show b n D≠0 by unfold b;omega]
  · simp [rail]
  · simp [drive]

/-- One narrow copier copies TWO rows: a suitable bridge and a
native continuation. The bridge opens but the continuation remains
an ordinary link to the first inserted row of its completion block. -/
theorem copy_input (n : ℕ) (D : Pat) : copied (input n D)=some (copiedBank n D) := by
  have L := before_len n D
  have G : 5≤b n D := by unfold b;omega
  rw [input,copied_concat (by omega)]
  have E : ((drive (b n D)).1,(drive (b n D)).2)=drive (b n D) := rfl
  rw [E]
  unfold copiedWith
  have N : ¬ ((drive (b n D)).1.length < (drive (b n D)).2+2 ∨
    fromEnd (drive (b n D)).1 ((drive (b n D)).2+2)<1) := by simp [drive,fromEnd];omega
  rw [if_neg N]
  have X : fromEnd (drive (b n D)).1 ((drive (b n D)).2+2)=b n D := rfl
  have Y : fromEnd (drive (b n D)).1 ((drive (b n D)).2+1)=b n D+2 := rfl
  rw [X,Y,show b n D+2-b n D=2 by omega]
  change (optMap (fun r : Row×ℕ => (ap r.1 (drive (b n D)).1 2).map (fun z=>(z,r.2)))
    (((before n D++[drive (b n D)]).drop (b n D-1)).take 2)).map
      (fun z=>(before n D++[drive (b n D)]).dropLast++z)=_
  have Span : ((before n D++[drive (b n D)]).drop (b n D-1)).take 2=
      [bridge (b n D),nodeRow (b n D) (b n D+1)] := by
    rw [show b n D-1=(ready n D).length by rw [ready_len]]
    simp [before,mid,List.append_assoc]
  rw [Span,List.dropLast_concat]
  simp (disch:=omega) [drive,ap,fromEnd,optMap,apEntry,bridge,wake,nodeRow,copiedBank,
    List.getElem?_cons_zero,List.getElem?_cons_succ,List.append_assoc,
    show b n D≠0 by omega,show b n D+3≠0 by omega]
  simp [show ¬b n D+2<4 by omega,show 4<b n D by omega,
    show ¬b n D<3 by omega,show ¬b n D+1<3 by omega,
    show ¬b n D+1+1<3 by omega,show ¬b n D+1+1<b n D by omega,
    show b n D+3+(b n D+1)-b n D=b n D+4 by omega,
    show b n D+3+(b n D+1+1)-b n D=b n D+4+1 by omega]

theorem input_tag (n : ℕ) (D : Pat) : case (input n D)=.M := by
  unfold case
  have A : (input n D).length≠2 := by simp [input,before_len,b]
  rw [if_neg A,copy_input,if_neg (by simp),input,kind_concat (by rw [before_len];unfold b;omega)]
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


private theorem before_pred {n : ℕ} {D Q : Pat} (K : before n D<+:Q) :
    predecessor Q (b n D+2)=4+n := by
  have F : b n D+2-1<(before n D).length := by rw [before_len];omega
  obtain ⟨Z,E⟩ := K
  unfold predecessor
  rw [←E,List.getD_append _ _ _ _ F,
    show b n D+2-1=(mid n D++[nodeRow (b n D) (b n D+1)]).length by simp [mid_len]]
  simp [before,rail,fromEnd]

def req (n : ℕ) (D : Pat) := inserted (copiedBank n D) 1 (b n D+2)
theorem req_exact (n : ℕ) (D : Pat) : req n D=(List.range' 4 (n+1)).reverse := by
  let Q := copiedBank n D
  have K : before n D<+:Q := (List.prefix_append ..).trans (List.prefix_append ..)
  have K' : pre n<+:Q := ((List.prefix_append ..).trans ((List.prefix_append ..).trans
    ((List.prefix_append ..).trans (List.prefix_append ..)))).trans K
  have E : chainXs Q 1 (b n D+2) (b n D+2)=
      (b n D+2)::((List.range' 4 (n+1)).reverse++[1]) := by
    change (if 1<b n D+2 then (b n D+2)::chainXs Q 1 (b n D+1) (predecessor Q (b n D+2)) else [b n D+2])=_
    rw [if_pos (by unfold b;omega),before_pred K,chain_exact K' (by unfold b;omega)]
  change ((chainXs Q 1 (b n D+2) (b n D+2)).drop 1).dropLast=_
  rw [E]
  simp

theorem req_sorted (n : ℕ) (D : Pat) :
    (req n D).insertionSort (·≤·)=List.range' 4 (n+1) := by
  apply List.Perm.eq_of_pairwise (le:= (·≤·)) (fun a b _ _ A B=>Nat.le_antisymm A B)
  · exact List.pairwise_insertionSort ..
  · exact (show Increasing (List.range' 4 (n+1)) from List.pairwise_lt_range').imp (fun h=>h.le)
  · rw [req_exact]
    exact (List.perm_insertionSort ..).trans (List.reverse_perm _)


theorem req_length (n : ℕ) (D : Pat) : (req n D).length=n+1 := by rw [req_exact];simp

#print axioms input_valid
#print axioms input_stable
#print axioms input_width
#print axioms copy_input
#print axioms req_sorted
end LogicUnity.CrossRepo.DotRankWidthCompressionContinuation
