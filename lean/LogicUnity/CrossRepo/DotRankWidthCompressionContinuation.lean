import LogicUnity.CrossRepo.DotRankWidthCompressionContinuationCore
namespace LogicUnity.CrossRepo.DotRankWidthCompressionContinuation
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 RawBLPWellFormed RawOrderedCopy
open RawCompletionTransport RawCompletionLocality RawCompletionPrefix RawAncestrySignatures
open RawPersistentPrefix RawStableCopy RawFrozenSuffixCopy RawStableFrontier RawTransientClosure
open LogicUnity.CrossRepo.RankWidth (schedule_last)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.Lanes.AstraA6.BlockAmplification
open DotRankWidthUpperLive (rail pre pre_len pre_valid pre_stable pre_prefix pre_width Bounded bridge headTape)
open DotRankWidthCompressionBank (Bank ready b ready_len)

def block (n : ℕ) (D : Pat) : Pat :=
  compBlock (wake (b n D)) (b n D+3) ((req n D).insertionSort (·≤·))

def child (n : ℕ) (D : Pat) : Pat :=
  before n D++block n D++[nodeRow (b n D+3) (b n D+n+5)]

theorem block_len (n : ℕ) (D : Pat) : (block n D).length=n+2 := by
  unfold block
  rw [comp_block_length,(List.perm_insertionSort ..).length_eq,req_length]

theorem full_wake (n : ℕ) (D : Pat) :
    fullcomp (copiedBank n D) ((before n D).length+1)=child n D := by
  let i := (before n D).length
  let r := wake (b n D)
  let t := nodeRow (b n D+3) (b n D+4)
  have A : (copiedBank n D)[i]?=some r := by simp [copiedBank,i,r,List.append_assoc]
  have B : req n D≠[] := by
    intro Y
    have X := req_length n D
    rw [Y] at X
    simp at X
  unfold fullcomp
  rw [Nat.add_sub_cancel,A]
  change comp (copiedBank n D) (i+1) (req n D)=_
  rw [splice_relation i A B]
  have Left : (copiedBank n D).take i=before n D := by simp [copiedBank,i,List.append_assoc]
  have Right : (copiedBank n D).drop (i+1)=[t] := by
    unfold copiedBank
    rw [show i+1=(before n D++[r]).length by simp [i]]
    exact List.drop_left
  unfold splice
  rw [Left,Right,List.map_singleton]
  dsimp only [i,r]
  rw [before_len]
  change before n D++block n D++[laterRow _ ((req n D).insertionSort (·≤·)).length t]=_
  have E : ((req n D).insertionSort (·≤·)).length=n+1 :=
    (List.perm_insertionSort ..).length_eq.trans (req_length n D)
  rw [E]
  have Shift : laterRow (b n D+3) (n+1) t=nodeRow (b n D+3) (b n D+n+5) := by
    have X : b n D+3≠0 := by unfold b;omega
    unfold t
    simp only [laterRow,nodeRow,X,if_false,List.map_cons,List.map_nil,bump,
      if_neg (show ¬ b n D+3<0 by omega),if_neg (show ¬ b n D+3<1 by omega),
      if_neg (show ¬ b n D+3<2 by omega),if_neg (Nat.lt_irrefl _),
      if_pos (show b n D+3<b n D+4 by omega),
      if_pos (show b n D+3<b n D+4+1 by omega)]
    rw [show b n D+4+(n+1)=b n D+n+5 by omega,
      show b n D+4+1+(n+1)=b n D+n+5+1 by omega]
  rw [Shift]
  rfl

private theorem schedule_unsuitable (P : Pat) (r : Row×ℕ) (N : suitable r.1=false) :
    schedule (P++[r])=schedule P := by
  have E := schedule_inflated P [r] 0
  have L : Lift 0 [r]=[r] := BOPath.Above.lift_id 3 [r]
  have S : schedule [r]=[] := by simp [schedule,N]
  rw [L,S,List.map_nil,List.nil_append] at E
  exact E

theorem move {n : ℕ} {D : Pat} (K : Bank n D) : M (input n D)=some (child n D) := by
  rw [M,copy_input,Option.map_some]
  change some (finish (copiedBank n D) (schedule (copiedBank n D)))=_
  have E : schedule (copiedBank n D)=(before n D).length::schedule (before n D) := by
    unfold copiedBank
    rw [schedule_unsuitable _ _ (by simp [nodeRow,suitable,show b n D+3≠0 by unfold b;omega])]
    exact schedule_last _ _ (by simp [wake,suitable])
  rw [E,finish,List.foldl_cons,full_wake]
  have F := finish_before_cut (D:=block n D++[nodeRow (b n D+3) (b n D+n+5)]) (before_stable K)
    (is:=schedule (before n D)) (fun _=>schedule_hit)
  simpa only [child,finish,List.append_assoc] using congrArg some F

theorem child_valid {n : ℕ} {D : Pat} (K : Bank n D) : Valid (child n D) :=
  M_valid (input_valid K) (move K)

theorem child_limit {n : ℕ} {D : Pat} (K : Bank n D) : case (child n D)=.limit := by
  obtain ⟨R,E⟩ := (before_valid K).starts
  unfold child
  rw [←E,List.append_assoc base R,case_node]
  simp [show b n D+3≠0 by unfold b;omega]

/-- One generated bank of wide rows is retained under a native limit
continuation in the actual M child. Every E choice then repeats the
entire bank with its wide data rows and fresh receiver slots. -/
theorem child_E {n : ℕ} {D : Pat} (K : Bank n D) (m : ℕ) :
    E (child n D) m=some (before n D++RawTransientClosure.copies (b n D+3) (block n D) (2^m)) := by
  have V := child_valid K
  have L : 2<(child n D).length := by simp [child,before_len,block_len,b];omega
  have P : Valid (before n D++block n D) := by
    simpa only [child,List.dropLast_concat] using V.dropLast L
  have H : (before n D).length+1=b n D+3 := by rw [before_len]
  have B : ∀ t∈block n D,∀ x∈t.1,x≤b n D+3+(block n D).length := by
    intro t T x X
    obtain ⟨j,J,E⟩ := List.getElem_of_mem T
    have R := P.rows ((before n D).length+j) (by simp;omega)
    rw [List.getElem_append_right (by omega)] at R
    simp only [Nat.add_sub_cancel_left] at R
    rw [E] at R
    have Z := R.entry_le X
    omega
  have Pos : 0<(block n D).length := by rw [block_len];omega
  unfold child
  rw [E_suffix H (by unfold b;omega) Pos B,RawTransientClosure.layout_copies]


def wideCell (n : ℕ) (D : Pat) : Row×ℕ :=
  ([0,1]++List.range' 4 (n+1)++[b n D+2,b n D+3]++
      List.range' (b n D+4) (n+2),n+3)

theorem block_last (n : ℕ) (D : Pat) : ∃ Z,block n D=Z++[wideCell n D] := by
  rw [block,req_sorted]
  refine ⟨(List.range (n+1)).map (fun k=>
    (completedCore (wake (b n D)) ((List.range' 4 (n+1)).take (k+1))++
      List.range' (b n D+4) (k+1),2+k+1)),?_⟩
  simp only [compBlock,List.length_range']
  simp [wideCell,completedCore,wake,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,show 1+(3+b n D)=4+b n D by omega]

theorem wideCell_width (n : ℕ) (D : Pat) : (wideCell n D).1.length=7+2*n := by
  simp [wideCell];omega

def countWide (w : ℕ) (P : Pat) : ℕ := (P.filter (fun r=>w<r.1.length)).length
theorem count_append (w : ℕ) (P Q : Pat) :
    countWide w (P++Q)=countWide w P+countWide w Q := by simp [countWide]

theorem count_map (w : ℕ) (f : ℕ→ℕ) (P : Pat) :
    countWide w (P.map (mapRow f))=countWide w P := by
  unfold countWide
  rw [List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro s S
  simp [Function.comp_apply,mapRow]

theorem count_copies {a w : ℕ} {P : Pat} (N : 1≤countWide w P) (k : ℕ) :
    k≤countWide w (RawTransientClosure.copies a P k) := by
  induction k with
  | zero => simp [countWide,RawTransientClosure.copies]
  | succ k IH =>
    rw [RawTransientClosure.copies,count_append,count_map]
    omega

/-- At width-six input, the generated M child has a limit continuation
whose arbitrary dyadic expansion retains an unbounded number of actual
wide control cells in a single call. Not a sequence of independent
rank calculations. -/
theorem repeated_wide {n : ℕ} {D : Pat} (K : Bank n D) (m : ℕ) :
    ∃ Q, E (child n D) m=some Q ∧ 2^m≤countWide (6+2*n) Q := by
  refine ⟨before n D++RawTransientClosure.copies (b n D+3) (block n D) (2^m),child_E K m,?_⟩
  obtain ⟨Z,E⟩ := block_last n D
  have N : 1≤countWide (6+2*n) (block n D) := by
    rw [E,count_append]
    simp [countWide,wideCell_width]
  have G := count_copies (a:=b n D+3) N (2^m)
  rw [count_append]
  omega

#print axioms input_valid
#print axioms input_stable
#print axioms input_width
#print axioms copy_input
#print axioms req_sorted
#print axioms move
#print axioms child_limit
#print axioms child_E
#print axioms repeated_wide
end LogicUnity.CrossRepo.DotRankWidthCompressionContinuation
