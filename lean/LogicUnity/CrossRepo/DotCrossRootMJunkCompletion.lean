import LogicUnity.CrossRepo.DotCrossRootMJunkActual
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

theorem padFrom_headD (f : ℕ → ℕ) (j : ℕ) {R : Pat} (ne : R≠[]) :
    (padFrom f j R).getD 0 ([],0)=padRow f j (R.getD 0 ([],0)) := by
  cases R with
  | nil=>contradiction
  | cons r R=>rfl

theorem padFrom_getD_live {f : ℕ → ℕ} (inc : StrictMono f) (one : f 1=1)
    {P : Pat} {x : ℕ} (pos : 0 < x) (fit : x ≤ P.length) :
    (padFrom f 1 P).getD (f x-1) ([],0)=padRow f x (P.getD (x-1) ([],0)) := by
  have d : (padFrom f 1 P).drop (f x-1)=padFrom f x (P.drop (x-1)) := by
    have q := padFrom_drop inc 1 P (show x-1 ≤ P.length by omega)
    simpa [one,show 1+(x-1)=x by omega] using q
  have ne : P.drop (x-1)≠[] := by
    intro e
    have q := congrArg List.length e
    simp [List.length_drop] at q;omega
  have get (R : Pat) (k : ℕ) : (R.drop k).getD 0 ([],0)=R.getD k ([],0) := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_drop]
  rw [←get (padFrom f 1 P),d,padFrom_headD f x ne,get]

theorem pad_predecessor {f : ℕ → ℕ} (inc : StrictMono f) (one : f 1=1)
    {P : Pat} (v : Valid P) {x : ℕ} (pos : 0 < x) (fit : x ≤ P.length) :
    predecessor (padFrom f 1 P) (f x)=f (predecessor P x) := by
  unfold predecessor
  rw [padFrom_getD_live inc one pos fit]
  have xf : x-1 < P.length := by omega
  have r := v.rows (x-1) xf
  rw [List.getD_eq_getElem _ _ xf]
  exact pad_fromEnd (by decide) r.nontrivial f x

theorem pad_inserted {f : ℕ → ℕ} (inc : StrictMono f) (one : f 1=1)
    {P : Pat} (v : Valid P) {l u : ℕ} (lo : 1 ≤ l) (fit : u ≤ P.length) :
    (inserted P l u).map f=inserted (padFrom f 1 P) (f l) (f u) := by
  unfold inserted
  rw [List.map_dropLast,List.map_drop,chain_transport_above v f inc l
    (fun x hx hfit=>pad_predecessor inc one v (by omega) hfit) u fit u (f u) le_rfl le_rfl]

theorem pad_stable {f : ℕ → ℕ} (inc : StrictMono f) (z : f 0=0) (a : f 1=1) (b : f 2=2)
    (c : f 3=3) {P : Pat} (v : Valid P) (s : Stable P) : Stable (padFrom f 1 P) := by
  apply stable_from_predecessors (pad_valid inc z a b c v)
  intro r m su
  -- Every padded row is a live padRow or a three-entry junk row.
  have rowmem (j : ℕ) (R : Pat) :
      ∀r ∈ padFrom f j R,(∃ (k : ℕ) (h : k < R.length),r=padRow f (j+k) R[k]) ∨ ∃ x,r=junkRow x := by
    induction R generalizing j with
    | nil=>intro r m;contradiction
    | cons q R ih=>
      intro r mr
      rw [padFrom] at mr
      rcases List.mem_append.mp mr with first|later
      · unfold liveChunk at first
        rcases List.mem_cons.mp first with e|e
        · exact .inl ⟨0,by simp,by simpa using e⟩
        · obtain ⟨x,_,e⟩ := List.mem_map.mp e
          exact .inr ⟨x,e.symm⟩
      · rcases ih (j+1) r later with ⟨k,fit,e⟩|e
        · refine .inl ⟨k+1,by simp;omega,?_⟩
          simpa [Nat.add_assoc,Nat.add_comm 1 k] using e
        · exact .inr e
  rcases rowmem 1 P r m with ⟨k,kf,e⟩|⟨x,e⟩
  · have rv := v.rows k kf
    have sv : suitable P[k].1=true := by
      rw [e] at su
      have ln := pad_len (s:=P[k].1) (by have:=rv.nontrivial;omega) f (1+k)
      simpa only [padRow,suitable,ln] using su
    have q := stable_predecessors v s (List.getElem_mem kf) sv
    have bounds := gap_bounds rv sv
    have gl : gapLo r=f (gapLo P[k]) := by
      rw [e]
      unfold gapLo padRow
      exact pad_getD (s:=P[k].1) (k:=P[k].2-1) (by have:=rv.step_fits;omega) f (1+k)
    have gh : gapHi r=f (gapHi P[k]) := by
      rw [e]
      unfold gapHi padRow
      exact pad_getD (s:=P[k].1) (k:=P[k].2) (by have:=rv.step_fits;omega) f (1+k)
    rw [gl,gh,pad_predecessor inc a v (by omega) (by omega)]
    exact inc.monotone q
  · rw [e] at su
    simp [junkRow,suitable] at su

#print axioms pad_predecessor
#print axioms pad_inserted
#print axioms pad_stable
end LogicUnity.CrossRepo.DotCrossRootMJunk
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

/-- Completion inserts a contiguous live run at the completed row;
holes before it stay put and holes after it shift by the inserted
length. This is the exact new live embedding. -/
def compEmbedding (f : ℕ → ℕ) (i n x : ℕ) : ℕ :=
  if x ≤ i then f x else if x ≤ i+n then f i+(x-i) else f (x-n)+n

theorem compEmb_old (f : ℕ → ℕ) {i n x : ℕ} (lo : x ≤ i) :
    compEmbedding f i n x=f x := by simp [compEmbedding,lo]

theorem compEmb_mid (f : ℕ → ℕ) {i n x : ℕ} (lo : i ≤ x) (hi : x ≤ i+n) :
    compEmbedding f i n x=f i+(x-i) := by
  rcases eq_or_lt_of_le lo with rfl|lt
  · simp [compEmbedding]
  · simp [compEmbedding,show ¬x ≤ i by omega,hi]

theorem compEmb_later (f : ℕ → ℕ) {i n x : ℕ} (lo : i < x) :
    compEmbedding f i n (x+n)=f x+n := by
  simp [compEmbedding,show ¬x+n ≤ i by omega,show ¬x+n ≤ i+n by omega]

theorem compEmb_strict {f : ℕ → ℕ} (inc : StrictMono f) (i n : ℕ) :
    StrictMono (compEmbedding f i n) := by
  intro x y xy
  unfold compEmbedding
  by_cases a : y ≤ i
  · rw [if_pos (by omega),if_pos a];exact inc xy
  · rw [if_neg a]
    by_cases b : x ≤ i
    · rw [if_pos b]
      have q := inc.monotone b
      by_cases c : y ≤ i+n
      · rw [if_pos c];omega
      · rw [if_neg c]
        have z := inc (show i < y-n by omega)
        omega
    · rw [if_neg b]
      by_cases c : y ≤ i+n
      · rw [if_pos (by omega),if_pos c];omega
      · rw [if_neg c]
        by_cases d : x ≤ i+n
        · rw [if_pos d]
          have z := inc (show i < y-n by omega)
          omega
        · rw [if_neg d]
          have z := inc (show x-n < y-n by omega)
          omega

theorem compEmb_bump {f : ℕ → ℕ} (inc : StrictMono f) (i n x : ℕ) :
    compEmbedding f i n (bump i n x)=bump (f i) n (f x) := by
  by_cases lo : i < x
  · have q := inc lo
    simp [bump,lo,q,compEmb_later f lo]
  · have q := inc.monotone (show x ≤ i by omega)
    simp [bump,lo,not_lt.mpr q,compEmb_old f (show x ≤ i by omega)]

theorem pad_laterRow {f : ℕ → ℕ} (inc : StrictMono f) {i n j : ℕ} (lo : i < j) (r : Row×ℕ) :
    padRow (compEmbedding f i n) (j+n) (laterRow i n r)=
      laterRow (f i) n (padRow f j r) := by
  have q := inc lo
  unfold padRow padEntries laterRow
  simp only [List.map_append,List.map_map,List.map_dropLast,List.map_cons,List.map_nil,Prod.mk.injEq,and_true]
  rw [compEmb_later f lo]
  have e : bump (f i) n (f j+1)=f j+n+1 := by unfold bump;rw [if_pos (by omega)];omega
  rw [e]
  congr 1
  apply congrArg List.dropLast
  apply List.map_congr_left
  intro x m
  exact compEmb_bump inc i n x

theorem later_junkRow {i n j : ℕ} (lo : i < j) :
    laterRow i n (junkRow j)=junkRow (j+n) := by
  simp [laterRow,junkRow,bump,lo,show i < j+1 by omega]
  omega

theorem compEmb_chunk {f : ℕ → ℕ} (inc : StrictMono f) {i n j : ℕ} (lo : i < j) (r : Row×ℕ) :
    liveChunk (compEmbedding f i n) (j+n) (laterRow i n r)=
      (liveChunk f j r).map (laterRow (f i) n) := by
  have q := inc lo
  unfold liveChunk
  rw [List.map_cons,pad_laterRow inc lo]
  congr 1
  unfold junkChunk
  rw [compEmb_later f lo,show j+n+1=j+1+n by omega,compEmb_later f (show i < j+1 by omega)]
  have d := inc.monotone (show j ≤ j+1 by omega)
  rw [show f (j+1)+n-(f j+n)-1=f (j+1)-f j-1 by omega]
  rw [List.map_map]
  apply List.ext_getElem
  · simp
  · intro k hk hkk
    simp only [List.getElem_map,List.getElem_range',Function.comp_apply]
    rw [later_junkRow (by omega)]
    congr 1
    omega

theorem padFrom_later {f : ℕ → ℕ} (inc : StrictMono f) {i n j : ℕ} (lo : i < j) (R : Pat) :
    padFrom (compEmbedding f i n) (j+n) (R.map (laterRow i n))=
      (padFrom f j R).map (laterRow (f i) n) := by
  induction R generalizing j with
  | nil=>rfl
  | cons r R ih=>
    simp only [List.map_cons,padFrom,List.map_append,compEmb_chunk inc lo]
    rw [show j+n+1=j+1+n by omega,ih (by omega : i < j+1)]

theorem completedCore_pad {f : ℕ → ℕ} {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (S : Row) :
    completedCore (padRow f i r) (S.map f)=(completedCore r S).map f := by
  have fit : r.2 ≤ r.1.dropLast.length := by simp [List.length_dropLast];have:=v.step_fits;omega
  unfold completedCore padRow padEntries
  simp only [List.map_append]
  rw [List.take_append_of_le_length (by simpa using fit),←List.map_take]
  have ta : r.1.dropLast.take r.2=r.1.take r.2 := by
    have e := row_split (s:=r.1) (by intro e;have:=v.nontrivial;simp [e] at this)
    conv_rhs => rw [←e,List.take_append_of_le_length fit]
  rw [ta]
  rw [List.dropLast_drop_eq_drop_dropLast,List.dropLast_concat]
  rw [List.dropLast_drop_eq_drop_dropLast,List.map_drop]

theorem completedCore_mem_le {f : ℕ → ℕ} {i : ℕ} {r : Row×ℕ} (v : RowAt i r)
    (S : Row) (b : ∀x ∈ S,x ≤ i) :
    ∀x ∈ completedCore r S,x ≤ i := by
  intro x m
  unfold completedCore at m
  rcases List.mem_append.mp m with old|tail
  · rcases List.mem_append.mp old with pre|mid
    · have fit : r.2 ≤ r.1.dropLast.length := by simp [List.length_dropLast];have:=v.step_fits;omega
      have e := row_split (s:=r.1) (by intro e;have:=v.nontrivial;simp [e] at this)
      have tm : r.1.take r.2=r.1.dropLast.take r.2 := by conv_lhs => rw [←e,List.take_append_of_le_length fit]
      rw [tm] at pre
      exact dropLast_le_own v (List.mem_of_mem_take pre)
    · exact b x mid
  · rw [List.dropLast_drop_eq_drop_dropLast] at tail
    exact dropLast_le_own v (List.mem_of_mem_drop tail)

#print axioms compEmb_strict
#print axioms padFrom_later
#print axioms completedCore_pad
end LogicUnity.CrossRepo.DotCrossRootMJunk
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

theorem range_dropLast (a k : ℕ) : (List.range' a (k+1)).dropLast=List.range' a k := by
  apply List.ext_getElem
  · simp [List.length_dropLast]
  · intro j hj hj'
    rw [List.getElem_dropLast]
    simp only [List.getElem_range']

theorem range_append_last (a k : ℕ) : List.range' a k++[a+k]=List.range' a (k+1) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    by_cases e : j < k
    · rw [List.getElem_append_left (by simpa using e)]
      simp only [List.getElem_range']
    · have r : j=k := by simp at hj;omega
      subst j
      rw [List.getElem_append_right (by simp)]
      simp [List.getElem_range']

theorem range_compEmb (f : ℕ → ℕ) {i n k : ℕ} (fit : k ≤ n) :
    (List.range' (i+1) k).map (compEmbedding f i n)=List.range' (f i+1) k := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul]
    have h : j < k := by simpa using hj
    rw [compEmb_mid f (by omega) (by omega)]
    omega

theorem pad_completedPiece {f : ℕ → ℕ} {i n k : ℕ} {r : Row×ℕ}
    (v : RowAt i r) (S : Row) (b : ∀x ∈ S,x ≤ i) (fit : k ≤ n) (l : ℕ) :
    padRow (compEmbedding f i n) (i+k)
      (completedCore r S++List.range' (i+1) (k+1),l)=
      (completedCore (padRow f i r) (S.map f)++List.range' (f i+1) (k+1),l) := by
  have core : (completedCore r S).map (compEmbedding f i n)=(completedCore r S).map f := by
    apply List.map_congr_left
    intro x m
    exact compEmb_old f (completedCore_mem_le (f:=f) v S b x m)
  unfold padRow padEntries
  simp only [Prod.mk.injEq,and_true]
  rw [List.dropLast_append_of_ne_nil (by simp),range_dropLast,List.map_append,core,←completedCore_pad v S,
    range_compEmb f fit,compEmb_mid f (by omega) (by omega)]
  rw [List.append_assoc,show f i+(i+k-i)+1=f i+1+k by omega,range_append_last]
  rfl

theorem padFrom_range_map (g : ℕ → ℕ) (j n : ℕ) (r s : ℕ → Row×ℕ)
    (h : ∀ k < n,liveChunk g (j+k) (r k)=[s k]) :
    padFrom g j ((List.range n).map r)=(List.range n).map s := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.map_append,List.map_append,padFrom_append,ih (fun k m=>h k (by omega))]
    simp only [List.length_map,List.length_range,List.map_cons,List.map_nil,padFrom,List.append_nil,h n (by omega)]

theorem compEmb_junk_zero (f : ℕ → ℕ) {i n k : ℕ} (fit : k < n) :
    junkChunk (compEmbedding f i n) (i+k)=[] := by
  unfold junkChunk
  rw [compEmb_mid f (by omega) (by omega),compEmb_mid f (by omega) (by omega)]
  have e : f i+(i+k+1-i)-(f i+(i+k-i))-1=0 := by omega
  rw [e]
  rfl

theorem compEmb_junk_end {f : ℕ → ℕ} (inc : StrictMono f) (i n : ℕ) :
    junkChunk (compEmbedding f i n) (i+n)=
      (junkChunk f i).map (laterRow (f i) n) := by
  unfold junkChunk
  rw [compEmb_mid f (by omega) (by omega),show i+n+1=i+1+n by omega,
    compEmb_later f (show i < i+1 by omega),show i+n-i=n by omega]
  rw [show f (i+1)+n-(f i+n)-1=f (i+1)-f i-1 by omega,List.map_map]
  apply List.ext_getElem
  · simp
  · intro k hk hkk
    simp only [List.getElem_map,List.getElem_range',Function.comp_apply]
    rw [later_junkRow (by omega)]
    congr 1
    omega

/-- Completion creates live rows contiguously and shifts precisely
the old holes after the completed row. The whole compBlock commutes
with the newly embedded live indices. -/
theorem pad_compBlock {f : ℕ → ℕ} (inc : StrictMono f) {i : ℕ} {r : Row×ℕ}
    (v : RowAt i r) (S : Row) (b : ∀x ∈ S,x ≤ i) :
    padFrom (compEmbedding f i S.length) i (compBlock r i S)=
      compBlock (padRow f i r) (f i) (S.map f)++(junkChunk f i).map (laterRow (f i) S.length) := by
  let n := S.length
  let g := compEmbedding f i n
  let A := fun k=>(completedCore r (S.take (k+1))++List.range' (i+1) (k+1),r.2+k+1)
  let B := fun k=>(completedCore (padRow f i r) ((S.map f).take (k+1))++List.range' (f i+1) (k+1),r.2+k+1)
  have h : ∀ k < n,liveChunk g (i+k) (A k)=[B k] := by
    intro k hk
    unfold liveChunk
    rw [compEmb_junk_zero f hk]
    have p := pad_completedPiece (f:=f) (n:=n) v (S.take (k+1))
      (fun x m=>b x (List.mem_of_mem_take m)) hk.le (r.2+k+1)
    dsimp [A,B,g]
    rw [p,List.map_take]
  unfold compBlock
  simp only [List.length_map]
  change padFrom g i ((List.range n).map A++[(completedCore r S++List.range' (i+1) (n+1),r.2+n)])=
    ((List.range n).map B++[(completedCore (padRow f i r) (S.map f)++List.range' (f i+1) (n+1),r.2+n)])++
      (junkChunk f i).map (laterRow (f i) n)
  rw [padFrom_append,padFrom_range_map g i n A B h]
  simp only [List.length_map,List.length_range,padFrom,List.append_nil,liveChunk]
  rw [pad_completedPiece v S b le_rfl,compEmb_junk_end inc,List.append_assoc]
  rfl

#print axioms pad_compBlock
end LogicUnity.CrossRepo.DotCrossRootMJunk
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

theorem drop_split_live {P : Pat} {j : ℕ} (fit : j < P.length) :
    P.drop j=P[j]::P.drop (j+1) := by
  induction j generalizing P with
  | zero=>cases P with
    | nil=>simp at fit
    | cons r R=>rfl
  | succ j ih=>
    cases P with
    | nil=>simp at fit
    | cons r R=>
      change R.drop j=R[j]'(by simpa using fit)::R.drop (j+1)
      exact ih (by simpa using fit)

theorem padFrom_take_live {f : ℕ → ℕ} (inc : StrictMono f) (one : f 1=1)
    {P : Pat} {j : ℕ} (fit : j < P.length) :
    (padFrom f 1 P).take (f (j+1)-1)=padFrom f 1 (P.take j) := by
  simpa [one,Nat.add_comm] using padFrom_take inc 1 P fit.le

theorem padFrom_drop_after_live {f : ℕ → ℕ} (inc : StrictMono f) (one : f 1=1)
    {P : Pat} {j : ℕ} (fit : j < P.length) :
    (padFrom f 1 P).drop (f (j+1))=junkChunk f (j+1)++padFrom f (j+2) (P.drop (j+1)) := by
  have d : (padFrom f 1 P).drop (f (j+1)-1)=padFrom f (j+1) (P.drop j) := by
    simpa [one,Nat.add_comm] using padFrom_drop inc 1 P fit.le
  have k : 0 < f (j+1) := by have q:=inc.monotone (show 1 ≤ j+1 by omega);rw [one] at q;omega
  rw [show f (j+1)=f (j+1)-1+1 by omega,←List.drop_drop,d,drop_split_live fit]
  simp [padFrom,liveChunk]

theorem pad_gapLo {f : ℕ → ℕ} {i : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    gapLo (padRow f i r)=f (gapLo r) := by
  unfold gapLo padRow
  exact pad_getD (s:=r.1) (k:=r.2-1) (by have:=v.step_fits;omega) f i
theorem pad_gapHi {f : ℕ → ℕ} {i : ℕ} {r : Row×ℕ} (v : RowAt i r) :
    gapHi (padRow f i r)=f (gapHi r) := by
  unfold gapHi padRow
  exact pad_getD (s:=r.1) (k:=r.2) (by have:=v.step_fits;omega) f i

theorem padFrom_splice {f : ℕ → ℕ} (inc : StrictMono f) (one : f 1=1)
    {P : Pat} (v : Valid P) {j : ℕ} (fit : j < P.length) (S : Row)
    (b : ∀x ∈ S,x ≤ j+1) :
    padFrom (compEmbedding f (j+1) S.length) 1 (splice P j P[j] S)=
      splice (padFrom f 1 P) (f (j+1)-1) (padRow f (j+1) P[j]) (S.map f) := by
  let i := j+1
  let n := S.length
  let g := compEmbedding f i n
  have rv := v.rows j fit
  have pre : padFrom g 1 (P.take j)=padFrom f 1 (P.take j) := by
    apply padFrom_congr
    · intro k kf
      rw [List.getElem_take]
      have q : k < P.length := by simp [List.length_take] at kf;omega
      simpa [Nat.add_comm] using v.rows k q
    · intro x hx
      exact compEmb_old f (by simp [List.length_take,fit.le,i] at hx ⊢;omega)
  have fpos : 0 < f i := by have q:=inc.monotone (show 1 ≤ i by dsimp [i];omega);rw [one] at q;omega
  unfold splice
  change padFrom g 1 (P.take j++compBlock P[j] i S++(P.drop i).map (laterRow i n))=
    (padFrom f 1 P).take (f i-1)++compBlock (padRow f i P[j]) (f i-1+1) (S.map f)++
      ((padFrom f 1 P).drop (f i-1+1)).map (laterRow (f i-1+1) (S.map f).length)
  rw [padFrom_append,padFrom_append,pre]
  have ln : (P.take j++compBlock P[j] i S).length=j+n+1 := by
    simp [List.length_take,fit.le,comp_block_length,n,Nat.add_assoc]
  rw [ln,show 1+(j+n+1)=i+1+n by dsimp [i];omega,
    show 1+(P.take j).length=i by simp [List.length_take,fit.le,i,Nat.add_comm],
    pad_compBlock inc rv S b,padFrom_later inc (show i < i+1 by omega),
    show f i-1+1=f i by omega]
  rw [padFrom_take_live inc one fit,padFrom_drop_after_live inc one fit]
  simp only [List.map_append,List.length_map,List.append_assoc]
  rfl

theorem pad_fullcomp {f : ℕ → ℕ} (inc : StrictMono f) (one : f 1=1)
    {P : Pat} (v : Valid P) {j : ℕ} (fit : j < P.length) (su : suitable P[j].1=true) :
    ∃ g : ℕ → ℕ,StrictMono g ∧ (∀ x ≤ j+1,g x=f x) ∧
      fullcomp (padFrom f 1 P) (f (j+1))=padFrom g 1 (fullcomp P (j+1)) := by
  let i := j+1
  let r := P[j]
  let T := inserted P (gapLo r) (gapHi r)
  have rv : RowAt i r := v.rows j fit
  have pos : 0 < f i := by have q:=inc.monotone (show 1 ≤ i by dsimp [i];omega);rw [one] at q;omega
  have idx : f i-1 < (padFrom f 1 P).length := by
    rw [padFrom_len inc,one]
    have q := inc (show i < 1+P.length by dsimp [i];omega)
    omega
  have atPad : (padFrom f 1 P)[f i-1]'idx=padRow f i r := by
    have e := padFrom_getD_live inc one (show 0 < i by dsimp [i];omega) (show i ≤ P.length by dsimp [i];omega)
    rw [List.getD_eq_getElem _ _ idx,show i-1=j by dsimp [i],List.getD_eq_getElem _ _ fit] at e
    exact e
  have full : fullcomp P i=comp P i T := by
    unfold fullcomp i
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
    rfl
  have full' : fullcomp (padFrom f 1 P) (f i)=comp (padFrom f 1 P) (f i) (T.map f) := by
    unfold fullcomp
    rw [List.getElem?_eq_getElem idx,atPad]
    change comp _ _ (inserted (padFrom f 1 P) (gapLo (padRow f i r)) (gapHi (padRow f i r)))=_
    rw [pad_gapLo rv,pad_gapHi rv,←pad_inserted inc one v (suitable_gapLo_ge_one rv su)
      (by have q:=(gap_bounds rv su).2.1; dsimp [i] at *;omega)]
  by_cases empty : T=[]
  · refine ⟨f,inc,fun _ _=>rfl,?_⟩
    rw [full,full',empty]
    simp [comp]
  let S := T.insertionSort (· ≤ ·)
  let n := S.length
  let g := compEmbedding f i n
  have emp : T.map f≠[] := by simp [empty]
  have sm : (T.map f).insertionSort (· ≤ ·)=S.map f := (sort_map f inc T).symm
  have bounds : ∀ x ∈ S,x ≤ i := by
    have q := (gap_bounds rv su).2.1
    have hi : gapHi r ≤ P.length := by dsimp [i] at *;omega
    intro x m
    exact ((inserted_sort v hi).2 x m).2.le.trans (by omega)
  refine ⟨g,compEmb_strict inc i n,fun x hx=>compEmb_old f hx,?_⟩
  rw [full,full']
  rw [show f i=(f i-1)+1 by omega,splice_relation _ (by rw [List.getElem?_eq_getElem idx,atPad]) emp,
    splice_relation j (List.getElem?_eq_getElem fit) empty,sm]
  symm
  exact padFrom_splice inc one v fit S bounds

#print axioms padFrom_splice
#print axioms pad_fullcomp
end LogicUnity.CrossRepo.DotCrossRootMJunk
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

def PadMap (f : ℕ → ℕ) : Prop := StrictMono f ∧ ∀ x ≤ 3,f x=x

theorem padMap_zero {f : ℕ → ℕ} (h : PadMap f) : f 0=0 := h.2 0 (by decide)
theorem padMap_one {f : ℕ → ℕ} (h : PadMap f) : f 1=1 := h.2 1 (by decide)
theorem padMap_two {f : ℕ → ℕ} (h : PadMap f) : f 2=2 := h.2 2 (by decide)
theorem padMap_three {f : ℕ → ℕ} (h : PadMap f) : f 3=3 := h.2 3 (by decide)

theorem padMap_valid {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P) :
    Valid (padFrom f 1 P) :=
  pad_valid h.1 (padMap_zero h) (padMap_one h) (padMap_two h) (padMap_three h) v

theorem padMap_copy {f : ℕ → ℕ} (h : PadMap f) {a i : ℕ} (lo : 3 ≤ i) :
    PadMap (copyEmbedding f a i) :=
  ⟨copyEmbedding_strict h.1,fun x hx=>(copyEmbedding_old (by omega)).trans (h.2 x hx)⟩

theorem pad_complete_step {f : ℕ → ℕ} (h : PadMap f) {P Q : Pat} (v : Valid P)
    (st : CompleteStep P Q) :
    ∃ g,PadMap g ∧ CompleteStep (padFrom f 1 P) (padFrom g 1 Q) := by
  cases st with
  | atRow j fit su=>
    have lo := suitable_after_base v fit su
    let i := j+1
    have i3 : 3 ≤ i := by change 2 ≤ j at lo;dsimp [i];omega
    have pos : 0 < f i := by have q:=h.1.monotone (show 1 ≤ i by omega);rw [padMap_one h] at q;omega
    have idx : f i-1 < (padFrom f 1 P).length := by
      rw [padFrom_len h.1,padMap_one h]
      have q := h.1 (show i < 1+P.length by dsimp [i];omega)
      omega
    have rr : (padFrom f 1 P)[f i-1]'idx=padRow f i P[j] := by
      have e := padFrom_getD_live h.1 (padMap_one h) (show 0 < i by omega) (show i ≤ P.length by dsimp [i];omega)
      rw [List.getD_eq_getElem _ _ idx,show i-1=j by dsimp [i],List.getD_eq_getElem _ _ fit] at e
      exact e
    have su' : suitable (padFrom f 1 P)[f i-1].1=true := by
      rw [rr]
      have q := v.rows j fit
      have len := pad_len (s:=P[j].1) (by have:=q.nontrivial;omega) f i
      simpa only [padRow,suitable,len] using su
    obtain ⟨g,gi,agree,e⟩ := pad_fullcomp h.1 (padMap_one h) v fit su
    refine ⟨g,⟨gi,fun x hx=>(agree x (by omega)).trans (h.2 x hx)⟩,?_⟩
    have st' := CompleteStep.atRow (P:=padFrom f 1 P) (f i-1) idx su'
    rw [show f i-1+1=f i by omega,e] at st'
    exact st'

theorem pad_normalizes {P Q : Pat} (v : Valid P) (st : Normalizes P Q)
    {f : ℕ → ℕ} (h : PadMap f) :
    ∃ g,PadMap g ∧ Normalizes (padFrom f 1 P) (padFrom g 1 Q) := by
  induction st with
  | refl=>exact ⟨f,h,.refl⟩
  | @tail X Y pre step ih=>
    obtain ⟨g,hg,path⟩ := ih
    obtain ⟨k,hk,last⟩ := pad_complete_step hg (completes_valid pre v) step
    exact ⟨k,hk,path.tail last⟩

/-- Actual full canonical completion commutes with arbitrary inert
padding, with an explicitly tracked new embedding. This is an
existential embedding theorem, not fixed affine-translation fiction. -/
theorem pad_canonical {f : ℕ → ℕ} (h : PadMap f) {P : Pat} (v : Valid P) :
    ∃ g,PadMap g ∧ canonical (padFrom f 1 P)=padFrom g 1 (canonical P) := by
  obtain ⟨g,hg,path⟩ := pad_normalizes v (canonical_path P) h
  have st := pad_stable hg.1 (padMap_zero hg) (padMap_one hg) (padMap_two hg) (padMap_three hg)
    (canon_valid v) (canonical_stable v)
  have hv := padMap_valid h v
  exact ⟨g,hg,unique_complete hv (canonical_path _) path (canonical_stable hv) st⟩

theorem pad_M {f : ℕ → ℕ} (h : PadMap f) {U Q : Pat} {t : Row×ℕ}
    (u : Valid U) (v : Valid (U++[t])) (head : 0 < t.1.headD 0)
    (m : M (U++[t])=some Q) :
    ∃ g,PadMap g ∧ M (padFrom f 1 U++[padRow f (U.length+1) t])=some (padFrom g 1 Q) := by
  change (copied (U++[t])).map canonical=some Q at m
  obtain ⟨C,cp,e⟩ := Option.map_eq_some_iff.mp m
  let k := copyEmbedding f (cutLo t) (U.length+1)
  have pk : PadMap k := padMap_copy h (by have:=u.base_len;omega)
  have cv := copied_valid v cp
  obtain ⟨g,hg,eg⟩ := pad_canonical pk cv
  have eq := pad_copied h.1 (padMap_zero h) (padMap_one h) (padMap_two h) (padMap_three h) u v head
  rw [cp] at eq
  refine ⟨g,hg,?_⟩
  change (copied (padFrom f 1 U++[padRow f (U.length+1) t])).map canonical=_
  rw [eq]
  simp only [Option.map_some]
  rw [show padFrom (copyEmbedding f (cutLo t) (U.length+1)) 1 C=padFrom k 1 C from rfl,eg,e]

#print axioms pad_normalizes
#print axioms pad_canonical
#print axioms pad_M
end LogicUnity.CrossRepo.DotCrossRootMJunk
