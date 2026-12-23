import LogicUnity.CrossRepo.DotCrossRootMJunkEntry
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

def junkChunk (f : ℕ → ℕ) (j : ℕ) : Pat :=
  (List.range' (f j+1) (f (j+1)-f j-1)).map junkRow
def liveChunk (f : ℕ → ℕ) (j : ℕ) (r : Row×ℕ) : Pat :=
  padRow f j r::junkChunk f j
def padFrom (f : ℕ → ℕ) : ℕ → Pat → Pat
  | _,[]=>[]
  | j,r::R=>liveChunk f j r++padFrom f (j+1) R

theorem liveChunk_len {f : ℕ → ℕ} (inc : StrictMono f) (j : ℕ) (r : Row×ℕ) :
    (liveChunk f j r).length=f (j+1)-f j := by
  have q := inc (show j < j+1 by omega)
  simp [liveChunk,junkChunk];omega

theorem padFrom_len {f : ℕ → ℕ} (inc : StrictMono f) (j : ℕ) (R : Pat) :
    (padFrom f j R).length=f (j+R.length)-f j := by
  induction R generalizing j with
  | nil=>simp [padFrom]
  | cons r R ih=>
    rw [padFrom,List.length_append,liveChunk_len inc,ih]
    have q := inc (show j < j+1 by omega)
    have z := inc.monotone (show j+1 ≤ j+1+R.length by omega)
    simp only [List.length_cons,show j+(R.length+1)=j+1+R.length by omega]
    omega

theorem padFrom_append (f : ℕ → ℕ) (j : ℕ) (R S : Pat) :
    padFrom f j (R++S)=padFrom f j R++padFrom f (j+R.length) S := by
  induction R generalizing j with
  | nil=>simp [padFrom]
  | cons r R ih=>
    simp only [List.cons_append,padFrom,ih,List.length_cons,List.append_assoc]
    rw [show j+(R.length+1)=j+1+R.length by omega]

theorem padFrom_take {f : ℕ → ℕ} (inc : StrictMono f) (j : ℕ) (R : Pat)
    {k : ℕ} (fit : k ≤ R.length) :
    (padFrom f j R).take (f (j+k)-f j)=padFrom f j (R.take k) := by
  have e := padFrom_append f j (R.take k) (R.drop k)
  rw [List.take_append_drop] at e
  have ln : (padFrom f j (R.take k)).length=f (j+k)-f j := by
    rw [padFrom_len inc];simp [List.length_take,fit]
  rw [e,←ln,List.take_left]

theorem padFrom_drop {f : ℕ → ℕ} (inc : StrictMono f) (j : ℕ) (R : Pat)
    {k : ℕ} (fit : k ≤ R.length) :
    (padFrom f j R).drop (f (j+k)-f j)=padFrom f (j+k) (R.drop k) := by
  have e := padFrom_append f j (R.take k) (R.drop k)
  rw [List.take_append_drop] at e
  have ln : (padFrom f j (R.take k)).length=f (j+k)-f j := by
    rw [padFrom_len inc];simp [List.length_take,fit]
  rw [e,←ln,List.drop_left]
  simp [List.length_take,fit]

theorem optMap_append_law {α β : Type} (f : α → Option β) (R S : List α) :
    optMap f (R++S)=(optMap f R).bind (fun U=>(optMap f S).map (U++·)) := by
  induction R with
  | nil=>simp [optMap]
  | cons x R ih=>
    simp only [List.cons_append,optMap,ih]
    cases f x <;> cases optMap f R <;> cases optMap f S <;> rfl

theorem copyEmbedding_boundary {f : ℕ → ℕ} {a i j : ℕ} (lo : a ≤ j) :
    copyEmbedding f a i (i+j-a+1)=f i+f (j+1)-f a := by
  rw [show i+j-a+1=i+(j+1)-a by omega,copyEmbedding_affine (by omega : a ≤ j+1)]

theorem copyEmbedding_chunk_len {f : ℕ → ℕ} (inc : StrictMono f) {a i j : ℕ}
    (lo : a ≤ j) :
    copyEmbedding f a i (i+j-a+1)-copyEmbedding f a i (i+j-a)-1=f (j+1)-f j-1 := by
  rw [copyEmbedding_affine lo,copyEmbedding_boundary lo]
  have q := inc.monotone lo
  have z := inc (show j < j+1 by omega)
  omega

theorem junkChunk_copy {f : ℕ → ℕ} (inc : StrictMono f) (zero : f 0=0)
    {i j : ℕ} {t : Row×ℕ} (v : RowAt i t) (head : 0 < t.1.headD 0)
    (lo : cutLo t ≤ j) (hi : j < cutHi t) :
    optMap (remap (padRow f i t)) (junkChunk f j)=
      some (junkChunk (copyEmbedding f (cutLo t) i) (i+j-cutLo t)) := by
  let a := cutLo t
  let g := copyEmbedding f a i
  let n := f (j+1)-f j-1
  have vv := padRow_valid inc v
  have hh : 0 < (padRow f i t).1.headD 0 := by
    change 0 < (padEntries f i t.1).headD 0
    rw [pad_head (by have:=v.nontrivial;omega)]
    have q := inc head
    rwa [zero] at q
  have term (x : ℕ) (m : x ∈ List.range' (f j+1) n) :
      remap (padRow f i t) (junkRow x)=some (junkRow (f i+x-f a)) := by
    have q := List.mem_range'.mp m
    have fl := inc.monotone lo
    have fr := inc (show j < j+1 by omega)
    have fb := inc.monotone (show j+1 ≤ cutHi t by omega)
    rw [remap_junk vv hh (by rw [pad_cutLo v];omega) (by rw [pad_cutHi v];dsimp [n] at q;omega)]
    rw [pad_cutLo v]
  have tr := optMap_transport_mem junkRow junkRow (fun x=>some (f i+x-f a)) (remap (padRow f i t))
    (List.range' (f j+1) n) term
  have e := gap_optMap_eq_map (fun x=>some (f i+x-f a)) (fun x=>f i+x-f a)
    (List.range' (f j+1) n) (fun _ _=>rfl)
  unfold junkChunk
  change optMap (remap (padRow f i t)) ((List.range' (f j+1) n).map junkRow)=_
  rw [tr,e,Option.map_some]
  rw [copyEmbedding_chunk_len inc lo,copyEmbedding_affine lo]
  have er : (List.range' (f j+1) n).map (fun x=>f i+x-f a)=List.range' (f i+f j-f a+1) n := by
    apply List.ext_getElem
    · simp
    · intro k hk hkk
      simp only [List.getElem_map,List.getElem_range']
      have q : f a ≤ f j := inc.monotone lo
      omega
  rw [er]

theorem liveChunk_copy {f : ℕ → ℕ} (inc : StrictMono f) (zero : f 0=0)
    {i j : ℕ} {t s : Row×ℕ} (v : RowAt i t) (vs : RowAt j s) (head : 0 < t.1.headD 0)
    (lo : cutLo t ≤ j) (hi : j < cutHi t) (bound : j+1 ≤ i) :
    optMap (remap (padRow f i t)) (liveChunk f j s)=
      (remap t s).map (liveChunk (copyEmbedding f (cutLo t) i) (i+j-cutLo t)) := by
  have pos := lt_of_lt_of_le head (head_le_cut v.increasing v.step_fits)
  unfold liveChunk
  simp only [optMap,pad_remap inc v vs pos lo hi bound,junkChunk_copy inc zero v head lo hi]
  cases remap t s <;> rfl

def RowsFrom (j : ℕ) (R : Pat) : Prop := ∀ k (h : k < R.length),RowAt (j+k) R[k]

theorem padFrom_copy {f : ℕ → ℕ} (inc : StrictMono f) (zero : f 0=0)
    {i j : ℕ} {t : Row×ℕ} (v : RowAt i t) (head : 0 < t.1.headD 0)
    (R : Pat) (rows : RowsFrom j R) (lo : cutLo t ≤ j) (hi : j+R.length ≤ cutHi t)
    (roof : cutHi t ≤ i) :
    optMap (remap (padRow f i t)) (padFrom f j R)=
      (optMap (remap t) R).map (padFrom (copyEmbedding f (cutLo t) i) (i+j-cutLo t)) := by
  induction R generalizing j with
  | nil=>rfl
  | cons s R ih=>
    have vs : RowAt j s := by
      have z := rows 0 (by simp)
      change RowAt (j+0) s at z
      simpa using z
    have nxt : RowsFrom (j+1) R := by
      intro k hk
      have z := rows (k+1) (by simp;omega)
      simpa [Nat.add_assoc,Nat.add_comm 1 k] using z
    have hj : j < cutHi t := by simp at hi;omega
    rw [padFrom,optMap_append_law,liveChunk_copy inc zero v vs head lo hj (by omega),
      ih nxt (by omega) (by simp at hi;omega)]
    simp only [optMap]
    cases q : remap t s <;> cases e : optMap (remap t) R <;>
      simp [q,e,padFrom,show i+(j+1)-cutLo t=i+j-cutLo t+1 by omega]

#print axioms padFrom_copy
end LogicUnity.CrossRepo.DotCrossRootMJunk
