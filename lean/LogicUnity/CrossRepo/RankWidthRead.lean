import LogicUnity.CrossRepo.RankWidthFaces

/-!
# A shifted five-entry marker realises the epsilon suffix as a ranked prefix

After two prefix extractions the final control copies just one row.
The resulting pattern uses the chosen address as its first pivot.
-/

namespace LogicUnity.CrossRepo.RankWidth
open BOPath BOPath.Above BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


variable {pivot : ℕ} {z e : O} {φ F G : O → O} {T : ℕ → Pat}

variable {α β : O}

open Order (IsNormal)
open RankLinked

open RoadRankC PointerCover.Stack ClaudeRank2Linked ClaudeRank2Sum
open BOPath.Projection (stableSup)
open OpusRankWidthMove (Wide WideOp wide_eps wide_large next_base_mono one_lt_eps)
open RawStablePrefixAccess
variable {f : ℕ → O}
open RawCompletionPrefix RawPersistentPrefix
open RawNormalizationReduction RawCompletionConfluence RawStableSweep
variable {A B C : Pat}

def controlPair (P : Pat) (p : ℕ) :=
  P++[nodeRow p (P.length+1),tap p (P.length+1),stop p (P.length+1)]

def result (P : Pat) (p : ℕ) :=
  P++[nodeRow p (P.length+1),tap p (P.length+1),nodeRow (P.length+2) (P.length+3)]

theorem finish_copy (h : Marked P p) : copied (controlPair P p) = some (result P p) := by
  have h₀ := h.bounds
  let i := P.length+1
  let C := P++[nodeRow p i,tap p i]
  have s : controlPair P p = C++[stop p i] := by simp [controlPair,C,i]
  rw [s,copied_concat (by simp only [C,List.length_append,List.length_cons,List.length_nil];omega)]
  change (optMap (fun r : Row×ℕ=>(ap r.1 (stop p i).1 2).map (fun z=>(z,r.2)))
    (((C++[stop p i]).drop (i-1)).take (i+1-i))).map (fun z=>(C++[stop p i]).dropLast++z)=_
  rw [show i+1-i=1 by omega,show i-1=P.length by omega,←s,controlPair,List.drop_left,
    List.take_succ_cons,List.take_zero]
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp (disch:=omega) [result,stop,i,ap,fromEnd,optMap,apEntry,nodeRow,
    List.getElem?_cons_zero,List.getElem?_cons_succ,List.dropLast,show ¬ P.length+1+1<p by omega,
    show ¬ P.length+1<p by omega,show p<P.length+1 by omega,
    show p≠0 by omega,show 0<p by omega,show 1<p by omega,show 2<p by omega]
  omega

theorem finish_tag (h : Marked P p) : Raw.case (controlPair P p)=.M := by
  have h₀ := h.bounds
  unfold Raw.case
  rw [if_neg (by simp only [controlPair,List.length_append,List.length_cons,List.length_nil];omega),finish_copy h,if_neg (by simp)]
  have s : controlPair P p = P++[nodeRow p (P.length+1),tap p (P.length+1)]++[stop p (P.length+1)] :=
    by simp [controlPair]
  rw [s,kind_concat (by simp only [List.length_append,List.length_cons,List.length_nil];omega)]
  simp [stop,show p≠0 by omega]

theorem result_stable (h : Marked P p) (s : Stable P) : Stable (result P p) := by
  have g := h.bounds
  have e : result P p = P++[nodeRow p (P.length+1)]++[tap p (P.length+1)]++
      [nodeRow (P.length+2) (P.length+3)] := by simp [result]
  rw [e]
  apply stable_append_unsuitable _ (by simp [suitable,nodeRow])
  apply stable_append_unsuitable _ (by simp [suitable,tap])
  exact stable_append_unsuitable s (by simp [suitable,nodeRow,show p≠0 by omega])

theorem Marked.output (h : Marked P p) (s : Stable P)
    (q : AtRank (P++[pin p (P.length+1)]) y) : ∃ x, AtRank (result P p) x ∧ x≤y := by
  obtain ⟨b,r,l⟩ := h.opening s q
  obtain ⟨c,t,d⟩ := h.controls s r
  have e : M (controlPair P p) = some (result P p) :=
    M_of_triv (finish_copy h) (fun r i w=>by simpa using result_stable h s [] r i w)
  have z : rawStep (controlPair P p) 0=some (result P p) := by simp [rawStep,finish_tag h,e]
  exact ⟨_,t.child z ((rank_move (finish_tag h) e).mp t.rank),d.trans l⟩

theorem result_eq (h : Mark Q D) :
    result (stem++(Q++D)) (slot Q) = raise Q D (Product.advance tip) := by
  simp only [raise,Product.lay,relabel,result,Product.advance,closeAt,tip,
    List.map_append,List.map_cons,List.map_nil,List.singleton_append]
  simp [slot,nodeRow,mapRow,stub,tap,jump,sh,stem,base,Above.leaf]
  have := h.pos
  omega

end LogicUnity.CrossRepo.RankWidth

#print axioms LogicUnity.CrossRepo.RankWidth.finish_copy
#print axioms LogicUnity.CrossRepo.RankWidth.finish_tag
#print axioms LogicUnity.CrossRepo.RankWidth.result_stable
#print axioms LogicUnity.CrossRepo.RankWidth.Marked.output
#print axioms LogicUnity.CrossRepo.RankWidth.result_eq
