import LogicUnity.CrossRepo.RealizeBranchAnswer
import LogicUnity.CrossRepo.RawExpansionCompletion

/-!
# Commuting one E round with a lower completion, on actual codes

The entries below the cut are never used as the source of a new word.
Only the displacement of the cut changes. We keep equality of the entire
functions, including their tails above the last row.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {P Q : Pat} {T : Deck}
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy
open RawTransientClosure (limit_node)
open RawCompletionPrefix (fullcomp_append)
open RawExpansionCompletion (complete_before_cut node_earlier_shift)

variable {a i n : ℕ} {A : Row}

def rise (n a : ℕ) (w : Code) (f : ℕ → Code) (x : ℕ) :=
  if x ≤ n+1 then f x else
    let t := x - (n+1-a)
    w.app (if t ≤ n+1 then f t else w.app (f (t-1)))

theorem round_eq (len : T.2.length = P.length) (p : 0 < a) (b : a ≤ P.length) (w : Code) :
    RealizeQiTrace.round P T a w =
      (rise P.length a w T.1, T.2 ++ (T.2.drop (a-1)).map (Code.app w)) := by
  simp only [RealizeQiTrace.round,copy,AppPartialCopy.copyData,augment,List.getLast?_concat,
    List.length_append,List.length_singleton,Nat.add_sub_cancel]
  have lo : cutLo (expansionTag a P.length) = a := rfl
  have hi : cutHi (expansionTag a P.length) = P.length + 1 := rfl
  rw [lo,hi]
  refine Prod.ext (funext fun x => ?_) ?_
  · dsimp only [rise]
    split <;> simp_all only
  · dsimp only
    rw [List.drop_append_of_le_length (by omega : a-1 ≤ T.2.length)]
    have t : P.length + 1 - a = (T.2.drop (a-1)).length := by rw [List.length_drop];omega
    rw [t,List.take_left,←len,List.take_left]

theorem round_length (len : T.2.length = P.length) (p : 0 < a) (b : a ≤ P.length) (w : Code) :
    (RealizeQiTrace.round P T a w).2.length = P.length + (P.length+1-a) := by
  rw [round_eq len p b]
  simp only [List.length_append,List.length_map,List.length_drop,len]
  omega

theorem rise_swap (f : ℕ → Code) (w : Code) (d : ℕ) (ys : List Code)
    (c : i+1 < a) (m : a ≤ n) :
    rise (n+d) (a+d) w (compPts f (i+1) d ys) =
      compPts (rise n a w f) (i+1) d ys := by
  funext x
  by_cases low : x ≤ i+1+d
  · simp only [rise,compPts,if_pos (show x ≤ n+d+1 by omega),if_pos low,
      if_pos (show 0 ≤ n+1 by omega)]
    split
    · rw [if_pos (by omega)]
    rfl
  have w1 : n+d+1-(a+d) = n+1-a := by omega
  rw [compPts,rise,w1,if_neg (show ¬ x ≤ i+1 by omega),if_neg low]
  by_cases mid : x ≤ n+d+1
  · rw [if_pos mid,compPts,if_neg (by omega),if_neg low,rise,if_pos (by omega)]
  rw [if_neg mid,rise,if_neg (by omega)]
  dsimp only
  have l : i+1+d < x-(n+1-a)-1 := by omega
  have k : x-d-(n+1-a) = x-(n+1-a)-d := by omega
  rw [k]
  by_cases top : x-(n+1-a) ≤ n+d+1
  · rw [if_pos top,if_pos (by omega),compPts,if_neg (by omega),if_neg (by omega)]
  rw [if_neg top,if_neg (by omega),compPts,if_neg (by omega),if_neg (by omega)]
  rw [show x-(n+1-a)-1-d=x-(n+1-a)-d-1 by omega]

def splice (xs : List Code) (i d : ℕ) (J : Code) :=
  xs.take i ++ List.replicate (d+1) J ++ xs.drop (i+1)

theorem splice_len (xs : List Code) (d : ℕ) (J : Code) (b : i < xs.length) :
    (splice xs i d J).length = xs.length+d := by
  simp only [splice,List.length_append,List.length_take,List.length_replicate,List.length_drop]
  omega

theorem splice_drop (xs : List Code) (d : ℕ) (J : Code) (c : i+1 < a) (b : a ≤ xs.length) :
    (splice xs i d J).drop (a+d-1) = xs.drop (a-1) := by
  let ys := xs.take i ++ List.replicate (d+1) J
  have t : ys.length = i+d+1 := by
    simp only [ys,List.length_append,List.length_take,List.length_replicate]
    omega
  change (ys ++ xs.drop (i+1)).drop (a+d-1) = _
  rw [List.drop_append,List.drop_eq_nil_of_le (by omega : ys.length ≤ a+d-1),
    List.nil_append,List.drop_drop,show i+1+(a+d-1-ys.length)=a-1 by omega]

theorem splice_append (xs ys : List Code) (d : ℕ) (J : Code) (b : i < xs.length) :
    splice (xs ++ ys) i d J = splice xs i d J ++ ys := by
  rw [splice,splice,List.take_append_of_le_length b.le,List.drop_append_of_le_length b]
  simp only [List.append_assoc]

theorem fill_eq_raw (b : i < T.2.length) (d : A ≠ []) :
    fill T (i+1) A =
      (compPts T.1 (i+1) A.length (((A.insertionSort (· ≤ ·)).map T.1).map (Code.app T.2[i])),
        splice T.2 i A.length T.2[i]) := by
  have h : A.length ≠ 0 := fun z => d (List.length_eq_zero_iff.mp z)
  simp only [fill,compData,List.length_insertionSort,if_neg h,Nat.add_sub_cancel,
    List.getElem?_eq_getElem b,splice]

theorem round_swap (len : T.2.length = P.length) (c : i+1 < a) (b : a ≤ P.length)
    (size : Q.length = P.length + A.length) (d : A ≠ []) (lo : ∀ k ∈ A, k ≤ P.length+1) (w : Code) :
    RealizeQiTrace.round Q (fill T (i+1) A) (a+A.length) w =
      fill (RealizeQiTrace.round P T a w) (i+1) A := by
  have e : i < T.2.length := by omega
  have t : (fill T (i+1) A).2.length = Q.length := by
    rw [fill_eq_raw e d]
    exact (splice_len _ _ _ e).trans (by omega)
  rw [round_eq t (by omega) (by omega),round_eq len (by omega) b]
  have m : (A.insertionSort (· ≤ ·)).map (rise P.length a w T.1) =
      (A.insertionSort (· ≤ ·)).map T.1 :=
    List.map_congr_left fun k hk => if_pos (lo k ((List.perm_insertionSort ..).mem_iff.mp hk))
  rw [fill_eq_raw e d,fill_eq_raw (by simp only [List.length_append];omega) d,size]
  dsimp only
  rw [List.getElem_append_left e,m,splice_append _ _ _ _ e,splice_drop _ _ _ c (by omega),
    rise_swap _ _ _ _ c b]


end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.round_eq
#print axioms LogicUnity.CrossRepo.RealizeBranches.round_length
#print axioms LogicUnity.CrossRepo.RealizeBranches.rise_swap
#print axioms LogicUnity.CrossRepo.RealizeBranches.splice_len
#print axioms LogicUnity.CrossRepo.RealizeBranches.splice_drop
#print axioms LogicUnity.CrossRepo.RealizeBranches.fill_eq_raw
#print axioms LogicUnity.CrossRepo.RealizeBranches.round_swap
