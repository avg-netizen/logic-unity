import LogicUnity.CrossRepo.RealizeBranchExpansion
import LogicUnity.CrossRepo.RealizeQiCompletion

/-!
# Equality of the two literal limits

Complete a retained row in the parent and follow all its E children.
This gives the completed limit stream, including the precise inherited
word at every position. In particular every original row with a genuine
request occurs in such a diagram after appending two rows.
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

def owner (i d k : ℕ) := if k < i then k else max i (k-d)

theorem splice_source (xs : List Code) (d : ℕ) (b : i < xs.length) (k : ℕ) (e : k < xs.length + d) :
    (splice xs i d xs[i]).getD k .gen = xs.getD (owner i d k) .gen := by
  have fit : owner i d k < xs.length := by unfold owner;split <;> omega
  have sk : k < (splice xs i d xs[i]).length := by rw [splice_len _ _ _ b];omega
  rw [List.getD_eq_getElem _ _ sk,List.getD_eq_getElem _ _ fit]
  unfold splice
  have left : (xs.take i).length = i := by rw [List.length_take,Nat.min_eq_left b.le]
  have size : (xs.take i ++ List.replicate (d+1) xs[i]).length = i+d+1 := by
    rw [List.length_append,left,List.length_replicate];omega
  by_cases low : k < i
  · rw [List.getElem_append_left (by omega),List.getElem_append_left (by omega),List.getElem_take]
    simp only [owner,if_pos low]
  by_cases mid : k ≤ i+d
  · rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega),
      List.getElem_replicate]
    have a : owner i d k = i := by rw [owner,if_neg low,max_eq_left (by omega)]
    simp only [a]
  rw [List.getElem_append_right (by omega),List.getElem_drop]
  congr 1
  rw [owner,if_neg low,max_eq_right (by omega)]
  omega

namespace Lower
variable (h : Lower P a i)
include h

theorem pattern_swap (n : ℕ) :
    child (fullcomp (attach P a) (i+1)) n = enlarged (attach P a) i n := by
  let U := P.take (a-1)
  let B := P.drop (a-1)
  have x := h.before
  have y := h.fit
  have t := h.three
  have part : U ++ B = P := List.take_append_drop ..
  have pre : U <+: P := List.take_prefix ..
  have addr : U.length+1 = a := by simp only [U,List.length_take];omega
  have baseU := h.valid.starts.take (a-1)
  rw [List.take_of_length_le (by change 2 ≤ a-1;omega)] at baseU
  have uv : Valid U := h.valid.prefix baseU pre
  have e : i < U.length := by omega
  have awake : suitable U[i].1 = true :=
    (congrArg (fun r : Row × ℕ => suitable r.1) (pre.getElem e)).trans h.suitable_at
  have bd := RawReplicaSweep.valid_suffix_bounds h.valid part.symm addr
  have r := complete_before_cut uv addr (show a ≤ P.length+1 by omega) e awake
    (by simp only [B,List.length_drop];omega) bd (n+1)
  have w := run h.original.1 h.original.2 n
  have g : Raw.E (fullcomp (attach P a) (i+1)) (n+1) = some (enlarged (attach P a) i n) := by
    simpa only [part,←show attach P a = P ++ [nodeRow a (P.length+1)] from rfl,w,Option.map_some,
      enlarged] using r
  rw [child,g];rfl

theorem before_all (n : ℕ) : i < width (attach P a) n :=
  h.idx.trans_le (h.retained n).length_le

theorem after (s : AtLimit C j (attach P a) T) :
    AtLimit C j (fullcomp (attach P a) (i+1)) (RealizeQiTrace.complete (attach P a) T i) := by
  have k : P <+: attach P a := List.prefix_append ..
  have e := h.idx.trans_le k.length_le
  have suit : suitable (attach P a)[i].1 = true :=
    (congrArg (fun r : Row × ℕ => suitable r.1) (k.getElem h.idx)).symm.trans h.suitable_at
  obtain ⟨q,_,l⟩ := s.ok.complete e suit
  exact ⟨q,h.valid_after.2,fun x b => (l x (by omega)).trans (s.base x b)⟩

theorem point_swap (s : AtLimit C j (attach P a) T) :
    pointCode (fullcomp (attach P a) (i+1)) (RealizeQiTrace.complete (attach P a) T i) =
      filled (attach P a) T i := by
  funext k
  have z := long h.original.1 h.original.2 k
  rw [pointCode,h.branch_swap s.ok.length]
  exact (s.agrees_filled h.live (h.before_all k) k (by omega)).symm

theorem word_swap (s : AtLimit C j (attach P a) T) (k : ℕ) :
    actionCode (fullcomp (attach P a) (i+1)) (RealizeQiTrace.complete (attach P a) T i) k =
      actionCode (attach P a) T (owner i (cost (attach P a) i) k) := by
  have z := long h.original.1 h.original.2 k
  have b := h.before_all k
  have e := (s.finite k).length
  change (branch (attach P a) T k).2.length = width (attach P a) k at e
  have t : i < (branch (attach P a) T k).2.length := by omega
  have w : owner i (cost (attach P a) i) k < width (attach P a) k := by
    unfold owner;split <;> omega
  rw [actionCode,h.branch_swap s.ok.length,updated,RealizeQiTrace.complete,
    ←h.live.ask_eq h.original.1 h.original.2 b,fill_eq_raw t h.live.nonempty,s.action k _ w]
  exact splice_source _ _ t _ (by omega)

end Lower

def close (P : Pat) := P ++ [expansionTag P.length P.length]

theorem any_request (v : Valid P) (e : i < P.length) (suit : suitable P[i].1 = true)
    (ne : requests P i ≠ []) : Lower (close P) (P.length+1) i := by
  have k : P <+: close P := List.prefix_append ..
  refine ⟨valid_snoc v (expansionTag_at le_rfl),by omega,by simp [close],?_,?_⟩
  · rw [←prefix_get k e,List.getD_eq_getElem _ _ e];exact suit
  rwa [←request_prefix v k e suit]

open RealizeQiCompletion (middle raw_step)

theorem genuine : Lower (close middle) 5 3 ∧ ask (attach (close middle) 5) 3 = [2] ∧
    owner 3 (cost (attach (close middle) 5) 3) 4 = 3 := by
  have h : Lower (close middle) 5 3 := any_request raw_step.2.2.2.1 (by decide : 3 < middle.length)
    rfl (by decide)
  refine ⟨h,?_,?_⟩
  · exact (request_prefix h.valid (h.retained 3) h.idx h.suitable_at).symm.trans rfl
  rw [h.same_cost];rfl


end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.splice_source
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.pattern_swap
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.after
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.point_swap
#print axioms LogicUnity.CrossRepo.RealizeBranches.Lower.word_swap
#print axioms LogicUnity.CrossRepo.RealizeBranches.any_request
#print axioms LogicUnity.CrossRepo.RealizeBranches.genuine
