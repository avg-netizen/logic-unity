import LogicUnity.CrossRepo.RealizeBranchCompare
import LogicUnity.CrossRepo.RawCompletionPrefix

/-!
# The same literal request survives on all longer children

Read the request once at child i. Every stage containing the row produces
the same predecessor list and the same answer codes, including when the
original row and names came from earlier calls.
-/

namespace LogicUnity.CrossRepo.RealizeBranches

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega

variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {E : EmbeddingAlgebra α} {C : ComposeLaws E} {j : E.A} {P Q : Pat} {T : Deck}
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy
open RawCompletionPrefix (inserted_prefix)

def ask (P : Pat) (i : ℕ) := requests (child P i) i
def ins (P : Pat) (i : ℕ) := inputs (child P i) i
def cost (P : Pat) (i : ℕ) := (ask P i).length

structure Live (P : Pat) (i : ℕ) : Prop where
  suit : suitable (row P i).1 = true
  nonempty : ask P i ≠ []

def reply (P : Pat) (T : Deck) (i : ℕ) :=
  ((ins P i).map (pointCode P T)).map (Code.app (actionCode P T i))

def filled (P : Pat) (T : Deck) (i : ℕ) :=
  compPts (pointCode P T) (i+1) (cost P i) (reply P T i)

def enlarged (P : Pat) (i n : ℕ) := fullcomp (child P n) (i+1)

def updated (P : Pat) (T : Deck) (i n : ℕ) :=
  RealizeQiTrace.complete (child P n) (branch P T n) i

variable {i n : ℕ}

theorem request_prefix (v : Valid P) (k : P <+: Q) (e : i < P.length)
    (suit : suitable P[i].1 = true) : requests P i = requests Q i := by
  have b := (gap_bounds (v.rows i e) suit).2.1
  simp only [requests,←prefix_get k e ([],0),List.getD_eq_getElem _ _ e]
  exact inserted_prefix v k (by omega)

theorem final_length (v : Valid P) (e : i < P.length) (suit : suitable P[i].1 = true) :
    (fullcomp P (i+1)).length = P.length + (requests P i).length := by
  have b := (gap_bounds (v.rows i e) suit).2.1
  have t := inserted_sort v (lo:=gapLo P[i]) (show gapHi P[i] ≤ P.length by omega)
  rw [requests,List.getD_eq_getElem _ _ e,fullcomp,Nat.add_sub_cancel,List.getElem?_eq_getElem e]
  exact (comp_post v (i:=i+1) (by omega) e (r:=P[i]) (by congr 1) suit _ t.1 t.2).2.2

namespace Live
variable (r : Live P i) (v : Valid P) (l : Raw.case P = .limit)
include r v l

theorem suitable_at (e : i < width P n) : suitable (child P n)[i].1 = true := by
  rw [←row_eq v l n i e]
  exact r.suit

theorem ask_eq (e : i < width P n) : ask P i = requests (child P n) i := by
  rcases le_total i n with u|u
  · have t := long v l i
    exact request_prefix (valid v l i) (pattern_prefix v l u) t (r.suitable_at v l t)
  exact (request_prefix (valid v l n) (pattern_prefix v l u) e (r.suitable_at v l e)).symm

theorem inputs_eq (e : i < width P n) : ins P i = inputs (child P n) i :=
  congrArg (fun t : List ℕ => t.insertionSort (· ≤ ·)) (r.ask_eq v l e)

theorem low (k : ℕ) (m : k ∈ ins P i) : k < i := by
  have e := long v l i
  have b := (gap_bounds ((valid v l i).rows i e) (r.suitable_at v l e)).2.1
  have t := inserted_sort (valid v l i) (lo:=gapLo (child P i)[i])
    (show gapHi (child P i)[i] ≤ (child P i).length by unfold width at e;omega)
  rw [ins,inputs,requests,List.getD_eq_getElem _ _ e] at m
  have := (t.2 k m).2
  omega

theorem length (e : i < width P n) :
    (enlarged P i n).length = width P n + cost P i := by
  rw [enlarged,cost,r.ask_eq v l e]
  exact final_length (valid v l n) e (r.suitable_at v l e)

end Live

namespace AtLimit
variable (h : AtLimit C j P T) (r : Live P i)

theorem completed (h : AtLimit C j P T) (r : Live P i) (e : i < width P n) :
    Realized C j (enlarged P i n) (updated P T i n) :=
  ((h.finite n).complete e (r.suitable_at h.ok.valid h.lim e)).1

include h r

theorem update_code (e : i < width P n) :
    (updated P T i n).1 = compPts (branch P T n).1 (i+1) (cost P i) (reply P T i) := by
  have d : cost P i ≠ 0 := fun z => r.nonempty (List.length_eq_zero_iff.mp z)
  have g : i < (branch P T n).2.length := by rw [(h.finite n).length];exact e
  have w : (branch P T n).2[i]? = some (actionCode P T i) := by
    rw [h.action n i e,rowCode,List.getD_eq_getElem _ _ g,List.getElem?_eq_getElem g]
  have s : (ins P i).map (pointCode P T) = (ins P i).map (branch P T n).1 :=
    List.map_congr_left fun k m => h.point n k
      (by have := r.low h.ok.valid h.lim k m;omega)
  rw [updated,RealizeQiTrace.complete,←r.ask_eq h.ok.valid h.lim e,fill,compData]
  simp only [List.length_insertionSort,show (ask P i).length = cost P i from rfl,if_neg d,
    Nat.add_sub_cancel,w,reply,s]
  rfl

theorem agrees_filled (e : i < width P n) (k : ℕ) (b : k ≤ width P n + cost P i + 1) :
    filled P T i k = (updated P T i n).1 k := by
  rw [h.update_code r e,filled]
  simp only [compPts]
  split
  · exact h.point n k (by omega)
  split
  · rw [h.point n 0 (by omega)]
  exact h.point n _ (by omega)

end AtLimit

end LogicUnity.CrossRepo.RealizeBranches

#print axioms LogicUnity.CrossRepo.RealizeBranches.request_prefix
#print axioms LogicUnity.CrossRepo.RealizeBranches.final_length
#print axioms LogicUnity.CrossRepo.RealizeBranches.Live.ask_eq
#print axioms LogicUnity.CrossRepo.RealizeBranches.Live.low
#print axioms LogicUnity.CrossRepo.RealizeBranches.Live.length
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.completed
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.update_code
#print axioms LogicUnity.CrossRepo.RealizeBranches.AtLimit.agrees_filled
