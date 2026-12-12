import LogicUnity.Lanes.AstraA6.RawPackedCompletion

/-! Peel an entire consecutive portion of a completion chain with
a single range rule. This does not need to materialize triangular rows. -/
namespace LogicUnity.Lanes.AstraA6
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

def completionPredecessor (P : Pat) (x : ℕ) : ℕ :=
  fromEnd (P.getD (x-1) ([],0)).1 3

/-- The n addresses from base+n down to base+1. -/
def completionDescent (base : ℕ) : ℕ → List ℕ
  | 0=>[]
  | n+1=>(base+n+1)::completionDescent base n

theorem completionDescent_eq_range (base n : ℕ) :
    completionDescent base n=(List.range' (base+1) n).reverse := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [completionDescent,ih,List.range'_concat,List.reverse_append,List.reverse_singleton]
    simp [Nat.add_comm _ 1, Nat.add_assoc]

/-- The prefix of the chain above base follows a contiguous span. The
next predecessor at base itself can be a real gap; it is not assumed. -/
theorem chainXs_peel_span (P : Pat) {base lo n fuel : ℕ} (loBase : lo<base)
    (enough : n≤fuel) (edge : ∀ i<n, completionPredecessor P (base+i+1)=base+i) :
    chainXs P lo fuel (base+n)=
      completionDescent base n ++ chainXs P lo (fuel-n) base := by
  induction n generalizing fuel with
  | zero=>simp [completionDescent]
  | succ n ih=>
    cases fuel with
    | zero=>omega
    | succ fuel=>
      have E := edge n (by omega)
      have Active : lo<base+n+1 := by omega
      rw [show base+(n+1)=base+n+1 by omega,chainXs,if_pos Active]
      change _ :: chainXs P lo fuel (completionPredecessor P (base+n+1))=_
      rw [E,ih (by omega) (fun i h=>edge i (h.trans (Nat.lt_succ_self n))),
        completionDescent,Nat.succ_sub_succ_eq_sub,List.cons_append]

theorem chainXs_follow_gap (P : Pat) {x y lo fuel : ℕ}
    (go : lo<x) (step : completionPredecessor P x=y) :
    chainXs P lo (fuel+1) x=x::chainXs P lo fuel y := by
  rw [chainXs,if_pos go]
  change x::chainXs P lo fuel (completionPredecessor P x)=_
  rw [step]

/-- Numeric data for a chain can be checked as ranges, including
true jump links between them and a final stop at the lower cut. -/
theorem chainXs_span_then_gap (P : Pat) {base lo n fuel next : ℕ} (loBase : lo<base)
    (enough : n+1≤fuel) (edge : ∀ i<n, completionPredecessor P (base+i+1)=base+i)
    (nextEq : completionPredecessor P base=next) :
    chainXs P lo fuel (base+n)=
      completionDescent base n ++ base::chainXs P lo (fuel-n-1) next := by
  rw [chainXs_peel_span P loBase (by omega : n≤fuel) edge]
  have L : fuel-n=fuel-n-1+1 := by omega
  conv_lhs => rw [L]
  rw [chainXs_follow_gap P loBase nextEq]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.chainXs_span_then_gap
