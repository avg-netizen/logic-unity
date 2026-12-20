import LogicUnity.CrossRepo.BOPathProjectionCopy

/-!
# A single insertion is bounded by the starting predecessor depth

A row receiving u names produces rows at most 2u entries wider.
The number of other rows is immaterial.
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open RawAncestrySignatures RawOrderedCopy RawCompletionCost RawStableSweep
open RawCompletionLocality RawPersistentPrefix RawStablePrefixAccess
open RawStableCopy Relation
variable {d h u z p q : ℕ} {r r' : Row × ℕ}

theorem length_chain (v : Valid P) (l : ℕ) (k p : ℕ) (t : p≤P.length) :
    (chainXs P l k p).length≤depth P p+1 := by
  induction k generalizing p with
  | zero => simp [chainXs]
  | succ k ih =>
    rw [chainXs]
    split
    · rename_i h
      have b := Nat.zero_lt_of_lt h
      rw [List.length_cons,depth_pred v b t]
      exact Nat.succ_le_succ (ih _ ((predecessor_lt v b t).le.trans t))
    simp

theorem insert_le (v : Valid P) (t : p≤P.length) :
    (inserted P q p).length≤depth P p := by
  have h := length_chain v q p p t
  rw [inserted,List.length_dropLast,List.length_drop]
  omega

theorem cost_le (v : Valid P) (g : Profile P d n) (k : i<P.length) :
    rowCost P i≤d := by
  rw [rowCost,List.getD_eq_getElem _ _ k]
  split
  · rename_i a
    have h := (gap_bounds (v.rows _ k) a).2.1
    have e : gapHi P[i]≤P.length := by omega
    exact (insert_le v e).trans (g.chain _ e)
  exact Nat.zero_le _

theorem block_width (f : RowAt p r) (w : r.1.length≤n) (T : Row)
    (e : r'∈compBlock r p T) : r'.1.length≤n+2*T.length := by
  have z := f.step_fits
  unfold compBlock at e
  rcases List.mem_append.mp e with m|m
  · obtain ⟨j,k,rfl⟩ := List.mem_map.mp m
    have := List.mem_range.mp k
    simp only [completedCore,List.length_append,List.length_take,List.length_dropLast,
      List.length_drop,List.length_range']
    omega
  · obtain rfl := List.mem_singleton.mp m
    simp only [completedCore,List.length_append,List.length_take,List.length_dropLast,
      List.length_drop,List.length_range']
    omega

theorem splice_width (v : Valid P) (k : i<P.length) (g : Profile P h (n+2*d))
    (f : P[i].1.length≤n) (T : Row) (e : T.length≤d) :
    ∀ r∈splice P i P[i] T,r.1.length≤n+2*d := by
  intro r m
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · exact g.width _ ((List.take_prefix ..).subset m)
    · exact (block_width (v.rows _ k) f T m).trans (by omega)
  · obtain ⟨y,a,rfl⟩ := List.mem_map.mp m
    simpa only [laterRow,List.length_map] using g.width _ ((List.drop_suffix ..).subset a)

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.length_chain
#print axioms LogicUnity.CrossRepo.BOPath.Projection.insert_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.cost_le
#print axioms LogicUnity.CrossRepo.BOPath.Projection.block_width
#print axioms LogicUnity.CrossRepo.BOPath.Projection.splice_width
