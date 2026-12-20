import LogicUnity.CrossRepo.BOPathMarkerScale

/-!
# The supremum itself in five rows

All finite stages use the same two starting rows. A link to the first
pending marker copies that marker with its pending row, giving exactly
the dyadic subsequence of stages.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Marker
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}
open LogicUnity.TrackA.U5
variable {z t : U5} {c d p q : ℕ}


def headBlock (D : Pat) := base ++ D ++ [nodeRow 3 (point D),
  ([3,point D,point D+1,point D+2],1)]

def endBlock (D : Pat) := push (strip D 1) (point D+2)

theorem visible (D : Pat) (n : ℕ) :
    base ++ strip D n = headBlock D ++
      enc5 (markers n) (point D+1) 3 (point D) (point D+2) := by
  simp only [headBlock,strip,join,rows,unitAt,enc5,size5,List.nil_append,
    Nat.add_zero,List.append_assoc,List.cons_append]

theorem head_size (D : Pat) : (headBlock D).length+1=point D+2 := by
  simp only [headBlock,List.length_append,List.length_cons,List.length_nil,point]

theorem end_len (D : Pat) : (endBlock D).length=D.length+5 := by
  rw [endBlock,push,List.length_append,strip_len,List.length_singleton]

theorem open_end (h : Solid D a) (m : ℕ) :
    E (base++endBlock D) m = some (base++strip D (2^m)) := by
  have l := point_gt h.pos
  rw [endBlock,push,← List.append_assoc,visible,visible,nodeRow,
    if_neg (by omega : point D+2≠0),E_concat]
  change Eiter (point D+2) m _ = _
  rw [Eiter_block5 (head_size D) (by omega) (by omega) (by omega) (by omega),
    double_markers,one_mul]

theorem dyadic_sup :
    (⨆ m : ℕ, action (2^(m+1)) 0) = siblingOrdinal := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n => action n 0) (2^(m+1))
  refine Ordinal.iSup_le fun n => le_trans ?_ (Ordinal.le_iSup
    (fun i : ℕ => action (2^(i+1)) 0) n)
  exact (action_strict 0).monotone (by have := Nat.lt_two_pow_self (n:=n+1);omega)

theorem endpoint (h : Solid D a) : Solid (endBlock D) (a * siblingOrdinal) := by
  have l := point_gt h.pos
  have c : Raw.case (base++endBlock D) = .limit := tag _ (by omega)
  have p : point D+2 < point (strip D 1) := by
    simp only [point,List.length_append,strip_len];omega
  have v (m : ℕ) := strip_solid h (2^(m+1)) (Nat.two_pow_pos _)
  apply (strip_solid h 1 (by decide)).push (by omega) p
  · rw [← dyadic_sup,Ordinal.mul_iSup]
    exact .lim _ _ c (fun i => open_end h (i+1)) (fun i => (v i).rank)
  exact limit_free c fun i => ⟨_,open_end h (i+1),(v i).free⟩


end LogicUnity.CrossRepo.BOPath.Above.Marker

#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.visible
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.end_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.open_end
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.dyadic_sup
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.endpoint
