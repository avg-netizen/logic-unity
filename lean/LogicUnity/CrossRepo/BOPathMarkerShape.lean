import LogicUnity.CrossRepo.BOPathMarkerIsolated

/-!
# Adding the full children forest above a nonempty solid block

The inherited target is 3 and all local addresses start after D.
Only a link to 3 is needed to interpret a successor at this level.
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


def rows (D : Pat) (z : U5) := enc5 z 3 0 0 (point D)
def join (D : Pat) (z : U5) := D ++ rows D z
def runAt (D : Pat) (z : U5) := base ++ join D z

theorem run_eq (D : Pat) (z : U5) :
    runAt D z = (base++D)++enc5 z 3 0 0 (point D) := (List.append_assoc ..).symm

theorem join_len (D : Pat) (z : U5) : (join D z).length = D.length + size5 z := by
  rw [join,rows,List.length_append,length_enc5]

theorem join_leaf (D : Pat) (z : U5) :
    join D (.child z .nil) = push (join D z) 3 := by
  simp only [join,rows,enc5,push,point_add,length_enc5,List.append_assoc]

theorem join_pos (h : Solid D a) (z : U5) : 0 < (join D z).length := by
  rw [join_len]
  exact h.pos.trans_le (Nat.le_add_right _ _)

theorem valid_rows (v : Valid P) (r : HardyVisibility.AllRows (P.length+1) U) :
    Valid (P++U) := by
  refine ⟨v.starts.trans (List.prefix_append ..),?_⟩
  intro i l
  by_cases e : i < P.length
  · rw [List.getElem_append_left e];exact v.rows i e
  rw [List.length_append] at l
  rw [List.getElem_append_right (by omega)]
  simpa only [show P.length+1+(i-P.length)=i+1 by omega] using
    r (i-P.length) (by omega)

theorem ok (h : Solid D a) (k : Kids5 z) : Valid (runAt D z) := by
  have l := point_gt h.pos
  rw [run_eq]
  exact valid_rows h.ok ((SubtlePlainGamma0.rows_enc5 z).1 3 0 0 (point D)
    ((wf5_ok z).2.2 k) l.le l (fun e => by omega) (by simp))

theorem stable (h : Solid D a) (k : Kids5 z) : Stable (runAt D z) := by
  rw [run_eq]
  intro tail r m s
  rcases List.mem_append.mp m with v|v
  · rw [List.append_assoc]
    exact h.st _ r v s
  exact (triv_enc5 z).1 ((wf5_ok z).2.2 k) D tail 3 0 (point D) rfl
    (point_gt h.pos) r v s

theorem solid (h : Solid D a) (k : Kids5 z) (r : HasRankRaw (runAt D z) b)
    (f : NoDel (runAt D z)) : Solid (join D z) b :=
  ⟨⟨join_pos h z,ok h k,stable h k,
    isolated_append h.iso ((isolated z).2.2 k 3 0 (point D) le_rfl (point_gt h.pos).le),r⟩,f⟩


end LogicUnity.CrossRepo.BOPath.Above.Marker

#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.join_leaf
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.valid_rows
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.ok
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.stable
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.solid
