import LogicUnity.CrossRepo.BOPathMarkerShape

/-!
# The M and E steps with an arbitrary earlier block

In the copied forest the only suitable rows have trivial completion
even in the new context. The old rows are protected by stability.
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


theorem copy (h : Solid D a) (k : Kids5 z) (s : steps5 z ≠ 0) :
    copied (runAt D z) = some (runAt D (M5 z)) := by
  rw [run_eq,run_eq]
  exact (copied_enc5 z).2.2 k s _ 3 0 (point D) rfl le_rfl (point_gt h.pos)

theorem move (h : Solid D a) (k : Kids5 z) (s : steps5 z ≠ 0) :
    M (runAt D z) = some (runAt D (M5 z)) := by
  apply M_of_triv (copy h k s)
  intro r m l
  simpa using stable h ((wf5_M5 z).2.2 k) [] r m l

theorem trans_tag (h : Solid D a) (k : Kids5 z) (s : steps5 z ≠ 0) :
    Raw.case (runAt D z) = .M := by
  have c : copied (runAt D z) ≠ none := by rw [copy h k s];simp
  have l := point_gt h.pos
  cases k with
  | nil => exact absurd rfl s
  | @child i w _ f =>
    let b := point D + size5 i
    obtain ⟨X,u,j,e,t⟩ := (enc5_last_trans w).1 ((wf5_ok w).1 f) s
      b 3 (b+1) (by unfold b;omega) (by decide) (by omega)
    let P := base ++ D ++ (enc5 i 3 0 0 (point D) ++ nodeRow 3 b :: X)
    have y : runAt D (.child i w) = P ++ [(u,j)] := by
      rw [run_eq,enc5]
      simp only [P,b] at e ⊢
      rw [e]
      simp [List.append_assoc]
    have lp : P.length ≠ 1 := by simp [P,base]
    unfold Raw.case
    rw [if_neg c,y,if_neg (by simp;omega),kind_concat lp,
      if_neg (fun h => t h.1),if_neg (fun h => t h.1)]

theorem lim_tag (h : Solid D a) (k : Kids5 z) (s : Lim5 z) :
    Raw.case (runAt D z) = .limit := by
  have l := point_gt h.pos
  obtain ⟨X,q,j,t,e⟩ := enc5_last_lim z (.inl ((wf5_ok _).2.2 k)) s 3 0 0
    (point D) (by omega)
  rw [run_eq,e,← List.append_assoc,List.append_assoc base D,case_node,if_neg t.ne']

theorem expand (h : Solid D a) (k : Kids5 z) (s : Lim5 z) (m : ℕ) :
    E (runAt D z) m = some (runAt D (E5 m z)) := by
  have l := point_gt h.pos
  rw [run_eq,run_eq]
  exact E_enc5 m z (.inl ((wf5_ok _).2.2 k)) s 3 0 0 (point D) (base++D)
    rfl l.le l (by omega) (by omega)


end LogicUnity.CrossRepo.BOPath.Above.Marker

#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.copy
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.move
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.trans_tag
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.lim_tag
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.expand
