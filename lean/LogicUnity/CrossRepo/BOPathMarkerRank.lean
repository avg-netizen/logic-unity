import LogicUnity.CrossRepo.BOPathMarkerCalls

/-!
# Exact relative ranks throughout the U5 children grammar

Under the new reading of a root, the expression x acts by right
multiplication by ω raised to t5 x. All multiplication here is ordinal.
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


theorem relative (h : Solid D a) (r : HasRankU5 z x) :
    Kids5 z → Solid (join D z) (a * ω^x) := by
  induction r with
  | nil => intro _;simpa [join,rows,enc5] using h
  | @succ i b _ ih =>
    intro u
    cases u with
    | child k _ =>
      rw [join_leaf,opow_add_one,← mul_assoc]
      exact basic.step (ih k)
  | @trans z b s _ ih =>
    intro u
    have v := ih ((wf5_M5 z).2.2 u)
    have c := trans_tag h u s
    have e := move h u s
    exact solid h u (.trans c e v.rank) (noDel_move c e v.free)
  | @lim z t f _ ih =>
    intro u
    have c := lim_tag h u t
    have e (m : ℕ) := expand h u t (m+1)
    have v (m : ℕ) := ih m ((wf5_E5 (m+1) z).2.2 u)
    rw [(isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,Ordinal.mul_iSup]
    exact solid h u (.lim _ _ c e (fun m => (v m).rank))
      (limit_free c fun m => ⟨_,e m,(v m).free⟩)

theorem evaluate (h : Solid D a) (k : Kids5 z) :
    Solid (join D z) (a * ω^(t5 z)) :=
  relative h (theorem_J5 ((wf5_ok z).2.2 k)) k

theorem as_kids (u : Kids5 z) : Wf5 z := by
  induction z with
  | nil => exact .nil
  | child i k ih _ =>
    cases u with
    | child v w => exact .child (ih v) w
  | unit | tr | trc => cases u

theorem of_top (u : Top5 z) : Kids5 z := by
  induction u with
  | nil => exact .nil
  | child _ v ih => exact .child ih (as_kids v)

theorem range (h : Solid D a) :
    (∃ z : U5, Kids5 z ∧ HasRankRaw (runAt D z) b) ↔
      ∃ x < siblingOrdinal, b = a * ω^x := by
  constructor
  · rintro ⟨z,k,w⟩
    exact ⟨_,(u5_bound z).1,hasRankRaw_unique w (evaluate h k).rank⟩
  rintro ⟨x,l,rfl⟩
  obtain ⟨z,k,rfl⟩ := Range.kids_surjective x l
  exact ⟨z,k,(evaluate h k).rank⟩


end LogicUnity.CrossRepo.BOPath.Above.Marker

#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.relative
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.evaluate
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.of_top
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.range
