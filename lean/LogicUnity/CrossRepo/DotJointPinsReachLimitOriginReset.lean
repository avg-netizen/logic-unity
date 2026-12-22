import LogicUnity.CrossRepo.DotJointPinsReachLimitOriginFix

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginStep DotJointPinsReachLimitOriginFix
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ v l k p : Ω}
variable {F : Finset Ω} {f : Ω → Ω} {s' : Ω}

/-- Restore at the successor of a plain cofinal origin even if the
origin itself rises. The rise must be a direct pin; restoring just
through b would *not* preserve the short rows at its successor. -/
theorem restore_through_origin_next (U : QuietObstruction q d t δ)
    (D : GuardTail d b t δ) (A : SourceRowsBefore (o) d b t δ) (Act : AnyMotion (o) d b)
    (K : b ⋖ k) (Top : IsGreatest {z | Reach b z} l) (B : l ≤ t)
    (T : RootGuard (o) d v p l) (pb : p < b) (P : PosCopy s' d F f)
    (O : o ∈ F) (D₀ : d ∈ F) (B₀ : b ∈ F) (K₀ : k ∈ F) (V₀ : v ∈ F) (P₀ : p ∈ F)
    (Fd : f d = d) (Fb : b ≤ f b) (Fv : v ≤ f v)
    (Rows : SourceRow (o) d (f b) t δ) (Rise : b < f b → PinnedFrom d b (f b))
    (L : ∀ z ∈ F, z ≤ l) (L' : ∀ z ∈ F, f z ≤ l) (Low : ∀ z ∈ F, z < b → z ≤ p) :
    PosCopy s' k F (restoreThrough k f) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,C⟩ := exists_covBy_of_noMaxOrder l
  have Fix := fix_through_plain_origin_step hreg U D A Act K Top B (fun _ h => C.le_of_lt h)
  have Fk := le_of_not_gt (K.2 (Fb.trans_lt (P.mono _ B₀ _ K₀ K.lt)))
  refine ⟨restore_order P.mono K₀ Fk,fun _ _ h => if_pos h.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z k with h|h
    · exact (show restoreThrough k f z = z from if_pos h).trans_lt
        (h.trans_lt (Fk.trans_lt (P.bound _ K₀)))
    exact (show restoreThrough k f z = f z from if_neg h.not_ge).trans_lt (P.bound _ m)
  intro n x y e m
  have Z := (m _ le_rfl).2
  refine keep_origin_step hreg U D A Act K Top.1 B P D₀ B₀ K₀ Fd Fb Rows Rise e m
    (L _ Z) (L' _ Z) ((L _ Z).trans_lt C.lt) Fix ?_
  intro H Same No
  have Lx (r) (s : r ≤ n) : x r ≤ k → x r ≤ p := by
    intro z
    have s' := s.lt_of_ne (fun E => H.not_ge ((congrArg y E.symm).le.trans
      ((Same _ s z).symm.le.trans z)))
    exact Low _ (m _ s).1 (lt_of_not_ge (fun a => No ⟨r,s',a,z⟩))
  have Ly (r) (s : r ≤ n) : y r ≤ k → y r ≤ p := by
    intro z
    have a := (e.shape.le _ s).trans z
    exact (Same _ s a).symm.le.trans (Lx _ s a)
  have K' := T.keep hreg U B e m P O D₀ V₀ P₀ Fv
    (Fd.trans_le (T.low.trans T.finite.le)) (L _ Z) (L' _ Z) ((L _ Z).trans_lt C.lt)
    (T.fix_below hreg U B c (fun _ v => C.le_of_lt v))
  refine K'.congr ?_ ?_
  · intro r a
    change restoreThrough p f (x r) = restoreThrough k f (x r)
    by_cases c : x r ≤ k
    · exact (if_pos (Lx _ a c)).trans (if_pos c).symm
    exact (if_neg (fun z => c (z.trans (pb.le.trans K.le)))).trans (if_neg c).symm
  · intro r a
    change restoreThrough p f (y r) = restoreThrough k f (y r)
    by_cases c : y r ≤ k
    · exact (if_pos (Ly _ a c)).trans (if_pos c).symm
    exact (if_neg (fun z => c (z.trans (pb.le.trans K.le)))).trans (if_neg c).symm

#print axioms restore_through_origin_next

end LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset

