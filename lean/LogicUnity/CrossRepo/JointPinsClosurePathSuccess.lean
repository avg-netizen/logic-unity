import LogicUnity.CrossRepo.JointPinsClosurePathObstruction

/-!
# A restart always reaches the next rigid start
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

/-- Passage to the very next rigid start, with quietness relative to
the original base q. -/
structure PathStep (z q d a w t δ : Ω) : Prop where
  block : PathBlock z d a t
  gap : a < w
  clear : ∀ j, a < j → j < w → ¬Reach j w
  region : Region w t δ
  quiet : QuietRoof q w

def PathSuccess (z q d t δ : Ω) := ∃ a w, PathStep z q d a w t δ

theorem PathStep.rigid (P : PathStep (o) q d a w t δ) : PathRigid (o) w :=
  (P.region.rigid_input hreg).path

theorem PathStep.next (P : PathStep (o) q d a w t δ)
    (V : Reach j t) (L : d < j) (I : PathRigid (o) j) : w ≤ j :=
  le_of_not_gt fun k => P.block.no_middle hreg P.gap P.region.top.1 P.clear L k V I

include hreg in
theorem RestartChild.quiet_above (D : RestartChild d r j t t δ)
    (Q : QuietRoof q d) : QuietRoof q j := by
  have R := D.outer.top.1
  intro n x y e Y i s g
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  have Z := (e.shape.right _ _ s le_rfl).trans_eq Y
  have V := Y.trans_lt (D.high.trans D.outer.bound)
  rcases lt_or_ge (y i) d with k|k
  · have M := descend hreg e (show Reach d (y n) from
      Y.symm ▸ Reach.lower R D.low.le D.high.le) s k m
    exact m.ne (Q _ _ _ M.2 rfl 1 (by decide) g)
  have H := k.lt_of_ne fun z =>
    m.ne (((D.outer.fixed _ _ _ e V i s k (Z.trans D.high).le
      (D.past.trans_eq Y.symm) {y i}
      (by simpa using e.shape.right _ _ s le_rfl)).elim fun _ A =>
        (A.1.pin i s.le (Finset.mem_singleton_self _)).symm.trans
          (A.2 _ (Finset.mem_singleton_self _) z.ge)))
  have X := D.outer.over e V s H (Z.trans D.high).le (D.past.trans_eq Y.symm)
  obtain ⟨_,L,_,b,_,A⟩ := D.net _ (m.trans Z)
  have M := descend hreg e (reach_refl _) s (e.shape.right _ _ s le_rfl) m
  exact m.ne (A _ _ _ M.2 (b.trans_eq Y.symm) V 1 (by decide) X L)

theorem PathSuccess.of_restart (I : PathRigid (o) d) (Q : QuietRoof q d)
    (K : MinimalMixed t δ) (B : RestartRegion d r t δ)
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : d < x i) (l : x i < y i) (m : y i ≤ t) : PathSuccess (o) q d t δ := by
  obtain ⟨w,N,T,_⟩ := K.local_restart hreg B e h v s g l m
  have A := (T.rigid_input hreg).path
  refine ⟨d,w,⟨I,B.top.1,le_rfl,B.top.1,fun h => (lt_irrefl _ h).elim,?_⟩,
    N.low,fun _ => N.net.clear hreg,T,N.quiet_above hreg Q⟩
  intro z R M
  rcases lt_or_ge z w with k|k
  · exact le_of_not_gt fun g => N.net.clear hreg g k (R.lower k.le T.lt.le)
  exact (N.low.not_ge (A.floor hreg (Reach.lower T.top.1 k (reach_le R))
    M.choose_spec (Reach.lower B.top.1 M.choose_spec.1.le (reach_le R)))).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathStep.rigid
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathStep.next
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartChild.quiet_above
#print axioms LogicUnity.CrossRepo.JointPinsClosure.PathSuccess.of_restart
