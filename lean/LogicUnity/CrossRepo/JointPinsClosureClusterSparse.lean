import LogicUnity.CrossRepo.JointPinsClosureClusterStop

/-!
# A direct pin pulls back along reach and forces cofinal predecessors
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

theorem DirectPin.cofinal (D : DirectPin j w k) (h : j < w) :
    ReachCofinal j j := by
  classical
  have z : w < k := E.shape D |>.right 0 1 (by decide) le_rfl
  intro b p
  let F : Finset Ω := {b,j,w}
  obtain ⟨f,P⟩ := E.respond D F (by
    intro u i
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl
    exacts [p.trans (h.trans z),h.trans z,z])
  have B : b ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have W : w ∈ F := by simp [F]
  have X : f b = b := P.fix _ B p
  have Y : f w = j := P.pin 0 (by decide) W
  have R : Reach (f j) (f w) := P.keep _ _ _ D.reach (fun _ _ => ⟨J,W⟩)
  exact ⟨_,X.symm.trans_lt (P.mono _ B _ J p),(P.mono _ J _ W h).trans_eq Y,by rwa [Y] at R⟩

theorem DirectPin.pull (D : DirectPin j w k) (R : Reach v w) (g : j < v) (H : v ⋖ u) :
    DirectPin j v u := by
  classical
  have z : w < k := E.shape D |>.right 0 1 (by decide) le_rfl
  have b := reach_le R
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact g.trans H.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact H.lt
  · intro i q
    interval_cases i
    exacts [g.le,le_rfl]
  intro F L
  have W (a) (m : a ∈ F) := H.le_of_lt (L _ m)
  let G := insert v (insert w F)
  have V : v ∈ G := by simp [G]
  have Y : w ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  obtain ⟨f,P⟩ := E.respond D G (by
    intro a m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact b.trans_lt z
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [z,((W _ m).trans b).trans_lt z])
  have E' : f w = j := P.pin 0 (by decide) Y
  have Q : Reach (f v) (f w) := P.keep _ _ _ R (fun _ _ => ⟨V,Y⟩)
  rw [E'] at Q
  have O : OrderOn F f := fun _ m _ i => P.mono _ (I m) _ (I i)
  refine ⟨Function.update f v j,O.top W (reach_le Q),?_,?_,?_,?_⟩
  · intro a m t
    exact (Function.update_of_ne (t.trans g).ne _ _).trans (P.fix _ (I m) t)
  · intro i r m
    interval_cases i
    exacts [Function.update_self ..,(lt_irrefl u (L _ m)).elim]
  · intro a m
    change Function.update f v j a < u
    rcases (W _ m).eq_or_lt with rfl|h
    · rw [Function.update_self]
      exact g.trans H.lt
    rw [Function.update_of_ne h.ne]
    exact ((P.mono _ (I m) _ V h).trans_le (reach_le Q)).trans (g.trans H.lt)
  intro n x y e i
  exact (top_iff O W i Q).mpr (P.keep _ _ _ e (fun _ m => ⟨I (i _ m).1,I (i _ m).2⟩))

/-- The weaker hypothesis that a final interval below j contains no
other moving start with cofinally many predecessors reaching it. -/
def IsolatedCluster (z d j : Ω) :=
  ∃ r, r < j ∧ ∀ v, r < v → v < j → AnyMotion z d v → ¬ReachCofinal v v

theorem NoMovingCluster.isolated (D : NoMovingCluster z' d j) (g : d < j) :
    IsolatedCluster z' d j := ⟨d,g,fun _ _ h => D _ h⟩

include hreg in
theorem DirectPin.active (D : DirectPin j w k) (M : AnyMotion (o) d j)
    (h : j < w) : AnyMotion (o) d w :=
  moves_chain hreg M ⟨_,D.motion (M.choose_spec.lo.trans M.choose_spec.1) h⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.DirectPin.cofinal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.DirectPin.pull
#print axioms LogicUnity.CrossRepo.JointPinsClosure.DirectPin.active
#print axioms LogicUnity.CrossRepo.JointPinsClosure.NoMovingCluster.isolated
