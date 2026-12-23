import LogicUnity.CrossRepo.DotJointPinsAccumulationCappedPocket
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauTerminalSide
import LogicUnity.CrossRepo.DotJointPinsAccumulationPlateauDoubleMark
import LogicUnity.CrossRepo.DotJointPinsAccumulationSafeRootRestore

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationGuardedCrossing
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationNestedGlue
open DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationInactiveComponent
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l w : Ω}

open DotJointPinsAccumulationFrameRestore
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationCappedPocket
open DotJointPinsAccumulationPlateauTerminalSide DotJointPinsAccumulationShellTransition
open DotJointPinsAccumulationUltimatePin DotJointPinsAccumulationPlateauExactRoof
open DotJointPinsAccumulationFrameTransition DotJointPinsAccumulationPlateauDoubleMark
open DotJointPinsAccumulationEndpointTest
theorem guarded_crossing_impossible (U : QuietObstruction q d t δ)
    {k : Ω} (Guard : RootGuard (o) d r k h) (ht : h ≤ t)
    (kl : k ≤ l) (lh : l ≤ h) (Lev : PrefixLevel r l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (si : i < n)
    (xl : x i ≤ l) (ly : l < y i)
    (Mark : Marked (Response n x y E E) (y n) r r) (Fix : FixThrough d n x y) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder h
  have Below := Guard.fix_below hreg U ht b (fun _ z => B.le_of_lt z)
  have rl := Guard.finite.le.trans kl
  obtain ⟨A, AL, AT⟩ := Lev
  have ry := rl.trans_lt ly
  have yY := e.shape.right _ _ si le_rfl
  obtain ⟨M, ML, MT⟩ := Mark
  let T := {o,d,r,k,l,y i} ∪ (M ∪ A)
  have Sub : A ⊆ T := fun _ z => by simp [T,z]
  have dT : d ∈ T := by simp [T]
  have rT : r ∈ T := by simp [T]
  have kT : k ∈ T := by simp [T]
  have lT : l ∈ T := by simp [T]
  have yT : y i ∈ T := by simp [T]
  obtain ⟨f,P,Z⟩ := Fix T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m | m
    exacts [(botElem_le hreg _).trans_lt (ry.trans yY), Guard.low.trans_lt (ry.trans yY),
      ry.trans yY, kl.trans_lt (ly.trans yY), ly.trans yY, yY, ML _ m,
      (AL _ m).trans_lt (ly.trans yY)])
  have C : PosCopy (x n) d T f := ⟨P.mono, fun _ m z => Z _ m z.le, P.bound, P.keep⟩
  have Fr := MT _ _ P (fun _ z => by simp [T,z])
  have Fk := Guard.raise P.mono rT kT Fr
  have Fd : f d ≤ k := (Z _ dT le_rfl).le.trans (Guard.low.trans Guard.finite.le)
  have Fy := P.pin _ si.le yT
  have Fl := (C.mono _ lT _ yT ly).trans_eq Fy
  let g := restoreThrough k f
  have Q : PosCopy (x n) r A g := by
    refine ⟨fun _ z _ w u => restore_order P.mono kT Fk _ (Sub z) _ (Sub w) u,
      fun _ _ z => if_pos (z.le.trans Guard.finite.le), ?_, ?_⟩
    · intro z m
      rcases le_or_gt z k with L | L
      · exact (show g z = z from if_pos L).trans_lt (L.trans_lt (Fk.trans_lt (C.bound _ kT)))
      exact (show g z = f z from if_neg L.not_ge).trans_lt (C.bound _ (Sub m))
    intro n x y e On
    have Ay := AL _ (On _ le_rfl).2
    have Fyh : f (y n) ≤ h := ((C.mono _ (Sub (On _ le_rfl).2) _ yT (Ay.trans_lt ly)).trans_eq Fy).le.trans
      (xl.trans lh)
    exact Guard.keep hreg U ht e (fun _ j => ⟨Sub (On _ j).1,Sub (On _ j).2⟩)
      C (by simp [T]) dT rT kT Fr Fd (Ay.trans lh) Fyh (Ay.trans_lt (lh.trans_lt B.lt)) Below
  have Gl := AT A (Finset.Subset.refl _) _ _ _ Q (fun _ _ z => if_pos (z.trans Guard.finite.le))
  rcases kl.eq_or_lt with E | E
  · exact xl.not_gt ((E.symm.trans_le Fk).trans_lt (E.symm ▸ Fl))
  exact xl.not_gt (Gl.trans_lt ((show g l = f l from if_neg E.not_ge).trans_lt Fl))




#print axioms guarded_crossing_impossible
end LogicUnity.CrossRepo.DotJointPinsAccumulationGuardedCrossing
