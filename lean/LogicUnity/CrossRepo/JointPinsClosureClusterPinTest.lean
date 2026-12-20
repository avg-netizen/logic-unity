import LogicUnity.CrossRepo.JointPinsClosureClusterBounded

/-!
# A direct pin supplies the anchor test at an isolated child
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

theorem ChainBefore.pin_test (U : QuietObstruction q d t δ)
    (D : ChainBefore d p j δ) (A : ReachParent p j) (B : j ≤ t)
    (M : AnyMotion (o) d p) (N : IsolatedBefore (o) d j)
    (I : IsolatedCluster (o) d j) (X : ¬Step j)
    (T : DirectPin p j k) (K : j ⋖ k) (R : Reach j k) : AnchorTest d p j k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,g,l,⟨v,r,G,L,Y⟩,Q⟩ := D.high_anchor A I
  obtain ⟨H,Z,W⟩ := N.stop_lower hreg U B M A.lt X
  obtain ⟨u,P'⟩ := exists_covBy_of_noMaxOrder p
  have h := M.choose_spec.1
  have V := le_of_not_gt (P'.2 A.lt)
  let F := {o,d,p,u,b,j,k} ∪ (G ∪ H)
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [botElem_le hreg _,h.le.trans (A.lt.le.trans K.le),A.lt.le.trans K.le,V.trans K.le,
      l.le.trans K.le,K.le,le_rfl,(L _ m).trans (r.le.trans K.le),(Z _ m).le.trans K.le]
  intro F' s f I' P fd fp
  apply le_of_not_gt
  intro fj
  have d' : d ∈ F' := I' (by simp [F])
  have p' : p ∈ F' := I' (by simp [F])
  have u' : u ∈ F' := I' (by simp [F])
  have b' : b ∈ F' := I' (by simp [F])
  have j' : j ∈ F' := I' (by simp [F])
  have Y' := T.map P p' j' (I' (by simp [F]))
  have E := N.ends hreg U B M A.lt
  rcases fp.eq_or_lt with e|m
  · exact fj.not_ge (E.map_lower hreg T A.lt K (reach_trans A.reach R)
      P p' j' (I' (by simp [F])) e.symm)
  have fR : Reach (f d) (f p) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower h.le (A.lt.le.trans B)) (fun _ _ => ⟨d',p'⟩)
  have S' := W (fun _ a => I' (by simp [F,a])) P (fR.lower fd fp)
  have fu := V.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fj)
    (fun l => (P.mono _ u' _ j' l).trans fj)
  have H' := ChainActive.image_above hreg U M P' P (I' (by simp [F]))
    d' p' u' S' fp (fu.le.trans B)
  have x := P.mono _ p' _ j' A.lt
  have y := Q _ m (x.trans fj) H' (Y'.cofinal x) _ Y'.reach
  have z := Y (fun _ i => I' (by simp [F,i])) P fd fp
  exact y.not_gt (z.trans_lt (P.mono _ b' _ j' l))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.pin_test
