import LogicUnity.CrossRepo.JointPinsClosureRootsExit

/-!
# A complete restart whenever strict reach predecessors are locally bounded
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
variable {u' w' : Ω}
variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.close_motion (g : u < j) (V : j ≤ v) (Q : NoCluster u j)
    (L : ∀ z < j, ∃ x, z < x ∧ x < j ∧ AnyMotion (o) d x) : AnyMotion (o) d j := by
  have T : ActiveTo hreg d u v j := by
    intro z _ m
    obtain ⟨x,h,k,M⟩ := L _ m
    exact ⟨_,h,k.le.trans V,M⟩
  have A := D.roots hreg T (fun _ b h => Q _ b h.le)
  have Z : FreeStart u j := by
    intro z h k R
    obtain ⟨_,l,w,M⟩ := L _ k
    exact D.free hreg M (h.trans l) (w.le.trans V) _ h l (R.lower l.le w.le)
  have N : ¬Step j := by
    rintro ⟨z,H⟩
    obtain ⟨_,l,w,_⟩ := L _ H.lt
    exact H.2 l w
  have B := A.lift hreg D Q Z V g N
  exact B.flat.motion hreg ((D.reach hreg).lower g.le V) D.first.lo D.motion.1.le g L

theorem ShieldedWindow.greatest_motion_below (Q : NoCluster u l) (V : l ≤ v)
    (B : ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ l) :
    ∃ j, u ≤ j ∧ j ≤ l ∧ AnyMotion (o) d j ∧
      ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j := by
  let T := {j | j ≤ v ∧ AnyMotion (o) d j}
  have H : l ∈ upperBounds T := fun _ h => B _ h.2 h.1
  obtain ⟨j,J,N⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds T) ⟨_,H⟩
  have k := le_of_not_gt (N _ H)
  have G : u ∈ T := ⟨(D.up hreg).le,_,D.motion⟩
  refine ⟨_,J G,k,?_,fun _ M s => J ⟨s,M⟩⟩
  by_contra X
  refine X (D.close_motion hreg ((J G).lt_of_ne fun e => X (e ▸ G.2)) (k.trans V)
    (Q.sub le_rfl k) ?_)
  intro z g
  have L : ¬∀ y ∈ T, y ≤ z := fun V => N z (show z ∈ upperBounds T from
    fun y m => V y m) g
  push Not at L
  obtain ⟨y,V,m⟩ := L
  exact ⟨_,m,(J V).lt_of_ne (fun e => X (e ▸ V.2)),V.2⟩

theorem ShieldedWindow.greatest_motion (Q : NoCluster u v) :
    ∃ j, u ≤ j ∧ j ≤ v ∧ AnyMotion (o) d j ∧
      ∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j :=
  D.greatest_motion_below hreg Q le_rfl fun _ _ => id

theorem ShieldedWindow.exit_below (Q : NoCluster u l) (V : l ≤ v)
    (B : ∀ z, AnyMotion (o) d z → z ≤ v → z < l) (Z : FreeStart u l) :
    ∃ j l m, ShieldedExit hreg q d a p c t δ b r u w v j l m := by
  obtain ⟨j,g,h,⟨k,M⟩,J⟩ := D.greatest_motion_below hreg Q V (fun _ M h => (B _ M h).le)
  rcases g.eq_or_lt with rfl|g
  · exact ⟨_,_,_,D.same_exit hreg J⟩
  have V' : ActiveTo hreg d u v j := fun _ _ m => ⟨_,m,h.trans V,_,M⟩
  have Y := Q.sub le_rfl h
  have A := D.roots hreg V' (fun _ b h => Y _ b h.le)
  by_cases N : Step j
  · exact ⟨_,_,_,D.step_exit hreg A Y M g (h.trans V) N J⟩
  have z := B _ ⟨_,M⟩ (h.trans V)
  have B := A.base hreg D Y (h.trans V) g N ⟨_,M⟩
  obtain ⟨l,s,R⟩ := B.last_reach hreg
  exact ⟨_,_,_,B.interval_exit hreg A M J
    (Q.sub le_rfl (Z.before g z R.1).le) s R⟩

theorem ShieldedWindow.unclustered_exit (Q : NoCluster u v) :
    ∃ j l m, ShieldedExit hreg q d a p c t δ b r u w v j l m := by
  obtain ⟨j,g,h,⟨k,M⟩,J⟩ := D.greatest_motion hreg Q
  rcases g.eq_or_lt with rfl|g
  · exact ⟨_,_,_,D.same_exit hreg J⟩
  have V : ActiveTo hreg d u v j := fun _ _ m => ⟨_,m,h,_,M⟩
  have Y := Q.sub le_rfl h
  have A := D.roots hreg V (fun _ b h => Y _ b h.le)
  by_cases N : Step j
  · exact ⟨_,_,_,D.step_exit hreg A Y M g h N J⟩
  have B := A.base hreg D Y h g N ⟨_,M⟩
  obtain ⟨l,s,R⟩ := B.last_reach hreg
  exact ⟨_,_,_,B.interval_exit hreg A M J
    (Q.sub le_rfl (B.capped hreg (show Reach j l from R.1))) s R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.close_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.greatest_motion_below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.exit_below
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.greatest_motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.unclustered_exit
