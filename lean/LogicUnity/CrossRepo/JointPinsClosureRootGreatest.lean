import LogicUnity.CrossRepo.JointPinsClosureRootStep

/-!
# An unconditional greatest moving input in every shielded window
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

theorem EarlierRoots.base (A : EarlierRoots hreg q d a p c t δ b r u w v j)
    (V : j ≤ v) (g : u < j) (N : ¬Step j) (M : AnyMotion (o) d j) :
    ControlledBase hreg q d a p c t δ b r u w v j := by
  have B : MovingPoint hreg q d a p c t δ b r u w v j :=
    ⟨D,V,A.lift hreg D (D.free hreg M g V) V g N,M,N⟩
  exact B.controlled hreg A

theorem ShieldedWindow.all_roots (V : ActiveTo hreg d u v j) :
    EarlierRoots hreg q d a p c t δ b r u w v j := by
  intro z g h
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro N Z
    have A : EarlierRoots hreg q d a p c t δ b r u w v z :=
      fun _ i s => ih _ s i (s.trans h)
    obtain ⟨y,p,t',_,M⟩ := V _ g.le h
    have K := p.le.trans t'
    have R := (D.reach hreg).lower (g.le.trans p.le) t'
    exact A.base hreg D K g N
      (((A.lift hreg D Z K g N).terminal R p.le).pull_motion hreg
        p.le M (D.motion.1.trans g))

theorem ShieldedWindow.close_all (g : u < j) (V : j ≤ v)
    (L : ∀ z < j, ∃ x, z < x ∧ x < j ∧ AnyMotion (o) d x) : AnyMotion (o) d j := by
  have T : ActiveTo hreg d u v j := by
    intro z _ m
    obtain ⟨x,h,k,M⟩ := L _ m
    exact ⟨_,h,k.le.trans V,M⟩
  have A := D.all_roots hreg T
  have Z : FreeStart u j := by
    intro z h k R
    obtain ⟨_,l,w,M⟩ := L _ k
    exact D.free hreg M (h.trans l) (w.le.trans V) _ h l (R.lower l.le w.le)
  have N : ¬Step j := by
    rintro ⟨z,H⟩
    obtain ⟨_,l,w,_⟩ := L _ H.lt
    exact H.2 l w
  have B := A.lift hreg D Z V g N
  exact B.flat.motion hreg ((D.reach hreg).lower g.le V) D.first.lo D.motion.1.le g L

theorem ShieldedWindow.last_motion :
    ∃ j, u ≤ j ∧ j ≤ v ∧ AnyMotion (o) d j ∧
      (∀ z, AnyMotion (o) d z → z ≤ v → z ≤ j) ∧
      EarlierRoots hreg q d a p c t δ b r u w v j := by
  let T := {j | j ≤ v ∧ AnyMotion (o) d j}
  have H : v ∈ upperBounds T := fun _ h => h.1
  obtain ⟨j,J,N⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds T) ⟨_,H⟩
  have k := le_of_not_gt (N _ H)
  have G : u ∈ T := ⟨(D.up hreg).le,_,D.motion⟩
  have V : ActiveTo hreg d u v j := by
    intro z _ g
    have L : ¬∀ y ∈ T, y ≤ z := fun V => N z (show z ∈ upperBounds T from
      fun y m => V y m) g
    push Not at L
    obtain ⟨y,V,m⟩ := L
    exact ⟨_,m,V⟩
  refine ⟨_,J G,k,?_,fun _ M s => J ⟨s,M⟩,D.all_roots hreg V⟩
  by_contra X
  have g := (J G).lt_of_ne fun e => X (e ▸ G.2)
  refine X (D.close_all hreg g k ?_)
  intro z h
  obtain ⟨y,m,v',A⟩ := V _ (le_max_left _ _) (max_lt g h)
  exact ⟨_,(le_max_right _ _).trans_lt m,(J (show y ∈ T from ⟨v',A⟩)).lt_of_ne
    (fun e => X (e ▸ A)),A⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EarlierRoots.base
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.all_roots
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.close_all
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.last_motion
