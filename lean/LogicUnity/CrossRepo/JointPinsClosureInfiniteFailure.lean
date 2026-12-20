import LogicUnity.CrossRepo.JointPinsClosureSpanReflect

/-!
# The first wide failure forces a single moving input with arbitrarily long reach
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

open JointPinsClosureOverlapWide

theorem ShieldedWindow.exit_or_infinite (D : ShieldedWindow hreg q d a p c t δ b r u w v) :
    (∃ j k l, ShieldedExit hreg q d a p c t δ b r u w v j l k) ∨
      ∃ j, InfiniteBase hreg q d a p c t δ b r u w v j := by
  let T := {j | j ≤ v ∧ AnyMotion (o) d j}
  have H : v ∈ upperBounds T := fun _ h => h.1
  obtain ⟨j,J,N⟩ := (@wellFounded_lt Ω _ _).has_min (upperBounds T) ⟨_,H⟩
  have k := le_of_not_gt (N _ H)
  have G : u ∈ T := ⟨(D.up hreg).le,_,D.motion⟩
  have W (z) (g : z < j) : ∃ y, z < y ∧ y ≤ v ∧ AnyMotion (o) d y := by
    have L : ¬∀ y ∈ T, y ≤ z := fun V => N z (show z ∈ upperBounds T from
      fun y m => V y m) g
    push Not at L
    obtain ⟨y,V,m⟩ := L
    exact ⟨_,m,V⟩
  by_cases B : ∃ z, u < z ∧ z ≤ j ∧ ∀ n, ReachSpan n z
  · obtain ⟨z,⟨g,l,H⟩,P⟩ := (@wellFounded_lt Ω _ _).has_min
      {z | u < z ∧ z ≤ j ∧ ∀ n, ReachSpan n z} B
    have F : FiniteBelow u z := fun _ i s R => P _ ⟨i,s.le.trans l,R⟩ s
    have A := D.before_infinite hreg (fun _ _ s => W _ (s.trans_le l)) F
    exact .inr ⟨_,A.infinite hreg D F H g (l.trans k)⟩
  have N (z) (p : u < z) (l : z ≤ j) (R : ∀ n, ReachSpan n z) := B ⟨z,p,l,R⟩
  have F : FiniteBelow u j := fun _ p l => N _ p l.le
  have A := D.before_infinite hreg (fun _ _ => W _) F
  have M : j ∈ T := by
    by_contra X
    apply X
    have g := (J G).lt_of_ne fun e => X (e ▸ G)
    have L (z) (h : z < j) : ∃ x, z < x ∧ x < j ∧ AnyMotion (o) d x := by
      obtain ⟨y,p,q,V⟩ := W _ h
      have Y : y ∈ T := ⟨q,V⟩
      exact ⟨_,p,(J Y).lt_of_ne (fun e => X (e ▸ Y)),V⟩
    have Y : ¬Step j := by
      rintro ⟨_,H⟩
      obtain ⟨_,p,t,_⟩ := L _ H.lt
      exact H.2 p t
    exact ⟨k,(A.roof hreg D F Y g k).flat.motion hreg
      ((D.reach hreg).lower g.le k) D.first.lo D.motion.1.le g L⟩
  have P (x) (m : AnyMotion (o) d x) (t : x ≤ v) := J (show x ∈ T from ⟨t,m⟩)
  left
  rcases (J G).eq_or_lt with rfl|g
  · exact ⟨_,_,_,D.same_exit hreg P⟩
  obtain ⟨k',Q⟩ := M.2
  by_cases S' : Step j
  · exact ⟨_,_,_,D.successor_exit hreg A F Q g k S' P⟩
  obtain ⟨l,X⟩ := (A.base hreg D F S' g k M.2).finite_exit hreg A (N _ g le_rfl) Q P
  exact ⟨_,_,_,X⟩

theorem ProperBand.infinite_of_failure (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (M : Motion (o) p d a)
    (J : LeastObstructionBound δ) (K : PriorWideDoubles q d t δ)
    (N : ¬WideDoubled d t δ) :
    ∃ b r u w v j, InfiniteBase hreg q d a p c t δ b r u w v j ∧
      ∀ z, HasShields hreg q d a p c t δ b r z → z ≤ u := by
  obtain ⟨b,r,u,w,v,D,A⟩ := B.greatest_window hreg U M J (B.unique_inputs hreg U M K)
    (fun H => N (wideDoubled_of_double (.of_passable H)))
  rcases D.exit_or_infinite hreg with ⟨_,_,_,T⟩|⟨_,T⟩
  · exact (N (T.forces_wide hreg A)).elim
  exact ⟨_,_,_,_,_,_,T,A⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.exit_or_infinite
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.infinite_of_failure
