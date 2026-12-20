import LogicUnity.CrossRepo.JointPinsClosureFiniteExit

/-!
# Successor reach lengths are exact derived sets in the protected interval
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

theorem ReachSpan.reflect (H : ReachSpan (n+1) j) (g : k < j) :
    ∃ z, k < z ∧ z < j ∧ ReachSpan n z := by
  classical
  obtain ⟨l,R,y,V,h⟩ := H
  obtain ⟨A,B,T⟩ := V.support
  let F := {k,j,y} ∪ A
  have K : k ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have Y : y ∈ F := by simp [F]
  have G := V.le.trans_lt h
  obtain ⟨f,P⟩ := E.respond R F (by
    intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [g.trans G,G,h,(B _ m).trans_lt h])
  exact ⟨f j,(P.fix _ K g).symm.trans_lt (P.mono _ K _ J g),P.bound _ J,f y,
    P.keep _ _ _ (R.lower V.le h.le) (fun _ _ => ⟨J,Y⟩),
    T _ (fun _ m => by simp [F,m]) _ P.mono⟩

theorem MovingBase.span_iff (D : MovingBase hreg q d a p c t δ b r u w v j)
    (A : LowerBases hreg q d a p c t δ b r u w v j) :
    ReachSpan (n+2) j ↔
      ∀ y, u ≤ y → y < j → ∃ z, y < z ∧ z < j ∧ ReachSpan (n+1) z := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨fun H _ _ h => H.reflect h,fun P => D.repeats hreg A ?_ P⟩
  induction n with
  | zero =>
    obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder j
    exact ⟨_,D.step_up hreg W,span_of_steps (iterSucc_one.mpr W)⟩
  | succ n ih =>
    have Q (y) (s : u ≤ y) (p : y < j) : ∃ z, y < z ∧ z < j ∧ ReachSpan (n+1) z := by
      obtain ⟨_,g,h,T⟩ := P y s p
      exact ⟨_,g,h,T.lower (Nat.le_succ _)⟩
    exact D.repeats hreg A (ih Q) Q

structure InfiniteBase (q d a p c t δ b r u w v j : Ω) : Prop extends
    MovingBase hreg q d a p c t δ b r u w v j where
  spans : ∀ n, ReachSpan n j
  earlier : LowerBases hreg q d a p c t δ b r u w v j
  finite : FiniteBelow u j

theorem LowerBases.infinite (D : ShieldedWindow hreg q d a p c t δ b r u w v)
    (A : LowerBases hreg q d a p c t δ b r u w v j) (B : FiniteBelow u j)
    (H : ∀ n, ReachSpan n j) (g : u < j) (h : j ≤ v) :
    InfiniteBase hreg q d a p c t δ b r u w v j := by
  have N := (H 1).limit
  have L := A.roof hreg D B N g h
  refine ⟨A.base hreg D B N g h ?_,H,A,B⟩
  refine L.flat.motion hreg ((D.reach hreg).lower g.le h) D.first.lo D.motion.1.le g ?_
  intro x k
  obtain ⟨z,p,t,R⟩ := (H 2).reflect (max_lt g k)
  obtain ⟨s,l⟩ := max_lt_iff.mp p
  exact ⟨_,l,t,(A _ s t R.limit).active⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ReachSpan.reflect
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingBase.span_iff
#print axioms LogicUnity.CrossRepo.JointPinsClosure.LowerBases.infinite
