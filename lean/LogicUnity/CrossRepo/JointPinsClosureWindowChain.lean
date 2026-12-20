import LogicUnity.CrossRepo.JointPinsClosureWindowLift

/-!
# All the points before the first accumulation of moving inputs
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

/-- A limit of distinct moving inputs, above a specified starting input. -/
def MotionAccum (d u j : Ω) :=
  u < j ∧ ∀ k < j, ∃ z, k < z ∧ z < j ∧ AnyMotion (o) d z

theorem EndsNext.of_step (e : Step j) : EndsNext j :=
  fun _ _ g h R => no_step_of_reach R (g.trans h) e

theorem isolated_ends (M : Motion (o) l d j) (H : j ⋖ l) (g : u < j)
    (N : ¬MotionAccum hreg d u j) : EndsNext j := by
  classical
  intro y z p k R
  apply N
  refine ⟨g,?_⟩
  intro i m
  have T := (le_of_not_gt (H.2 p)).trans_lt k
  let F : Finset Ω := {o,d,i,j,l}
  have O : o ∈ F := by simp [F]
  have D : d ∈ F := by simp [F]
  have I : i ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have L : l ∈ F := by simp [F]
  have h := p.trans k
  obtain ⟨f,P⟩ := E.respond R F (by
    intro x s
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at s
    rcases s with rfl|rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans h),M.1.trans h,m.trans h,h,T])
  have Q : PosCopy j j F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have V := M.map Q O D J L
  rw [Q.fix _ O (M.lo.trans M.1),Q.fix _ D M.1] at V
  exact ⟨_,(P.fix _ I m).symm.trans_lt (P.mono _ I _ J m),P.bound _ J,_,V⟩

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.isolated_chain (N : Motion (o) w' d u') (V : u' ≤ v)
    (Z : ∀ j ≤ u', ¬MotionAccum hreg d u j) (G : u ≤ j) (K : j ≤ u') :
    InputBlock d u j ∧ (u < j → EndsNext j) ∧ (u < j → ¬Step j → AnyMotion (o) d j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases G.eq_or_lt with e|g
    · subst j
      exact ⟨InputBlock.base _ _,fun g => (lt_irrefl _ g).elim,fun g => (lt_irrefl _ g).elim⟩
    by_cases S' : Step j
    · obtain ⟨z,H⟩ := S'
      exact ⟨(ih _ H.lt (H.le_of_lt g) (H.le.trans K)).1.next H,
        fun _ => EndsNext.of_step ⟨_,H⟩,fun _ S' => (S' ⟨_,H⟩).elim⟩
    have L (z) (s : z < j) : ∃ b, z < b ∧ b < j := by
      by_contra! h
      exact S' ⟨_,s,fun _ g k => k.not_ge (h _ g)⟩
    have T := D.lift_inside hreg g (K.trans V) L
      (fun _ i s => (ih _ s i.le (s.le.trans K)).2.1 i)
      (fun _ i s => (ih _ s i (s.le.trans K)).1)
    obtain ⟨l,M⟩ := (T.terminal ((D.reach hreg).lower (g.le.trans K) V) K).pull_motion hreg
      K N (D.motion.1.trans g)
    have H := D.stuck.immediate hreg M
    have A := Z _ K
    have B : ¬∀ k < j, ∃ z, k < z ∧ z < j ∧ AnyMotion (o) d z := fun P => A ⟨g,P⟩
    push Not at B
    obtain ⟨z,h,P⟩ := B
    have m := max_lt g h
    have I := (ih _ m (le_max_left _ _) (m.le.trans K)).1
    exact ⟨I.mover hreg M m H (fun x i s => P _ ((le_max_right _ _).trans_lt i) s),
      fun _ => isolated_ends hreg M H g A,fun _ _ => ⟨_,M⟩⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.isolated_ends
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.isolated_chain
