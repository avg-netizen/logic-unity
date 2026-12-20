import LogicUnity.CrossRepo.JointPinsClosureClusterExact

/-!
# Passing the first limit and every isolated limit before the second limit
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

/-- There are non-successors arbitrarily far above u below j. -/
def SecondLimit (u j : Ω) :=
  u < j ∧ ∀ k < j, ∃ z, k < z ∧ z < j ∧ ¬Step z

theorem InputBlock.at_limit (J : InputBlock d u j)
    (R : Reach k l) (L : j < k) (E : k ⋖ l)
    (N : ∀ z, j < z → z < k → Step z) : InputBlock d u k := by
  classical
  obtain ⟨A,V,T⟩ := J
  let B := {j,k,l} ∪ A
  refine ⟨B,?_,?_⟩
  · intro b h z m
    simp only [B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [(L.trans h).le,h.le,le_of_not_gt (E.2 h),V b (L.trans h) _ m]
  intro F I s f P X U
  have G := T F (fun _ i => I (by simp [B,i])) s f P X U
  have K : k ∈ F := I (by simp [B])
  have W : l ∈ F := I (by simp [B])
  have M : Reach (f k) (f l) := P.keep _ _ _ R (fun _ _ => ⟨K,W⟩)
  exact le_of_not_gt fun h => no_step_of_reach M (P.mono _ K _ W E.lt)
    (N _ (G.trans_lt (P.mono _ (I (by simp [B])) _ K L)) h)

theorem before_second_ends (g : u < j) (N : ¬SecondLimit u j) : EndsNext j := by
  classical
  intro y z p k R
  apply N
  refine ⟨g,?_⟩
  intro i m
  let F : Finset Ω := {i,j,y}
  have I : i ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have Y : y ∈ F := by simp [F]
  obtain ⟨f,P⟩ := E.respond R F (by
    intro x s
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at s
    rcases s with rfl|rfl|rfl
    exacts [m.trans (p.trans k),p.trans k,k])
  have V : Reach (f j) (f y) := P.keep _ _ _ (R.lower p.le k.le) (fun _ _ => ⟨J,Y⟩)
  exact ⟨_,(P.fix _ I m).symm.trans_lt (P.mono _ I _ J m),P.bound _ J,
    no_step_of_reach V (P.mono _ J _ Y p)⟩

variable (D : ShieldedWindow hreg q d a p c t δ b r u w v)
include D

theorem ShieldedWindow.through_limits (N : Motion (o) w' d u') (V : u' ≤ v)
    (G : u ≤ j) (K : j ≤ u') (Z : ∀ z ≤ j, ¬SecondLimit u z) :
    InputBlock d u j ∧ (u < j → ¬Step j → AnyMotion (o) d j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rcases G.eq_or_lt with e|g
    · subst j
      exact ⟨InputBlock.base _ _,fun g => (lt_irrefl _ g).elim⟩
    have I {z} (h : z < j) (l : u ≤ z) :=
      (ih _ h l (h.le.trans K) (fun _ k => Z _ (k.trans h.le))).1
    by_cases S' : Step j
    · obtain ⟨z,H⟩ := S'
      exact ⟨(I H.lt (H.le_of_lt g)).next H,fun _ S' => (S' ⟨_,H⟩).elim⟩
    have L (z) (s : z < j) : ∃ b, z < b ∧ b < j := by
      by_contra! h
      exact S' ⟨_,s,fun _ g k => k.not_ge (h _ g)⟩
    have T := D.lift_inside hreg g (K.trans V) L
      (fun _ i s => before_second_ends i (Z _ s.le)) (fun _ i s => I s i)
    obtain ⟨l,M⟩ := (T.terminal ((D.reach hreg).lower (g.le.trans K) V) K).pull_motion hreg
      K N (D.motion.1.trans g)
    have H := D.stuck.immediate hreg M
    have R := (next_iff H).mpr (mover_recurrent hreg D.stuck M
      (K.trans (V.trans (D.upper hreg))) S')
    have B : ¬∀ k < j, ∃ z, k < z ∧ z < j ∧ ¬Step z := fun P => Z _ le_rfl ⟨g,P⟩
    push Not at B
    obtain ⟨z,h,P⟩ := B
    have m := max_lt g h
    exact ⟨(I m (le_max_left _ _)).at_limit R m H
      (fun _ i s => P _ ((le_max_right _ _).trans_lt i) s),fun _ _ => ⟨_,M⟩⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.InputBlock.at_limit
#print axioms LogicUnity.CrossRepo.JointPinsClosure.before_second_ends
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedWindow.through_limits
