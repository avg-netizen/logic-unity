import LogicUnity.CrossRepo.JointPinsClosureLevelCover

/-!
# Two further steps in the same age suffice to test a moving roof

Only points strictly below the threshold occur in the test. This lets
the threshold move along any relative age.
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

def InnerSteps (a v : Ω) :=
  ∀ s x y j k, Motion a s x y → s < j → j < k → k < v → Age a s k → False

theorem LevelActions.steps (D : LevelActions a v) : InnerSteps a v :=
  fun _ _ _ _ _ M l k h A => (l.trans k).not_ge
    ((D _ _ _ M (l.trans (k.trans h)).le).blocks A le_rfl)

theorem InnerSteps.transport (D : InnerSteps a w) (A : Age a w v) :
    InnerSteps a v := by
  classical
  intro s x y j k M l h g T
  let F : Finset Ω := {a,x,y,s,j,k}
  have p := l.trans (h.trans g)
  obtain ⟨f,H⟩ := A.respond F (by
    intro u m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [T.lo.trans p,M.1.trans (M.hi.trans p),M.hi.trans p,p,h.trans g,g])
  have Q : PosCopy w a F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : s ∈ F := by simp [F]
  have J : j ∈ F := by simp [F]
  have K : k ∈ F := by simp [F]
  have G := M.map Q X (by simp [F]) (by simp [F]) Y
  have R := T.map Q X Y K
  have E : f a = a := H.pin 0 (by decide) X
  rw [E] at G R
  exact D _ _ _ _ _ G (Q.mono _ Y _ J l) (Q.mono _ J _ K h) (Q.bound _ K) R

include hreg in
theorem InnerSteps.short (D : InnerSteps a v) : ShortMotions a v := by
  classical
  intro s x y z M l h R
  let F : Finset Ω := {a,x,y,s}
  obtain ⟨f,H⟩ := R.respond F (by
    intro u m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [M.lo.trans (M.1.trans (M.hi.trans l)),M.1.trans (M.hi.trans l),
      M.hi.trans l,l])
  have Q : PosCopy y y F f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have X : a ∈ F := by simp [F]
  have Y : x ∈ F := by simp [F]
  have Z : s ∈ F := by simp [F]
  have G := M.map Q X Y (by simp [F]) Z
  rw [Q.fix _ X (M.lo.trans M.1),Q.fix _ Y M.1] at G
  have A : Age a x z := E.comp (age_motion M) (R.param (M.lo.trans M.1))
  have L := Q.bound _ Z
  exact D _ _ _ _ _ G L (M.hi.trans l) h
    (age_part hreg A (G.1.trans G.hi).le (L.trans (M.hi.trans l)).le le_rfl)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LevelActions.steps
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerSteps.transport
#print axioms LogicUnity.CrossRepo.JointPinsClosure.InnerSteps.short
