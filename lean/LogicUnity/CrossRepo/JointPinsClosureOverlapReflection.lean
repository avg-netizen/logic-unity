import LogicUnity.CrossRepo.JointPinsClosureDoubleFailure

/-!
# The lower input is a limit of recurrent inputs while the upper reaches at most its successor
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

variable (D : Overlap hreg q d a p c t δ u w v l)
include D

theorem Overlap.cofinal_copy (R' : Reach u v) (h : j < u)
    (low : ∀ z ∈ F, z < v) :
    ∃ f, PosCopy u u F f ∧ j < f u ∧ f u < u ∧
      Motion (o) (f w) d (f u) ∧ f u ⋖ f w ∧ f w < u ∧
      Reach (f u) (f w) ∧ ¬Step (f u) ∧ Age a (f u) (f w) := by
  classical
  have T := R'
  have g := D.room hreg
  have k := (D.step hreg).lt
  have R := T.lower k.le g.le
  let G := insert (o) (insert d (insert a (insert u (insert w (insert j F)))))
  have O : o ∈ G := by simp [G]
  have X : d ∈ G := by simp [G]
  have Y : a ∈ G := by simp [G]
  have B : u ∈ G := by simp [G]
  have W : w ∈ G := by simp [G]
  have J : j ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have z := k.trans g
  have y := D.low.1
  obtain ⟨f,Q⟩ := E.respond T G (by
    intro x m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|m
    exacts [D.first.lo.trans (y.trans z),y.trans z,(D.age.lo).trans z,
      z,g,h.trans z,low _ m])
  have P : PosCopy u u G f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have M := D.low.map P O X B W
  rw [P.fix _ O (D.first.lo.trans y),P.fix _ X y] at M
  have E := D.stuck.immediate hreg M
  have V : Reach (f u) (f w) := P.keep _ _ _ R (fun _ _ => ⟨B,W⟩)
  have l := (P.fix _ Y (D.age.lo)).symm.trans_lt (P.mono _ Y _ B (D.age.lo))
  exact ⟨f,P.restrict I,(P.fix _ J h).symm.trans_lt (P.mono _ J _ B h),P.bound _ B,M,
    E,P.bound _ W,V,no_step_of_reach V E.lt,V.param l⟩

theorem Overlap.no_final_layer (R' : Reach u v) (Z : LayerEnd j u) : False := by
  obtain ⟨f,_,h,l,_,E,_,V,_⟩ := D.cofinal_copy hreg R' Z.lt (F:=∅) (by simp)
  exact ((Z.all _ l).resolve_left h.not_gt).no_reach h E.lt V

theorem Overlap.cap (R : Reach v j) : j ≤ l := by
  classical
  by_contra! g
  let F : Finset Ω := {o,d,u,v,l}
  have O : o ∈ F := by simp [F]
  have X : d ∈ F := by simp [F]
  have Y : u ∈ F := by simp [F]
  have Z : v ∈ F := by simp [F]
  have L : l ∈ F := by simp [F]
  have K := D.high.hi.trans g
  obtain ⟨f,P⟩ := E.respond R F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [D.first.lo.trans (D.high.1.trans K),D.high.1.trans K,D.lt.trans K,K,g])
  have H : PosCopy v v F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have M := D.high.map H O X Z L
  rw [H.fix _ O (D.first.lo.trans D.high.1),H.fix _ X D.high.1] at M
  exact D.empty hreg ((H.fix _ Y D.lt).symm.trans_lt (H.mono _ Y _ Z D.lt))
    (H.bound _ Z) ⟨_,M⟩

theorem Overlap.second_top (G : LayerEnd u v) : IsGreatest {z | Reach v z} l :=
  ⟨(next_iff (D.stuck.immediate hreg D.high)).mpr
    (mover_recurrent hreg D.stuck D.high (D.before_top hreg).le (G.not_step hreg)),
    fun _ R => D.cap hreg R⟩

theorem Overlap.finite_top (G : FiniteLayer u v) :
    IsGreatest {z | Reach v z} v :=
  ⟨JointPinsCoreHardWalls.reach_refl _,fun _ R =>
    le_of_not_gt fun g => G.no_reach D.lt g R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.cofinal_copy
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.no_final_layer
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.cap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.second_top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Overlap.finite_top
