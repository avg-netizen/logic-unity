import LogicUnity.CrossRepo.JointPinsClosurePairReach

/-!
# The first limit of limits reaches exactly two steps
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
variable (D : SecondCluster hreg q d a p c t δ b r u w v j)
include D

theorem SecondCluster.exact_reach (H : j ⋖ k) (G : k ⋖ l) :
    IsGreatest {z | Reach j z} l := by
  refine ⟨D.two_step hreg (D.roof hreg) H G (D.step_up hreg H)
    (D.step_inside hreg H) ?_,fun _ => D.two_cap hreg H G⟩
  intro x h
  obtain ⟨z,g,s,t,N,_⟩ := D.boundary hreg h
  refine ⟨_,g,t,N,D.lift_inside hreg s (t.le.trans D.within) ?_
    (fun _ i y => (D.earlier hreg i.le (y.trans t)).2.1 i)
    (fun _ i y => (D.earlier hreg i (y.trans t)).1)⟩
  intro y b
  by_contra! q
  exact N ⟨_,b,fun _ v k => (q _ v).not_gt k⟩

theorem SecondCluster.inside_two (H : j ⋖ k) (G : k ⋖ l) :
    l ≤ v := D.capped hreg (D.exact_reach hreg H G).1

theorem SecondCluster.stationary (H : j ⋖ k) (G : k ⋖ l)
    (p : j < z') (h : z' ≤ l) : ¬AnyMotion (o) d z' := by
  intro M
  have g := D.lt hreg
  have I := h.trans (D.inside_two hreg H G)
  have R : Reach j l := (D.exact_reach hreg H G).1
  exact g.ne' (D.unique M (I.trans D.inside) (D.start hreg) (g.trans p)
    ((D.reach hreg).lower (g.trans p).le I) ((D.start hreg).trans g) p (R.lower p.le h))

theorem SecondCluster.lock (H : j ⋖ k) (G : k ⋖ l) {z t' : Ω}
    (P : PosCopy t' z F f) (U : u ∈ F) (J : j ∈ F) (K : k ∈ F) (L : l ∈ F)
    (A : u ≤ f u) : j ≤ f j ∧ k ≤ f k ∧ l ≤ f l := by
  have p := P.mono _ J _ K H.lt
  have q := P.mono _ K _ L G.lt
  have s := A.trans_lt (P.mono _ U _ J (D.lt hreg))
  have M : Reach (f j) (f l) :=
    P.keep _ _ _ (show Reach j l from (D.exact_reach hreg H G).1) (fun _ _ => ⟨J,L⟩)
  have X := le_of_not_gt fun h => (D.earlier hreg s.le h).2.1 s p q M
  have Y := le_of_not_gt (H.2 (X.trans_lt p))
  exact ⟨X,Y,le_of_not_gt (G.2 (Y.trans_lt q))⟩

theorem SecondCluster.level_two (H : j ⋖ k) (G : k ⋖ l) : PrefixLevel u l := by
  classical
  refine ⟨{u,j,k,l},?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    exacts [(D.lt hreg).le.trans (H.le.trans G.le),H.le.trans G.le,G.le,le_rfl]
  intro F I s t f P B
  have U : u ∈ F := I (by simp)
  exact (D.lock hreg H G P U (I (by simp)) (I (by simp)) (I (by simp))
    (B _ U le_rfl).ge).2.2

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.exact_reach
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.inside_two
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.stationary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.lock
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SecondCluster.level_two
