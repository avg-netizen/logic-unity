import LogicUnity.CrossRepo.JointPinsClosureMovingLimitLevel

/-!
# A passage across the last limit input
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

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.limit_guard (Z : LayerEnd v j) (k : j ≤ c)
    (M : Motion (o) l d j) :
    ∃ W : Finset Ω, (∀ z ∈ W, z ≤ l) ∧
      ∀ F, W ⊆ F → ∀ s f, PosCopy s d F f → f a ≤ c ∨ f j ≤ c →
        (f d = d → f a ≤ a) ∧ (a ≤ f d → l < f d) := by
  classical
  obtain ⟨W,H,J⟩ := D.guard hreg (Z.lt.le.trans k)
  have L := (D.limit_level hreg Z k M).2
  let B := insert d (insert a (insert p (insert j (insert u W))))
  have y := (D.step.lt.trans_le D.age.le).trans Z.lt
  have z := (D.start hreg).trans y
  have p' := le_of_not_gt (D.band.step.2 z)
  refine ⟨B,?_,?_⟩
  · intro t m
    simp only [B,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m
    exacts [(M.1.trans M.hi).le,(z.trans M.hi).le,p'.trans M.hi.le,
      M.hi.le,(y.trans M.hi).le,(H _ m).trans (Z.lt.trans M.hi).le]
  intro F I s f P Q
  have X : d ∈ F := I (by simp [B])
  have A : a ∈ F := I (by simp [B])
  have T : p ∈ F := I (by simp [B])
  have G : u ∈ F := I (by simp [B])
  have Y : j ∈ F := I (by simp [B])
  have R := J F (fun _ i => I (by simp [B,i])) s f P
    (Q.imp_right fun h => (P.mono _ G _ Y y).le.trans h)
  refine ⟨R.1,fun m => lt_of_not_ge fun h => ?_⟩
  have da : Reach (f d) (f a) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower D.first.1.le D.band.first.bound.le)
    (fun _ _ => ⟨X,A⟩)
  have ap : Reach (f a) (f p) := P.keep _ _ _
    (Reach.lower D.band.top.1 D.first.hi.le (p'.trans k)) (fun _ _ => ⟨A,T⟩)
  have b' := P.mono _ X _ A D.first.1
  have p'' := P.mono _ A _ T D.first.hi
  have g := R.2 m
  have bound := L.blocks ((JointPinsCoreHardWalls.reach_trans da ap).param
    (((D.start hreg).trans_le (D.step.le.trans D.age.le)).trans g)) h
  have low : j ≤ f d := le_of_not_gt fun e =>
    ((Z.all _ e).resolve_left g.not_gt).no_reach g b' da
  exact (D.stuck.immediate hreg M).2 (low.trans_lt b') (p''.trans_le bound)

theorem MovingInterval.limit_pass (Z : LayerEnd v j) (k : j ≤ c)
    (M : Motion (o) l d j) (H : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ j) :
    c = t ∧ Passage d a l t δ := by
  obtain ⟨lc,L⟩ := D.limit_level hreg Z k M
  have U := lc.trans D.band.high
  have G := D.limit_guard hreg Z k M
  have R : ControlledEnd hreg q d a p c t δ j l l :=
    ⟨D.band,D.stuck,D.prior,D.least,D.first,(D.liftable hreg Z k).lt,
      D.stuck.immediate hreg M,M,H,le_rfl,U,fun h => (h.not_ge lc).elim,L,G,
      fun e h y i => D.guard_hold hreg (Z.lt.trans M.hi).le U (fun _ s => s.le.trans lc)
        (D.limit_block hreg Z k M) G e h y i⟩
  exact R.total hreg

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.limit_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.limit_pass
