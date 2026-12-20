import LogicUnity.CrossRepo.JointPinsClosureMovingGreatest
import LogicUnity.CrossRepo.JointPinsClosureBeforeEndpoint

/-!
# Keeping the finite test valid through every successor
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

theorem MovingInterval.inside (L : ¬Step u) : v ≤ c := by
  by_contra! h
  have E := (D.short h).1
  have R := (next_iff D.step).mpr (mover_recurrent hreg D.stuck D.motion
    (D.low.trans D.band.high) L)
  have k := D.band.top.2 (JointPinsCoreHardWalls.reach_trans
    (Reach.lower D.band.top.1 (D.start hreg).le D.low) R)
  exact D.step.lt.not_ge (k.trans_eq E.symm)

theorem MovingInterval.guard (k : v ≤ c) :
    ∃ W : Finset Ω, (∀ z ∈ W, z ≤ v) ∧
      ∀ F, W ⊆ F → ∀ s f, PosCopy s d F f → f a ≤ c ∨ f u ≤ c →
        (f d = d → f a ≤ a) ∧ (a ≤ f d → v < f d) := by
  classical
  have E := D.toMovingCut
  have B := E.band
  have U := E.stuck
  have t' := E.step.le.trans D.age.le
  have r' := (D.r_le hreg).trans D.age.le
  have pb := le_of_not_gt (B.step.2 E.layer.lt)
  have pr := pb.trans_lt E.next.hi
  let W : Finset Ω := {o,d,a,p,b,r,u,w}
  refine ⟨W,?_,?_⟩
  · intro z m
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [botElem_le hreg _,E.motion.1.le.trans t',(E.start hreg).le.trans t',
      pr.le.trans r',E.next.hi.le.trans r',r',t',D.age.le]
  intro F I s f H V
  have O : o ∈ F := I (by simp [W])
  have X : d ∈ F := I (by simp [W])
  have Y : a ∈ F := I (by simp [W])
  have P : p ∈ F := I (by simp [W])
  have Z : r ∈ F := I (by simp [W])
  have T : u ∈ F := I (by simp [W])
  have W' : w ∈ F := I (by simp [W])
  have G (h : a < f a) := by
    have fu : f u ≤ c := V.elim (fun l =>
      B.top.2 (JointPinsCoreHardWalls.reach_trans (Reach.lower B.top.1 h.le l)
        (show Reach (f a) (f u) from H.keep _ _ _
          (Reach.lower B.top.1 (E.start hreg).le E.low) (fun _ _ => ⟨Y,T⟩)))) id
    exact B.motion_guard hreg U E.prior E.first E.motion E.low
      (E.start hreg) H O X Y T W' fu
  constructor
  · exact fun h => le_of_not_gt fun l => l.not_ge ((G l).1 h)
  intro h
  have ha := H.mono _ X _ Y E.first.1
  have t := h.lt_of_ne (Ne.symm (G (h.trans_lt ha)).2.1)
  by_contra! fd
  have R : Reach (f d) (f r) := H.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (E.next.1.trans E.next.hi).le
      ((r'.trans k).trans B.high)) (fun _ _ => ⟨X,Z⟩)
  have M := E.first.map H O X Y P
  rw [H.fix _ O E.first.lo] at M
  have A' : Reach (f a) (f r) := H.keep _ _ _
    (Reach.lower B.top.1 (E.layer.lt.trans E.next.hi).le (r'.trans k))
    (fun _ _ => ⟨Y,Z⟩)
  have b' : f p < f b := by
    have j := pb.lt_of_ne (by
      intro h
      exact E.first.1.ne (U.quiet_at hreg E.next (E.lower.trans (E.low.trans B.high))
        _ _ _ E.first.2 h 1 (by decide) U.limit.1.le))
    exact H.mono _ P _ (I (by simp [W])) j
  have b'' := H.mono _ (I (by simp [W])) _ Z E.next.hi
  exact B.no_shift_inside hreg U E.prior E.first E.layer E.next (D.brief hreg) D.upper D.high
    ⟨_,_,_,_,t,M,R.lower M.1.le (H.mono _ Y _ Z (E.layer.lt.trans E.next.hi)).le,
      b',b''.trans_le (D.level.blocks (R.param t) fd),A'.lower (H.mono _ Y _ (I (by simp [W]))
        E.layer.lt).le b''.le⟩

theorem MovingInterval.extend_guard (k : v ≤ c) (L : FiniteLayer v j)
    (Z : Motion (o) l d s') (G : u ≤ s') (_V : s' ≤ c) (H' : l ≤ j) :
    ∃ W : Finset Ω, (∀ z ∈ W, z ≤ j) ∧
      ∀ F, W ⊆ F → ∀ s f, PosCopy s d F f → f a ≤ c ∨ f s' ≤ c →
        (f d = d → f a ≤ a) ∧ (a ≤ f d → j < f d) := by
  classical
  obtain ⟨W,H,J⟩ := D.guard hreg k
  let B := insert (o) (insert d (insert a (insert s' (insert l (insert u W)))))
  have g := (D.start hreg).trans_le G
  have m := Z.hi.le.trans H'
  refine ⟨B,?_,?_⟩
  · intro z i
    simp only [B,Finset.mem_insert] at i
    rcases i with rfl|rfl|rfl|rfl|rfl|rfl|i
    exacts [botElem_le hreg _,Z.1.le.trans m,g.le.trans m,m,H',G.trans m,(H _ i).trans L.le]
  intro F I z f P Q
  have M : d ∈ F := I (by simp [B])
  have A : a ∈ F := I (by simp [B])
  have U : u ∈ F := I (by simp [B])
  have Y : s' ∈ F := I (by simp [B])
  have R := J F (fun _ i => I (by simp [B,i])) z f P (Q.imp_right fun h =>
    (G.eq_or_lt.elim (fun t => (congrArg f t).le) (fun t => (P.mono _ U _ Y t).le)).trans h)
  refine ⟨R.1,fun m => lt_of_not_ge fun h => ?_⟩
  have T : Reach (f d) (f a) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower D.first.1.le D.band.first.bound.le)
    (fun _ _ => ⟨M,A⟩)
  exact (L.lower (R.2 m).le h).no_reach (R.2 m) (P.mono _ M _ A D.first.1) T

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.inside
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.extend_guard
