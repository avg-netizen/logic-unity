import LogicUnity.CrossRepo.JointPinsClosureChainCover

/-!
# Combining the two finite tests to fix proper and terminal pins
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
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

include hreg in
theorem ChainStop.pin (U : QuietObstruction q d t δ) (e : E n x y)
    (V : y n < δ) (s : i < n) (h : d ≤ y i) (v : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (P : Marked (Response n x y E E) (y n) p p)
    (S' : ChainStop d p (x i) (y n))
    (T : AnchorTest d p b a) (g : a < y n) (L : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ b ≤ f b := by
  classical
  obtain ⟨A,H,J⟩ := S'
  obtain ⟨B,K,W⟩ := T
  obtain ⟨D,Y,Q⟩ := P
  let G := {d,y i} ∪ (A ∪ (B ∪ (D ∪ F)))
  have Z : y i ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have c := e.shape.right _ _ s le_rfl
  obtain ⟨f,N,R,_⟩ := U.local_respond e V s h v M G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m|m|m|m
    exacts [h.trans_lt c,c,H _ m,(K _ m).trans_lt g,Y _ m,L _ m])
  have X : Reach (f d) (f (y i)) := R.keep _ _ _ ((U.limit.reach hreg U.lt.le).2.lower h v)
    (fun _ _ => ⟨by simp [G],Z⟩)
  rw [N.pin _ s.le Z] at X
  have A' := J (fun _ m => by simp [G,m]) R X
  have P' := Q _ _ N (fun _ m => by simp [G,m])
  have R' := R.restrict I
  exact ⟨f,⟨R'.mono,fun _ m => N.fix _ (I m),fun _ a m => N.pin _ a (I m),R'.bound,R'.keep⟩,
    W (fun _ m => by simp [G,m]) R A' P'⟩

structure ChainBefore (d p j δ : Ω) : Prop where
  cover : ∀ u, p ≤ u → u < j → ChainCover d p u j δ
  stop : ∀ u, p ≤ u → u < j → ∀ c, j ≤ c → (j < c ∨ ¬Step j) → ChainStop d p u c

variable (U : QuietObstruction q d t δ) (D : ChainBefore d p j δ)
include U D hreg

theorem ChainBefore.fixed (e : E n x y) (V : y n < δ)
    (H : j ≤ y n) (N : j < y n ∨ ¬Step j) (s : i < n)
    (g : d ≤ p) (b : p ≤ x i) (k : x i < j) (v : j ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (P : Marked (Response n x y E E) (y n) p p) : x i = y i := by
  classical
  obtain ⟨z,L,B,⟨a,G,T⟩,Q⟩ := D.cover _ b k
  rcases le_or_gt (y i) z with r|r
  · exact Q e V s le_rfl r (B.trans_le H)
  have X := g.trans b
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans X) (k.le.trans v)
  obtain ⟨f,R,Z⟩ := ChainStop.pin hreg U e V s (X.trans (e.shape.le _ s.le)) Y M P
    (D.stop _ b k _ H N) T (G.trans_le H) (F:={z,y i}) (by
      intro a m
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      exact m.elim (fun c => c.trans_lt (B.trans_le H))
        (fun c => c.trans_lt (e.shape.right _ _ s le_rfl)))
  exact (L.not_gt (Z.trans_lt ((R.mono _ (by simp) _ (by simp) r).trans_eq
    (R.pin _ s.le (by simp))))).elim

theorem ChainBefore.terminal (e : E n x y) (V : y n < δ)
    (H : y n = j) (N : ¬Step j) (s : i < n)
    (g : d ≤ p) (b : p ≤ x i) (v : j ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (P : Marked (Response n x y E E) (y n) p p) : x n = y n := by
  classical
  refine (e.shape.le _ le_rfl).eq_or_lt.resolve_right fun m => ?_
  have L := e.shape.left _ _ s le_rfl
  have G := m.trans_eq H
  obtain ⟨z,B,K,⟨a,R,T⟩,_⟩ := D.cover _ (b.trans L.le) G
  obtain ⟨f,X,Z⟩ := ChainStop.pin hreg U e V s
    ((g.trans b).trans (e.shape.le _ s.le))
    (((e.shape.right _ _ s le_rfl).trans_eq H).le.trans v) M P
    (D.stop _ b (L.trans G) _ H.ge (.inr N)) T (R.trans_eq H.symm)
    (F:={z}) (by simpa using K.trans_eq H.symm)
  exact B.not_gt (Z.trans_lt (X.bound _ (Finset.mem_singleton_self _)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainStop.pin
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ChainBefore.terminal
