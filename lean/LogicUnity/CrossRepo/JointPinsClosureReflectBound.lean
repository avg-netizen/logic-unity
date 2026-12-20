import LogicUnity.CrossRepo.JointPinsClosureReflect

/-!
# Finite prior thresholds forbid a descent past the first limit

The lift at the first limit turns a later motion into one at the
limit itself. Reflection would put this limit strictly inside a
finite interval, preserving its reach of the successor.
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


variable {u : Ω}

theorem ProperBand.reflect_recurrent (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages FiniteLayer q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) u d r) (k : r ≤ c)
    (g : a < b) (h : b < r) (R : Recurrent b) (V : AnyMotion (o) d b) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨w,W⟩ := exists_covBy_of_noMaxOrder b
  have v := le_of_not_gt (W.2 h)
  let F : Finset Ω := {a,b,w}
  obtain ⟨A,t',f,_,_,J,_,l,_,_,H,_,_,T⟩ :=
    B.reflect hreg U K M N (g.trans h) k F (by
      intro z m
      simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      exacts [(g.trans h).le,h.le,v])
  have X : a ∈ F := by simp [F]
  have Y : b ∈ F := by simp [F]
  have Z : w ∈ F := by simp [F]
  obtain ⟨_,L⟩ := V
  have S' := T _ _ (L.trim W) v Y Z
  have D := l.trans_lt (H.mono _ X _ Y g)
  have C' := H.mono _ Y _ Z W.lt
  exact (J.lower D.le (C'.le.trans S')).no_reach D C'
    (H.keep _ _ _ ((next_iff W).mpr R) (fun _ _ => ⟨Y,Z⟩))

theorem ProperBand.reflect_bound (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages FiniteLayer q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (V : AnyMotion (o) d r)
    (k : r ≤ c) : r ≤ b := by
  by_contra! h
  obtain ⟨_,N⟩ := V
  have v := h.le.trans k
  have G := L.lt.trans h
  have Z := (B.limit_liftable hreg U L v).terminal
    (Reach.lower B.top.1 G.le k) h.le
  exact B.reflect_recurrent hreg U K M N k L.lt h (B.limit_recurrent hreg U L v)
    (Z.pull_motion hreg h.le N (B.first.lt.trans L.lt))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.reflect_bound
