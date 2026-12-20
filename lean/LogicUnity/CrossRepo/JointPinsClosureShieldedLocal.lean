import LogicUnity.CrossRepo.JointPinsClosureShieldedEnd

/-!
# The full fixed prefix for rows local to the interval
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
variable {u' w' edge : Ω}
variable (D : ShieldedExit hreg q d a p c t δ b r u w v u' w' edge)
include D

theorem ShieldedExit.near_fixed (e : E n x y) (V : y n < δ)
    (h : w' < y n) (W : ∀ z < y n, z ≤ v)
    (s : i < n) (g : u ≤ x i) : FixThrough d n x y := by
  classical
  have Y := g.trans (e.shape.le _ s.le)
  have L := D.motion.1.le.trans Y
  have y' := W _ (e.shape.right _ _ s le_rfl)
  have H := y'.trans (D.upper hreg)
  have M := D.mark hreg e V h s L y'
  rcases le_or_gt (x i) w' with s'|s'
  · exact D.first_block hreg e V h s g s' y' M
  obtain ⟨A',L',J''⟩ := (D.past _ _ g h).resolve_right fun H => s'.not_ge H.2.2.1
  intro F low
  let G := {o,d,a,p,u,w,w',y i} ∪ (A' ∪ F)
  have O : o ∈ G := by simp [G]
  have X : d ∈ G := by simp [G]
  have A : a ∈ G := by simp [G]
  have U : u ∈ G := by simp [G]
  have B : w ∈ G := by simp [G]
  have B' : w' ∈ G := by simp [G]
  have I : y i ∈ G := by simp [G]
  have J : F ⊆ G := fun _ i => by simp [G,i]
  have Z := (D.cut hreg).trans h
  have K : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [D.first.lo.trans (D.motion.1.trans Z),D.motion.1.trans Z,(D.start hreg).trans Z,
      (le_of_not_gt (D.band.step.2 (D.start hreg))).trans_lt Z,Z,(D.wide hreg).trans_lt h,h,e.shape.right _ _ s le_rfl,L' _ m,low _ m]
  obtain ⟨f,Q,P,fd,J'⟩ := D.guarded hreg e V h s L H M (FiniteLayer.base _) G K
  have R : Reach (f d) (f (y i)) := P.keep _ _ _
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower L H) (fun _ _ => ⟨X,I⟩)
  rw [Q.pin _ s.le I] at R
  have T (z) (m : z ∈ G) := W _ ((P.bound _ m).trans_le (e.shape.le _ le_rfl))
  rcases D.displaced hreg (J' (T _ U) ((T _ U).trans D.inside)) fd R g with m|m
  · have C' := P.restrict J
    refine ⟨f,⟨C'.mono,fun _ m => Q.fix _ (J m),fun _ j m => Q.pin _ j (J m),
      C'.bound,C'.keep⟩,?_⟩
    intro z p l
    rcases l.eq_or_lt with rfl|l
    exacts [m,C'.fix _ p l]
  have fu := (Y.eq_or_lt.elim (fun t => (congrArg f t).le)
    (fun t => (P.mono _ U _ I t).le)).trans_eq (Q.pin _ s.le I)
  have E := J'' (fun _ m => by simp [G,m]) P O X A (by simp [G]) U B (T _ U) fu m R
  have C' := (D.repair hreg P X B' E (fun _ m => W _ (K _ m)) T).restrict J
  refine ⟨_,⟨C'.mono,?_,?_,C'.bound,C'.keep⟩,fun _ _ l =>
    if_pos (l.trans (D.motion.1.le.trans (D.cut hreg).le))⟩
  · intro z p l
    by_cases b : z ≤ w'
    · exact if_pos b
    exact (show restoreThrough w' f z = f z from if_neg b).trans (Q.fix _ (J p) l)
  intro i l p
  by_cases b : y i ≤ w'
  · rw [show restoreThrough w' f (y i) = y i from if_pos b]
    rcases lt_or_ge (y i) d with z|z
    · exact (P.fix _ (J p) z).symm.trans (Q.pin _ l (J p))
    have k := l.lt_of_ne fun a => h.not_ge (a ▸ b)
    have x' := D.stuck.limit.floor e V k z ((W _ (e.shape.right _ _ k le_rfl)).trans (D.upper hreg))
    exact (D.touch hreg e V h W k x' ((e.shape.le _ l).trans b)).1.symm
  exact (show restoreThrough w' f (y i) = f (y i) from if_neg b).trans (Q.pin _ l (J p))

theorem ShieldedExit.fixed (e : E n x y) (V : y n < δ)
    (h : w' < y n) (W : ∀ z < y n, z ≤ v) (s : i < n) (Y : u ≤ y i) :
    FixThrough u n x y := by
  have X := D.first_floor hreg e V h W s Y
  exact D.promote_input hreg e V h W s X (D.near_fixed hreg e V h W s X)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.near_fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.fixed
