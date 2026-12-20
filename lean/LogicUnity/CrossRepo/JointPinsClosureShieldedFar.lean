import LogicUnity.CrossRepo.JointPinsClosureShieldedCrossing

/-!
# Eliminating displacement above the local interval and along the finite tail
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

theorem ShieldedExit.far_fixed (e : E n x y) (V : y n < δ)
    (H : v < l) (K : l < y n) (L : l ≤ t)
    (S' : FiniteLayer v j) (wide : ∀ z < j, z ≤ c)
    (s : i < n) (g : u ≤ x i) (B : x i ≤ j) (Y : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d) : FixThrough d n x y := by
  classical
  obtain ⟨A,T,J⟩ := D.protect hreg
  have U := g.trans (e.shape.le _ s.le)
  have b := D.motion.1.le.trans U
  intro F low
  obtain ⟨A',T',J''⟩ := (D.past _ _ g ((D.cover hreg H).trans_lt K)).resolve_right
    (fun Z => Z.1.2 (Z.2.1.trans_lt H) K)
  let G := {o,d,a,p,u,w,v,l,y i} ∪ (A' ∪ (A ∪ F))
  have X : d ∈ G := by simp [G]
  have C' : a ∈ G := by simp [G]
  have U' : u ∈ G := by simp [G]
  have E' : v ∈ G := by simp [G]
  have Z : l ∈ G := by simp [G]
  have I : y i ∈ G := by simp [G]
  have F' : F ⊆ G := fun _ m => by simp [G,m]
  have q' := H.trans K
  have h := (D.up hreg).trans q'
  obtain ⟨f,Q,P,fd,J'⟩ := D.guarded hreg e V ((D.cover hreg H).trans_lt K) s b Y M S' G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m|m|m
    exacts [D.first.lo.trans (D.motion.1.trans h),D.motion.1.trans h,(D.start hreg).trans h,
      (le_of_not_gt (D.band.step.2 (D.start hreg))).trans_lt h,h,
      D.age.le.trans_lt q',q',K,e.shape.right _ _ s le_rfl,T' _ m,(T _ m).trans_lt q',low _ m])
  have R := (D.stuck.limit.reach hreg D.stuck.lt.le).2
  have R' : Reach (f d) (f (y i)) := P.keep _ _ _ (R.lower b Y) (fun _ _ => ⟨X,I⟩)
  have E := Q.pin _ s.le I
  rw [E] at R'
  have m : f u ≤ c := by
    rcases U.eq_or_lt with z|z
    · exact ((congrArg f z).trans E).le.trans
        (((e.shape.le _ s.le).trans_eq z.symm).trans D.low)
    exact wide _ (((P.mono _ U' _ I z).trans_eq E).trans_le B)
  have b' := (U.eq_or_lt.elim (fun t => (congrArg f t).le)
    (fun t => (P.mono _ U' _ I t).le)).trans_eq E
  have T' := (D.displaced hreg (J' (b'.trans B) m) fd R' g).resolve_right (by
    intro p'
    have h' : f d ≤ v := by
      by_contra! h'
      have X' := S'.lower h'.le ((show f d ≤ x i from R'.shape.le 0 le_rfl).trans B)
      exact X'.no_reach h' (P.mono _ X _ C' D.first.1)
        (P.keep _ _ _ (R.lower D.first.1.le D.band.first.bound.le) (fun _ _ => ⟨X,C'⟩))
    have R'' : Reach (f d) (f l) := P.keep _ _ _
      (R.lower ((D.motion.1.trans (D.up hreg)).trans H).le L) (fun _ _ => ⟨X,Z⟩)
    have fr := D.level.blocks (R''.param ((D.start hreg).trans_le p')) h'
    have fv := (P.mono _ E' _ Z H).trans_le fr
    have fu := (P.mono _ U' _ E' (D.up hreg)).trans fv
    have k := J'' (fun _ p => by simp [G,p]) P (by simp [G]) X C' (by simp [G])
      U' (by simp [G]) fu.le b' p' R'
    exact fv.not_ge (J G (fun _ m => by simp [G,m]) _ _ P k))
  have Y' := P.restrict F'
  refine ⟨f,⟨Y'.mono,fun _ m => Q.fix _ (F' m),fun _ j m => Q.pin _ j (F' m),
    Y'.bound,Y'.keep⟩,?_⟩
  intro z m l
  rcases l.eq_or_lt with rfl|l
  exacts [T',Y'.fix _ m l]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedExit.far_fixed
