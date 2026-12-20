import LogicUnity.CrossRepo.JointPinsClosureBeforeReach

/-!
# Supporting a proper high pin fixes the last moving input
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

variable (D : MovingInterval hreg q d a p c t δ b r u w v)
include D

theorem MovingInterval.fixed (g : w < v) (e : E n x y) (V : y n < δ)
    (h : w < y n) (W : ∀ z < y n, z ≤ v) (s : i < n) (Y : u ≤ y i) :
    FixThrough u n x y := by
  classical
  obtain ⟨X,T⟩ := D.high_pin hreg g e V h W s Y
  have l := e.shape.right _ _ s le_rfl
  have k := X.trans_lt (e.shape.left _ _ s le_rfl)
  have A : Age a u (y i) := (Reach.lower (D.top hreg g).1 Y (W _ l)).param (D.start hreg)
  intro F low
  let G := insert (o) (insert d (insert a (insert u (insert w (insert (y i) F)))))
  have O : o ∈ G := by simp [G]
  have D' : d ∈ G := by simp [G]
  have B : a ∈ G := by simp [G]
  have U : u ∈ G := by simp [G]
  have S' : w ∈ G := by simp [G]
  have I : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ m => by simp [G,m]
  have m := D.step.lt.trans h
  obtain ⟨f,H,J⟩ := D.respond hreg g e V W k.le T (F := G) (by
    intro z p
    simp only [G,Finset.mem_insert] at p
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|p
    exacts [D.first.lo.trans (D.motion.1.trans m),D.motion.1.trans m,
      (D.start hreg).trans m,m,h,l,low _ p])
  have Q : PosCopy (x n) u G f := ⟨H.mono,J,H.bound,H.keep⟩
  have M := D.motion.map Q O D' U S'
  rw [J _ O (D.first.lo.trans D.motion.1),J _ D' D.motion.1] at M
  have L := A.map Q B U I
  rw [J _ B (D.start hreg),H.pin _ s.le I] at L
  have fu := (D.last hreg ⟨_,M⟩ (W _ ((H.bound _ U).trans_le (e.shape.le _ le_rfl)))).eq_or_lt.resolve_right fun p =>
      D.no_age hreg p (age_part hreg L le_rfl p.le X)
  have R := Q.restrict Z
  refine ⟨f,⟨R.mono,fun _ i => H.fix _ (Z i),fun _ t b => H.pin _ t (Z b),R.bound,R.keep⟩,?_⟩
  intro z p t
  rcases t.eq_or_lt with rfl|t
  exacts [fu,R.fix _ p t]

theorem MovingInterval.quiet (g : w < v) (B : l ≤ δ) (L : ∀ z < l, ∀ h < z, h ≤ v) :
    FixedBetween u w l := by
  intro n x y e h k i s z m
  have T := D.fixed hreg g e (k.trans_le B) (h.trans_le (e.shape.le _ le_rfl))
    (L _ k) s (z.le.trans (e.shape.le _ s.le))
  have Y := T.pin_level e s ((PrefixLevel.base _).next D.step) m
  exact le_antisymm (e.shape.le _ s.le) (Y.trans (le_of_not_gt (D.step.2 z)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.fixed
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.quiet
