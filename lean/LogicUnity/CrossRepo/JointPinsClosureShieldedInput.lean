import LogicUnity.CrossRepo.JointPinsClosureActiveCluster
import LogicUnity.CrossRepo.JointPinsClosureUniquePromote

/-!
# A cofinal family of levels with fixed proper pins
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

structure ShieldedLevel (d a δ j : Ω) : Prop where
  level : PrefixLevel a j
  hold : ∀ {n : ℕ} {x y : ℕ → Ω} {i : ℕ}, E n x y → j < y n → y n < δ →
    i < n → d ≤ x i → x i ≤ j → Marked (Response n x y E E) (y n) d d →
    x i = y i ∧ FixThrough d n x y

def ShieldsBelow (d a δ u : Ω) :=
  ∀ z < u, ∃ j, z ≤ j ∧ a < j ∧ j < u ∧ ShieldedLevel d a δ j ∧ ¬AnyMotion (o) d j

structure ShieldedInput (q d a p c t δ b r u w : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  unique : UniqueInputs hreg d a c
  least : LeastObstructionBound δ
  first : Motion (o) p d a
  layer : LayerEnd a b
  next : Motion (o) r d b
  lower : b ≤ u
  low : u ≤ c
  step : u ⋖ w
  motion : Motion (o) w d u
  limit : ¬Step u
  shields : ShieldsBelow hreg d a δ u

theorem ShieldedLevel.block (G : ShieldedLevel d a δ j)
    (M : Motion a l k s') (H : d < a) (x : k ≤ j) (h : j < l) (v : l < δ) : False := by
  classical
  exact M.1.ne (G.hold M.2 h v (i:=1) (by decide) (H.trans M.lo).le x
    ⟨{d},by simpa [triple,cons] using H.trans (M.lo.trans (M.1.trans M.hi)),fun _ _ T m =>
      (T.fix _ (m (Finset.mem_singleton_self _)) H).ge⟩).1

theorem ShieldedInput.start (D : ShieldedInput hreg q d a p c t δ b r u w) : a < u :=
  D.layer.lt.trans_le D.lower

theorem ShieldedInput.clear (D : ShieldedInput hreg q d a p c t δ b r u w)
    (h : j < u) (A : Age a j u) : False := by
  obtain ⟨_,l,_,v,G,_⟩ := D.shields _ h
  exact v.not_ge (G.level.blocks A l)

theorem ShieldedInput.stays (D : ShieldedInput hreg q d a p c t δ b r u w)
    (M : Motion a l j k) (h : j < u) (z : u ≤ l) (v : l < δ) : False := by
  obtain ⟨_,s,_,g,G,_⟩ := D.shields _ h
  exact G.block M D.first.1 s (g.trans_le z) v

theorem ShieldedInput.r_le (D : ShieldedInput hreg q d a p c t δ b r u w) : r ≤ w := by
  rcases D.lower.eq_or_lt with h|h
  · exact le_of_not_gt ((D.stuck.immediate hreg D.next).2 (h.trans_lt D.step.lt))
  exact (le_of_not_gt ((D.stuck.immediate hreg D.next).2 h)).trans D.step.le

theorem ShieldedInput.room (D : ShieldedInput hreg q d a p c t δ b r u w) :
    w ≤ c := by
  have R := (next_iff D.step).mpr (mover_recurrent hreg D.stuck D.motion
    (D.low.trans D.band.high) D.limit)
  exact D.band.top.2 (JointPinsCoreHardWalls.reach_trans
    (Reach.lower D.band.top.1 (D.start hreg).le D.low) R)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedLevel.block
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInput.start
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInput.clear
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInput.stays
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInput.r_le
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ShieldedInput.room
