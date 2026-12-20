import LogicUnity.CrossRepo.JointPinsClosureBeforeAlign

/-!
# The last moving input reaches the entire following age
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

theorem MovingInterval.respond (g : w < v) (e : E n x y) (V : y n < δ)
    (W : ∀ z < y n, z ≤ v) (k : u ≤ x n) (T : FixThrough a n x y)
    (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z < u → f z = z := by
  classical
  let A := insert a (F.filter (· < u))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  have l : A.max' m < u := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt (D.start hreg)) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨f,H,Z⟩ := D.align hreg g e V W k T l F low
  exact ⟨f,H,fun _ i h => Z _ i (A.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨i,h⟩)))⟩

theorem MovingInterval.top (g : w < v) : IsGreatest {z | Reach u z} v := by
  have A := age_predecessor (D.start hreg) D.step D.age g
  refine ⟨unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => A.le⟩,?_⟩,?_⟩
  · intro F low
    obtain ⟨f,H,Z⟩ := D.respond hreg g A (D.upper.trans_lt D.stuck.base.bound)
      (fun _ h => (show _ < v from h).le) le_rfl (through_head A rfl le_rfl) low
    exact ⟨f,H.mono,Z,fun _ _ m => (lt_irrefl v (low _ m)).elim,H.bound,H.keep⟩
  intro z R
  have B : Reach u z := R
  exact D.level.blocks (B.param (D.start hreg)) A.le

theorem MovingInterval.mark (_g : w < v) (e : E n x y) (V : y n < δ)
    (h : w < y n) (s : i < n) (Y : d ≤ y i) (V' : y i ≤ v) :
    Marked (Response n x y E E) (y n) d d := by
  have z := V'.trans D.upper
  have X := D.stuck.limit.floor e V s Y z
  have Q := row_system hreg e s D.first.lo
    ((D.stuck.limit.reach hreg D.stuck.lt.le).2.lower X ((e.shape.le _ s.le).trans z))
  refine (Q.dichotomy hreg (D.stuck.limit.rigid hreg D.stuck.lt
    D.stuck.base.bound)).resolve_right ?_
  rintro ⟨k,M⟩
  exact (D.step.lt.trans_le (k.le_of_lt h)).not_ge (D.last hreg ⟨_,M⟩ V')

theorem MovingInterval.high_pin (g : w < v) (e : E n x y) (V : y n < δ)
    (h : w < y n) (W : ∀ z < y n, z ≤ v) (s : i < n) (Y : u ≤ y i) :
    u ≤ x i ∧ FixThrough a n x y := by
  have Z := W _ (e.shape.right _ _ s le_rfl)
  have N := D.mark hreg g e V h s (D.motion.1.le.trans Y) Z
  obtain ⟨X,T⟩ := D.promote hreg g e V ((D.r_le hreg).trans_lt h) W s ((D.start hreg).le.trans Y)
    (.inl (D.lower.trans Y)) N
  refine ⟨le_of_not_gt fun t => ?_,T⟩
  have K := t.trans_le Y
  exact (D.below hreg (T.relative_motion e s
    (X.lt_of_ne (fun r => K.ne (T.lock e s r.ge))) K) t).not_ge (D.step.le.trans h.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.respond
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.mark
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingInterval.high_pin
