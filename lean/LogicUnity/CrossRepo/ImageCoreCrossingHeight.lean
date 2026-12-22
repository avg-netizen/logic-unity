import LogicUnity.CrossRepo.ImageCoreCrossingRanks

/-!
# An ordinal lower bound for every head spanning a sequence of losses
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

open Ordinal
open scoped Ordinal

noncomputable def position (x : Ω) := Ordinal.typein ((· < ·) : Ω → Ω → Prop) x

theorem position_strict : StrictMono (position : Ω → Ordinal.{u}) :=
  fun _ _ h => (Ordinal.typein_lt_typein _).mpr h

theorem accumulate_opow {α : Ordinal.{u}} (pa : p < a)
    (h : ∀ x < a, ∃ y < a, position x + ω ^ α ≤ position y) :
    position p + ω ^ (α + 1) ≤ position a := by
  rw [Ordinal.opow_add_one]
  have W := (Ordinal.isNormal_add_right (position p)).comp
    (Ordinal.isNormal_mul_right (Ordinal.opow_pos α Ordinal.omega0_pos))
  apply (W.le_iff_forall_le Ordinal.isSuccLimit_omega0).mpr
  intro β k
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp k
  have m (n : ℕ) : ∃ x < a, position p + ω ^ α * (n : Ordinal) ≤ position x := by
    induction n with
    | zero => exact ⟨p,pa,by simp⟩
    | succ n ih =>
      obtain ⟨x,t,l⟩ := ih
      obtain ⟨y,g,i⟩ := h x t
      refine ⟨y,g,?_⟩
      rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
      exact (add_le_add_left l _).trans i
  obtain ⟨_,t,l⟩ := m n
  exact l.trans (position_strict t).le

/-- At every predecessor loss the reflected lower heads accumulate
at a. A sequence of losses of type α costs a full ω^α in every
final interval below a. -/
theorem loss_sequence_height (α : Ordinal.{u}) (f : Set.Iio α → Ω)
    (m : StrictMono f) (u : ∀ i, UnitLoss reg O (f i)) (h : Fact [a,b,z] 1)
    (v : ∀ i, a < f i ∧ f i < z) (pa : p < a) :
    position p + ω ^ α ≤ position a := by
  induction α using Ordinal.limitRecOn generalizing a b z p with
  | zero =>
    rw [Ordinal.opow_zero]
    exact Order.succ_le_iff.mpr (position_strict pa)
  | add_one α ih =>
    let top : Set.Iio (α+1) := ⟨α,Order.lt_succ α⟩
    let I : Set.Iio α → Set.Iio (α+1) := fun i => ⟨i.1,(show i.val < α from i.2).trans (Order.lt_succ α)⟩
    have j : StrictMono I := fun _ _ l => l
    refine accumulate_opow pa ?_
    intro x xa
    obtain ⟨r,e,i,t⟩ := loss_predecessor reg (u top) h (v top).1 (v top).2 xa
    exact ⟨r,i,ih (f ∘ I) (m.comp j) (fun o => u (I o)) t
      (fun o => ⟨i.trans (v (I o)).1,m (show I o < top from o.2)⟩) e⟩
  | limit α l ih =>
    have W := (Ordinal.isNormal_add_right (position p)).comp
      (Ordinal.isNormal_opow (Ordinal.one_lt_omega0 : (1 : Ordinal.{u}) < ω))
    apply (W.le_iff_forall_le l).mpr
    intro β k
    let I : Set.Iio β → Set.Iio α := fun i => ⟨i.1,(show i.val < β from i.2).trans k⟩
    have j : StrictMono I := fun _ _ s => s
    exact ih β k (f ∘ I) (m.comp j) (fun o => u (I o)) h (fun o => v (I o)) pa

def LossSpan (a z : Ω) := {t | a < t ∧ t < z ∧ UnitLoss reg O t}

noncomputable def lossType (a z : Ω) : Ordinal.{u} :=
  Ordinal.type ((· < ·) : LossSpan reg a z → LossSpan reg a z → Prop)

theorem head_height (h : Fact [a,b,z] 1) (pa : p < a) :
    position p + ω ^ lossType reg a z ≤ position a := by
  let r := ((· < ·) : LossSpan reg a z → LossSpan reg a z → Prop)
  let f : Set.Iio (lossType reg a z) → Ω := fun t => (Ordinal.enum r t).1
  exact loss_sequence_height reg _ f (fun _ _ l => Ordinal.enum_lt_enum.mpr l)
    (fun i => (Ordinal.enum r i).2.2.2) h
    (fun i => ⟨(Ordinal.enum r i).2.1,(Ordinal.enum r i).2.2.1⟩) pa

#print axioms position_strict
#print axioms accumulate_opow
#print axioms loss_sequence_height
#print axioms head_height

end LogicUnity.CrossRepo.ImageCoreCofinalLift
