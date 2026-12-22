import LogicUnity.CrossRepo.ImageCoreCrossingVeblenThree
import LogicUnity.CrossRepo.ImageCoreCrossingPeakPin

/-!
# Third Veblen bound for the positive and signed stages and obstructed starts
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
open ImageCoreOrdinal
open Ordinal
open scoped Ordinal
variable {α β γ : Ordinal.{u}}

theorem opow_veblen_three : (ω : Ordinal.{u}) ^ veblen 3 0 = veblen 3 0 := by
  rw [← veblen_zero_apply]
  exact veblen_veblen_of_lt (by simp) _

theorem limit_veblen_three : Order.IsSuccLimit (veblen 3 (0 : Ordinal.{u})) := by
  rw [← opow_veblen_three]
  exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 Ordinal.veblen_pos.ne'

theorem height_three_of_forall (h : ∀ α < veblen 3 0, position p + ω ^ α < position a) :
    position p + veblen 3 0 ≤ position a := by
  have i := Ordinal.isNormal_add_right (position p)
  apply (i.le_iff_forall_le limit_veblen_three).mpr
  intro α l
  exact (i.strictMono.monotone (Ordinal.right_le_opow α Ordinal.one_lt_omega0)).trans
    (h _ l).le

include reg in
theorem positive_height_three (s : PosCoreI a) (k : (Set.Iio a).Countable) (l : p < a) :
    position p + veblen 3 0 ≤ position a := by
  apply height_three_of_forall
  intro α t
  obtain ⟨_,_,_,_,_,j⟩ := (highForce_below_three reg t).positive reg k s l
  exact j

theorem stage_height_three (l : p < S) : position p + veblen 3 0 ≤ position S := by
  have k := (next_spec reg (Iio_botI_countable reg)).2.2.1
  apply height_three_of_forall
  intro α t
  obtain ⟨_,_,_,_,_,j⟩ := (highForce_below_three reg t).transfer reg k (signed_stage_cofinal reg) l
  exact j

theorem all_stage_heights_three :
    (∀ p < D, position p + veblen 3 0 ≤ position D) ∧
    (∀ p < S, position p + veblen 3 0 ≤ position S) ∧
    (∀ p < K, position p + veblen 3 0 ≤ position K) ∧ veblen 3 0 ≤ position D := by
  have k : ∀ p < D, position p + veblen 3 0 ≤ position D := fun _ l =>
    positive_height_three reg (leastPosCoreI_posCoreI reg) (Iio_leastPosCoreI_countable reg) l
  refine ⟨k,fun _ l => stage_height_three reg l,fun _ l =>
    positive_height_three reg (posCoreI_of_coreI (leastCoreI_spec reg).2.2.1)
      (leastCoreI_spec reg).2.2.2.1 l,?_⟩
  have o : O < D := (botI_le reg _).lt_of_ne fun e => by
    obtain ⟨f,_,h⟩ := leastPosCoreI_posCoreI reg {O}
    exact (h _ (Finset.mem_singleton_self _)).not_ge (e.ge.trans (botI_le reg _))
  exact le_add_self.trans (k O o)

include reg in
theorem UpperTails.height_three (s : UpperTails a b) (c : (Set.Iio b).Countable)
    (l : p < b) : position p + veblen 3 0 ≤ position b := by
  have w := max_lt s.1 l
  have y : UpperAge (max a p) b := fun G h =>
    s.2 _ w _ fun _ i => (le_max_left _ _).trans (h _ i)
  have k : (Set.Iio (max a p)).Countable := c.mono fun _ j => j.trans w
  apply height_three_of_forall
  intro α t
  have u := y.depth_bound reg k (highForce_below_three reg t)
  have h : position p ≤ position (max a p) :=
    (le_max_right a p).eq_or_lt.elim (fun e => (congrArg position e).le)
      (fun e => (position_strict e).le)
  exact (add_le_add_left h _).trans_lt u

theorem StartPeak.height_three (k : StartPeak reg a p) (v : LastCut a S) (l : t < p) :
    position t + veblen 3 0 ≤ position p :=
  (k.tails reg v).height_three reg ((next_spec reg (Iio_botI_countable reg)).2.2.1.mono
    (fun _ i => i.trans_le k.upper)) l

theorem LastCut.force_below_three (v : LastCut a S) (n : ¬Covers (stepUp reg a) S)
    (t : α < veblen 3 0) :
    ∃ H, StepBarrier reg a S H ∧
      ∀ f, Copy O H f → (∀ x ∈ H, a ≤ f x ∧ f x < S) →
        position a + ω ^ α < position (f a) := by
  obtain ⟨H,k,m⟩ := v.force_motion reg n (highForce_below_three reg t)
  exact ⟨H,k,fun _ h u => (m _ h u).1⟩

#print axioms opow_veblen_three
#print axioms limit_veblen_three
#print axioms height_three_of_forall
#print axioms positive_height_three
#print axioms stage_height_three
#print axioms all_stage_heights_three
#print axioms UpperTails.height_three
#print axioms StartPeak.height_three
#print axioms LastCut.force_below_three

end LogicUnity.CrossRepo.ImageCoreCofinalLift
