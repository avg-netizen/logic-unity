import LogicUnity.CrossRepo.JointPinsFullTranslated
import LogicUnity.CrossRepo.RealizePairAlgebra

/-!
# Every orbit shift exceeds its old counterpart somewhere

In the block projection the new omissions on the larger hull all
dominate the original shifts. Each increase is strict at an explicit
translated gap point with a singleton support.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Source
variable (B : EmbeddingAlgebra.{0,w} ℕ) (z : B.A) (v : Inside (kappa B z) H f)
local notation "D" => algebra v.toSeedHull (chart (Frame.ofInside v)) B
local notation "ax" => kappa B z
local notation "loc" => point v.toSeedHull (chart (Frame.ofInside v))
open Translated


theorem old_le (n : ℕ) (x : Set.range f) :
    omitSlot M n x.val ≤ ((D).act (uWord D z n) x).val := by
  rw [word]
  exact inc v (RealizePair.orbit_plan B z).spacing (B.act_strictMono (uWord B z n))
    (skipAt_mono n) (funext fun i => orbit_shift z n i) x

theorem middle_at (n : ℕ) : middle (B:=D) z n = loc (middle z n) := by
  rw [application,application,Products.Abstract.prev,Products.Abstract.prev,word,word,orbit]
  exact at_point _ _ (B.act_strictMono _) _

theorem middle_slots (n : ℕ) : slots (middle (B:=D) z n).val = {n+2} := by
  rw [middle_at B z v,point_slots v (RealizePair.orbit_plan B z).spacing,
    v.blocks.floor_eq (gap z n).1.le (gap z n).2]

theorem strict (n : ℕ) :
    let x := middle (B:=D) z n
    omitSlot M n x.val < ((D).act (uWord D z (n+1)) x).val ∧
    ((D).act (uWord D z (n+1)) x).val < ((D).act (uWord D z n) x).val := by
  let x := middle (B:=D) z n
  have a : omitSlot M n x.val = omitSlot M (n+2) x.val := by
    rw [omitSlot,omitSlot,slot_agree,middle_slots B z v]
    simp [skipAt]
  obtain ⟨l,r⟩ := split (B:=D) z n
  exact ⟨(a.trans_le (old_le B z v (n+2) x)).trans_lt l,r⟩

theorem fails (n : ℕ) : ∃ x : Set.range f, x.val ∉ H ∧
    omitSlot M n x.val < ((D).act (uWord D z n) x).val := by
  have a := (strict B z v n).1.trans (strict B z v n).2
  refine ⟨_,?_,a⟩
  intro h
  rw [word] at a
  have t := old_actions (Frame.ofInside v) (B.act_strictMono (uWord B z n)) (skipAt_mono n)
    (funext fun i => orbit_shift z n i) ⟨_,h⟩
  exact a.ne (congrArg Subtype.val t.symm)

end Source

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.old_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.middle_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.middle_slots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.strict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.fails
