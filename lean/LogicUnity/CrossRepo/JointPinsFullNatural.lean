import LogicUnity.CrossRepo.JointPinsFullPull

/-!
# Thinning as an order embedding of the whole iterate

It fixes all seeds, commutes with every increasing reindexing, and
preserves the exact finite support. Consequently the projection can
neither add nor lose a shift equation on the distinguished points.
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
namespace Thin
variable {D : Set Ω} {g : Ω → Ω} {e : ℕ → IterUlt M} {x y : IterUlt M}


noncomputable def trim (g : Ω → Ω) (x : I) :=
  ofFn M (rep x).arity (nonempty_of_normalMeasure M).some (read g x)

theorem eval_trim (g : Ω → Ω) (x : I) : AE M {t | val (trim g x) t = read g x t} := by
  apply val_ofFn
  intro t z l
  simp only [read,val_congr x l]

theorem fixes (g : Ω → Ω) (i : ℕ) : trim g (s i) = s i := by
  apply (eq_iff_ae _ _).mpr
  simpa only [read_seed] using eval_trim g (s i)

theorem mono (u : StrictMono g) : StrictMono (trim (M:=M) g) := by
  intro x y l
  apply (lt_iff_ae _ _).mpr
  exact ((ordered u l).inter ((eval_trim g x).inter (eval_trim g y))).mono fun _ h =>
    (show val (trim g x) _ = _ from h.2.1).trans_lt ((show read g x _ < _ from h.1).trans_eq
      (show val (trim g y) _ = _ from h.2.2).symm)

theorem natural (g : Ω → Ω) (a : StrictMono q) (x : I) :
    trim g (shift M _ a x) = shift M _ a (trim g x) := by
  apply (eq_iff_ae _ _).mpr
  apply ((eval_trim g (shift M _ a x)).inter ((reindex g a x).inter
    ((ae_comp a (eval_trim g x)).inter (val_shift a (trim g x))))).mono
  rintro t ⟨b,c,d,h⟩
  exact b.trans (c.trans (d.symm.trans h.symm))

theorem dependencies (u : StrictMono g) (x : I) : slots (trim g x) = slots x := by
  ext i
  rw [←Translated.slots_iff,←Translated.slots_iff,omitSlot,omitSlot,
    ←natural,←natural,(mono u).lt_iff_lt]

namespace Projection
variable {w : Ω → Ω} {F : IterUlt M → IterUlt M} (v : Projection H e w F)
include v

theorem target (i : ℕ) : F (s i) = trim w (e i) := by
  apply (eq_iff_ae _ _).mpr
  exact ((v.reads i).inter (eval_trim w _)).mono fun _ h => h.1.trans h.2.symm

theorem recover (a : StrictMono r) (i j : ℕ) :
    F (s j) = shift M _ a (F (s i)) ↔ e j = shift M _ a (e i) := by
  rw [v.target,v.target,←natural,(mono v.strict).injective.eq_iff]

end Projection
end Thin

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.fixes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.natural
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.dependencies
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.Projection.target
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Thin.Projection.recover
