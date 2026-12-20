import LogicUnity.CrossRepo.JointPinsFullLimitPullback

/-!
The predilator of a pointed action on the natural numbers

The construction is intrinsic to the u-words and is unconditional.
The countable comparison test suffices to obtain a dilator.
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
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
variable {z} {o : Obj z X} {v₀ : State (Room X)}
open RnDilatorIteratedCollapse (Predilator Dilator Trace Psi psi_wellFounded normalForm_exists_unique)

noncomputable def pred (z : D.A) : Predilator where
  obj X _ := Obj z X
  lin _ _ := linear
  map {_ _} _ _ f := relabel z f
  map_id {_} _ x := relabel_id x
  map_comp {_ _ _} _ _ _ g f x := relabel_comp g f x
  supp {_} _ x := supp x
  supp_natural {_ _} _ _ f x := supp_natural f x
  supp_cond {_ _} _ _ f x h := supp_cond f x h

theorem normalForm (x : Obj z X) :
    ∃! a : Σ t : Trace (pred z), Fin t.1.1 ↪o X,
      relabel z a.2 a.1.1.2 = x := normalForm_exists_unique (pred z) x

theorem preserves (t : CountableTest z) [WellFoundedLT X] : WellFoundedLT (Obj z X) :=
  wf_obj (from_countable z t _)

noncomputable def dilator (t : CountableTest z) : Dilator where
  toPredilator := pred z
  preserves_wf {X} _ h := by
    haveI : WellFoundedLT X := ⟨h⟩
    exact (preserves t (X:=X)).wf

theorem psi (t : CountableTest z) (ν : Type) [LinearOrder ν] [WellFoundedLT ν] :
    WellFoundedLT (Psi ν (pred z)) :=
  psi_wellFounded ν (dilator t)

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.pred
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.normalForm
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.preserves
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.dilator
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.psi
