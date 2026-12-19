import LogicUnity.CrossRepo.RealizeDirectCanonical
import LogicUnity.CrossRepo.RealizeDirectSteel

/-!
# A canonical LimitLaverSteel, exactly when one exists

The Laver–Steel condition in the algebraic direct limit is necessary
even for realizations in larger universes. Under it the actual direct
limit supplies all the fields, with faithful stage maps and exact cuts.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserver AppMovingObserverBarrier AppMovingRawLift
open AppFirstMovingCap AppMovingCapFrontier AppMovingCapDichotomy
open AppMovingSameCapNumeric AppMovingSameCapSubsumes AppMovingOrdinalTransfer
open AppMovingIterationInterface AppMovingOrdinalLimit RealizeOrderLimit
open RealizeBlockLimit

variable (H : Leveled)

theorem canonical_slots : (canonical H).slotSteps = bonds H := by
  funext i
  ext k
  exact congrFun (render_word H (tr H i)) k

theorem exact_block :
    SameCapBlock H ↔ ∀ k, WellFounded ((canonical H).Steel k) := by
  rw [Series.steel_iff,block_limit,←canonical_slots]

noncomputable def realization (t : ∀ k, WellFounded ((canonical H).Steel k)) :
    LimitLaverSteel.{0} H where
  L := (canonical H).Space
  app := (canonical H).applyAt
  Cap := (canonical H).Levels
  Γ := (canonical H).atLevel
  Γ_next := stage_level H
  ι := stage H
  ι_app := stage_app H
  ι_next := stage_next H
  Same k x y := (canonical H).cut k x = (canonical H).cut k y
  same_equiv _ := ⟨fun _ => rfl,fun e => e.symm,fun e g => e.trans g⟩
  same_right k x y c e := by rw [Series.cut_app,Series.cut_app,e]
  same_of_eval n C D a e := by
    rw [←a] at e
    exact (stage_test H n C.top C.word D.word).mpr e
  Active := (canonical H).Live
  active_ι n C := ((canonical H).live_put n C.top _).mpr
    (laver_val_ne_zero.mp (active_at_cap H C.top C.word C.active))
  laverSteel := t

universe u

theorem required (R : LimitLaverSteel.{u} H) :
    ∀ k, WellFounded ((canonical H).Steel k) :=
  (exact_block H).mp R.block

theorem reduces (R : LimitLaverSteel.{u} H) : Nonempty (LimitLaverSteel.{0} H) :=
  ⟨realization H (required H R)⟩

theorem canonical_iff :
    Nonempty (LimitLaverSteel.{0} H) ↔ SameCapBlock H :=
  ⟨fun ⟨R⟩ => R.block,fun b => ⟨realization H ((exact_block H).mp b)⟩⟩

theorem faithful (t : ∀ k, WellFounded ((canonical H).Steel k)) (i : ℕ) :
    Function.Injective ((realization H t).ι i) := stage_injective H i

theorem exact_same (t : ∀ k, WellFounded ((canonical H).Steel k)) (i k : ℕ) (x y : Canonical) :
    (realization H t).Same ((realization H t).Γ i k)
      ((realization H t).ι i x) ((realization H t).ι i y) ↔
    evalL k (read x) = evalL k (read y) := stage_test H i k x y

end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.exact_block
#print axioms LogicUnity.CrossRepo.RealizeDirect.realization
#print axioms LogicUnity.CrossRepo.RealizeDirect.reduces
#print axioms LogicUnity.CrossRepo.RealizeDirect.canonical_iff
#print axioms LogicUnity.CrossRepo.RealizeDirect.faithful
#print axioms LogicUnity.CrossRepo.RealizeDirect.exact_same
