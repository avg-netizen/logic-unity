import LogicUnity.CrossRepo.RealizeDirectPower
import LogicUnity.CrossRepo.RealizeDirectSchedules

/-!
# The raw Qi interpreter in every well-ordered direct limit

At any stage, the map taking an active slot shift to its algebraic
class commutes with both operations. The lift sends the exact evaluation
of every code to that of the same code in the target algebra.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open AppDyadicCritical LaverFBridge AppRibbonCopy AppMixedSuffix
open RealizeQiSource RealizeQiTrace RealizeQiProcess
open RealizeClosedShifts (Active applyActive system)
open RealizeOrderLimit SubtleOmega FactLogic CompletionLos
open TriplesMeasureSeeds (IterUlt)
universe u

theorem read_comp {H : Leveled} (a b : Active H) :
    readActive (RealizeClosedShifts.compose a b) = comp (readActive a) (readActive b) := by
  apply (RealizeLaverLimit.faithful (regular_active _) ((regular_active a).comp (regular_active b)) H).mp
  rw [render_active,render_split (regular_active a) (regular_active b),render_active,render_active]
  rfl

namespace Series
variable (C : Series)

variable (i : ℕ) (H : Leveled) {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)

def inject (a : Active H) : C.Motion := C.name i (readActive a) (regular_active a) (active_at a).ne

theorem inject_eq : Function.Injective (C.inject i H) := by
  intro a b h
  have e : readActive a = readActive b := C.put_inj i (congrArg Subtype.val h)
  apply Subtype.ext
  rw [←render_active a,←render_active b]
  exact render_congr _ _ e

theorem inject_app (a b : Active H) :
    C.inject i H (applyActive a b) = C.applyMotion (C.inject i H a) (C.inject i H b) := by
  apply Subtype.ext
  change C.put i (readActive (applyActive _ _)) = C.applyAt (C.put i _) (C.put i _)
  rw [read_app,apply_put]

theorem inject_comp (a b : Active H) :
    C.inject i H (RealizeClosedShifts.compose a b) =
      C.composeMotion (C.inject i H a) (C.inject i H b) := by
  apply Subtype.ext
  change C.put i (readActive (RealizeClosedShifts.compose _ _)) = C.product (C.put i _) (C.put i _)
  rw [read_comp,product_put]

theorem inject_crit (a : Active H) :
    C.moved U (C.inject i H a) = C.send U i (TriplesMeasureSeeds.seed (RealizeClosedShifts.cut a)) := by
  rw [C.moved_stage U (p:=C.inject i H a) (i:=i) (x:=readActive a) rfl (active_at a),
    ←(RealizeQiComparison.cut_spec H a 0).1]

theorem lift_read (a : Active H) :
    liftR U (regular_active a) = RealizeDyadicLift.lift U (system H) a := by
  unfold liftR RealizeDyadicLift.lift
  congr 1
  exact render_active a

theorem inject_act (a : Active H) (x : IterUlt U) :
    C.move U (C.inject i H a) (C.send U i x) =
      C.send U i (RealizeDyadicLift.lift U (system H) a x) := by
  rw [←lift_read]
  exact C.move_stage U (p:=C.inject i H a) (x:=readActive a) rfl x

variable [WellFoundedLT Ω] [WellFoundedLT C.Slots]

local notation "A" => compSystem H U
local notation "B" => C.targetComp U
local notation "F" => C.send U i
local notation "J" => C.inject i H

theorem eval_stage (a : Active H) (w : Code) :
    eval B (J a) w = J (eval A a w) := by
  induction w with
  | gen => rfl
  | app x y h g =>
    rw [eval,eval,h,g]
    exact (C.inject_app i H _ _).symm
  | comp x y h g =>
    rw [eval,eval,h,g]
    exact (C.inject_comp i H _ _).symm

theorem pin_stage (a : Active H) (w : Code) :
    pin B (J a) w = F (pin A a w) := by
  rw [RealizeQiTrace.pin,RealizeQiTrace.pin,eval_stage]
  exact C.inject_crit i H U _

theorem square_stage (a : Active H) (w : Code) (x : IterUlt U) :
    C.move U (eval B (J a) w) (F x) = F ((actionSystem H U).act (eval A a w) x) := by
  rw [eval_stage]
  exact C.inject_act i H U _ _

theorem trace_stage (a : Active H) (D : Deck) :
    (interpret B (J a) D).1 = F ∘ (interpret A a D).1 ∧
    (interpret B (J a) D).2 = (interpret A a D).2.map J := by
  refine ⟨funext fun n => C.pin_stage i H U a (D.1 n),?_⟩
  have e : eval B (J a) = J ∘ eval A a := funext (C.eval_stage i H U a)
  exact (congrArg (fun f => D.2.map f) e).trans
    (List.map_map (l:=D.2) (f:=eval A a) (g:=J)).symm

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.inject_eq
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.inject_app
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.inject_comp
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.inject_crit
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.inject_act
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.eval_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.square_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.trace_stage
