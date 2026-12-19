import LogicUnity.CrossRepo.RealizeDirectSchedules
import LogicUnity.CrossRepo.RealizeBlockEquivalence
import LogicUnity.CrossRepo.AppMovingOrdinalLimit

/-!
# The actual diagonal of transition words from u₂ onward

The stage readings are faithful, intertwine application, and use the
same critical order as the moving-cap comparison. The quotient seen by
all finite algebras is exactly the depth at the first infinite cut.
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

noncomputable def canonical : Series :=
  ⟨fun i => word (tr H i),fun _ => regular_word H _⟩

theorem app_read (t w : Canonical) :
    word (read ((canonicalAlgebra H).app t w)) = app (word (read t)) (word (read w)) :=
  RealizeLaverLimit.ext _ _ (canonical_eval_app H _ _)

noncomputable def diagonal : (canonical H).Diagonal where
  indices i := sig H (tr H i)
  crit i := sig_zero H _
  step i := by
    change word (read (transition (canonicalAlgebra H) generator (i+1))) = _
    rw [transition_iterates,app_read]
    rfl

theorem canonical_steps : (canonical H).steps = caps H := by
  funext i
  ext k
  exact image_word H (tr H i) k

noncomputable def stage (i : ℕ) (t : Canonical) :=
  (canonical H).put i (word (read t))

theorem stage_injective (i : ℕ) : Function.Injective (stage H i) := by
  intro x y t
  have e := (canonical H).put_inj i t
  have a : Observes (read x) (read y) := fun n => congrArg (fun z : Point => z.val n) e
  exact (Quotient.out_eq x).symm.trans ((Quotient.sound a).trans (Quotient.out_eq y))

theorem stage_app (i : ℕ) (x y : Canonical) :
    stage H i ((canonicalAlgebra H).app x y) =
      (canonical H).applyAt (stage H i x) (stage H i y) := by
  rw [stage,stage,stage,app_read,Series.apply_put]

theorem stage_next (i : ℕ) (x : Canonical) :
    stage H (i+1) ((canonicalAlgebra H).app (transition (canonicalAlgebra H) generator i) x)
      = stage H i x := by
  rw [stage,app_read]
  exact (canonical H).consistent _ _

theorem stage_level (i k : ℕ) :
    (canonical H).atLevel (i+1)
      ((canonicalAlgebra H).act (transition (canonicalAlgebra H) generator i) k)
      = (canonical H).atLevel i k := by
  rw [canonical_read_action,←image_word]
  exact compatible (canonical H).steps _ _

theorem stage_test (i k : ℕ) (x y : Canonical) :
    (canonical H).cut ((canonical H).atLevel i k) (stage H i x) =
    (canonical H).cut ((canonical H).atLevel i k) (stage H i y) ↔
    evalL k (read x) = evalL k (read y) :=
  (canonical H).cut_test _ _ _ _

theorem residual_stage (i : ℕ) (x : Canonical) :
    (diagonal H).residue (stage H i x) =
    2 ^ sig H (tr H i) - evalL (sig H (tr H i)) (read x) :=
  (diagonal H).residue_put _ _

theorem canonical_lost :
    let C := canonical H
    let p := stage H 0 (transition (canonicalAlgebra H) generator 0)
    p ≠ C.unit ∧ ∀ g : C.Space → ℕ, Series.Lawful g → (Set.range g).Finite → g p = g C.unit :=
  (diagonal H).lost

end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.canonical_steps
#print axioms LogicUnity.CrossRepo.RealizeDirect.stage_injective
#print axioms LogicUnity.CrossRepo.RealizeDirect.stage_next
#print axioms LogicUnity.CrossRepo.RealizeDirect.stage_test
#print axioms LogicUnity.CrossRepo.RealizeDirect.residual_stage
#print axioms LogicUnity.CrossRepo.RealizeDirect.canonical_lost
