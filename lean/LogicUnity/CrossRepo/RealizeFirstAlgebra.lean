import LogicUnity.CrossRepo.RealizeFirstRanks
import LogicUnity.CrossRepo.RealizeDyadicLift

/-!
# Realization of the full application and composition laws in the first collapse

The carrier may be any embedding algebra acting on natural slots.
Its canonical action on the first collapse consists of elementary
movers, with a comparison on actual critical points and functions
and with witness transport on the entire new domain.
-/

namespace LogicUnity.CrossRepo.RealizeFirstAction
open MixedIter SubtleOmega FactLogic Filter ImageMover
open RnDilatorIteratedCollapse
variable {Ω : Type} [LinearOrder Ω] (U : NormalMeasure Ω)

local notation "X" => First U
local notation "D" => uniform U (First U)
local notation "e" => firstRoll U
open LogicUnity.TrackA AppRibbonCopy
open RealizePowerAlgebra (action)
open TriplesMeasureSeeds (IterUlt)
open CompletionLos
universe v
variable [WellFoundedLT Ω] (E : EmbeddingAlgebra.{0,v} ℕ)

noncomputable def run (a : E.A) (x : X) := act U (action E a) x

theorem run_el (a : E.A) : Elementary (run U E a) := act_el U _

theorem run_eq (a b : E.A) : run U E a = run U E b ↔ E.act a = E.act b := by
  constructor
  · intro h
    have t : action E a = action E b := act_inj U (DFunLike.ext _ _ (congrFun h))
    exact funext fun i => DFunLike.congr_fun t i
  · intro h
    have t : action E a = action E b := DFunLike.ext _ _ (congrFun h)
    funext x
    rw [run,run,t]

theorem run_app (a b : E.A) (x : X) :
    run U E (E.app a b) (run U E a x) = run U E a (run U E b x) := by
  have t : (action E a).trans (action E (E.app a b)) = (action E b).trans (action E a) :=
    DFunLike.ext _ _ (E.act_app a b)
  unfold run
  rw [←act_comp,←act_comp,t]

theorem run_comp (C : ComposeLaws E) (a b : E.A) (x : X) :
    run U E (C.comp a b) x = run U E a (run U E b x) := by
  have t : action E (C.comp a b) = (action E b).trans (action E a) :=
    DFunLike.ext _ _ (C.act_comp a b)
  unfold run
  rw [←act_comp,t]

noncomputable def point (a : E.A) := mark U (E.crit a + 1)

theorem run_mover (a : E.A) : MoverI (run U E a) (point U E a) :=
  act_mover U (f:=action E a) (E.crit_fix a) (E.crit_lt a)

theorem point_app (a b : E.A) : point U E (E.app a b) = run U E a (point U E b) := by
  rw [point,E.crit_app,point,run,act_mark]
  rfl

noncomputable def algebra : EmbeddingAlgebra X where
  A := E.A
  app := E.app
  act := run U E
  crit := point U E
  ld := E.ld
  act_strictMono := fun a => (run_el U E a).mono
  crit_lt := fun a => (run_mover U E a).moves
  crit_fix := fun a => (run_mover U E a).fix
  crit_app := point_app U E
  act_app := run_app U E

noncomputable def compositions (C : ComposeLaws E) : ComposeLaws (algebra U E) where
  comp := C.comp
  act_comp := run_comp U E C
  crit_comp := by
    intro a b
    change point U E (C.comp a b) = min (point U E a) (point U E b)
    simp only [point,C.crit_comp]
    exact ((mark_mono U).comp (show StrictMono (fun k : ℕ => k+1) from
      fun _ _ h => Nat.succ_lt_succ h)).monotone.map_min

theorem run_bridge (a : E.A) (x : IterUlt U) :
    run U E a (bridge U x) = bridge U (RealizeDyadicLift.lift U E a x) :=
  bridge_shift U (action E a) x

theorem point_bridge (a : E.A) :
    point U E a = bridge U ((RealizeDyadicLift.lifted U E).crit a) :=
  (bridge_seed U (E.crit a)).symm

theorem on_answer (a b : E.A) (z : X) (xs us : List X) (l : ℕ) :
    let f := run U E a
    let g := run U E b
    let h := run U E (E.app a b)
    (Answer (BelowR Fact (f z)) (xs.map f) l (us.map f) ((us.map f).map h) ∧
      Fact (fList (xs.map f) (us.map f) ((us.map f).map h) l) (l + us.length)) ↔
    (Answer (BelowR Fact z) xs l us (us.map g) ∧ Fact (fList xs us (us.map g) l) (l + us.length)) := by
  intro f g h
  have t : (us.map f).map h = (us.map g).map f := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => run_app U E a b x
  rw [t]
  exact (run_el U E a).complete _ _ _ _ _

theorem bridge_answer (a : E.A) (z : IterUlt U) (xs us : List (IterUlt U)) (l : ℕ) :
    let f := bridge U
    let g := RealizeDyadicLift.lift U E a
    let h := run U E a
    (Answer (BelowR Fact (f z)) (xs.map f) l (us.map f) ((us.map f).map h) ∧
      Fact (fList (xs.map f) (us.map f) ((us.map f).map h) l) (l + us.length)) ↔
    (Answer (BelowR Fact z) xs l us (us.map g) ∧ Fact (fList xs us (us.map g) l) (l + us.length)) := by
  intro f g h
  have t : (us.map f).map h = (us.map g).map f := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => run_bridge U E a x
  rw [t]
  exact (bridge_el U).complete _ _ _ _ _

end LogicUnity.CrossRepo.RealizeFirstAction

#print axioms LogicUnity.CrossRepo.RealizeFirstAction.run_eq
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.run_mover
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.algebra
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.compositions
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.run_bridge
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.point_bridge
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.on_answer
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.bridge_answer
