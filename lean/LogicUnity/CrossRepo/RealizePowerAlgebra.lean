import LogicUnity.CrossRepo.RealizeDirectAlgebra
import LogicUnity.CrossRepo.RealizeMixedLogic

/-!
# Elementary lifts of an embedding algebra on any well-ordered index set

The lift preserves critical points, the application square and actual
composition. Application transports a completion together with the
particular answer, in both directions.
-/

namespace LogicUnity.CrossRepo.RealizePowerAlgebra
open LogicUnity.TrackA AppRibbonCopy MixedIter FactLogic
open SubtleOmega ImageMover CompletionLos

universe u v w
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)
  {I : Type v} [LinearOrder I] [WellFoundedLT I] (E : EmbeddingAlgebra.{v,w} I)

noncomputable def action (a : E.A) : I ↪o I :=
  OrderEmbedding.ofStrictMono _ (E.act_strictMono a)

noncomputable def perform (a : E.A) (x : Power U I) := liftIndex U (action E a) x

theorem on_seed (a : E.A) (i : I) :
    perform U E a (seed (uniform U I) i) = seed (uniform U I) (E.act a i) :=
  lift_seed U (action E a) i

theorem perform_eq (a b : E.A) :
    perform U E a = perform U E b ↔ E.act a = E.act b := by
  have h : perform U E a = perform U E b ↔ liftIndex U (action E a) = liftIndex U (action E b) :=
    ⟨fun e => DFunLike.ext _ _ (congrFun e),fun e => funext (fun x => DFunLike.congr_fun e x)⟩
  rw [h,lift_faithful]
  exact ⟨fun e => funext (fun i => DFunLike.congr_fun e i),fun e => DFunLike.ext _ _ (congrFun e)⟩

theorem perform_app (a b : E.A) (x : Power U I) :
    perform U E (E.app a b) (perform U E a x) = perform U E a (perform U E b x) := by
  have e : (action E a).trans (action E (E.app a b)) = (action E b).trans (action E a) :=
    DFunLike.ext _ _ (E.act_app a b)
  unfold perform
  rw [←lift_comp,←lift_comp,e]

theorem perform_comp (C : ComposeLaws E) (a b : E.A) (x : Power U I) :
    perform U E (C.comp a b) x = perform U E a (perform U E b x) := by
  have e : action E (C.comp a b) = (action E b).trans (action E a) :=
    DFunLike.ext _ _ (C.act_comp a b)
  unfold perform
  rw [←lift_comp,e]

variable [WellFoundedLT Ω]

theorem elementary (a : E.A) : Elementary (perform U E a) := by
  letI : Nonempty I := ⟨E.crit a⟩
  exact emb_el (uniform U I) (uniform U I) (E.act_strictMono a) (fun _ => rfl)

theorem mover (a : E.A) :
    MoverI (perform U E a) (seed (uniform U I) (E.crit a)) := by
  letI : Nonempty I := ⟨E.crit a⟩
  exact mixed_mover (uniform U I) (E.act_strictMono a) (fun _ => rfl) _
    (E.crit_fix a) (E.crit_lt a)

noncomputable def lift : EmbeddingAlgebra (Power U I) where
  A := E.A
  app := E.app
  act := perform U E
  crit := seed (uniform U I) ∘ E.crit
  ld := E.ld
  act_strictMono := fun a => (mover U E a).mono
  crit_lt := fun a => (mover U E a).moves
  crit_fix := fun a => (mover U E a).fix
  crit_app := by intro a b; simp only [Function.comp_apply,E.crit_app,on_seed]
  act_app := perform_app U E

noncomputable def liftComp (C : ComposeLaws E) : ComposeLaws (lift U E) where
  comp := C.comp
  act_comp := perform_comp U E C
  crit_comp := by
    intro a b
    change seed _ (E.crit (C.comp _ _)) = _
    rw [C.crit_comp]
    exact (seed_increasing _).monotone.map_min

theorem completion (a b : E.A) (z : Power U I) (xs us : List (Power U I)) (l : ℕ) :
    let f := perform U E a
    let g := perform U E b
    let h := perform U E (E.app a b)
    (Answer (BelowR Fact (f z)) (xs.map f) l (us.map f) ((us.map f).map h) ∧
      Fact (fList (xs.map f) (us.map f) ((us.map f).map h) l) (l + us.length)) ↔
    (Answer (BelowR Fact z) xs l us (us.map g) ∧ Fact (fList xs us (us.map g) l) (l + us.length)) := by
  intro f g h
  have e : (us.map f).map h = (us.map g).map f := by
    rw [List.map_map,List.map_map]
    exact List.map_congr_left fun x _ => perform_app U E a b x
  rw [e]
  exact (elementary U E a).complete _ _ _ _ _

end LogicUnity.CrossRepo.RealizePowerAlgebra

#print axioms LogicUnity.CrossRepo.RealizePowerAlgebra.perform_eq
#print axioms LogicUnity.CrossRepo.RealizePowerAlgebra.perform_app
#print axioms LogicUnity.CrossRepo.RealizePowerAlgebra.elementary
#print axioms LogicUnity.CrossRepo.RealizePowerAlgebra.mover
#print axioms LogicUnity.CrossRepo.RealizePowerAlgebra.lift
#print axioms LogicUnity.CrossRepo.RealizePowerAlgebra.liftComp
#print axioms LogicUnity.CrossRepo.RealizePowerAlgebra.completion
