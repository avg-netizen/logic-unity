import LogicUnity.CrossRepo.RealizePairFixed
import LogicUnity.CrossRepo.RealizePairDomain
import LogicUnity.CrossRepo.RealizeAbstractUniversality
import LogicUnity.CrossRepo.RealizeClosedComposition

/-!
# Transporting a whole application algebra and the original pair together
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {p j k r : ℕ → ℕ}

local notation "s" => seed (M:=U)
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech
universe w

variable (E : EmbeddingAlgebra.{0,w} ℕ)

theorem orbit_plan (a : E.A) : Plan (kappa E a) (E.act a)
    (E.act (E.app a a)) (E.act (E.app (E.app a a) a)) where
  mono := kappa_strictMono E a
  strictJ := E.act_strictMono _
  strictK := E.act_strictMono _
  strictR := E.act_strictMono _
  next _ := rfl
  fixJ := E.crit_fix _
  fixK := by rw [kappa,kappa,←E.crit_app];exact E.crit_fix _
  kj := E.act_app _ _
  rk := E.act_app _ _

namespace Representation
variable (D : Representation U Y)

def onMap (a : E.A) := D.push (E.act a) (E.act_strictMono a)
def onCut (a : E.A) := D.into (s (E.crit a))

theorem eq_iff (a b : E.A) : D.onMap E a = D.onMap E b ↔ E.act a = E.act b := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · funext n
    have h := congrFun e (D.into (s n))
    unfold onMap at h
    rw [D.along,D.along] at h
    exact (seed_strictMono U).injective (D.incl.mono.injective h)
  · unfold onMap
    congr 1

theorem movers (a : E.A) : MoverI (D.onMap E a) (D.onCut E a) :=
  D.mover _ (E.crit_fix a) (E.crit_lt a)

def onAlgebra : EmbeddingAlgebra.{v,w} Y where
  A := E.A
  app := E.app
  act := D.onMap E
  crit := D.onCut E
  ld := E.ld
  act_strictMono := fun _ => (D.movers E _).mono
  crit_lt := fun _ => (D.movers E _).moves
  crit_fix := fun _ => (D.movers E _).fix
  crit_app a b := by rw [onCut,E.crit_app,onCut,onMap,D.along]
  act_app a b := (D.square _ _ _ _).mpr (E.act_app a b)

def onComposition (C : ComposeLaws E) : ComposeLaws (D.onAlgebra E) where
  comp := C.comp
  act_comp a b x := by
    change D.onMap E (C.comp a b) x = D.onMap E a (D.onMap E b x)
    unfold onMap
    rw [D.mul]
    have z : E.act (C.comp a b) = E.act a ∘ E.act b := funext (C.act_comp a b)
    congr 2
  crit_comp a b := by
    change D.onCut E (C.comp a b) = min (D.onCut E a) (D.onCut E b)
    rw [onCut,C.crit_comp,onCut,onCut,(seed_strictMono U).monotone.map_min,
      D.incl.mono.monotone.map_min]

def observe (a : E.A) := D.includeOld (kappa_strictMono E a)

theorem model (a : E.A) : Extension (D.observe E a)
    (D.onMap E a) (D.onMap E (E.app a a)) (D.onMap E (E.app (E.app a a) a)) :=
  D.realize (orbit_plan E a)

theorem graph_app (a : E.A) (x y : IterUlt U) :
    D.onMap E (E.app (E.app a a) a) (D.observe E a x) = D.observe E a y ↔
    ∃ b, x = kMap U b ∧ y = kMap U (up U b) := D.graph (orbit_plan E a) x y

theorem compare_cut (a : E.A) (i : ℕ) :
    D.onCut E (uWord E a i) = D.observe E a (s i) := by
  rw [onCut,crit_uWord,observe,D.axis]

theorem compare_map (a b : E.A) (x : IterUlt U) :
    D.onMap E a (D.observe E b x) = D.observe E (E.app a b) x := by
  unfold onMap observe includeOld
  rw [Function.comp_apply,D.commute,←shift_comp,Function.comp_apply]
  have e : E.act a ∘ kappa E b = kappa E (E.app a b) :=
    funext (fun n => (kappa_app E a b n).symm)
  congr 2

theorem compare_answer (a b : E.A) (c : IterUlt U) (xs us ys : List (IterUlt U)) (l : ℕ) :
    let q := D.onMap E a ∘ D.observe E b
    (Answer (BelowR Fact (q c)) (xs.map q) l (us.map q) (ys.map q) ∧
     Fact (fList (xs.map q) (us.map q) (ys.map q) l) (l+us.length)) ↔
    (Answer (BelowR Fact c) xs l us ys ∧ Fact (fList xs us ys l) (l+us.length)) := by
  have e : D.onMap E a ∘ D.observe E b = D.observe E (E.app a b) := funext (D.compare_map E a b)
  dsimp only
  rw [e]
  exact (D.model E _).incl.complete _ _ _ _ _

end Representation

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.orbit_plan
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.onAlgebra
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.onComposition
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.model
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.graph_app
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.compare_cut
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.compare_map
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.compare_answer
