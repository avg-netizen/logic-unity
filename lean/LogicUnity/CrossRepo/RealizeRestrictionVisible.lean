import LogicUnity.CrossRepo.RealizeRestrictionOutputs

/-!
# Exactly what the old inputs see of a whole endomorphism

The measurements here include all outputs in the enlarged model.
Agreement at one input, and on all inputs, are both detected on seeds.
-/

namespace LogicUnity.CrossRepo.RealizeRestriction

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} {C : ComposeLaws E} (j : E.A) (L : Laver E C)
  {a b : Code} {i k n m : ℕ} {r t : Record}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open MixedIter (uniform prefixIso prefix_shift)

def seen (a : E.A) := D.onMap E a ∘ D.observe E j

theorem see (b : E.A) (i : ℕ) :
    seen D j b (s i) = D.into (s (E.act b (κ i))) := by
  rw [seen,Function.comp_apply,D.bridge_eq,Representation.onMap,D.along]

theorem seen_at (b d : E.A) (x : IterUlt U) :
    seen D j b x = seen D j d x ↔ ∀ i ∈ slots x, E.act b (κ i) = E.act d (κ i) := by
  unfold seen Representation.onMap Representation.observe Representation.includeOld
  simp only [Function.comp_apply,D.commute,←shift_comp,D.incl.mono.injective.eq_iff]
  exact slot_agree _ _ x

theorem seen_eq (b d : E.A) :
    seen D j b = seen D j d ↔ ∀ i, E.act b (κ i) = E.act d (κ i) := by
  refine ⟨fun h i => ?_,fun h => funext fun x => (seen_at D j b d x).mpr fun i _ => h i⟩
  exact (seen_at D j b d (s i)).mp (congrFun h _) _ (by rw [slots_seed];simp)

include L

theorem within (c : accepts n a = true) (d : accepts m b = true) (x : IterUlt U) :
    seen D j (eval C j a) x = seen D j (eval C j b) x ↔
      ∀ i ∈ slots x, output n a i = output m b i := by
  simp only [seen_at,same_output j L c d]

theorem full_comparison (c : accepts n a = true) (d : accepts m b = true) :
    same n a m b = true ↔ seen D j (eval C j a) = seen D j (eval C j b) := by
  rw [seen_eq,same_iff j L c d]

theorem decide_seen (H : Leveled) (a b : Code) :
    same (level H a) a (level H b) b = true ↔
    seen D j (eval C j a) = seen D j (eval C j b) :=
  full_comparison D j L (sufficient H a) (sufficient H b)

end LogicUnity.CrossRepo.RealizeRestriction

#print axioms LogicUnity.CrossRepo.RealizeRestriction.seen_at
#print axioms LogicUnity.CrossRepo.RealizeRestriction.seen_eq
#print axioms LogicUnity.CrossRepo.RealizeRestriction.within
#print axioms LogicUnity.CrossRepo.RealizeRestriction.full_comparison
#print axioms LogicUnity.CrossRepo.RealizeRestriction.decide_seen
