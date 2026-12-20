import LogicUnity.CrossRepo.JointPinsCardinalGapCompression

/-!
# Two proper inclusions

The first hole of a frame supplies a point of its range outside
the input hull. The first gap of the dyadic start map similarly
witnesses that the critical carrier omits an actual entry.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full (Pattern Frame Solution NativeOn FaithfulOn Matches)
variable {c : Cardinal.{u}} {i : ℕ}

open RealizeDyadicSlots (start start_mono level level_mark move move_start)
open RealizeQiUniversality (realize slot_gamma act_realize crit_realize)
open RealizePair (slots slots_shift range_iff)
variable (L : Leveled)
local notation "J" => RealizeQiUniversality.initial L
local notation "K" => system L
local notation "P" => kappa (RealizeQiUniversality.initial L) (root L)
local notation "lifted" => realize L (gen L) (RealizeQiUniversality.laws L)
variable {f : H → IterUlt M}


theorem missing (d : StrictMono p) (l : p i + 1 < p (i+1)) :
    s (p i + 1) ∉ Set.range (shift M _ d) := by
  rw [range_iff,RealizePair.slots_seed]
  intro t
  obtain ⟨j,r⟩ := t _ (Finset.mem_singleton_self _)
  have a := d.lt_iff_lt.mp (show p i < p j by omega)
  have b := d.lt_iff_lt.mp (show p j < p (i+1) by omega)
  omega

theorem proper (d : Frame p H f) (l : First p i) : H ⊂ Set.range f := by
  refine ⟨d.cover,?_⟩
  intro h
  let a := d.point (p i+1)
  have m := h (Set.mem_range_self (f:=f) a)
  let b : H := ⟨f a,m⟩
  exact missing d.blocks.mono l.1 ⟨b.val,congrArg Subtype.val
    (d.elementary.mono.injective (show f (d.act d.blocks.mono b) = f a from d.back b))⟩

variable (v : Frame (kappa (system L) (gen L)) H f)

theorem inner : Frame (kappa (core L) (gen L)) H (f ∘ v.act start_mono) := by
  rw [critical_sequence]
  exact critical_frame L v

theorem proper_core (w : PairSlots.Reflect H) :
    H ⊂ Set.range (f ∘ v.act start_mono) ∧ Set.range (f ∘ v.act start_mono) ⊂ Set.range f := by
  refine ⟨proper (critical_frame L v) (critical L),subset L v,?_⟩
  intro h
  exact missing start_mono (i:=1) (M:=M) (by decide)
    ((core_test L v w (v.point (start 1+1))).mp (h (Set.mem_range_self _)))

theorem inner_act (a : (K).A) (x : Set.range (f ∘ v.act start_mono)) :
    (Full.push v.toSeedHull (Full.Source.chart v) ((K).act_strictMono a)
      (Set.inclusion (subset L v) x)).val =
    (Full.push v.toSeedHull (Full.Source.chart (inner L v)) ((core L).act_strictMono a) x).val := by
  obtain ⟨y,rfl⟩ := (Full.Source.chart (inner L v)).surjective x
  change (Full.push _ _ _ (Full.Source.chart v (v.act start_mono y))).val = _
  rw [Full.along,Full.along]
  change f (v.act ((K).act_strictMono a) (v.act start_mono y)) =
    f (v.act start_mono (v.act ((core L).act_strictMono a) y))
  rw [←v.toSeedHull.act_comp,←v.toSeedHull.act_comp]
  exact congrArg f (congrFun (v.toSeedHull.act_congr _ _
    (funext fun n => (act_at L a n).symm)) y)

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.missing
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.proper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.inner
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.proper_core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.inner_act
