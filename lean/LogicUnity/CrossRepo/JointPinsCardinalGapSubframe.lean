import LogicUnity.CrossRepo.JointPinsCardinalGapSources

/-!
# The critical frame inside a faithful frame

The dyadic start map sends each critical index to the first
entry at that level. Precomposition with its action restricts
an arbitrary entry frame to a critical one over the same hull.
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


theorem lift_act (a : (J).A) : (K).act (lifted a) ∘ start = start ∘ (J).act a := by
  funext n
  simp only [Function.comp_apply,←slot_gamma L,act_realize]

theorem lift_crit (a : (J).A) : (K).crit (lifted a) = start ((J).crit a) := by
  rw [crit_realize,slot_gamma]

variable (v : Frame (kappa (system L) (gen L)) H f)

theorem critical_frame : Frame P H (f ∘ v.act start_mono) := by
  let d : StrictMono P := kappa_strictMono _ _
  refine ⟨v.toSeedHull,⟨d,Full.at_zero L⟩,
    v.elementary.comp (v.toSeedHull.elementary start_mono),fun n x y => ?_,fun x => ?_⟩
  · exact (v.toSeedHull.signed start_mono n x y).trans (v.signs n _ _)
  have h := v.toSeedHull.act_congr (start_mono.comp d) v.blocks.mono
    (funext (Full.Limit.dyadic_base L))
  exact (congrArg f ((v.toSeedHull.act_comp start_mono d x).symm.trans (congrFun h x))).trans
    (v.back x)

theorem subset : Set.range (f ∘ v.act start_mono) ⊆ Set.range f := Set.range_comp_subset_range _ _

theorem restrict_action (a : (J).A) (x : H) :
    (Full.push v.toSeedHull (Full.Source.chart v) ((K).act_strictMono (lifted a))
      (Full.Source.chart v (v.act start_mono x))).val =
    (Full.push v.toSeedHull (Full.Source.chart (critical_frame L v)) ((J).act_strictMono a)
      (Full.Source.chart (critical_frame L v) x)).val := by
  rw [Full.along,Full.along]
  change f (v.act ((K).act_strictMono (lifted a)) (v.act start_mono x)) =
    f (v.act start_mono (v.act ((J).act_strictMono a) x))
  rw [←v.toSeedHull.act_comp,←v.toSeedHull.act_comp]
  exact congrArg f (congrFun (v.toSeedHull.act_congr _ _ (lift_act L a)) x)

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.lift_act
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.lift_crit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.critical_frame
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.subset
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.restrict_action
