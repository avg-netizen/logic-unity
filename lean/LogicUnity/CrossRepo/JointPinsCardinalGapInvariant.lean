import LogicUnity.CrossRepo.JointPinsCardinalGapSubframe

/-!
# Complete invariance of the critical carrier

Every active closed map preserves and reflects membership in the
dyadic starts. On the measured hull this becomes an exact test for
membership in the smaller carrier after *any* entry action.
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

open RealizeQiComparison (level_start)
open RealizeDyadicSlots (move_mono)

theorem on_starts (a : (K).A) (i : ℕ) : (K).act a i ∈ Set.range start ↔ i ∈ Set.range start := by
  obtain ⟨t,h⟩ : Closed L ((K).act a) := a.property.1
  obtain ⟨j,e⟩ := (h i).exists
  rw [e]
  constructor
  · rintro ⟨n,b⟩
    have q := congrArg level b
    rw [level_start,move,level_mark] at q
    exact ⟨level i,(move_mono L (t j)).injective (by rw [move_start,←q,b])⟩
  rintro ⟨n,rfl⟩
  exact ⟨_,(move_start L (t j) n).symm⟩

theorem fixed_range (a : (K).A) (x : I) :
    shift M _ ((K).act_strictMono a) x ∈ Set.range (shift M _ start_mono) ↔
      x ∈ Set.range (shift M _ start_mono) := by
  rw [range_iff,slots_shift,range_iff]
  refine ⟨fun h j d => (on_starts L a j).mp (h _ (Finset.mem_image_of_mem _ d)),?_⟩
  intro h _ m
  obtain ⟨j,d,rfl⟩ := Finset.mem_image.mp m
  exact (on_starts L a j).mpr (h j d)

variable (v : Frame (kappa (system L) (gen L)) H f)

theorem core_test (w : PairSlots.Reflect H) (x : H) :
    f x ∈ Set.range (f ∘ v.act start_mono) ↔ x.val ∈ Set.range (shift M _ start_mono) := by
  constructor
  · rintro ⟨z,e⟩
    exact ⟨z.val,congrArg Subtype.val (v.elementary.mono.injective e)⟩
  rintro ⟨z,e⟩
  have h : z ∈ H := w.reflects start_mono z (e.symm ▸ x.property)
  exact ⟨⟨z,h⟩,congrArg f (Subtype.ext e)⟩

theorem invariant (w : PairSlots.Reflect H) (a : (K).A) (x : Set.range f) :
    (Full.push v.toSeedHull (Full.Source.chart v) ((K).act_strictMono a) x).val ∈
      Set.range (f ∘ v.act start_mono) ↔ x.val ∈ Set.range (f ∘ v.act start_mono) := by
  obtain ⟨z,rfl⟩ := (Full.Source.chart v).surjective x
  rw [Full.along]
  exact (core_test L v w (v.act ((K).act_strictMono a) z)).trans
    ((fixed_range L a z.val).trans (core_test L v w z).symm)

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.on_starts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.fixed_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.core_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.invariant
