import LogicUnity.CrossRepo.JointPinsCardinalGapInvariant

/-!
# Restricting every closed shift to the critical levels

There is no restriction to finitely generated words. A single
finite approximation at the first moved index puts the critical
point at the start of a block. The restriction therefore still
has precisely the inherited critical point.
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

noncomputable def act (a : (K).A) (n : ℕ) := level ((K).act a (start n))

noncomputable def crit (a : (K).A) := level ((K).crit a)

theorem act_at (a : (K).A) (n : ℕ) : start (act L a n) = (K).act a (start n) := by
  obtain ⟨j,h⟩ := (on_starts L a (start n)).mpr ⟨n,rfl⟩
  rw [act,←h,level_start]

theorem crit_at (a : (K).A) : start (crit L a) = (K).crit a := by
  obtain ⟨t,h⟩ : Closed L ((K).act a) := a.property.1
  obtain ⟨j,d⟩ := (h.first (show RealizeClosedShifts.First ((K).act a) ((K).crit a) from
    ⟨(K).crit_fix a,(K).crit_lt a⟩)).exists
  rw [crit,←d,level_start]

noncomputable def core : EmbeddingAlgebra ℕ where
  A := (K).A
  app := (K).app
  act := act L
  crit := crit L
  ld := (K).ld
  act_strictMono a i j u := start_mono.lt_iff_lt.mp (by
    rw [act_at,act_at]
    exact (K).act_strictMono a (start_mono u))
  crit_lt a := start_mono.lt_iff_lt.mp (by rw [act_at,crit_at];exact (K).crit_lt a)
  crit_fix a n h := start_mono.injective (by
    rw [act_at]
    exact (K).crit_fix a _ ((start_mono h).trans_eq (crit_at L a)))
  crit_app a b := start_mono.injective (by rw [act_at,crit_at,crit_at,(K).crit_app])
  act_app a b n := start_mono.injective (by simp only [act_at,(K).act_app])

noncomputable def rules : ComposeLaws (core L) where
  comp := (compositions L).comp
  act_comp a b n := start_mono.injective (by
    change start (act L _ n) = start (act L a (act L b n))
    simp only [act_at,(compositions L).act_comp])
  crit_comp a b := start_mono.injective (by
    change start (crit L _) = start (min (crit L a) (crit L b))
    rw [start_mono.monotone.map_min,crit_at,crit_at,crit_at,(compositions L).crit_comp])

theorem rules_laver : Laver (core L) (rules L) :=
  let u := RealizeQiUniversality.laws L
  ⟨u.assoc,u.left,u.right,u.braid⟩

theorem critical_sequence : kappa (core L) (gen L) = P := by
  funext i
  apply start_mono.injective
  rw [Full.Limit.dyadic_base]
  induction i with
  | zero => exact crit_at L _
  | succ n h =>
    rw [kappa,kappa]
    change start (act L (gen L) _) = _
    rw [act_at,h]

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.act_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.crit_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.rules
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.rules_laver
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.critical_sequence
