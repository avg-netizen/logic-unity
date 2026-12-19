import LogicUnity.CrossRepo.RealizeFreshSplit
import LogicUnity.CrossRepo.RealizeFreshBounded

/-!
# Partial graphs forget exactly the differing inputs of two actual words
-/

namespace LogicUnity.CrossRepo.RealizeFresh

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LaverFBridge AppRibbonCopy AppDyadicCritical RealizeQiSource RealizeQiTrace
open RealizeLaverLists RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizePair TriplesMeasureSeeds SubtleOmega FactLogic RealizeOrbitRows

universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y] (D : Representation U Y)
  {E : EmbeddingAlgebra.{0,w} ℕ} (C : ComposeLaws E) (j : E.A)
  {a b : Code} {i k n m : ℕ} {r t : Record}

local notation "s" => seed (M:=U)
local notation "κ" => kappa E j
open RealizeRestriction (seen seen_eq old)

local notation "W" => eval C j

open RealizeRestriction (seen_at)

theorem gap_outputs :
    seen D j (W secondCode) (s 1) = D.into (s (gamma E j 6)) ∧
    seen D j (W firstCode) (s 1) = D.into (s (gamma E j 8)) := by
  rw [RealizeRestriction.see,RealizeRestriction.see,first_action,second_action,←gapPoint,
    (two_values j).1,(two_values j).2]
  exact ⟨rfl,rfl⟩

theorem gap_disagree (x : IterUlt U) :
    seen D j (W firstCode) x = seen D j (W secondCode) x ↔ 1 ∉ slots x := by
  rw [seen_at]
  refine ⟨fun h u => ?_,fun h i e => only_one C j (fun a => h (a ▸ e))⟩
  have l := h 1 u
  rw [first_action,second_action] at l
  exact (split j).ne l.symm

theorem both_domains (x : IterUlt U) :
    (seen D j (W firstCode) x ∈ Set.range (D.observe E j) ↔ 1 ∉ slots x) ∧
    (seen D j (W secondCode) x ∈ Set.range (D.observe E j) ↔ 1 ∉ slots x) := by
  have a : seen D j (W firstCode) x ∈ Set.range (D.observe E j) ↔ 1 ∉ slots x := by
    rw [seen,Function.comp_apply,D.domain]
    refine ⟨fun h u => (miss_both C j).1 (h 1 u),fun h i e => ?_⟩
    rw [Hit,first_action]
    rcases i with _|_|i
    · rw [r_zero]
      exact ⟨3,rfl⟩
    · exact (h e).elim
    rw [r_late]
    exact ⟨i+4,rfl⟩
  refine ⟨a,⟨fun u m => ?_,fun u => ?_⟩⟩
  · exact (miss_both C j).2 ((D.domain E j _ _).mp u _ m)
  rwa [←(gap_disagree D C j x).mpr u,a]

theorem old_equal : old D C j firstCode = old D C j secondCode := by
  ext ⟨x,y⟩
  change seen D j (W firstCode) x = _ ↔ seen D j (W secondCode) x = _
  obtain ⟨a,b⟩ := both_domains D C j x
  constructor
  · intro l
    exact ((gap_disagree D C j x).mpr (a.mp ⟨y,l.symm⟩)).symm.trans l
  intro l
  exact ((gap_disagree D C j x).mpr (b.mp ⟨y,l.symm⟩)).trans l

theorem strict_visibility :
    old D C j firstCode = old D C j secondCode ∧
    seen D j (W firstCode) ≠ seen D j (W secondCode) :=
  ⟨old_equal D C j,fun e => (gap_disagree D C j _).mp
    (congrFun e (s 1)) (by rw [slots_seed];simp)⟩

end LogicUnity.CrossRepo.RealizeFresh

#print axioms LogicUnity.CrossRepo.RealizeFresh.gap_outputs
#print axioms LogicUnity.CrossRepo.RealizeFresh.gap_disagree
#print axioms LogicUnity.CrossRepo.RealizeFresh.both_domains
#print axioms LogicUnity.CrossRepo.RealizeFresh.old_equal
#print axioms LogicUnity.CrossRepo.RealizeFresh.strict_visibility
