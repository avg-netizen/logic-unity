import LogicUnity.CrossRepo.MeasureDependentMitchell
import LogicUnity.CrossRepo.CoiterateSmallMeasures
import LogicUnity.CrossRepo.DotMeasureGuardedComparison
import LogicUnity.CrossRepo.MeasureFiniteDepthTransport
import LogicUnity.CrossRepo.MitchellRankTransfinite

/-!
# Stage 3, one measure and coiteration: the entries of the column "Has"

Every theorem speaks about given normal measures on well-orders. No measure is shown to exist and
no pair in Mitchell's order is shown to exist.
-/

namespace LogicUnity.CrossRepo.TMainStageMeasure

set_option autoImplicit false

set_option linter.all false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-! ### Dependent names decide Mitchell's order (A-R1495) -/

section
open LogicUnity.CrossRepo.MeasureDependentMitchell LogicUnity.CrossRepo.SubtleOmega
  LogicUnity.CrossRepo.TriplesMeasureSeeds
universe u
variable {Ω : Type u} [LinearOrder Ω]

/-- For two normal measures and one candidate name defined on a large set: the name represents W below U,
or one set tells the two apart at every seed. This is a dichotomy for the given name. If it fails,
another name may still represent W below U; no program finds a name. -/
theorem name_or_difference (W U : NormalMeasure Ω) (w : DepMeasureName Ω)
    (hdom : w.dom ∈ U.U) :
    RepresentedBy W U w ∨
      ∃ A : Set Ω, ∀ i : ℕ,
        MemLift W A (seed (M := W) i) ∧ ¬ MemLift U (pullback w A) (seed (M := U) i) :=
  LogicUnity.CrossRepo.MeasureDependentMitchell.mitchell_pair_decision W U w hdom

end

section
open LogicUnity.CrossRepo.MeasureDependentMitchell LogicUnity.CrossRepo.SubtleOmega
universe u
variable {Ω : Type u} [LinearOrder Ω]

/-- U has a predecessor in Mitchell's order iff U concentrates on points that carry a normal measure. -/
theorem predecessor_iff (U : NormalMeasure Ω) :
    (∃ W : NormalMeasure Ω, MitchellLT W U) ↔
      {ξ : Ω | Nonempty (NormalMeasure (Set.Iio ξ))} ∈ U.U :=
  LogicUnity.CrossRepo.MeasureDependentMitchell.exists_mitchellLT_iff_concentrates_on_measurables U

end

section
open LogicUnity.CrossRepo.MeasureDependentMitchell
universe u

/-- Mitchell's order is well-founded on any well-order. -/
theorem mitchell_wellfounded {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] :
    WellFounded (MitchellLT (Ω := Ω)) :=
  LogicUnity.CrossRepo.MeasureDependentMitchell.mitchellLT_wellFounded

end

/-! ### Small coiteration (A-R1521) -/

section
open LogicUnity.CrossRepo.CoiterateSmallMeasures Cardinal LogicUnity.CrossRepo.SubtleOmega
  LogicUnity.CrossRepo.RnKunenCoiterationFodor
universe u v
variable {θ : Cardinal.{u}} {Ω₁ Ω₂ : Type v} [LinearOrder Ω₁] [LinearOrder Ω₂]

/-- Two structures, each with one normal measure and fewer than θ predicates for each finite number of
seeds, agree at a stage below θ. Here θ is regular and uncountable. Agreement is the relation
`StageAgreed` of the module, for linear iteration with constant names. -/
theorem small_agreement (hθ : θ.IsRegular) (hω : ℵ₀ < θ)
    (U₁ : NormalMeasure Ω₁) (F₁ : SmallPredFamily.{u, v} Ω₁) (hF₁ : ∀ n, #(F₁.Carrier n) < θ)
    (U₂ : NormalMeasure Ω₂) (F₂ : SmallPredFamily.{u, v} Ω₂) (hF₂ : ∀ n, #(F₂.Carrier n) < θ) :
    ∃ γ : Pt θ, StageAgreed U₁ F₁ U₂ F₂ γ :=
  LogicUnity.CrossRepo.CoiterateSmallMeasures.coiter_terminates_small_measures hθ hω U₁ F₁ hF₁ U₂ F₂ hF₂

end

section
open LogicUnity.CrossRepo.CoiterateSmallMeasures LogicUnity.CrossRepo.SubtleOmega
  LogicUnity.CrossRepo.RnKunenCoiterationFodor
universe v
variable {Ω₁ Ω₂ : Type v} [LinearOrder Ω₁] [LinearOrder Ω₂]

/-- For countably many predicates the stage is countable. -/
theorem countable_agreement
    (U₁ : NormalMeasure Ω₁) (F₁ : SmallPredFamily.{0, v} Ω₁) (hF₁ : ∀ n, Countable (F₁.Carrier n))
    (U₂ : NormalMeasure Ω₂) (F₂ : SmallPredFamily.{0, v} Ω₂) (hF₂ : ∀ n, Countable (F₂.Carrier n)) :
    ∃ γ : Pt (Cardinal.aleph 1), StageAgreed U₁ F₁ U₂ F₂ γ :=
  LogicUnity.CrossRepo.CoiterateSmallMeasures.coiter_terminates_countable U₁ F₁ hF₁ U₂ F₂ hF₂

end

section
open LogicUnity.CrossRepo.DotMeasureGuardedComparison
open scoped Cardinal
open SubtleOmega CoiterateSmallMeasures
universe v
variable {Ω Λ : Type v} [LinearOrder Ω] [LinearOrder Λ] {θ : Cardinal.{0}}

/-- At the stage ω the relation `StageAgreed` holds for any two structures, with no condition on their
size. So the two theorems before are weak: with constant names and finite supports, agreement at a limit
stage is automatic. They do not say that the two iterates become comparable. -/
theorem agreement_is_automatic (hω : ℵ₀<θ)
    (U : NormalMeasure Ω) (F : SmallPredFamily.{0,v} Ω)
    (V : NormalMeasure Λ) (G : SmallPredFamily.{0,v} Λ) :
    StageAgreed U F V G (omegaStage hω) :=
  by first | (exact LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness hω U F V G; trace "W agreement_is_automatic LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness hω U F V G") | (exact LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ hω U F V G; trace "W agreement_is_automatic LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ hω U F V G") | (exact LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ _ hω U F V G; trace "W agreement_is_automatic LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ _ hω U F V G") | (exact LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ _ _ hω U F V G; trace "W agreement_is_automatic LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ _ _ hω U F V G") | (exact LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ _ _ _ hω U F V G; trace "W agreement_is_automatic LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ _ _ _ hω U F V G") | (exact LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ _ _ _ _ hω U F V G; trace "W agreement_is_automatic LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness _ _ _ _ _ hω U F V G") | (apply LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness <;> (first | assumption | infer_instance); trace "W agreement_is_automatic by apply LogicUnity.CrossRepo.DotMeasureGuardedComparison.agrees_omega_without_smallness <;> first | assumption | infer_instance")

end

/-! ### The guarded comparison on finite depth (A-R1588) -/

section
open LogicUnity.CrossRepo.DotMeasureGuardedComparison
open scoped Cardinal
open SubtleOmega MeasureDependentMitchell CoiterateSmallMeasures RnKunenCoiterationFodor
  DotMeasureGuardedDepth
universe v
variable {Ω Λ : Type v} [LinearOrder Ω] [LinearOrder Λ] {θ : Cardinal.{0}} {μ ν : Type}
  (env : μ→DepMeasureName Ω) (env' : ν→DepMeasureName Λ)

/-- If a set of finite depth separates two measures, the first agreement is at the stage ω. -/
theorem guarded_first_stage (hω : ℵ₀<θ) (U : NormalMeasure Ω) (V : NormalMeasure Λ)
    (n : ℕ) (d : depth n U) (e : ¬depth n V) :
    IsLeast {α : Pt θ | StageAgreed U (family env) V (family env') α} (omegaStage hω) :=
  LogicUnity.CrossRepo.DotMeasureGuardedComparison.first_agreement_omega _ _ hω U V n d e

end

section
open LogicUnity.CrossRepo.DotMeasureGuardedComparison
open scoped Cardinal
open SubtleOmega MeasureDependentMitchell CoiterateSmallMeasures RnKunenCoiterationFodor
  DotMeasureGuardedDepth
universe v
variable {θ : Cardinal.{0}}

/-- For W below U with W of exact finite depth the first agreement is at ω. The pair is a hypothesis. -/
theorem guarded_pair {Ω : Type v} [LinearOrder Ω]
    (hω : ℵ₀<θ) {W U : NormalMeasure Ω} (w : MitchellLT W U)
    (n : ℕ) (yes : depth n W) (no : ¬depth (n+1) W)
    (env : Unit→DepMeasureName Ω) :
    IsLeast {α : Pt θ | StageAgreed U (family env) W (family env) α} (omegaStage hω) :=
  LogicUnity.CrossRepo.DotMeasureGuardedComparison.mitchell_pair_first_agreement hω w n yes no env

end

section
open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.MeasureDependentMitchell
universe u

/-- The next depth set separates W from U then. -/
theorem depth_separates {Ω : Type u} [LinearOrder Ω] {W U : NormalMeasure Ω}
    {d : ℕ} (hWU : MitchellLT W U) (hWd : depth d W) (hWnot : ¬ depth (d + 1) W) :
    D (d + 1) ∈ U.U ∧ D (d + 1) ∉ W.U :=
  LogicUnity.CrossRepo.MeasureFiniteDepthTransport.canonical_depth_separation hWU hWd hWnot

end

/-! ### Transfinite Mitchell rank below the order type (A-R1610) -/

section
open LogicUnity.CrossRepo.MitchellRankTransfinite
open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- For α below the order type of the well-order: the rank of U is at least α iff the set of depth α is
large. -/
theorem rank_at_least {α : Ordinal.{u}} (hα : α < Ordinal.type (α := Ω) (· < ·))
    (U : NormalMeasure Ω) : α ≤ o U ↔ Dord α ∈ U.U :=
  LogicUnity.CrossRepo.MitchellRankTransfinite.le_rank_iff hα U

end

section
open LogicUnity.CrossRepo.MitchellRankTransfinite
open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The exact rank, for α+1 below the order type. At or above the order type nothing is said. -/
theorem rank_exactly {α : Ordinal.{u}} (hα : α + 1 < Ordinal.type (α := Ω) (· < ·))
    (U : NormalMeasure Ω) : o U = α ↔ Dord α ∈ U.U ∧ Dord (α + 1) ∉ U.U :=
  LogicUnity.CrossRepo.MitchellRankTransfinite.rank_eq_iff hα U

end

section
open LogicUnity.CrossRepo.MitchellRankTransfinite
open LogicUnity.CrossRepo.SubtleOmega (NormalMeasure)
open LogicUnity.CrossRepo.MeasureDependentMitchell
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- At finite levels these are the sets of the earlier family. -/
theorem rank_finite (n : ℕ) (U : NormalMeasure Ω) : (n : Ordinal.{u}) ≤ o U ↔ D n ∈ U.U :=
  LogicUnity.CrossRepo.MitchellRankTransfinite.nat_le_rank_iff n U

end

end LogicUnity.CrossRepo.TMainStageMeasure
