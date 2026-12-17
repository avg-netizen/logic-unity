import LogicUnity.CrossRepo.DotCompilerEpsCnfIndex
import LogicUnity.CrossRepo.UnitForestNormalization
import LogicUnity.CrossRepo.RnEncoderUnitForest
import LogicUnity.CrossRepo.RnII3Canonical313

/-! An executable original-code implementation of the Candidate A
unit-forest encoder on the complete compiled initial segment. -/
namespace LogicUnity.CrossRepo.DotUnitCompilerBridge

open Ordinal OriginalProblems.Patterns Proofs.N61 LogicUnity.TrackA
open EffectiveSelfIndexedEpsilon UnitForestNormalization RnCanonicalValueLimit RnEncoderUnitForest
open DotCompilerSerialAll DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex
open scoped Ordinal

abbrev O := Ordinal.{0}
noncomputable abbrev horizon : O := ε_ ((ω : O)^ω)

def cutoffSyntax : Code := .eps (.node DotCompilerFiniteEpsAtoms.omegaSyntax 1 .zero)

theorem cutoff_value : eval cutoffSyntax = horizon := by
  simp [cutoffSyntax,eval,DotCompilerFiniteEpsAtoms.omegaSyntax_eval]

theorem cutoff_good : cutoffSyntax.Good := by
  change DotCompilerFiniteEpsAtoms.omegaSyntax.Good ∧ True ∧ 0 < (1:ℕ) ∧
    (0:O) < ω^eval DotCompilerFiniteEpsAtoms.omegaSyntax ∧
    ¬ (DotCompilerFiniteEpsAtoms.omegaSyntax.IsAtom ∧ 1=1 ∧ Code.zero=.zero)
  exact ⟨DotCompilerFiniteEpsAtoms.omegaSyntax_good,trivial,by decide,
    opow_pos _ omega0_pos,by simp [DotCompilerFiniteEpsAtoms.omegaSyntax,Code.IsAtom]⟩

def admitted (u : U) : Bool := less (normalizeU u) cutoffSyntax

theorem admitted_iff (u : U) : admitted u = true ↔ U.t u < horizon := by
  rw [admitted,(semantic_lt_and_eq _ _ (normalizeU_good u) cutoff_good).1,
    normalizeU_eval,cutoff_value]

def unitCode (u : U) : ℕ := compile cnfAlphabet (normalizeU u)

def compileUnit (u : U) : Option ℕ :=
  if admitted u then some (unitCode u) else none

theorem unitCode_exact {u : U} (h : U.t u < horizon) :
    ∃ hc : pattern 2 (unitCode u), valueIndex (asValue (unitCode u) hc) = U.t u := by
  obtain ⟨hc,e⟩ := compile_below_epsPowOmega (normalizeU_good u) (by rwa [normalizeU_eval])
  exact ⟨hc,e.trans (normalizeU_eval u)⟩

theorem compileUnit_spec {u : U} {c : ℕ} :
    compileUnit u = some c ↔ U.t u < horizon ∧ c = unitCode u := by
  unfold compileUnit
  split
  · next h =>
    have l := (admitted_iff u).1 h
    simp [l,eq_comm]
  · next h =>
    have l : ¬ U.t u < horizon := fun e => h ((admitted_iff u).2 e)
    simp [l]

theorem unitCode_hasValue {u : U} (h : U.t u < horizon)
    {hc : pattern 2 (unitCode u)} : HasValueU 2 u (asValue (unitCode u) hc) := by
  obtain ⟨_,e⟩ := unitCode_exact h
  exact (hasValueU_iff _ _).2 e

theorem unitCode_encoder {u : U} (h : U.t u < horizon)
    {hc : pattern 2 (unitCode u)} :
    asValue (unitCode u) hc = encoder 2 u
      (h.trans RnIndexOmegaOmega.epsilon_omega_omega_lt_canonicalAnswer) :=
  hasValueU_unique (unitCode_hasValue h) (encoder_hasValueU _ _)

theorem unitCode_compare {u v : U} (hu : U.t u < horizon) (hv : U.t v < horizon) :
    RnCarlson313.test (unitCode u,unitCode v) = true ↔ U.t u ≤ U.t v := by
  obtain ⟨p,ep⟩ := unitCode_exact hu
  obtain ⟨q,eq⟩ := unitCode_exact hv
  rw [RnII3Canonical313.test_canonical p q, ←ep,←eq]
  exact (valueIndex_le_iff (asValue (unitCode u) p) (asValue (unitCode v) q)).symm

theorem closed_admission {u v : U} (h : Step u v) (hu : admitted u = true) :
    admitted v = true :=
  (admitted_iff v).2 ((step_rank_le h).trans_lt ((admitted_iff u).1 hu))

theorem step_matches_weak_comparison {u v : U} (h : Step u v) (hu : admitted u = true) :
    RnCarlson313.test (unitCode v,unitCode u) = true := by
  exact (unitCode_compare ((admitted_iff v).1 (closed_admission h hu)) ((admitted_iff u).1 hu)).2
    (step_rank_le h)

theorem onto_compiled_interval {x : O} (hx : x < horizon) :
    ∃ u, U.t u = x ∧ (∃ hc : pattern 2 (unitCode u), valueIndex (asValue (unitCode u) hc) = x) := by
  obtain ⟨t,hg,he,_⟩ := covers_below_epsPowOmega hx
  obtain ⟨u,eu⟩ := normalizeU_surjective hg
  have eq : U.t u=x := (normalizeU_eval u).symm.trans ((congrArg eval eu).trans he)
  exact ⟨u,eq,eq ▸ unitCode_exact (eq.symm ▸ hx)⟩

#print axioms admitted_iff
#print axioms unitCode_encoder
#print axioms unitCode_compare
#print axioms step_matches_weak_comparison
#print axioms onto_compiled_interval
end LogicUnity.CrossRepo.DotUnitCompilerBridge
