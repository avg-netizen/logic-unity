import LogicUnity.Lanes.AstraA7.OrbitBooks
import LogicUnity.CrossRepo.RawUnderExact
import LogicUnity.CrossRepo.RawShortRanked
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawUnderExact

/-- A direct certificate. The last three cases include previously established
bounds used to separate the residual frontier. -/
def Direct (P : Pat) : Prop :=
  (∃ S,P=firstRow++S ∧ Script .book S) ∨ P=Stages.startTape 2 ∨ P=Named.bo ∨
    ∀ r∈P.dropLast,r.1.length≤4

theorem direct_ranked (p : Direct P) (v : Valid P) (s : Stable P) : Ranked P := by
  rcases p with ⟨S,rfl,h⟩|rfl|rfl|h
  · exact script_ranked h v s
  · exact two_ranked
  · exact bo_ranked
  · exact RawShortRanked.short_prefix_ranked P v h

/-- Syntactic closure using finite derivations, with no ordinal or rank premise. -/
inductive Covered : Pat → Prop
  | direct {P : Pat} : Direct P → Covered P
  | descend {P Q : Pat} : Valid P → Stable P → Covered P → Under P Q → Covered Q
  | pull {P Q : Pat} : Raw.case P=.M → M P=some Q → Covered Q → Covered P

theorem covered_ranked (p : Covered P) (v : Valid P) (s : Stable P) : Ranked P := by
  induction p with
  | direct d => exact direct_ranked d v s
  | descend a b _ u ih => exact (under_ranked a b (ih a b) _ u).2.2
  | pull c h _ ih =>
    have t : StepR rawStep _ _ := ⟨0,by rw [rawStep,c];exact h⟩
    exact (ranked_iff_child v c h).mpr (ih (raw_call_valid v t.choose_spec) (raw_stable v s t))

def Remaining (X : Pat) := Valid X ∧ Stable X ∧ Raw.case X=.M ∧ ¬ Affine X ∧ ¬ Covered X

theorem under_iff (v : Valid P) (s : Stable P) :
    Ranked P ↔ ∀ X,Under P X → Remaining X → Ranked X.dropLast → Ranked X := by
  refine ⟨fun _r X u _ _=>(under_ranked v s _r X u).2.2,fun h=>?_⟩
  apply (ranked_iff_moving_under v s).mpr
  intro X u a b c d z
  by_cases e : Covered X
  · exact covered_ranked e a b
  exact h X u ⟨a,b,c,d,e⟩ z

theorem general_iff :
    (∀ P,Valid P → Ranked P) ↔ ∀ X,Remaining X → Ranked X.dropLast → Ranked X := by
  refine ⟨fun h X a _=>h X a.1,fun h=>general_i1_iff_movingClosure.mpr ?_⟩
  intro X a b c d z
  by_cases e : Covered X
  · exact covered_ranked e a b
  exact h X ⟨a,b,c,d,e⟩ z

#print axioms direct_ranked
#print axioms covered_ranked
#print axioms under_iff
#print axioms general_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
