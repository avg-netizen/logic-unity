import LogicUnity.CrossRepo.DotIClosureRelativeReachBase
import LogicUnity.CrossRepo.DotIClosureSignedSpliceDownReach
import LogicUnity.CrossRepo.ImageCoreStoppedComponentsAndJumpRoot

namespace LogicUnity.CrossRepo.DotIClosureRelativeReach
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreReachMaxAndMinimalScreen
open ImageCoreStoppedComponentsAndJumpRoot
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r d z b c a : Ω} {xs : List Ω} {l : ℕ}

/-- Least noncore ancestor, ignoring the unbounded positive-core
ancestors. The resulting bounded components partition every noncore
point, including those above the first positive core. -/
def RelativeRoot (r : Ω) : Prop :=
  ¬PosCoreI r ∧ ∀ s<r,¬PosCoreI s→¬Reach s r

noncomputable def relativeRoot (p : Ω) (N : ¬PosCoreI p) : Ω :=
  WellFounded.min wellFounded_lt {r : Ω | ¬PosCoreI r ∧ Reach r p}
    ⟨p,N,reach_refl p⟩

theorem relativeRoot_spec (N : ¬PosCoreI p) :
    RelativeRoot (relativeRoot p N) ∧ Reach (relativeRoot p N) p := by
  let H : Set Ω:={r | ¬PosCoreI r ∧ Reach r p}
  have ne:H.Nonempty:=⟨p,N,reach_refl p⟩
  have m:relativeRoot p N∈H:=WellFounded.min_mem wellFounded_lt H ne
  refine ⟨⟨m.1,?_⟩,m.2⟩
  intro s sr ns R
  exact WellFounded.not_lt_min wellFounded_lt H (show s∈H from ⟨ns,R.trans m.2⟩) sr

theorem relativeRoot_unique (A : RelativeRoot r) (B : RelativeRoot b)
    (R : Reach r p) (T : Reach b p) : r=b := by
  rcases lt_trichotomy r b with h|h|h
  · exact (B.2 r h A.1 (R.trim h.le T.1)).elim
  · exact h
  · exact (A.2 b h B.1 (T.trim h.le R.1)).elim

theorem component_exact (N : ¬PosCoreI p) :
    ∃! r,RelativeRoot r ∧ r≤p ∧ p<reachBound reg r := by
  obtain ⟨J,R⟩:=relativeRoot_spec N
  refine ⟨relativeRoot p N,⟨J,(global_reach_iff reg J.1).mp R⟩,?_⟩
  intro y K
  exact relativeRoot_unique K.1 J ((global_reach_iff reg K.1.1).mpr K.2) R

/-- The successor of a maximal bounded component is either a new
relative root or a positive core, and never lies inside another
bounded component. -/
theorem component_end (R : RelativeRoot r) :
    PosCoreI (reachBound reg r) ∨ RelativeRoot (reachBound reg r) := by
  by_cases C:PosCoreI (reachBound reg r)
  · exact .inl C
  right
  refine ⟨C,fun s sr ns H=>?_⟩
  rcases lt_or_ge s r with t|t
  · exact R.2 s t ns (H.trim t.le (reachBound_global_mem reg R.1).1.le)
  · exact (reachBound_global_mem reg R.1).2
      (((global_reach_iff reg R.1).mpr ⟨t,sr⟩).trans H)

/-- A nontrivial positive row with a bounded root has every proper
coordinate in its single bounded component; no width restriction. -/
theorem proper_in_component (R : RelativeRoot r) (hp : Reach r p)
    (T : Fact xs l) (len : l+2≤xs.length) (head:xs.head?=some p)
    (zmem:z∈xs.dropLast) : r≤z ∧ z<reachBound reg r := by
  exact (global_reach_iff reg R.1).mp
    (hp.trans (DotIClosureSignedSplice.fact_head_reach T len head zmem))

/-- Full completion, not just short/non-suitable rows, is constant
on any roofs beyond a positive core above a noncore row head. -/
theorem terminal_above_core (N:¬PosCoreI p) (pd:p<d) (D:PosCoreI d)
    (hd:xs.head?=some p) (lo:∀ z∈xs,z<d) (dq:d≤q) :
    Fact (xs++[q]) l ↔ Fact (xs++[d]) l := by
  have no:¬Reach p d:=fun R=>N (core_of_reach_core R D)
  exact ImageCoreBlocks.terminal D dq (safe_of_stop pd.le no) hd lo

theorem proper_core_forces_head_core (T:Fact xs l) (len:l+2≤xs.length)
    (hd:xs.head?=some p) (Z:z∈xs.dropLast) (D:PosCoreI z) : PosCoreI p :=
  core_of_reach_core (DotIClosureSignedSplice.fact_head_reach T len hd Z) D

#print axioms relativeRoot_spec
#print axioms relativeRoot_unique
#print axioms component_exact
#print axioms component_end
#print axioms proper_in_component
#print axioms terminal_above_core
#print axioms proper_core_forces_head_core
end LogicUnity.CrossRepo.DotIClosureRelativeReach
