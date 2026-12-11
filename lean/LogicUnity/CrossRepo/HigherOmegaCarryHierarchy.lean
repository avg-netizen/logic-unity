import LogicUnity.CrossRepo.OriginalSecondOmegaSuccessor

/-! The normal-function side of iterating the successor omega-power
carry. The row-one classification at each new band additionally needs
its literal protected polynomial transport. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}

theorem epsilonBase_step {S : (O→O)→O→O} (hS : DiagonalStep S)
    {f : O→O} (hf : EpsilonBase f) : EpsilonBase (S f) := by
  have N := hS.1 hf.normal hf.positive
  have A := hS.2 hf.normal hf.positive
  refine ⟨N,?_,?_⟩
  · exact epsilon_pos (hf.epsilon _ (A 0))
  · intro a a0
    have F := A a
    rw [a0] at F
    exact hf.epsilon _ F

noncomputable def higherCarryDiag (S : (O→O)→O→O) (f : O→O) (u : O) : O :=
  rangeHierarchy S (S f) u 0

noncomputable def liftOmegaCarry (S : (O→O)→O→O) (f : O→O) : O→O :=
  if EpsilonBase f then deriv (higherCarryDiag S f) else deriv f

theorem higherCarryDiag_normal {S : (O→O)→O→O} (hS : DiagonalStep S)
    {f : O→O} (hf : EpsilonBase f) : IsNormal (higherCarryDiag S f) :=
  rangeHierarchy_diag_normal hS (epsilonBase_step hS hf).normal (epsilonBase_step hS hf).positive

theorem liftOmegaCarry_diagonal {S : (O→O)→O→O} (hS : DiagonalStep S) :
    DiagonalStep (liftOmegaCarry S) := by
  constructor
  · intro f _ _
    unfold liftOmegaCarry
    split <;> exact isNormal_deriv _
  · intro f N pos i
    by_cases good : EpsilonBase f
    · rw [liftOmegaCarry,if_pos good]
      let a := deriv (higherCarryDiag S f) i
      have fix : higherCarryDiag S f a=a := deriv_fp (higherCarryDiag_normal hS good) i
      have SB := epsilonBase_step hS good
      have left : higherCarryDiag S f 0≤a :=
        ((higherCarryDiag_normal hS good).monotone zero_le).trans_eq fix
      have pos0 : 0<higherCarryDiag S f 0 := by
        rw [higherCarryDiag,rangeHierarchy_zero]
        exact SB.positive
      have az := pos0.trans_le left
      have abs := (rangeHierarchy_stages hS SB.normal SB.positive a).2.2 0 az 0
      rw [rangeHierarchy_zero] at abs
      change rangeHierarchy S (S f) a 0=a at fix
      have E : S f a=a := fix ▸ abs
      have A := hS.2 N pos a
      rw [E] at A
      exact A
    · rw [liftOmegaCarry,if_neg good]
      exact deriv_fp N i

noncomputable def finiteOmegaCarry : ℕ→(O→O)→O→O
  | 0=>omegaCarryStep
  | j+1=>liftOmegaCarry (finiteOmegaCarry j)

theorem finiteOmegaCarry_diagonal (j : ℕ) : DiagonalStep (finiteOmegaCarry j) := by
  induction j with
  | zero => exact omegaCarryStep_diagonal
  | succ j ih => exact liftOmegaCarry_diagonal ih

theorem finiteOmegaCarry_one : finiteOmegaCarry 1=compoundStepExt := by
  funext f
  by_cases hf : EpsilonBase f
  · change liftOmegaCarry omegaCarryStep f=compoundStepExt f
    rw [liftOmegaCarry,compoundStepExt,if_pos hf,if_pos hf,compoundOmegaStep]
    congr 1
    funext u
    simp only [higherCarryDiag,compoundCoeffDiagonal,successorCoeffStage,omegaCarryStep_of_epsilonBase hf]
  · change liftOmegaCarry omegaCarryStep f=compoundStepExt f
    rw [liftOmegaCarry,compoundStepExt,if_neg hf,if_neg hf]

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finiteOmegaCarry_diagonal
#print axioms LogicUnity.CrossRepo.finiteOmegaCarry_one
