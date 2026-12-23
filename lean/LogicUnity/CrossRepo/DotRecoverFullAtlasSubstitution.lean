import LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048
namespace LogicUnity.CrossRepo.DotRecoverFullAtlasSubstitution
open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullOrbitAgeIff
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : Self ho)
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => gamma Alg z
local notation "O" => Set.Iio o

/-- Change the generator of an arbitrary compiler expression. -/
def subst (v : Code) : Code → Code
  | .gen => v
  | .app a b => .app (subst v a) (subst v b)
  | .comp a b => .comp (subst v a) (subst v b)

theorem eval_subst (v w : Code) :
    RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z v) w=
      RealizeQiSource.eval Cmp z (subst v w) := by
  induction w with
  | gen => rfl
  | app a b A B => rw [RealizeQiSource.eval,subst,RealizeQiSource.eval,A,B]
  | comp a b A B => rw [RealizeQiSource.eval,subst,RealizeQiSource.eval,A,B]

noncomputable def generated (v : Code) : Self ho := RealizeQiSource.eval Cmp z v

/-- The cap of a substituted generator is an exactly named
cap of the original one. Its level is a table calculation. -/
noncomputable def levelShift (v : Code) (n : ℕ) : ℕ :=
  RealizeQiComparison.index (levelled z) (subst v (RealizeQiComparison.numeral n))

theorem gamma_subst (v : Code) (n : ℕ) :
    gamma Alg (generated z v) n=γ (levelShift z v n) := by
  have H := RealizeQiUniversality.critical (levelled z) (generated z v) (universeLaws ho)
    (RealizeQiComparison.numeral n)
  rw [RealizeQiComparison.index_numeral] at H
  rw [←H]
  change (Alg).crit (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z v) (RealizeQiComparison.numeral n))=_
  rw [eval_subst z]
  exact RealizeQiUniversality.critical (levelled z) z (universeLaws ho) _

theorem shift_mono (v : Code) : StrictMono (levelShift z v) := by
  intro a b H
  apply (RealizeAbstractTables.strict Alg z).lt_iff_lt.mp
  rw [←gamma_subst z v a,←gamma_subst z v b]
  exact RealizeAbstractTables.strict Alg (generated z v) H

/-- Every live numeral of the generated mover has a computable
source-table representative at the shifted cap. -/
noncomputable def projectLetter (v : Code) (n : ℕ) (a : Letters n) : Letters (levelShift z v n) :=
  letterOf (levelShift z v n) (some (subst v (RealizeQiComparison.pure (shiftWord a.val))))

theorem generated_output (v : Code) (n : ℕ) (a : Letters n) (x : O) :
    output (generated z v) n a x=
    (actualCore z).act (some (subst v (RealizeQiComparison.pure (shiftWord a.val)))) x := by
  rw [←letter_action (generated z v)]
  change (Alg).act (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z v) _) x=
    (Alg).act (RealizeQiSource.eval Cmp z (subst v _)) x
  rw [eval_subst z]

theorem match_output (v : Code) (n : ℕ) (a : Letters n) (x : O) :
    output (generated z v) n a x<γ (levelShift z v n)∨
      output z (levelShift z v n) (projectLetter z v n a) x<γ (levelShift z v n) →
    output (generated z v) n a x=output z (levelShift z v n) (projectLetter z v n a) x := by
  rw [generated_output z]
  exact match_core z _ _ x

/-- Restrict a finite signature along the table-computed map
of numeral labels. This operation knows no ordinals. -/
def project {m n : ℕ} (p : Letters n → Letters m) (s : Signature m) : Signature n :=
  (fun a=>s.1 (p a),fun a b=>s.2 (p a) (p b))

/-- Pointwise atlas substitution, including overflow flags
and the exact live relative order. No extra realization
hypothesis is needed. -/
theorem sig_subst (v : Code) (n : ℕ) (x : O) :
    sig (generated z v) n x=project (projectLetter z v n) (sig z (levelShift z v n) x) := by
  classical
  have B (a : Letters n) :
      output (generated z v) n a x<gamma Alg (generated z v) n↔
      output z (levelShift z v n) (projectLetter z v n a) x<γ (levelShift z v n) := by
    rw [gamma_subst z v n]
    constructor
    · intro H
      exact (match_output z v n a x (Or.inl H)).symm.trans_lt H
    · intro H
      exact (match_output z v n a x (Or.inr H)).trans_lt H
  have A (a b : Letters n) :
      (output (generated z v) n a x<output (generated z v) n b x ∧
        output (generated z v) n a x<gamma Alg (generated z v) n ∧
        output (generated z v) n b x<gamma Alg (generated z v) n)↔
      (output z (levelShift z v n) (projectLetter z v n a) x<
          output z (levelShift z v n) (projectLetter z v n b) x ∧
        output z (levelShift z v n) (projectLetter z v n a) x<γ (levelShift z v n) ∧
        output z (levelShift z v n) (projectLetter z v n b) x<γ (levelShift z v n)) := by
    rw [B a,B b]
    constructor <;> rintro ⟨H,A,B⟩
    · rw [match_output z v n a x (Or.inr A),match_output z v n b x (Or.inr B)] at H
      exact ⟨H,A,B⟩
    · rw [←match_output z v n a x (Or.inr A),←match_output z v n b x (Or.inr B)] at H
      exact ⟨H,A,B⟩
  apply Prod.ext
  · funext a
    exact decide_eq_decide.mpr (B a)
  · funext a b
    exact decide_eq_decide.mpr (A a b)

/-- EXACT substitution formula: the finite atlas of a
generated mover is a projection of one finite source atlas,
not a new semantic search on the target rank. -/
theorem atlas_subst (v : Code) (n : ℕ) :
    Atlas (generated z v) n=
      project (projectLetter z v n) '' Atlas z (levelShift z v n) := by
  ext s
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨sig z (levelShift z v n) x,Set.mem_range_self _,(sig_subst z v n x).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,sig_subst z v n x⟩

/-- A complete relative criterion for full finite observation
inclusion between arbitrary generated movers from the same
root, using only projections of that root's finite atlases. -/
theorem generated_iff (v w : Code) :
    GraphAgeTransfer (actualCore (generated z v)).act (actualCore (generated z w)).act↔
      ∀ n,project (projectLetter z v n) '' Atlas z (levelShift z v n)⊆
        project (projectLetter z w n) '' Atlas z (levelShift z w n) := by
  rw [atlas_iff]
  simp only [atlas_subst]

#print axioms gamma_subst
#print axioms atlas_subst
#print axioms generated_iff
end LogicUnity.CrossRepo.DotRecoverFullAtlasSubstitution
