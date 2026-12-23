import LogicUnity.CrossRepo.DotRecoverFullMixedTable
import LogicUnity.CrossRepo.RoadRecoverPattern
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotRecoverFullAgreementAge
open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppRibbonCopy
open RealizeQiSource RealizeAbstractRestriction RealizeAbstractTables RealizeLaverLists RoadRecover
open DotRecoverFullMixedTable
variable {α : Type*} [LinearOrder α] [WellFoundedLT α]
variable {E : EmbeddingAlgebra α} {C : ComposeLaws E} (L : RealizeLaverLists.Laver E C)
variable {u v : E.A} {γ : α}

include L in
theorem eval_agree (H : Agree E γ u v) (w : Code) :
    Agree E γ (RealizeQiSource.eval C u w) (RealizeQiSource.eval C v w) := by
  induction w with
  | gen => exact H
  | app a b A B => exact A.app B
  | comp a b A B => exact agree_comp L A B

/-- Agreement at a cap retains every member of a critical
sequence lying below that cap. This controls witness images
under finite approximation uniformly. -/
theorem kappa_agree (H : Agree E γ u v) (k : ℕ) (B : kappa E u k≤γ) :
    kappa E u k=kappa E v k := by
  induction k with
  | zero => exact H.crit (Or.inl B)
  | succ k IH =>
    have A : kappa E u k≤γ := (kappa_lt_succ E u k).le.trans B
    have Q := IH A
    have E₀ : E.act u (kappa E u k)=E.act v (kappa E u k) := H.act _ (Or.inl B)
    exact E₀.trans (congrArg (E.act v) Q)

include L in
/-- The full signed pattern, not just the positive equations,
survives an agreement at a cap over its tuple. No bound on
outputs of negative graph facts is required. -/
theorem shows_agree {I : Type*} {W : Set Code} {P : Pattern I} {x : I → α}
    (H : Agree E γ u v) (B : ∀ i,x i≤γ) :
    Shows C u W P x↔Shows C v W P x := by
  have F (w : Code) (i j : I) :
      E.act (RealizeQiSource.eval C u w) (x i)=x j↔
        E.act (RealizeQiSource.eval C v w) (x i)=x j := by
    have Q := (eval_agree L H w).act (x i)
    constructor
    · intro X
      exact (Q (Or.inl (X.trans_le (B j)))).symm.trans X
    · intro X
      exact (Q (Or.inr (X.trans_le (B j)))).trans X
  exact ⟨fun X=>⟨X.1,fun w M i j=>(F w i j).symm.trans (X.2 w M i j)⟩,
    fun X=>⟨X.1,fun w M i j=>(F w i j).trans (X.2 w M i j)⟩⟩

#print axioms eval_agree
#print axioms kappa_agree
#print axioms shows_agree
end LogicUnity.CrossRepo.DotRecoverFullAgreementAge
