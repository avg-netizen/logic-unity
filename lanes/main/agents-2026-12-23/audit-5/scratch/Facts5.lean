import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
/-! Fifth audit: small facts behind the proposed corrections. Not in the library. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)

/-- 0 and ω are ranks of `OrdP`: the part of "the least set" that has no theorem in `OpsClass`. -/
theorem rankP_zero : RankP 0 := (all_iff (t := .z) trivial).mp trivial
theorem rankP_omega : RankP ω := by
  have h := (all_iff omega_spec.1).mp (all_pow all_one)
  rwa [omega_spec.2] at h

/-- With them, `RankP` is the least set. -/
theorem rankP_is_least : (RankP 0 ∧ RankP ω ∧ (∀ D : Desc, D.Ok → Att D → RankP D.rank) ∧ (∀ x y, RankP x → RankP y → RankP (x+y)) ∧
      ∀ x y, RankP x → RankP y → RankP (x^y)) ∧
    ∀ S : O → Prop, S 0 → S ω → (∀ D : Desc, D.Ok → Att D → S D.rank) → (∀ x y, S x → S y → S (x+y)) →
      (∀ x y, S x → S y → S (x^y)) → ∀ x, RankP x → S x :=
  ⟨⟨rankP_zero,rankP_omega,fun _ => rankP_eps,fun _ _ => .add,fun _ _ => .pow⟩,fun S z w e a p _ h => rankP_least S z w e a p h⟩

/-- The rank of `mixP` is `C`. -/
theorem mixP_rank : HasRankRaw mixP coreBound := by
  have h := (atom_block.mul factor_block).rank
  have f : (ω:O)^(coreBound:O) = coreBound := by
    have q := omega0_opow_epsilon (coreBound:O)
    rwa [show ε_ (coreBound:O) = coreBound from core_fixed] at q
  have l : (ω:O) ≤ coreBound := by
    have := nonote_repr_lt_coreBound omegaNote
    rw [omegaNote_repr] at this
    exact this.le
  have e : (ω:O)*coreBound = coreBound := by
    calc (ω:O)*coreBound = ω^(1:O)*ω^(coreBound:O) := by rw [opow_one,f]
      _ = ω^((1:O)+coreBound) := (opow_add ..).symm
      _ = coreBound := by rw [one_add_of_omega0_le l,f]
  rwa [e] at h

/-- So its rank has a name, although the tool computes none. -/
theorem mixP_named : ∃ i, denotesE epsStep i coreBound := by
  have k : OrdK (stem ++ factorRows) := (OrdZ.base factor_tree).toK
  obtain ⟨x,r,d⟩ := nameOf_spec k
  exact ⟨_,hasRankRaw_unique r factor_block.rank ▸ d⟩
#print axioms rankP_is_least
#print axioms mixP_rank
#print axioms mixP_named
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
