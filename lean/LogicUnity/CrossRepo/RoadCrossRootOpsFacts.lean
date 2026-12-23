import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootOpsPlace

/-!
# CROSS-ROOT: four facts that the fifth audit found without a theorem

* **`rankP_is_least`**: the ranks of `OrdP` are the least set with 0, ω and the attained epsilon numbers that is closed under sum and power:
  they are such a set, and every such set contains them (`rankP_least`).
* `mixP_rank`: the tape `mixP`, which is in `OrdP` and not in `OrdK`, has the rank `coreBound`. `mixP_named`: so its rank has a name.
* **`name_halts`**: the search of the tape tool for a name, `Tool.name`, ends on every tape of `OrdK`, at every large budget.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (clearName_halts)

/-! ## The ranks of `OrdP` -/

theorem rankP_zero : RankP 0 := (all_iff (t := .z) trivial).mp trivial

theorem rankP_omega : RankP ω := by
  have h := (all_iff omega_spec.1).mp (all_pow all_one)
  rwa [omega_spec.2] at h

/-- **The ranks of `OrdP` are the least set** that contains 0, ω and the attained epsilon numbers and is closed under sum and power. -/
theorem rankP_is_least : (RankP 0 ∧ RankP ω ∧ (∀ D : Desc, D.Ok → Att D → RankP D.rank) ∧ (∀ x y, RankP x → RankP y → RankP (x+y)) ∧
      ∀ x y, RankP x → RankP y → RankP (x^y)) ∧
    ∀ S : O → Prop, S 0 → S ω → (∀ D : Desc, D.Ok → Att D → S D.rank) → (∀ x y, S x → S y → S (x+y)) →
      (∀ x y, S x → S y → S (x^y)) → ∀ x, RankP x → S x :=
  ⟨⟨rankP_zero,rankP_omega,fun _ => rankP_eps,fun _ _ => .add,fun _ _ => .pow⟩,fun S z w e a p _ h => rankP_least S z w e a p h⟩

/-! ## The tape `mixP` -/

/-- **The rank of `mixP`** is `coreBound`: ω times it. -/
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

/-- **The rank of `mixP` has a name**, although `mixP` is not in `OrdK` and the tape tool computes none for it. Existence. -/
theorem mixP_named : ∃ x i, HasRankRaw mixP x ∧ denotesE epsStep i x := by
  obtain ⟨x,r,d⟩ := nameOf_spec (OrdZ.base factor_tree).toK
  exact ⟨coreBound,_,mixP_rank,hasRankRaw_unique r factor_block.rank ▸ d⟩

/-! ## The search of the tool for a name -/

namespace Tool
variable {P : Pat}

theorem clauseT_settles (r : Reader) (v : Valid P) (h : WideK P) : Compose.Some' fun f => clauseT r f P := by
  rcases h with h|h|h
  · obtain ⟨U,rfl,u⟩ := h
    obtain ⟨D,d⟩ := Option.isSome_iff_exists.mp ((descT_class U).mpr u)
    obtain ⟨N,a⟩ := nameC_total (descT_sound d).ok
    refine ⟨N,fun n l => orElse_some' (orElse_some' ?_)⟩
    rw [if_pos (by rw [drop_stem]),drop_stem,r.eq,d]
    exact a n l
  · obtain ⟨N,a⟩ := clearName_halts v h
    exact ⟨N,fun n l => orElse_some' (orElse_some (a n l))⟩
  · obtain ⟨N,a⟩ := gapN_settles h
    exact ⟨N,fun n l => orElse_some (by rw [gapNR_eq]; exact a n l)⟩

/-- **On every tape of `OrdK` the search for a name ends**, at every large budget. No budget is computed. The name is right by `name_sound`. -/
theorem name_halts (h : OrdK P) : ∃ N, ∀ f, N ≤ f → (name f P).isSome = true :=
  Joint.nameJ_halts (g:=clauseT reader) (K:=fun P => Valid P ∧ Joint.Low P ∧ WideK P) Joint.low_closed
    (clauseT_sound reader) (fun h => clauseT_settles reader h.1 h.2.2) (Joint.low_leaves h (OrdK.low h)) (OrdK.low h)

end Tool
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
