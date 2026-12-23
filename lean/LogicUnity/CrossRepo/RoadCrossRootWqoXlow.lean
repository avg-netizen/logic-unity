import LogicUnity.CrossRepo.RoadCrossRootWqoXleast
import LogicUnity.CrossRepo.RoadCrossRootOpsCone
/-!
# CROSS-ROOT: the ranks of the class over the wider blocks lie below the height

* `At.low`, `Tm.low`: the value of every term is below the height of the epsilon base. No normality is needed.
* **`rankW_height`**: all ranks of `OrdW` are below the height; **`rankW_ordK`**: each of them is the rank of a tape of `OrdK`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
namespace Wide
variable {x y p q c : O} {i : ℕ} {P : Pat}

theorem height_index (h : c < height εF) : ε_ c < height εF := by
  have e := height_fixes epsilon_jump 0
  change ε_ (height εF) = height εF at e
  exact (epsilon_jump.normal.strictMono h).trans_eq e

/-- The points of the steps of all stages stay below the height. -/
theorem height_point (i : ℕ) (hp : p < height εF) (hq : q < height εF) (hc : c < height εF) :
    sectionAfter (stage εF i) p q c < height εF := by
  have j := support epsilon_jump i
  have d := (stage_large_mem epsilon_jump (Nat.lt_succ_self i) ⟨_,height_fixes epsilon_jump (i+1)⟩).2 p hp
  exact ((sectionAfter_cmp_of_diag j.normal j.eps hp d (b:=q) (c:=c)).2.2 hq).1 hc

mutual
theorem At.low : ∀ a : At, a.val < height εF
  | .sd => by rw [At.val]; exact core_low
  | .ix c => by rw [At.ix_fix]; exact height_index c.low
  | .mv i p q c => by rw [At.val]; exact height_point i p.low q.low c.low
theorem Tm.low : ∀ t : Tm, t.val < height εF
  | .z => by rw [vz]; exact zero_lt_one.trans one_low
  | .pw e r => by
    rw [Tm.val]
    refine height_add ?_ r.low
    rw [← height_pow]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr e.low
  | .at a r => by rw [Tm.val]; exact height_add a.low r.low
end

/-- **All ranks of the class are below the height.** -/
theorem rankW_height (h : RankW x) : x < height εF := by
  obtain ⟨t,_,_,rfl⟩ := ordW_ranks.mp h
  exact t.low

/-- **Every rank of the class is the rank of a tape of `OrdK`**, and so of `OrdC`. -/
theorem rankW_ordK (h : RankW x) : (∃ Q, OrdK Q ∧ HasRankRaw Q x) ∧ ∃ Q, OrdC Q ∧ HasRankRaw Q x :=
  ⟨ordK_ranks.mpr (rankW_height h),ordC_ranks.mpr (rankW_height h)⟩

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
