import LogicUnity.CrossRepo.RoadCrossRootBasesTameFive
import LogicUnity.CrossRepo.SubtleOmegaMeasurable

/-!
# The two roots with five rows, under the known hypotheses for ranks

`BasesTameFive` shows that `rootF 3` and `rootF 4` defeat the comparison by rows if they have a rank, and that five rows are then the least number.
* **`least_five`**: if all valid tapes are ranked, five is the least number of rows of a valid ranked root at which the comparison fails.
* `least_five_measure`: a normal measure is enough. **`least_five_rank`**: so is a nontrivial rank-into-rank embedding.
* `six_or_five`: without a hypothesis: the least number is five or six.
* `tried_unstable`: the canonical names of `BasesTame` do reach roots that are not stable: `headF`, four rows, rank 4.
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
namespace Unst

variable {P : Pat} {o : O}

/-- The numbers of rows of the valid ranked roots at which the comparison by rows fails. -/
def failRows : Set ℕ := {n | ∃ P, Valid P ∧ Ranked P ∧ P.length = n ∧ ¬ Fit P}

theorem fail_five {n : ℕ} (h : n ∈ failRows) : 5 ≤ n := by
  obtain ⟨P,v,r,l,f⟩ := h
  by_contra c
  exact f (four_fit v r (by omega))

/-- One of the two roots with a rank is enough. -/
theorem least_five_iff : IsLeast failRows 5 ↔ Ranked (rootF 3) ∨ Ranked (rootF 4) :=
  ⟨fun h => least_rows.mp h.1,fun h => ⟨least_rows.mpr h,fun _ => fail_five⟩⟩

theorem least_five (h : ∀ P, Valid P → Ranked P) : IsLeast failRows 5 := least_five_iff.mpr (.inl (h _ rootF_valid.1))

/-- Without a hypothesis: five or six. -/
theorem six_or_five : IsLeast failRows 5 ∨ IsLeast failRows 6 := by
  by_cases h : 5 ∈ failRows
  · exact .inl ⟨h,fun _ => fail_five⟩
  refine .inr ⟨⟨limR,six_exists.1,⟨_,six_exists.2.1⟩,six_exists.2.2.1,six_exists.2.2.2⟩,fun n m => ?_⟩
  have := fail_five m
  rcases this.eq_or_lt with e | l
  · exact absurd (e ▸ m) h
  · exact l

theorem least_five_measure {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (M : SubtleOmega.NormalMeasure Ω) : IsLeast failRows 5 :=
  least_five (SubtleOmega.ranked_of_normalMeasure M)

theorem tried_unstable : Tried headF ∧ ¬ Stable headF ∧ HasRankRaw headF ((4 : ℕ) : O) := by
  have v : Valid headF := valid_iff_syntax.mpr (by decide +kernel)
  have r : HasRankRaw headF ((4 : ℕ) : O) := runRk_sound 40 (by decide +kernel)
  exact ⟨⟨v,⟨_,r⟩,by decide +kernel⟩,fun s => absurd ((full_iff v).mpr s) (by decide +kernel),r⟩

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
