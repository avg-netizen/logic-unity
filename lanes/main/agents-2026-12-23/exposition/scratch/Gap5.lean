import LogicUnity.CrossRepo.RoadCrossRootMain
import LogicUnity.CrossRepo.RnLowChains
-- Two consequences of `class_ranks` that EXPOSITION.md states without a Lean name
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-- A rank of the class below C is `ε_f`, `f < ε₀`, with `f < ω^ω` or `f` a limit. -/
theorem below_core {P : Pat} {x : O} (h : TreeIn P) (r : HasRankRaw P x) (l : x < coreBound) :
    ∃ f : NONote, x = ε_ f.repr ∧ (f.repr < (ω:O)^(ω:O) ∨ Order.IsSuccLimit f.repr) := by
  obtain ⟨D,ok,a,rfl⟩ := class_ranks.mp ⟨P,h,r⟩
  cases D with
  | low f => exact ⟨f,rfl,a⟩
  | idx c => exact absurd ((Lead.ge ok.2.2).trans (epsilon_jump.normal.strictMono.le_apply (x := cnfVal εF c))) (not_le.mpr l)

/-- No rank of the class lies from `ε_(ε₀)` on below C. -/
theorem no_gap {P : Pat} {x : O} (h : TreeIn P) (r : HasRankRaw P x) (lo : ε_ ε₀ ≤ x) : coreBound ≤ x := by
  by_contra c
  obtain ⟨f,rfl,_⟩ := below_core h r (not_le.mp c)
  exact absurd (epsilon_jump.normal.strictMono.le_iff_le.mp lo) (not_le.mpr (LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon f.1))

theorem limit_yes : ∃ P, TreeIn P ∧ HasRankRaw P (ε_ ((ω:O)^(ω:O))) :=
  class_ranks.mpr ⟨.low Calc.indexBound,trivial,.inr (by
    rw [Calc.indexBound_repr]; exact isSuccLimit_opow_left isSuccLimit_omega0 omega0_ne_zero),by
    rw [Desc.rank,Calc.indexBound_repr]⟩

theorem next_no : ¬ ∃ P, TreeIn P ∧ HasRankRaw P (ε_ ((ω:O)^(ω:O)+1)) := by
  rintro ⟨P,h,r⟩
  have w : (ω:O)^(ω:O)+1 < coreBound := by
    have a := nonote_repr_lt_coreBound (Calc.indexBound)
    rw [Calc.indexBound_repr] at a
    exact (Order.IsSuccLimit.add_one_lt (by
      have e : (ω:O)^(coreBound:O) = coreBound := (Expr.val_eps epsilon_jump .seed)
      rw [← e]; exact isSuccLimit_opow_left isSuccLimit_omega0 (ne_of_gt (zero_le.trans_lt a))) a)
  have c : ε_ ((ω:O)^(ω:O)+1) < (coreBound:O) := by
    have e : ε_ (coreBound : O) = coreBound := expr_fixed .seed
    conv_rhs => rw [← e]
    exact epsilon_jump.normal.strictMono w
  obtain ⟨f,e,k⟩ := below_core h r c
  rw [← epsilon_jump.normal.strictMono.injective e] at k
  rcases k with k|k
  · exact absurd k (not_lt.mpr le_self_add)
  · exact absurd (Order.succ_eq_add_one ((ω:O)^(ω:O)) ▸ k) (Order.not_isSuccLimit_succ _)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.no_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.limit_yes
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.next_no
