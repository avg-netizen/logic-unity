import LogicUnity.CrossRepo.RoadCrossRootUniqImage
import LogicUnity.CrossRepo.BOPathIndexGamma
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-- The sums in well-formed descriptions of the second form are limits. -/
theorem pos_limit : ∀ (c : Cnf), Pos c → c ≠ [] → Order.IsSuccLimit (cnfVal εF c)
  | [], _, h => absurd rfl h
  | (o,e)::t, p, _ => by
    have q : 0 < optExp εF o e := by
      cases o with
      | none => exact p e List.mem_cons_self
      | some w => exact (Expr.val_pos epsilon_jump w).trans_le le_self_add
    rw [cnfVal_cons]
    by_cases ht : t = []
    · subst ht
      change Order.IsSuccLimit ((ω:O)^optExp εF o e + 0)
      rw [add_zero]
      exact isSuccLimit_opow_left isSuccLimit_omega0 q.ne'
    · exact Ordinal.isSuccLimit_add _ (pos_limit t (fun e m => p e (List.mem_cons_of_mem _ m)) ht)

/-- The next epsilon number after `C` is not a rank of the class. -/
theorem after_core : ¬ ∃ P, TreeIn P ∧ HasRankRaw P (ε_ ((coreBound:O)+1)) := by
  intro h
  obtain ⟨D,ok,_,e⟩ := class_ranks.mp h
  cases D with
  | low f =>
    have e := epsilon_jump.normal.strictMono.injective e
    exact absurd ((nonote_repr_lt_coreBound f).trans (lt_add_one _)) (by rw [e]; exact lt_irrefl _)
  | idx c =>
    have e : cnfVal εF c = coreBound+1 := epsilon_jump.normal.strictMono.injective e
    obtain ⟨w,f,t,q⟩ := ok.2.2
    have l := pos_limit c ok.2.1 (by rw [q]; simp)
    rw [e] at l
    exact absurd l (Order.not_isSuccLimit_add_one _)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.after_core
